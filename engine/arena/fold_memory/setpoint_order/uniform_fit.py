"""Reconstruct and check a fitted reversible network for the four-bin pooled return."""
import argparse
import json
from decimal import localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fitted import PADS, decimal, number
from clock import UNITS, clock, scaled_interval
from order import equilibrium, input_vector
from hosts import Cone3D, Host


EQUILIBRIUM = F(10,77)
RATES = (F("13.01559"), F("41.16020"), F("105.20854"))
WEIGHTS = (F("0.0610105"), F("0.3433310"))
WEIGHTS += (1-EQUILIBRIUM-sum(WEIGHTS),)


def rational_path(atoms, pad_mass):
    """Stieltjes recurrence on values at the atoms, with the first atom at zero."""
    previous = [F(0)]*len(atoms)
    p = [F(1)]*len(atoms)
    previous_norm = F(1)
    volumes, edges = [], []
    for degree in range(len(atoms)):
        norm = sum(w*v*v for (_,w),v in zip(atoms,p))
        volumes.append(pad_mass*p[0]**2/norm)
        if degree:
            edges.append(pad_mass*abs(previous[0]*p[0])/(16*previous_norm))
        alpha = sum(rate*w*v*v for (rate,w),v in zip(atoms,p))/norm
        following = [(rate-alpha)*v - norm/previous_norm*u
                     for (rate,_),v,u in zip(atoms,p,previous)]
        previous, p, previous_norm = p, following, norm
    return volumes, edges


def construct(exact=False):
    cone = Cone3D(4)
    q = EQUILIBRIUM
    # Fit on 500 log-spaced times [1e-5,4], with equilibrium and y(0) fixed.
    # Freeze rounded modal rates and weights before the conservative-path construction.
    atoms = list(zip(RATES,WEIGHTS))
    def encode(x):
        return str(x) if exact else number(decimal(x))
    graph = {"fit": "N=4 equal-half cone, pooled channel; fitted rates and internal volumes",
             "clock_multiplier": 16, "ports": [], "volumes": {}, "edges": []}
    for (name, depth, k), weight in zip(PADS, (F(5,8), F(3,8))):
        a = sum(cone.vol[side,k,k] for side in ("E","I"))
        portion = (1-q)*weight
        measure = [(F(0),q)]
        while portion > 0:
            rate, available = atoms[0]
            used = min(portion, available)
            measure.append((rate, used/weight))
            portion -= used
            if used == available:
                atoms.pop(0)
            else:
                atoms[0] = rate, available-used
        masses, conductances = rational_path(measure, a)
        traces = [name+"-E", name+"-I"]
        graph["ports"].append({"setpoint_depth": depth, "bin": k, "traces": traces})
        for trace in traces:
            graph["volumes"][trace] = encode(a/2)
        remaining = a/q-a
        for j in range(1, len(masses)):
            site = name+str(j)
            recorded_mass = encode(remaining if j == len(masses)-1 else masses[j])
            graph["volumes"][site] = recorded_mass
            remaining -= F(recorded_mass)
            if j == 1:
                for trace in traces:
                    graph["edges"].append([trace, site, encode(conductances[0]/2)])
            else:
                graph["edges"].append([name+str(j-1), site, encode(conductances[j-1])])
    return graph


def verify(graph):
    h = Host("PooledUniformFit",4,graph["fit"],False)
    cone = Cone3D(4)
    bins = {}
    for p, (name, depth, k) in zip(graph["ports"], PADS):
        assert p == {"setpoint_depth": depth, "bin": k, "traces": [name+"-E",name+"-I"]}
        for label, side in zip(p["traces"], ("E","I")):
            assert F(graph["volumes"][label]) == cone.vol[side,k,k]
            bins[label] = k
    assert len(bins) == 4
    for label, mass in graph["volumes"].items():
        assert F(mass) > 0
        k = bins.get(label,-1)
        h.add(label,F(mass),k,k)
    assert len(h.sites) == 8 and graph["clock_multiplier"] == h.n**2
    for a,b,c in graph["edges"]:
        assert F(c) > 0 and a != b
        h.link(a,b,F(c))
    f = input_vector(h)
    assert sum(h.vol[s]*f[s]**2 for s in h.sites) == F(16,15)
    assert equilibrium(h,f) == EQUILIBRIUM
    return h


def jump_rows(h):
    rows = {s: {} for s in h.sites}
    for (a,b), c in h.links.items():
        for s,t in ((a,b),(b,a)):
            rows[s][t] = 16*c/h.vol[s]
    return rows


def verify_three_rates(rounded):
    """Prove the exact three-rate response is uniformly within 1e-15 of the rounded graph."""
    exact = verify(construct(exact=True))
    rows = jump_rows(exact)
    f = input_vector(exact)
    launch = f.copy()
    # Check four moments and the annihilating polynomial of the actual rational generator.
    rates = (F(0),) + RATES
    weights = (EQUILIBRIUM,) + WEIGHTS
    v = launch.copy()
    annihilator = launch.copy()
    def positive_heat(vector):
        return {s: sum(r*(vector[s]-vector[t]) for t,r in row.items())
                for s,row in rows.items()}
    for k, rate in enumerate(rates):
        moment = sum(exact.vol[s]*f[s]*v[s] for s in f)/F(16,15)
        assert moment == sum(w*x**k for x,w in zip(rates,weights))
        v = positive_heat(v)
        applied = positive_heat(annihilator)
        annihilator = {s: applied[s]-rate*u for s,u in annihilator.items()}
    assert not any(annihilator.values())

    rounded_rows = jump_rows(rounded)
    # Duhamel and l-infinity Markov contraction give at most t times this error.
    gap = 2*max(sum(abs(r-rounded_rows[s][t]) for t,r in row.items())
                for s,row in rows.items())
    error_through_four = 4*gap*max(f.values())/F(16,15)
    # Both collocated responses decrease to q. Beyond t=4 the ideal transient
    # is at most (1-q)exp(-4 min(rate)) < 2^-52 and the rounded one is at
    # most this plus its discrepancy at t=4.
    assert min(RATES) > 13
    assert error_through_four + F(1,2**52) < F(1,10**15)


def decreasing_exponential(x):
    """Rational bounds for exp(-x), by a positive Taylor sum and geometric tail."""
    term = total = F(1)
    for k in range(1, 256):
        term *= x/k
        total += term
        if k+2 > x:
            tail = term*x/(k+1)/(1-x/(k+2))
            if tail < F(1,10**14):
                return 1/(total+tail), 1/total
    raise ArithmeticError("Exponential enclosure failed")


def verify_order_floor():
    """Four alternating residuals exclude two positive decay rates at tolerance .002."""
    q, a = F(10,77), F(117,500)
    times = (F(1,240), F(1,44), F(1,16), F(3,16))
    residuals = []
    for j, t in enumerate(times):
        h = Cone3D(4)
        # The fixed clock's first tick on these links equals time t on the native links.
        h.links = {edge: c*(32*t) for edge,c in h.links.items()}
        lo, hi = clock(h,input_vector(h))[0]
        slow = decreasing_exponential(F(117,5)*t)
        fast = decreasing_exponential(F(897,10)*t)
        g = [q+a*s+(1-q-a)*f for s,f in zip(slow,fast)]
        interval = scaled_interval(g[0]-F(hi,UNITS), g[1]-F(lo,UNITS))
        lower = interval[0] if j % 2 == 0 else -interval[1]
        assert lower > UNITS//500
        residuals.append(interval)
    return residuals


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true",help="write the graph as rational decimals")
    args = p.parse_args()
    with localcontext() as ctx:
        ctx.prec = 64
        graph = construct()
    verify_three_rates(verify(graph))
    path = HERE/"uniform_fit.json"
    if args.record:
        path.write_text(json.dumps(graph,indent=2)+"\n")
    assert json.loads(path.read_text()) == graph
    print("Alternating two-mode comparison residuals, divided by", UNITS, ":", verify_order_floor())
    print("Exact three-rate curve differs from the stored graph by less than 1e-15 for all times.")
    print("Eight-state pooled fit reproduces its stored graph, pad masses, initial value and equilibrium.")
