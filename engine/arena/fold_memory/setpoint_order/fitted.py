"""Fit an abstract heat graph to eight pooled returns, and replay its rational certificate."""
import argparse
import json
import sys
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from order import equilibrium, input_vector
from clock import UNITS, clock
from hosts import Cone3D, Host

FILE = HERE / "fitted.json"
PADS = (("private", "3/8", 1), ("shared", "1/2", 2))


def decimal(x):
    return D(x.numerator) / D(x.denominator)


def inner_by_moments(p, r, moments):
    return sum(a*b*moments[i+j] for i, a in enumerate(p) for j, b in enumerate(r))


def value(p, x):
    v = D(0)
    for a in reversed(p):
        v = x*v+a
    return v


def multiply_linear(p, root):
    return [a-root*b for a, b in zip([D(0)]+p, p+[D(0)])]


def recurrence(p, previous, alpha, beta):
    following = multiply_linear(p, alpha)
    for i, coefficient in enumerate(previous):
        following[i] -= beta*coefficient
    return following


def radau(moments):
    """Five-node left Gauss–Radau for the decaying part in z=exp(-rate/32)."""
    left = D(1)/1024
    weighted = [b-left*a for a, b in zip(moments, moments[1:])]
    p, previous, previous_norm, roots = [D(1)], [], D(1), []
    for _ in range(4):
        norm = inner_by_moments(p, p, weighted)
        alpha = inner_by_moments([D(0)]+p, p, weighted)/norm
        following = recurrence(p, previous, alpha, norm/previous_norm)
        bounds = [left]+roots+[D(1)]
        roots = []
        for lo, hi in zip(bounds, bounds[1:]):
            positive = value(following, lo) > 0
            assert positive != (value(following, hi) > 0)
            for _ in range(160):
                mid = (lo+hi)/2
                if (value(following, mid) > 0) == positive:
                    lo = mid
                else:
                    hi = mid
            roots.append((lo+hi)/2)
        previous, p, previous_norm = p, following, norm
    nodes = [left]+roots
    atoms = []
    for i, z in enumerate(nodes):
        cardinal = [D(1)]
        for j, other in enumerate(nodes):
            if i != j:
                cardinal = multiply_linear(cardinal, other)
        weight = inner_by_moments(cardinal, [D(1)], moments)/value(cardinal, z)
        assert weight > 0
        atoms.append((-32*z.ln(), weight))
    return atoms


def path_from_measure(atoms, pad_mass):
    """Orthogonalize in decay rate; ground-state transform yields a conservative path."""
    def inner(p, r):
        return sum(w*value(p, x)*value(r, x) for x, w in atoms)
    p, previous, previous_norm = [D(1)], [], D(1)
    volumes, edges = [], []
    for k in range(len(atoms)):
        norm = inner(p, p)
        volumes.append(pad_mass*p[0]**2/norm)
        if k:
            # Negative off-diagonal after alternation; divide by native clock N².
            edges.append(pad_mass*abs(previous[0]*p[0])/previous_norm/16)
        if k+1 < len(atoms):
            alpha = inner([D(0)]+p, p)/norm
            following = recurrence(p, previous, alpha, norm/previous_norm)
            previous, p, previous_norm = p, following, norm
    return volumes, edges


def number(x):
    return format(x.quantize(D("1e-23")), "f").rstrip("0").rstrip(".")


def construct(cone, intervals, q):
    """Only the eight interval midpoints, equilibrium and pad geometry enter the fit."""
    mass = [sum(cone.vol[s] for s in cone.sites if cone.x[s] == cone.y[s] == k)
            for _, _, k in PADS]
    weights = [decimal(1/a/sum(1/b for b in mass)) for a in mass]
    eq = decimal(q)
    moments = [1-eq]+[(D(lo)+hi)/(2*UNITS)-eq for lo, hi in intervals]
    positive = radau(moments)
    groups = [[(D(0), eq*w)] for w in weights]
    left = (1-eq)*weights[0]
    for rate, w in positive:
        lower = min(left, w)
        if lower:
            groups[0].append((rate, lower))
            left -= lower
        if w > lower:
            groups[1].append((rate, w-lower))
    graph = {"fit": "N=4 equal-half cone; arbitrary fitted conductances; two disconnected paths with split pad endpoints",
             "clock_multiplier": 16, "ports": [], "volumes": {}, "edges": []}
    for (name, depth, k), a, w, group in zip(PADS, mass, weights, groups):
        volumes, edges = path_from_measure([(x,v/w) for x,v in group], decimal(a))
        traces = [name+"-E", name+"-I"]
        graph["ports"].append({"setpoint_depth": depth, "bin": k, "traces": traces})
        for label, side in zip(traces, ("E", "I")):
            graph["volumes"][label] = number(decimal(cone.vol[side,k,k]))
        for j in range(1, len(volumes)):
            label = name+str(j)
            # Exact component mass preserves the measured equilibrium after rounding.
            if j == len(volumes)-1:
                volumes[j] = decimal(a)/eq-sum(D(graph["volumes"][v])
                                                 for v in graph["volumes"] if v.startswith(name))
            graph["volumes"][label] = number(volumes[j])
            if j == 1:
                for trace in traces:
                    graph["edges"].append([trace, label, number(edges[0]/2)])
            else:
                graph["edges"].append([name+str(j-1), label, number(edges[j-1])])
    return graph


def verify(graph, cone, intervals, q):
    h = Host("FittedGraph", 4, graph["fit"], False)
    assert graph["clock_multiplier"] == h.n**2
    pad_bins = {}
    for port, (name, depth, k) in zip(graph["ports"], PADS):
        assert (port["setpoint_depth"], port["bin"], port["traces"]) == (depth, k, [name+"-E", name+"-I"])
        for label, side in zip(port["traces"], ("E", "I")):
            assert F(graph["volumes"][label]) == cone.vol[side,k,k]
            pad_bins[label] = k
    assert len(pad_bins) == 4 and len(graph["ports"]) == 2
    for label, mass in graph["volumes"].items():
        assert F(mass) > 0
        k = pad_bins.get(label, -1)
        h.add(label, F(mass), k, k)
    assert len(h.sites) <= 10
    for a, b, c in graph["edges"]:
        assert F(c) > 0 and a != b
        h.link(a, b, F(c))
    # A heat pulse cannot reach the other contact in this particular fitted wiring.
    private, shared = (set(port["traces"]) for port in graph["ports"])
    reached = set(private)
    while True:
        expanded = reached | {t for a, b in h.links for s, t in ((a, b), (b, a)) if s in reached}
        if expanded == reached:
            break
        reached = expanded
    assert reached.isdisjoint(shared)
    f = input_vector(h)
    native_f = input_vector(cone)
    initial_return = sum(h.vol[s]*f[s]**2 for s in h.sites)
    assert initial_return == sum(cone.vol[s]*native_f[s]**2 for s in cone.sites)
    returns = clock(h, f)
    eq = equilibrium(h, f)
    bounds = [max(abs(cl-rh), abs(ch-rl)) for (cl,ch),(rl,rh) in zip(intervals, returns)]
    assert eq == q and max(bounds) <= 1
    return {"initial_return": str(initial_return),
            "equilibrium": str(eq), "interval_denominator": UNITS,
            "fitted_return_intervals": returns, "absolute_error_upper_numerators": bounds}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="regenerate fitted.json from the native fixture")
    args = parser.parse_args()
    cone = Cone3D(4)
    f = input_vector(cone)
    intervals, q = clock(cone, f), equilibrium(cone, f)
    if args.record:
        with localcontext() as ctx:
            ctx.prec = 64
            graph = construct(cone, intervals, q)
        graph["verification"] = verify(graph, cone, intervals, q)
        FILE.write_text(json.dumps(graph, indent=2)+"\n")
    graph = json.loads(FILE.read_text())
    result = verify(graph, cone, intervals, q)
    assert result == graph["verification"]
    print(f"{len(graph['volumes'])} vertices; max normalized error ≤ "
          f"{max(result['absolute_error_upper_numerators'])}/{UNITS}; equilibrium {q} exactly.")


if __name__ == "__main__":
    main()
