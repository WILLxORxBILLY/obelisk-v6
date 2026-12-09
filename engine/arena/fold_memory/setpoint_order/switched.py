"""Certify a full 2x2 impulse response on [0,infinity) using exact rational bounds."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from clock import Q, BITS, UNITS, poisson, stochastic_rows, self_read
from order import input_vector
from hosts import Host, Cone3D, Cone3DExactArea, WeightedTable

HERE = Path(__file__).resolve().parent
CHANNELS = ((0, 0), (0, 1), (1, 1))
BLOCK_STEPS = 128


def graph(spec):
    table = WeightedTable(4)
    h = Host("ConnectedFit", 4, "fitted positive scalar table with ten addresses", False)
    for i, j, mass in spec["volumes"]:
        assert F(mass) > 0
        h.add((i, j), F(mass), i, j)
    for a, b, c in spec["conductances"]:
        assert F(c) > 0
        h.link(tuple(a), tuple(b), F(c))
    assert h.sites == table.sites and h.links.keys() == table.links.keys()
    assert all(h.vol[k, k] == table.vol[k, k] for k in (1, 2))
    return h


def kernel(dt, rate, rows):
    """Entrywise lower approximation to the exact heat matrix, with its row-sum defect."""
    weights = poisson(rate * dt)
    columns = []
    for j in range(len(rows)):
        v = [Q*int(i == j) for i in range(len(rows))]
        mix = [weights[0]*x for x in v]
        for w in weights[1:]:
            v = [sum(c*v[k] for k, c in row) >> BITS for row in rows]
            mix = [s+w*x for s, x in zip(mix, v)]
        columns.append([x >> BITS for x in mix])
    matrix = list(zip(*columns))
    defect = max(Q-sum(row) for row in matrix)
    assert 0 <= defect < Q
    return matrix, defect


class TwoContacts:
    def __init__(self, h):
        f = input_vector(h)
        scale = self_read(h, f)
        self.scale = scale
        self.rate, self.rows = stochastic_rows(h)
        self.states, self.reads, self.ceilings = [], [], []
        self.curvature, self.initial_self = [], []
        self.errors = [F(1, Q), F(1, Q)]
        components = {}
        for s in h.sites:
            # Both native sheets are connected; the positive fitted table has one component.
            label = s[0] if len(s) == 3 else "table"
            components.setdefault(label, []).append(s)
        deposits = []
        for pad in (1, 2):
            g = {s: 2*f[s] if h.x[s] == h.y[s] == pad else F(0) for s in h.sites}
            self.reads.append([(i, h.vol[s]*g[s]) for i, s in enumerate(h.sites) if g[s]])
            assert sum(w for _, w in self.reads[-1]) == 1
            self.states.append([int(Q*g[s]/scale) for s in h.sites])
            self.ceilings.append(max(g.values())/scale)
            self.initial_self.append(self_read(h, g)/scale)
            Lg = dict.fromkeys(h.sites, F(0))
            for (a, b), c in h.links.items():
                flux = h.n**2*c*(g[b]-g[a])
                Lg[a] += flux/h.vol[a]
                Lg[b] -= flux/h.vol[b]
            self.curvature.append(self_read(h, Lg)/scale)
            deposits.append([sum(h.vol[s]*g[s] for s in group) for group in components.values()])
        masses = [sum(h.vol[s] for s in group) for group in components.values()]
        self.eq = [sum(x*y/v for x, y, v in zip(deposits[i], deposits[j], masses))/scale
                   for i, j in CHANNELS]

    def prepare(self, dt):
        self.matrix, defect = kernel(dt, self.rate, self.rows)
        self.loss = [(1+ceiling*defect)/Q for ceiling in self.ceilings]

    def advance(self):
        for i, state in enumerate(self.states):
            self.states[i] = [sum(c*x for c, x in zip(row, state)) >> BITS for row in self.matrix]
            self.errors[i] += self.loss[i]
        outs = []
        for i, j in CHANNELS:
            low = sum(w*self.states[i][k] for k, w in self.reads[j])/Q
            outs.append((low, low+self.errors[i]))
        return outs

    def second_bound(self, i, j, t):
        # Spectral theorem and Cauchy-Schwarz; AM-GM rationalizes the geometric mean.
        at_zero = (self.curvature[i]+self.curvature[j])/2
        if t == 0:
            return at_zero
        return min(at_zero, (self.initial_self[i]+self.initial_self[j])/(2*t*t))

    def tail_bound(self, at_end, i, j):
        # exp(-tH) minus its stationary projection is positive semidefinite.
        return sum(at_end[2*k][1]-self.eq[2*k] for k in (i, j))/2


def upper_units(x):
    return -(-x*UNITS // 1)


def compare(native, rival):
    a, b = TwoContacts(native), TwoContacts(rival)
    assert a.scale == b.scale and a.initial_self == b.initial_self
    t, end = F(0), F(1, 32)
    worst = [F(0)]*3
    previous = [F(0)]*3
    while t < 1:
        dt = (end-t)/BLOCK_STEPS
        a.prepare(dt)
        b.prepare(dt)
        for _ in range(BLOCK_STEPS):
            ha, hb = a.advance(), b.advance()
            for k, (i,j) in enumerate(CHANNELS):
                gap = max(ha[k][1]-hb[k][0], hb[k][1]-ha[k][0])
                curvature = a.second_bound(i,j,t) + b.second_bound(i,j,t)
                worst[k] = max(worst[k], max(previous[k],gap) + curvature*dt*dt/8)
                previous[k] = gap
            t += dt
        end *= 2
    tail = [abs(a.eq[k]-b.eq[k]) + a.tail_bound(ha,i,j) + b.tail_bound(hb,i,j)
            for k,(i,j) in enumerate(CHANNELS)]
    return {"initial_scale":str(a.scale), "native_equilibrium":list(map(str,a.eq)),
            "rival_equilibrium":list(map(str,b.eq)), "tail_starts":str(t),
            "finite_upper":list(map(upper_units,worst)), "tail_upper":list(map(upper_units,tail)),
            "uniform_upper":[upper_units(max(x,y)) for x,y in zip(worst,tail)]}


def calculate():
    specs = json.loads((HERE/"switched_graphs.json").read_text())
    out = {}
    for make in (Cone3D, Cone3DExactArea):
        h = make(4)
        out[h.name] = compare(h, graph(specs[h.name]))
        assert max(out[h.name]["uniform_upper"]) < UNITS//500, out[h.name]
    # Every connected, unit-gain table has the constant equilibrium matrix 1/(D V).
    # Its minimax entrywise error with free V is half the native equilibrium range.
    for name, row in out.items():
        native = list(map(F, row["native_equilibrium"]))
        low, high = min(native), max(native)
        center = (low+high)/2
        assert all(F(v) == center for v in row["rival_equilibrium"])
        row["optimal_connected_equilibrium_error"] = str((high-low)/2)
        assert F(row["initial_scale"]) == F(16, 15)
        row["fixed_native_volume_equilibrium_error"] = str(max(abs(x-F(15,128)) for x in native))
        assert F(row["fixed_native_volume_equilibrium_error"]) > F(1,500)
        determinant = native[0]*native[2]-native[1]**2
        assert determinant == (0 if name == "Cone3D" else F(1,32768))
    return {"error_denominator":UNITS,"channels":["private self","cross","shared self"],"fits":out}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = calculate()
    output = HERE/"switched.json"
    if args.record:
        output.write_text(json.dumps(result,indent=2)+"\n")
    assert json.loads(output.read_text()) == result
    print(result)
