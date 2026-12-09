"""Enclose the absolute pooled-response error on [0, infinity) at N=4."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from clock import BITS, Q, UNITS, poisson, scaled_interval, self_read, stochastic_rows
from fitted import PADS
from order import equilibrium, input_vector
from hosts import Cone3D, Host


HERE = Path(__file__).resolve().parent
LIMIT = UNITS // 500
SUBDIVISIONS = 256


def fitted_host(graph, cone):
    host = Host("FittedGraph", 4, graph["fit"], False)
    assert graph["clock_multiplier"] == host.n**2 and len(graph["ports"]) == 2
    pads = {}
    for pad, (name, depth, k) in zip(graph["ports"], PADS):
        assert pad == {"setpoint_depth": depth, "bin": k, "traces": [name+"-E", name+"-I"]}
        for s, side in zip(pad["traces"], ("E", "I")):
            pads[s] = k
            assert F(graph["volumes"][s]) == cone.vol[side, k, k]
    for s, v in graph["volumes"].items():
        assert F(v) > 0
        host.add(s, F(v), pads.get(s, -1), pads.get(s, -1))
    assert len(host.sites) <= 10
    for a, b, c in graph["edges"]:
        assert a != b and F(c) > 0
        host.link(a, b, F(c))
    return host


class Evolution:
    """Positive rational uniformization with a componentwise lower iterate."""
    def __init__(self, host):
        f = input_vector(host)
        self.h0 = self_read(host, f)
        self.eq = equilibrium(host, f)
        self.receiver = [(i, host.vol[s]*f[s]) for i, s in enumerate(host.sites) if f[s]]
        assert sum(w for _, w in self.receiver) == 1
        self.ceiling = max(f.values()) / self.h0
        self.state = [int(Q*f[s]/self.h0) for s in host.sites]
        self.error = F(1, Q)
        self.rate, self.rows = stochastic_rows(host)
        self.defect = max(Q - sum(v for _, v in row) for row in self.rows)
        derivative = dict.fromkeys(host.sites, F(0))
        for (a, b), c in host.links.items():
            flow = host.n**2 * c * (f[b]-f[a])
            derivative[a] += flow/host.vol[a]
            derivative[b] -= flow/host.vol[b]
        self.curvature = self_read(host, derivative) / self.h0

    def prepare(self, dt):
        self.pieces = max(1, -(-self.rate*dt // 8))
        self.weights = poisson(self.rate*dt/self.pieces)
        power_loss = (self.ceiling*self.defect + 1) / Q
        self.loss = ((len(self.weights)-1)*power_loss +
                     (self.ceiling*(Q-sum(self.weights)) + 1) / Q)

    def advance(self):
        for _ in range(self.pieces):
            power = self.state
            mix = [self.weights[0]*x for x in power]
            for w in self.weights[1:]:
                power = [sum(p*power[j] for j, p in row) >> BITS for row in self.rows]
                for i, x in enumerate(power):
                    mix[i] += w*x
            self.state = [v >> BITS for v in mix]
            self.error += self.loss
        lo = sum(w*self.state[i] for i, w in self.receiver) / Q
        return scaled_interval(lo, lo + self.error)


def compare(native, fitted):
    """Interpolate the difference using the two individually convex self responses."""
    a, b = Evolution(native), Evolution(fitted)
    assert a.h0 == b.h0 and a.eq == b.eq
    curvature = max(a.curvature, b.curvature)
    t, stop = F(0), F(1, 32)
    previous_gap = 0
    first_failure = None
    max_grid = max_upper = 0
    worst_segment = worst_grid = None
    steps = 0
    while True:
        dt = (stop - t) / SUBDIVISIONS
        a.prepare(dt)
        b.prepare(dt)
        for _ in range(SUBDIVISIONS):
            native_read, fitted_read = a.advance(), b.advance()
            al, ah = native_read
            bl, bh = fitted_read
            gap = max(ah-bl, bh-al)
            lower_gap = max(0, al-bh, bl-ah)
            endpoint = t + dt
            if lower_gap > max_grid:
                max_grid = lower_gap
                worst_grid = str(endpoint)
            if lower_gap > LIMIT and first_failure is None:
                first_failure = {"time": str(endpoint), "native": native_read, "fitted": fitted_read}
            # Each chord lies above its positive exponential mixture. Its deviation
            # lies in [0, K dt²/8]. Subtracting the two chords costs the larger K.
            # For t>0, λ² exp(-tλ) <= 1/t²; all spectral weights sum to one.
            local = min(curvature, 1/t**2) if t else curvature
            interpolation = -(-(UNITS * local * dt**2 / 8) // 1)
            upper = max(gap, previous_gap) + interpolation
            if upper > max_upper:
                max_upper = upper
                worst_segment = [str(t), str(endpoint)]
            t, previous_gap = endpoint, gap
        steps += SUBDIVISIONS
        # Each decreasing function stays in [eq, its certified upper endpoint].
        tail_upper = -(-(max(ah, bh) - UNITS*a.eq) // 1)
        if tail_upper <= UNITS // 10**5:
            break
        if stop >= 64:
            raise ArithmeticError("Tail still too large")
        stop *= 2
    total = max(max_upper, tail_upper)
    decision = "uniform fit" if total <= LIMIT else "fails" if first_failure else "undecided"
    return {"states": len(fitted.sites), "initial_read": str(a.h0), "equilibrium": str(a.eq),
            "curvatures_at_zero": [str(a.curvature), str(b.curvature)],
            "finite_intervals": steps, "largest_interval_upper": max_upper,
            "interval_at_largest_upper": worst_segment, "largest_grid_lower": max_grid,
            "time_at_largest_grid_lower": worst_grid, "tail_from": str(t),
            "tail_upper": tail_upper, "uniform_upper": total, "first_failing_grid_read": first_failure,
            "decision": decision}


def calculate():
    cone = Cone3D(4)
    results = {}
    for name in ("fitted.json", "uniform_fit.json"):
        graph = json.loads((HERE / name).read_text())
        results[name] = compare(cone, fitted_host(graph, cone))
    return {"absolute_error_denominator": UNITS, "threshold": "1/500",
            "subdivisions_per_dyadic_block": SUBDIVISIONS, "graphs": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    data = calculate()
    path = HERE / "all_time.json"
    if args.record:
        path.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    if data != json.loads(path.read_text()):
        raise SystemExit("All-time certificate differs from replay")
    for name, row in data["graphs"].items():
        print(name, row["decision"], row["uniform_upper"], "/", UNITS)
