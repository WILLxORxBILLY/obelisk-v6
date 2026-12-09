"""Rigorous fixed-clock return intervals. Run directly to check clock.json."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


BITS = 60
Q = 1 << BITS
UNITS = 10**10
TOLERANCE = UNITS // 500  # two independent errors of 0.001
HERE = Path(__file__).resolve().parent


def poisson(mean):
    """Lower bounds for Poisson weights, scaled by Q, using rational arithmetic."""
    # A geometric bound on the positive Taylor tail bounds exp(mean) from above.
    total = term = F(1)
    k = 0
    while True:
        k += 1
        term *= mean / k
        total += term
        if k > mean and term < F(1, Q**2):
            next_term = term * mean / (k + 1)
            upper = total + next_term / (1 - mean / (k + 2))
            break
    weight = 1 / upper
    weights = [int(Q * weight)]
    retained = weights[0]
    while Q - retained > 128:
        weight *= mean / len(weights)
        value = int(Q * weight)
        if value == 0 and len(weights) > mean:
            raise ArithmeticError("Poisson weight budget exhausted")
        weights.append(value)
        retained += value
    return weights


def stochastic_rows(host):
    """Return uniformization rate and entrywise lower bounds for its Markov matrix."""
    ids = {s: i for i, s in enumerate(host.sites)}
    jumps = [[] for _ in ids]
    for (a, b), c in host.links.items():
        for s, t in ((a, b), (b, a)):
            jumps[ids[s]].append((ids[t], host.n**2 * c / host.vol[s]))
    exits = [sum(row_rate for _, row_rate in row) for row in jumps]
    rate = 1
    while rate < max(exits):
        rate *= 2
    rows = []
    for i, (jump, exit_rate) in enumerate(zip(jumps, exits)):
        row = [(j, int(Q * r / rate)) for j, r in jump]
        row.append((i, int(Q * (1 - F(exit_rate, rate)))))
        rows.append(row)
    return rate, rows


def scaled_interval(lo, hi):
    return [int(lo * UNITS // 1), int(-(-hi * UNITS // 1))]


def heat_reads(host, source, receiver, scale):
    """Enclose the weighted receiver's reading of each evolved source, divided by scale."""
    port = [(i, host.vol[s] * receiver[s]) for i, s in enumerate(host.sites) if receiver.get(s, 0)]
    assert all(w > 0 for _, w in port) and sum(w for _, w in port) == 1
    assert scale > 0 and all(v >= 0 for v in source.values())
    initial = [source.get(s, 0) / scale for s in host.sites]
    if not host.links:
        fixed = sum(w * initial[i] for i, w in port)
        return [scaled_interval(fixed, fixed) for _ in range(8)]
    ceiling = max(initial)
    state = [int(Q * x) for x in initial]
    error = F(1, Q)
    rate, rows = stochastic_rows(host)
    pieces = max(1, rate // 256)
    weights = poisson(F(rate, 32 * pieces))

    # For temperatures in [0, ceiling], one rounded matrix step loses at most
    # (ceiling * defect + 1)/Q in any row. Every exact power is a contraction.
    defect = max(Q - sum(w for _, w in row) for row in rows)
    power_error = (ceiling * defect + 1) / Q
    # Missing Poisson mass includes the tail and every downward-rounded weight.
    step_error = ((len(weights) - 1) * power_error
                  + (ceiling * (Q - sum(weights)) + 1) / Q)
    result = []
    for _ in range(8):
        for _ in range(pieces):
            power = state
            mixture = [weights[0] * x for x in power]
            for w in weights[1:]:
                power = [sum(p * power[j] for j, p in row) >> BITS for row in rows]
                for i, x in enumerate(power):
                    mixture[i] += w * x
            state = [x >> BITS for x in mixture]
            error += step_error
        lo = sum(w * state[i] for i, w in port) / Q
        result.append(scaled_interval(lo, lo + error))
    return result


def self_read(host, f):
    return sum(host.vol[s] * value**2 for s, value in f.items())


def clock(host, f):
    """Enclose the normalized collocated heat return at j/32, 1 <= j <= 8."""
    return heat_reads(host, f, f, self_read(host, f))


def cross_clock(host, f):
    """Switch the two previously pooled contacts, preserving the pooled calibration."""
    private, shared = 3*host.n//8, host.n//2
    source = {s: 2*v for s, v in f.items() if v and host.x[s] == host.y[s] == private}
    receiver = {s: 2*v for s, v in f.items() if v and host.x[s] == host.y[s] == shared}
    assert sum(host.vol[s] * v for s, v in source.items()) == 1
    return heat_reads(host, source, receiver, self_read(host, f))


def first_resolved(cone, rival):
    marks = []
    for (cl, ch), (rl, rh) in zip(cone, rival):
        if max(cl - rh, rl - ch) > TOLERANCE:
            marks.append(True)
        elif max(ch - rl, rh - cl) <= TOLERANCE:
            marks.append(False)
        else:
            raise ArithmeticError("Enclosure straddles the frozen threshold")
    return next((j for j, separated in enumerate(marks, 1) if separated), None)


def calculate():
    from order import equilibrium, fixtures, input_vector

    meshes = {}
    for n in (4, 8, 16):
        hosts = {}
        for host in fixtures(n):
            f = input_vector(host)
            cross = cross_clock(host, f)
            zeros = [[0, 0] for _ in range(8)]
            if host.name == "MonotoneNull" and cross != zeros:
                raise ArithmeticError("Disconnected null gave a cross return")
            hosts[host.name] = {"returns": clock(host, f), "equilibrium": str(equilibrium(host, f)),
                                "cross_returns": cross,
                                "first_cross_tick_against_zero": first_resolved(cross, zeros)}
        first = {}
        for cone in ("Cone3D", "Cone3DExactArea"):
            values = hosts[cone]["returns"]
            first[cone] = {name: first_resolved(values, row["returns"])
                           for name, row in hosts.items()}
        meshes[str(n)] = {"hosts": hosts, "first_resolved_tick": first}
    return {"return_interval_denominator": UNITS, "tick": "1/32",
            "absolute_separation_threshold": "1/500", "meshes": meshes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    data = calculate()
    path = HERE / "clock.json"
    if args.record:
        from order import write_certificate
        write_certificate(path, data)
    if data != json.loads(path.read_text()):
        raise SystemExit("The clock replay differs from its recorded enclosures.")
    for n, mesh in data["meshes"].items():
        print(n, mesh["first_resolved_tick"])
