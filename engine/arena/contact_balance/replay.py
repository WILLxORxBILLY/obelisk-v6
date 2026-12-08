"""Four-bin surface contact, archived readings and exact marginal balance (stdlib only)."""
import argparse
import csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

if not __package__:  # Direct script invocation from any directory.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from arena import evaluate as ev, hosts

CONTACT = {"sealed": F(0), "1/3": F(1, 2), "2/3": F(2), "open": None}
HEADER = ["host", "start", "contact", "preparation",
          *(f"a_bin{k}" for k in range(1, 5)), *(f"b_bin{k}" for k in range(1, 5)),
          "net_into_interior"]


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def contact_generator(host, rate):
    """Add a symmetric jump rate at each equal-volume diagonal pair, in amount units."""
    if rate < 0:
        raise ValueError("a contact rate must be nonnegative")
    matrix = ev.generator(host)
    index = {site: k for k, site in enumerate(host.sites)}
    for k in range(host.n):
        if host.vol["E", k, k] != host.vol["I", k, k]:
            raise ValueError("the archived membrane uses equal-volume diagonal halves")
        e, i = index["E", k, k], index["I", k, k]
        matrix[e][e] -= rate
        matrix[i][i] -= rate
        matrix[e][i] += rate
        matrix[i][e] += rate
    return matrix


def axis_column(n, k, ring):
    """Column of the free one-coordinate generator including its reflecting endpoints."""
    result = [F(0)] * n
    for neighbor in (k-1, k+1):
        if 0 <= neighbor < n:
            rate = F(2 * max(k, neighbor), 2*k+1) if ring else F(1)
            result[neighbor] += rate
            result[k] -= rate
    return result


def open_square(host, ring):
    """Merge coincident cells, evolve on the rectangle, then split at equal density."""
    n = host.n
    sites = host.sites
    merge = [[F(i*n+j == k) for _, i, j in sites] for k in range(n*n)]
    lift = [[F(value, 2 if i == j else 1) for value in column]
            for (_, i, j), column in zip(sites, zip(*merge))]
    square = [[F(0)] * (n*n) for _ in range(n*n)]
    for i, j in product(range(n), repeat=2):
        col = i*n+j
        for k, value in enumerate(axis_column(n, i, ring)):
            square[k*n+j][col] += value
        for k, value in enumerate(axis_column(n, j, False)):
            square[i*n+k][col] += value
    require(ev.mm(ev.mm(merge, ev.generator(host)), lift) == square, "open merge generator")
    if ring:
        cylinder = hosts.MatchedCylinder(n)
        order = [i*n+j for i, j in cylinder.sites]
        require(ev.generator(cylinder) == [[square[a][b] for b in order] for a in order],
                "open generator differs from matched cylinder")
    return merge, square, lift


def check_balances():
    """Exact column-by-column pooled balance and unit-contact cancellation on both halves."""
    count = 0
    for n in (1, 2, 3, 4, 8):
        for ring in (False, True):
            host = hosts.Cone3D(n) if ring else hosts.FlatMeridian(n)
            sealed = ev.generator(host)
            unit = contact_generator(host, F(1))
            pooled = ev.fine_pooled(host)
            lhs = ev.mm(pooled, sealed)
            require(ev.mm(pooled, unit) == lhs, f"direct pooled exchange, n={n}")
            volumes = [host.vol[s] for s in host.sites]
            for gen in (sealed, unit):
                require(not any(map(sum, zip(*gen))), "column conservation")
                require(not any(ev.mv(gen, volumes)), "stationary volumes")
            for col, (side, i, j) in enumerate(host.sites):
                radial, axial = axis_column(n, i, ring), axis_column(n, j, False)
                rhs = [(a+b)/2 for a, b in zip(radial, axial)]
                if ring and i == j:
                    sign = 1 if side == "E" else -1
                    amplitude = F(sign, 2*(2*i+1))
                    for dest in (i-1, i+1):
                        if 0 <= dest < n:
                            rhs[dest] += amplitude
                            rhs[i] -= amplitude
                require(rhs == [row[col] for row in lhs], f"balance {host.name} {side} {i} {j}")
                count += 1
    require(count == 224, "unexpected number of lattice columns")
    return count


def initial(host, cells, mirror):
    amounts = ev.prepare(host, cells)
    if mirror:
        index = {site: k for k, site in enumerate(host.sites)}
        for k, site in enumerate(host.sites):
            if site[0] == "E":
                amounts[index[host.partner[site]]] = amounts[k]
    return amounts


def four_bin_rows():
    """Yield the original 32 rows in CSV order. Values following the four labels are floats."""
    for name, make in (("flat", hosts.FlatMeridian), ("ring", hosts.Cone3D)):
        host = make(4)
        merge, square, lift = open_square(host, name == "ring")
        ports = ev.fine_pooled(host)
        for label, rate in CONTACT.items():
            generator = contact_generator(host, rate) if rate is not None else None
            for mirror, (prep, cells) in product((False, True),
                                                 (("I", ev.PREP_I), ("II", ev.PREP_II))):
                start = initial(host, cells, mirror)
                if generator is None:
                    merged = ev.expm_apply(square, ev.mv(merge, start), 1)
                    final = ev.mv(lift, merged)
                else:
                    final = ev.expm_apply(generator, start, 1)
                outer = [value if s[0] == "E" else 0 for s, value in zip(host.sites, final)]
                crossing = sum(value-old for s, value, old in zip(host.sites, final, start)
                               if s[0] == "I")
                require(abs(sum(final)-sum(start)) < 2e-13 and min(final) >= -2e-13,
                        "evolution lost mass or positivity")
                yield [name, "mirror" if mirror else "empty", label, prep,
                       *ev.mv(ports, outer), *ev.mv(ports, final), crossing]


def check_controls():
    """Derivative witnesses on the tables and cone; exact marginal ties on the controls."""
    expected = {
        "Cone3D": (2, (F(1, 15), -F(1, 12), -F(1, 30), F(1, 20))),
        "Cone3DExactArea": (2, (F(2, 75), -F(17, 800), -F(43, 2400), F(1, 80))),
        "OrderedTableHalfDiagonal": None,
        "OrderedTable": (2, (-F(1, 4), F(1, 4), F(1, 4), -F(1, 4))),
        "WeightedTable": (1, (F(1, 240), 0, 0, -F(1, 240))),
        "FlatMeridian": None, "MatchedCylinder": None, "MonotoneNull": None}
    seen = set()
    for make in hosts.HOSTS:
        host = make(4)
        result = ev.run(host, F(0))
        witness = expected[host.name]
        if witness:
            order, vector = witness
            require(result["first_order"] == order and
                    tuple(-F(v) for v in result["first_coefficient"]) == vector,
                    f"{host.name} signed II-I witness")
        else:
            require(result["verdict"] == "tie", f"{host.name} equal at all times")
        seen.add(host.name)
    require(seen == set(expected), "missing host")

    for ring in (False, True):
        host = hosts.Cone3D(4) if ring else hosts.FlatMeridian(4)
        if not ring:
            swap = [host.sites.index(host.partner[s]) for s in host.sites]
            for rate in (F(0), F(1)):
                matrix = contact_generator(host, rate)
                require(matrix == [[matrix[a][b] for b in swap] for a in swap],
                        "flat membrane lost its transposition symmetry")
        for mirror in (False, True):
            a, b = (initial(host, cells, mirror) for cells in (ev.PREP_I, ev.PREP_II))
            for coord in (host.x, host.y):
                for k in range(4):
                    require(sum(x-y for x, y, s in zip(a, b, host.sites) if coord[s] == k) == 0,
                            "different initial marginal on open rectangle")

    null = hosts.MonotoneNull(4)
    for mirror in (False, True):
        for cells in (ev.PREP_I, ev.PREP_II):
            start = initial(null, cells, mirror)
            require(not any(ev.mv(contact_generator(null, F(1)), start)), "null evolved")


def check():
    """Fast gate. Raise on an exact identity failure or a mismatch with a saved float."""
    count = check_balances()
    check_controls()
    actual = list(four_bin_rows())
    with Path(__file__).with_name("readings.csv").open(newline="") as f:
        rows = csv.reader(f)
        require(next(rows) == HEADER, "archived header changed")
        saved = list(rows)
    require(len(actual) == len(saved) == 32, "expected 32 four-bin readings")
    max_error = 0.0
    for generated, reference in zip(actual, saved):
        require(reference[:4] == generated[:4] and len(reference) == len(HEADER), "row mismatch")
        error = max(abs(x-float(y)) for x, y in zip(generated[4:], reference[4:]))
        require(error <= 6e-13, f"archived sample {generated[:4]} differs by {error}")
        max_error = max(max_error, error)
    return dict(exact_columns=count, controls=len(hosts.HOSTS), rows=len(actual), samples=len(actual)*9,
                max_abs_error=max_error)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check", "rows"], nargs="?", default="check")
    if parser.parse_args().command == "check":
        print(check())
    else:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(HEADER)
        for row in four_bin_rows():
            writer.writerow(row[:4] + [f"{x if abs(x)>8e-14 else 0:.12f}" for x in row[4:]])
