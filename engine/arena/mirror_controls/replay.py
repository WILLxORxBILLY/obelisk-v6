"""Bounded checks for the mirror-exchange audit. Run from any directory."""
import argparse
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import evaluate as A
import hosts as H
from fold_memory.cut import cut_cylinder


def require(test, message):
    if not test:
        raise ValueError(message)


def difference(host):
    return [b - a for a, b in zip(A.prepare(host, A.PREP_I), A.prepare(host, A.PREP_II))]


def shell_bin(i, j, n):
    """floor(10 * distance from apex), capped at the overflow bin, using cell centers."""
    return min(10, math.isqrt(100 * ((2*i + 1)**2 + (2*j + 1)**2)) // (2*n))


def sealed_transfer_orders(host):
    """Earliest nonzero fine-bin derivative for one unit of mass moved from a partner."""
    if not host.has_partner:
        return "no native partner"
    sites = host.sites
    index = {s: i for i, s in enumerate(sites)}
    partner = [index[host.partner[s]] for s in sites]
    exterior = [i for i, s in enumerate(sites) if s[0] == "E"]
    heat, sensor = A.generator(host), A.fine_pooled(host)
    require(all(row[i] == row[partner[i]] for row in sensor for i in exterior),
            f"{host.name}: the initial transfer must be invisible")
    if host.name in ("MonotoneNull", "FlatMeridian"):
        require(all(heat[i][j] == heat[partner[i]][partner[j]]
                    for i in range(len(sites)) for j in range(len(sites))),
                f"{host.name}: heat must commute with the mirror for the all-time tie")
        return {"invisible_at_every_time": len(exterior)}

    delayed = []
    for i in exterior:
        first = [row[i] - row[partner[i]] for row in heat]
        if not any(A.mv(sensor, first)):
            delayed.append(sites[i])
            second = A.mv(sensor, A.mv(heat, first))
            require(second == [1, F(-3, 2), F(1, 2)] + [0] * (host.n - 3),
                    f"{host.name}: unexpected second derivative at {sites[i]}")
    expected = [("E", 0, 0)] if host.name == "Cone3DExactArea" else []
    require(delayed == expected, f"{host.name}: second-order transfers {delayed}")
    return {"order_one": len(exterior) - len(delayed), "order_two_sites": delayed}


def exact_host(h):
    L, Q, d = A.generator(h), A.pooled(h), difference(h)
    require(any(d) and sum(d) == 0 and not any(A.mv(Q, d)), h.name + " swap start")
    v = d
    order = None
    # By Cayley-Hamilton, exhausting these powers proves a tie at every time.
    for k in range(len(d)):
        if any(A.mv(Q, v)):
            order = k
            break
        v = A.mv(L, v)
    out = {"sealed_first_heat_derivative": order, "partner_exchange": "n/a"}
    if h.has_partner:
        G = A.generator(h, F(1), transport=False)
        shell = [[F(shell_bin(h.y[s], h.x[s], h.n) == k) for s in h.sites] for k in range(11)]
        require(any(any(row) for row in G), h.name + " empty exchange operator")
        require(not any(any(row) for row in A.mm(Q, G) + A.mm(shell, G)), h.name + " local swap")
        # Cross term in the second time derivative of heat, since shell G = 0.
        columns = list(zip(*A.mm(A.mm(shell, L), G)))
        witness = next(((s, col) for s, col in zip(h.sites, columns) if any(col)), None)
        out.update(partner_exchange="pooled and shell rows annihilate exchange",
                   shell_second_derivative_changes=witness is not None,
                   pooled_closed_and_swap_ties_all_strengths=A.ties_at_every_strength(h))
        if witness:
            site, values = witness
            out["shell_witness"] = {"site": site, "by_bin": [str(x) for x in values]}
    return out


def locked_witness():
    h = H.WeightedTable(4)
    L, Q, d = A.generator(h), A.pooled(h), difference(h)
    derivative = A.mv(Q, A.mv(L, d))
    require(derivative == [F(1, 240), 0, 0, -F(1, 240)], "locked derivative")
    # P = I + L/8 is column stochastic. ||Q P^k d||_1 <= ||d||_1 = 2.
    P = [[F(i == j) + x / 8 for j, x in enumerate(row)] for i, row in enumerate(L)]
    require(all(min(col) >= 0 and sum(col) == 1 for col in zip(*P)), "uniformization rate")
    require(all(min(col) >= 0 and sum(col) == 1 for col in zip(*Q)) and
            sum(map(abs, d)) == 2, "uniformization norm")
    total = [F(0)] * 4
    v = d
    for k in range(43):
        weight = F(8**k, math.factorial(k))
        total = [a + weight*b for a, b in zip(total, A.mv(Q, v))]
        v = A.mv(P, v)
    err = 2 * F(8**43, math.factorial(43)) / (1 - F(8, 44))
    require(total[0] > err and all(x < -err for x in total[1:]), "locked time-one signs")
    ordinary = [math.exp(-8)*float(x) for x in total]
    reference = [0.0022407925550804522, -0.0006153033260719106,
                 -0.0011777541906360758, -0.0004477350383724655]
    require(max(abs(a-b) for a, b in zip(ordinary, reference)) < 1e-15, "locked saved values")
    return {"derivative_II_minus_I": list(map(str, derivative)), "scaled_tail_bound": str(err),
            "ordinary_Q_t1_approx": ordinary}


def check_cut_cylinder():
    def conductances(host):
        return {frozenset(edge): value for edge, value in host.links.items()}

    for n in (2, 3, 4, 8, 16):
        cylinder = H.MatchedCylinder(n)
        for integrated, cone in ((False, H.Cone3D(n)), (True, H.Cone3DExactArea(n))):
            cut = cut_cylinder(cylinder, integrated)
            label = f"{cone.name} at {n} bins"
            require(sorted(cut.sites) == sorted(cone.sites), f"{label}: site labels")
            require(cut.vol == cone.vol, f"{label}: volumes")
            require(cut.seed == cone.seed, f"{label}: seeds")
            require(cut.x == cone.x and cut.y == cone.y, f"{label}: endpoint bins")
            require(conductances(cut) == conductances(cone), f"{label}: conductances")


def check():
    check_cut_cylinder()
    results = {}
    for make in H.HOSTS:
        h = make(4)
        results[h.name] = exact_host(h)
    orders = {k: v["sealed_first_heat_derivative"] for k, v in results.items()}
    expected = {"Cone3D": 2, "WeightedTable": 1, "OrderedTable": 2, "FlatMeridian": None,
                "MatchedCylinder": None, "MonotoneNull": None, "OrderedTableHalfDiagonal": None,
                "Cone3DExactArea": 2}
    for name, order in expected.items():
        require(orders[name] == order, f"{name} sealed derivative order {orders[name]}")
    require(results["Cone3D"]["shell_second_derivative_changes"], "cone shell witness")
    require(results["FlatMeridian"]["pooled_closed_and_swap_ties_all_strengths"], "flat pooled closure")
    cone = H.Cone3D(4)
    L, G = A.generator(cone), A.generator(cone, F(1), transport=False)
    Q, d = A.pooled(cone), difference(cone)
    # QG = 0 above leaves Q L^2 d + g Q L G d in the second heat derivative.
    second = A.mv(Q, A.mv(L, A.mv(L, d)))
    slope = A.mv(Q, A.mv(L, A.mv(G, d)))
    require(not any(A.mv(Q, A.mv(L, d))) and second[0] == F(1, 15) and slope[0] == 0,
            "native first bin at every finite strength")
    rival = A.lumping_certificate(4)
    require(rival["pair_averaged_generator_is_table"] and rival["reading_agrees"] and
            rival["preparations_agree"] and not rival["equal_density_is_preserved"] and
            rival["table_weight_is_x_plus_y_off_surface"] and rival["surface_cell_weight_is_its_ring_weight"],
            "matched-weight table comparison")
    transfers = {n: {make.__name__: sealed_transfer_orders(make(n)) for make in H.HOSTS}
                 for n in (4, 8)}
    return {"n": 4, "hosts": results, "locked": locked_witness(), "table_rival": rival,
            "single_pair_transfers_in_fine_bins": transfers,
            "native_second_derivative_II_minus_I": {"constant": list(map(str, second)),
                                                    "coefficient_of_g": list(map(str, slope))}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="also run the archived NumPy/SciPy grids")
    args = parser.parse_args()
    report = {"fast": check()}
    if args.deep:
        from numerical import deep
        report["deep"] = deep()
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
