"""Exact evolutionarily stable sets of two-port games, and their covariance under the swap.

Fractions only. A two-port game is a symmetric game on the two ports {radial, vertical}:
`a` = payoff of radial against radial, `b` = radial against vertical, `c` = vertical against
radial, `d` = vertical against vertical. A mixed strategy is the share `s` of radial.
The swap of the two fields exchanges the ports: it sends the game (a, b, c, d) to (d, c, b, a)
and the share s to 1 - s.

ESS (Maynard Smith): s is stable when every other q does no better against s, and when q does
equally well against s, s does strictly better against q. With g(s) = s a + (1-s) b - s c - (1-s) d
(radial's advantage against s) and k = a - b - c + d:
    E(q, s) - E(s, s) = (q - s) g(s),   g(q) = g(s) + (q - s) k.

Checks, all exact:
1. `ess_set` (closed form) agrees with the definition, tested against every q in a grid of 1/24.
2. Covariance: ESS(swapped game) = {1 - s : s in ESS(game)}, for every game with integer entries
   in -3..3 (2401 games).
3. Null control: without the swap (same game, s -> 1 - s) the sets differ for many games.
4. The port-sharing game at a cell: probing the port the other did not probe pays that port's arm;
   probing the same port pays half of it. The radial and vertical arms of every point both equal
   the departure (Obelisk.Geometry), so at every exterior cell off the boundary the stable set is
   exactly {1/2}; for general arms (R, V) it is {(2R - V)/(R + V)} when V/2 < R < 2V.
"""
from fractions import Fraction as F
import json, sys, os

GRID = [F(i, 24) for i in range(25)]


def E(game, q, s):
    a, b, c, d = game
    return q * s * a + q * (1 - s) * b + (1 - q) * s * c + (1 - q) * (1 - s) * d


def is_ess_def(game, s, qs):
    for q in qs:
        if q == s:
            continue
        lhs, rhs = E(game, q, s), E(game, s, s)
        if lhs > rhs:
            return False
        if lhs == rhs and not E(game, q, q) < E(game, s, q):
            return False
    return True


def ess_set(game):
    a, b, c, d = game
    out = set()
    if a > c or (a == c and b > d):
        out.add(F(1))
    if d > b or (d == b and c > a):
        out.add(F(0))
    k = a - b - c + d
    if k < 0 and b > d and c > a:
        out.add(F(b - d, b - d + c - a))
    return out


def swap(game):
    a, b, c, d = game
    return (d, c, b, a)


def all_games(lo=-3, hi=3):
    r = range(lo, hi + 1)
    return [(F(a), F(b), F(c), F(d)) for a in r for b in r for c in r for d in r]


def port_sharing(R, V):
    return (R / 2, R, V, V / 2)


def run():
    games = all_games()
    # 1. closed form against the definition (grid of q plus the closed-form points)
    mismatch = 0
    for g in games:
        cand = ess_set(g)
        qs = sorted(set(GRID) | cand)
        for s in qs:
            if (s in cand) != is_ess_def(g, s, qs):
                mismatch += 1
    # 2. covariance under the swap
    cov_fail = sum(1 for g in games if ess_set(swap(g)) != {1 - s for s in ess_set(g)})
    # 3. null control: no swap of the game
    null_differ = sum(1 for g in games if ess_set(g) != {1 - s for s in ess_set(g)})
    # 4. port-sharing at cells (r, h) with 0 <= h < 1, 1 - h < r <= 1, on a grid of 1/12
    cells, cell_fail = 0, 0
    for i in range(13):
        for j in range(12):
            r, h = F(i, 12), F(j, 12)
            if 1 - h < r <= 1:
                cells += 1
                dep = r + h - 1
                radial_arm = r - (1 - h)          # r - (radialSetpoint p).r
                vertical_arm = h - (1 - r)        # h - (verticalSetpoint p).h
                assert radial_arm == dep == vertical_arm
                if ess_set(port_sharing(radial_arm, vertical_arm)) != {F(1, 2)}:
                    cell_fail += 1
    arms = {}
    for R in range(1, 7):
        for V in range(1, 7):
            S = ess_set(port_sharing(F(R), F(V)))
            arms[f"{R}/{V}"] = sorted(str(s) for s in S)
            if F(V, 2) < R < 2 * V:
                assert S == {F(2 * R - V, R + V)}
    return {
        "games": len(games),
        "closed_form_mismatches": mismatch,
        "swap_covariance_failures": cov_fail,
        "null_control_games_not_covariant_without_swap": null_differ,
        "exterior_cells_checked": cells,
        "cells_with_stable_set_not_one_half": cell_fail,
        "port_sharing_stable_sets_by_arms_R/V": arms,
    }


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "two_port_ess.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        if k != "port_sharing_stable_sets_by_arms_R/V":
            print(f"{k}: {v}")
    print("arms 2/1:", res["port_sharing_stable_sets_by_arms_R/V"]["2/1"],
          " 1/1:", res["port_sharing_stable_sets_by_arms_R/V"]["1/1"],
          " 1/3:", res["port_sharing_stable_sets_by_arms_R/V"]["1/3"])
