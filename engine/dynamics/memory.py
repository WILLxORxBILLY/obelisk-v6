#!/usr/bin/env python3
"""Exact memory-threshold certificates (Lean: `Obelisk.Readings.Dynamics.Closure`).

1. Four preparations +-X, +-Z at contrast lam, probes X, Z: a k-state classical model is a k-gon in
   the square [-1, 1]^2 holding the diamond (+-lam, 0), (0, +-lam). Three states: the triangle
   (-1,-1), (1,-1/3), (-1/3,1) holds it at lam = 2/3 (exact weights, also in Lean). Control: four
   states (the square's corners) hold it for every lam <= 1; one state only lam = 0. Evidence for
   the upper bound (not a proof): no triangle with vertices on a rational grid of the square's edges
   holds the diamond at lam = 2/3 + 1/60.
2. A reusable noisy quarter-turn with contrast r: a classical k-state chain must carry the
   eigenvalue i r. Four states: P = r C4 + (1 - r) U4 (C4 the 4-cycle, U4 uniform) is stochastic and
   has i r as an eigenvalue, exactly over Q(i), for every rational 0 < r <= 1. Three states: the
   eigenvalues of 3-state stochastic matrices lie in the triangle on the cube roots of unity
   together with [-1, 1] (Karpelevich, n = 3; cited, not proved here), which contains i r exactly
   when r^2 <= 1/3. Control: the qubit realises every r with dimension 2.
3. The three-state model (Lean: `Obelisk.Readings.Dynamics.MemoryCost`): the triangle of item 1 carries
   the turn (x, z) -> (-r z, r x) for every 0 <= r <= 1/2, with the table 2r W + (1 - 2r) c (W the
   half-contrast weights, c the centre's). Its trace is 1 and the trace of its square is 1 - 2 r^2,
   as for any three-state table carrying the turn; a nonnegative table has trace of its square at
   least 1/3, whence 3 r^2 <= 1 without the cited region.
"""
from fractions import Fraction as F
import itertools


def in_triangle(P, A, B, C):
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    d1, d2, d3 = cross(A, B, P), cross(B, C, P), cross(C, A, P)
    neg = d1 < 0 or d2 < 0 or d3 < 0
    pos = d1 > 0 or d2 > 0 or d3 > 0
    return not (neg and pos)


def diamond(lam):
    return [(lam, F(0)), (-lam, F(0)), (F(0), lam), (F(0), -lam)]


def edge_grid(steps):
    pts = set()
    for k in range(steps + 1):
        t = F(-1) + F(2 * k, steps)
        pts |= {(t, F(-1)), (t, F(1)), (F(-1), t), (F(1), t)}
    return sorted(pts)


def triangles_holding(lam, steps):
    grid = edge_grid(steps)
    D = diamond(lam)
    return sum(1 for A, B, C in itertools.combinations(grid, 3)
               if all(in_triangle(P, A, B, C) for P in D))


def quarter_turn_chain(r):
    """P = r C4 + (1 - r) U4 and the check P v = (i r) v for v = (1, i, -1, -i), over Q(i)."""
    C4 = [[F(int(i == (j + 1) % 4)) for j in range(4)] for i in range(4)]
    P = [[r * C4[i][j] + (1 - r) * F(1, 4) for j in range(4)] for i in range(4)]
    stoch = all(x >= 0 for row in P for x in row) and all(sum(P[i][j] for i in range(4)) == 1 for j in range(4))
    # v_j = i^(-j) as (re, im); C4 shifts j -> j + 1, so (C4 v)_i = v_{i-1} = i * v_i.
    v = [(F(1), F(0)), (F(0), F(-1)), (F(-1), F(0)), (F(0), F(1))]
    Pv = [(sum(P[i][j] * v[j][0] for j in range(4)), sum(P[i][j] * v[j][1] for j in range(4))) for i in range(4)]
    target = [(-r * v[i][1], r * v[i][0]) for i in range(4)]       # (i r) v_i
    return stoch, Pv == target


TRI = [(F(-1), F(-1)), (F(1), F(-1, 3)), (F(-1, 3), F(1))]
HALF = [[F(1, 4), F(0), F(1, 2)], [F(3, 4), F(3, 8), F(1, 8)], [F(0), F(5, 8), F(3, 8)]]   # HALF[i][j]
CENTRE = [F(1, 4), F(3, 8), F(3, 8)]


def three_state_turn(r):
    P = [[2 * r * HALF[i][j] + (1 - 2 * r) * CENTRE[i] for j in range(3)] for i in range(3)]
    stoch = all(x >= 0 for row in P for x in row) and all(sum(P[i][j] for i in range(3)) == 1 for j in range(3))
    turn = all(sum(TRI[i][0] * P[i][j] for i in range(3)) == -r * TRI[j][1] and
               sum(TRI[i][1] * P[i][j] for i in range(3)) == r * TRI[j][0] for j in range(3))
    tr = sum(P[i][i] for i in range(3))
    tr2 = sum(P[i][j] * P[j][i] for i in range(3) for j in range(3))
    return {"r": str(r), "stochastic": stoch, "carries_turn": turn, "trace": str(tr), "trace_sq": str(tr2)}


def wide_turn(r):
    """The triangle (0, 1), (-a, -1/2), (a, -1/2), a = 1/(2r): carries the turn when 1/2 <= r, 3 r^2 <= 1."""
    a = 1 / (2 * r)
    T = [(F(0), F(1)), (-a, F(-1, 2)), (a, F(-1, 2))]
    cols = [[F(1, 3), (3 * r * r + 1) / 3, (1 - 3 * r * r) / 3], [F(0), (1 - r * r) / 2, (r * r + 1) / 2],
            [F(2, 3), (1 - 3 * r * r) / 6, (3 * r * r + 1) / 6]]
    stoch = all(w >= 0 for c in cols for w in c) and all(sum(c) == 1 for c in cols)
    turn = all(sum(cols[j][i] * T[i][0] for i in range(3)) == -r * T[j][1] and
               sum(cols[j][i] * T[i][1] for i in range(3)) == r * T[j][0] for j in range(3))
    in_square = all(abs(c) <= 1 for p in T for c in p)
    return {"r": str(r), "stochastic": stoch, "carries_turn": turn, "in_square": in_square}


def certificate():
    tri = [(F(-1), F(-1)), (F(1), F(-1, 3)), (F(-1, 3), F(1))]
    corners = [(F(-1), F(-1)), (F(1), F(-1)), (F(1), F(1)), (F(-1), F(1))]
    out = {
        "triangle_at_2_3": all(in_triangle(P, *tri) for P in diamond(F(2, 3))),
        "square_holds_at_1": all(min(abs(P[0]), abs(P[1])) <= 1 for P in diamond(F(1))),
        "grid_triangles_at_2_3": triangles_holding(F(2, 3), 6),
        "grid_triangles_above": triangles_holding(F(2, 3) + F(1, 60), 6),
        "quarter_turn": [],
        "three_state_turn": [three_state_turn(r) for r in (F(0), F(1, 4), F(1, 3), F(1, 2))],
        "wide_turn": [wide_turn(r) for r in (F(1, 2), F(11, 20), F(4, 7), F(15, 26), F(3, 5))],
    }
    for r in (F(1, 4), F(1, 2), F(4, 7), F(3, 5), F(3, 4), F(1)):
        stoch, eig = quarter_turn_chain(r)
        out["quarter_turn"].append({"r": str(r), "four_state_stochastic": stoch, "eigenvalue_ir": eig,
                                    "three_states_possible": r * r <= F(1, 3)})
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(certificate(), indent=1))
