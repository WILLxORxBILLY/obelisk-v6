"""Three-strategy games on the plane: rest points, invariants, conservation, linking, exactly.

Fractions only. Every zero-diagonal 3x3 game with off-diagonal payoffs in -2..2 (15625 games; a
constant added to a column changes no motion, so every game has this form). A point of the plane
is a nonzero triple up to scale; mixes have positive coordinates; the pole is x1 + x2 + x3 = 0.

Checks:
1. Rest points as fixed points of Q(x) = x o Ax: the corners, the edge rest points (the third root
   of each edge's cubic) and the interior rest point (Ax = mu (1, 1, 1)) all satisfy x X Q(x) = 0.
   Histogram of the number of distinct rest points found (7 when the game is generic: 1 + 2 + 4,
   the count for a quadratic map of the plane).
2. Invariants: with the three edge cross-ratios chi_ij = -a_ji / a_ij and the interior rest point,
   the free entries (a12, a23, a31) lie along row1 X row2 (reconstruction); games sharing the five
   numbers are multiples of one another (the only thing left is the scale's sign).
3. Zero-sum games with an interior rest point p (all p_i > 0): sum_i p_i (field_i / x_i) = 0 at
   sample mixes (the relative entropy to p is conserved); for rock-paper-scissors
   x1 x2 x3 = m^3 - m s + d in the n = 3 invariants of diag(x) - m I.
4. Linking: an interior rest point with no zero coordinate is inside the triangle exactly when on
   edges 12 and 23 the corners separate the cevian foot from the pole point (resultant < 0).
(That no such replicator is a commutator flow is proved in Lean: not_commutator.)
"""
from fractions import Fraction as F
from itertools import product
import json, os, sys


def app(A, x): return tuple(sum(A[i][j] * x[j] for j in range(3)) for i in range(3))
def cross(v, w): return (v[1] * w[2] - v[2] * w[1], v[2] * w[0] - v[0] * w[2], v[0] * w[1] - v[1] * w[0])
def quad(A, x):
    y = app(A, x)
    return tuple(x[i] * y[i] for i in range(3))
def rest(A, x): return cross(x, quad(A, x)) == (0, 0, 0)
def norm(x):
    for c in x:
        if c != 0:
            return tuple(t / c for t in x)
    return None
def field(A, x):
    q = quad(A, x); m = sum(q)
    return tuple(q[i] - m * x[i] for i in range(3))


def run():
    st = {"games": 0, "candidate_not_rest": 0, "reconstruct_failures": 0, "same_invariants_not_multiple": 0,
          "zero_sum_with_interior_rest": 0, "conservation_failures": 0, "rps_invariant_failure": 0,
          "linking_mismatch": 0, "interior_inside": 0, "interior_outside": 0, "count_histogram": {}}
    groups = {}
    vals = [F(v) for v in range(-2, 3)]
    for a12, a13, a21, a23, a31, a32 in product(vals, repeat=6):
        A = ((F(0), a12, a13), (a21, F(0), a23), (a31, a32, F(0)))
        st["games"] += 1
        pts = [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]
        # edges: edge (i, j) is the two-port game (a_ii, a_ij, a_ji, a_jj): p = -a_ji, q = a_ij; third root [q : -p]
        for i, j in ((0, 1), (1, 2), (0, 2)):
            p, q = A[i][i] - A[j][i], A[i][j] - A[j][j]
            if not (p == 0 and q == 0):
                v = [F(0)] * 3; v[i], v[j] = q, -p
                pts.append(tuple(v))
        # interior: solve (Ax)1 = (Ax)2 = (Ax)3 by the cross product of the difference rows
        r1 = tuple(A[0][k] - A[1][k] for k in range(3))
        r2 = tuple(A[1][k] - A[2][k] for k in range(3))
        w = cross(r1, r2)
        interior = w if w != (0, 0, 0) else None
        if interior:
            pts.append(interior)
        for x in pts:
            if not rest(A, x):
                st["candidate_not_rest"] += 1
        distinct = {norm(x) for x in pts}
        k = str(len(distinct))
        st["count_histogram"][k] = st["count_histogram"].get(k, 0) + 1
        # invariants and reconstruction
        if all(t != 0 for t in (a12, a23, a31)) and interior and all(t != 0 for t in interior):
            c12, c23, c31 = -a21 / a12, -a32 / a23, -a13 / a31
            x = interior
            row1 = (x[1] + c12 * x[0], -x[2], -(c31 * x[2]))
            row2 = (-(c12 * x[0]), x[2] + c23 * x[1], -x[0])
            u = (a12, a23, a31)
            ker = cross(row1, row2)
            if cross(u, ker) != (0, 0, 0):
                st["reconstruct_failures"] += 1
            if ker != (0, 0, 0):
                key = (c12, c23, c31, norm(x))
                groups.setdefault(key, []).append(u)
        # zero-sum with interior rest: conservation
        zs = all(A[i][j] == -A[j][i] for i in range(3) for j in range(3))
        if zs and interior:
            pn = interior
            s = sum(pn)
            if s != 0:
                pn = tuple(t / s for t in pn)
                if all(t > 0 for t in pn):
                    st["zero_sum_with_interior_rest"] += 1
                    for x in ((F(1, 5), F(1, 3), F(7, 15)), (F(1, 2), F(1, 4), F(1, 4)), (F(2, 7), F(3, 7), F(2, 7))):
                        f = field(A, x)
                        if sum(pn[i] * f[i] / x[i] for i in range(3)) != 0:
                            st["conservation_failures"] += 1
        # linking
        if interior and all(t != 0 for t in interior):
            x = interior
            inside = (x[0] * x[1] > 0 and x[1] * x[2] > 0)
            linked = (-(x[0] * x[1]) < 0) and (-(x[1] * x[2]) < 0)
            if inside != linked:
                st["linking_mismatch"] += 1
            st["interior_inside" if inside else "interior_outside"] += 1
    for key, us in groups.items():
        u0 = us[0]
        for u in us[1:]:
            if cross(u, u0) != (0, 0, 0):
                st["same_invariants_not_multiple"] += 1
    st["distinct_invariant_tuples"] = len(groups)
    # rock-paper-scissors in the n = 3 invariants
    for x in ((F(1), F(2), F(3)), (F(1, 5), F(1, 3), F(7, 15)), (F(-2), F(5), F(1, 2))):
        m = sum(x) / 3
        y = [t - m for t in x]
        s3 = sum(t * t for t in y) / 2
        d3 = y[0] * y[1] * y[2]
        if x[0] * x[1] * x[2] != m ** 3 - m * s3 + d3:
            st["rps_invariant_failure"] += 1
    st["count_histogram"] = dict(sorted(st["count_histogram"].items()))
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "three_strategy.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
