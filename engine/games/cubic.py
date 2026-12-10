"""The cubic of a two-port game: rest points, pole, cross-ratio, stability, exactly.

Fractions only. For every game (a, b, c, d) with integer payoffs in -3..3 (2401 games), with
p = a - c, q = b - d, the replicator in homogeneous coordinates is C / L with C = x y (p x + q y)
and L = x + y. Checks:
1. The replicator rate at s equals C(s, 1 - s); its rest points in [0, 1] are the roots of C.
2. disc C = (p q)^2.
3. The third root [q : -p] is a port when p = 0 or q = 0, on the pole when p = q, else distinct;
   it is a mix exactly when the agents {ports} and {rest point, pole} are linked (resultant < 0).
4. The cross-ratio (port1, port2; rest, pole) is p / q; exchanging ports inverts it.
5. Stability of an interior rest point: the replicator's derivative there has the sign of
   kappa = p - q; hawk-dove (p < 0 < q) is stable, coordination (q < 0 < p) unstable.
6. The Hessian is -4 (p^2 x^2 + p q x y + q^2 y^2), discriminant -3 p^2 q^2 (definite), the same for
   a game and its negative: it does not see stability.
7. As forms: C(q x, p y) = (p q)^2 x y (x + y) (one class, positive scalar).
8. The rate of D(s* || s) along the replicator, s'(s - s*)/(s(1 - s)), equals kappa (s - s*)^2.
Tabulates the classes and the number of distinct cross-ratios (up to inversion) among the
games with an interior rest point: games are not all alike.
"""
from fractions import Fraction as F
import json, os, sys


def br(u, v): return u[0] * v[1] - u[1] * v[0]


def run():
    st = {"games": 0, "rest_mismatch": 0, "disc_mismatch": 0, "linked_mismatch": 0,
          "cross_mismatch": 0, "swap_mismatch": 0, "stability_mismatch": 0, "hessian_mismatch": 0,
          "form_class_mismatch": 0, "kl_mismatch": 0,
          "classes": {"all_rest": 0, "repeated": 0, "third_on_pole": 0, "interior_stable": 0,
                      "interior_unstable": 0, "third_outside": 0}}
    chis = set()
    test = [F(k, 13) for k in range(-4, 18)]
    R = range(-3, 4)
    for a in R:
        for b in R:
            for c in R:
                for d in R:
                    a_, b_, c_, d_ = map(F, (a, b, c, d))
                    p, q = a_ - c_, b_ - d_
                    st["games"] += 1
                    C = lambda x, y: x * y * (p * x + q * y)
                    rep = lambda s: s * (1 - s) * (s * a_ + (1 - s) * b_ - s * c_ - (1 - s) * d_)
                    if any(rep(s) != C(s, 1 - s) for s in test):
                        st["rest_mismatch"] += 1
                    A, B, Cc, D = 0, p, q, 0
                    disc = B * B * Cc * Cc - 4 * A * Cc ** 3 - 4 * B ** 3 * D - 27 * A * A * D * D + 18 * A * B * Cc * D
                    if disc != (p * q) ** 2:
                        st["disc_mismatch"] += 1
                    # Hessian
                    for x, y in ((F(1), F(2)), (F(-3), F(1)), (F(2), F(5))):
                        H = (2 * p * y) * (2 * q * x) - (2 * p * x + 2 * q * y) ** 2
                        if H != -4 * (p * p * x * x + p * q * x * y + q * q * y * y):
                            st["hessian_mismatch"] += 1
                    if (p * q) ** 2 - 4 * p * p * q * q != -3 * (p * q) ** 2:
                        st["hessian_mismatch"] += 1
                    # forms: one class
                    if p != 0 and q != 0:
                        for x, y in ((F(1), F(2)), (F(-3), F(1))):
                            if C(q * x, p * y) != (p * q) ** 2 * x * y * (x + y):
                                st["form_class_mismatch"] += 1
                    cl = st["classes"]
                    if p == 0 and q == 0:
                        cl["all_rest"] += 1; continue
                    if p == 0 or q == 0:
                        cl["repeated"] += 1; continue
                    if p == q:
                        cl["third_on_pole"] += 1; continue
                    sstar = q / (q - p)
                    interior = 0 < sstar < 1
                    # linked: resultant of {[1:0],[0:1]} with {[q:-p],[1:-1]}
                    r, pole = (q, -p), (F(1), F(-1))
                    form = lambda w: br(r, w) * br(pole, w)
                    res = form((F(1), F(0))) * form((F(0), F(1)))
                    if interior != (res < 0):
                        st["linked_mismatch"] += 1
                    chi = br((1, 0), r) * br((0, 1), pole) / (br((1, 0), pole) * br((0, 1), r))
                    if chi != p / q:
                        st["cross_mismatch"] += 1
                    ps, qs = d_ - b_, c_ - a_          # the game with its ports exchanged
                    if ps / qs != 1 / chi:
                        st["swap_mismatch"] += 1
                    kappa = p - q
                    if interior:
                        slope_exact = sstar * (1 - sstar) * kappa
                        # exact derivative of s(1 - s)(q + kappa s) at sstar
                        deriv = (1 - 2 * sstar) * (q + kappa * sstar) + sstar * (1 - sstar) * kappa
                        if deriv != slope_exact or ((kappa < 0) != (p < 0 < q)):
                            st["stability_mismatch"] += 1
                        cl["interior_stable" if kappa < 0 else "interior_unstable"] += 1
                        chis.add(min(chi, 1 / chi))
                        for s in test:
                            if 0 < s < 1:
                                lhs = rep(s) * (s - sstar) / (s * (1 - s))
                                if lhs != kappa * (s - sstar) ** 2:
                                    st["kl_mismatch"] += 1
                    else:
                        cl["third_outside"] += 1
    st["interior_cross_ratios_up_to_inversion"] = len(chis)
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "cubic.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
