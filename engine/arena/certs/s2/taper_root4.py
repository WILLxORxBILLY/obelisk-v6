"""The n = 4 witness of Rule B2 of taper_probe.py, refined and exhibited exactly.

taper_probe.py counted one real root of sigma_4(t), t = eps^2, in (0, 1), and printed its isolating
interval unrefined as [0, 1]. This script pins it down.

KILL RULE, FIXED BEFORE THE FIRST RUN. Rule B2 ("the two spectra stay apart along the whole
taper") is recorded as closed at n = 4 only if all of the following hold exactly:
  1. sigma_4 has a sign change between two rationals 0 < a < b < 1 (exact integer evaluation),
     refined by bisection until b - a < 2^-40.
  2. On [sqrt(a), sqrt(b)] every mass of the two pencils is positive, so the leading coefficients
     of F_E(lam, eps) and F_I(lam, eps) do not vanish, and a root of the resultant there is a common
     root lam of the two sheets' polynomials.
  3. That common root is not 0: the constant coefficient of F_E(lam, eps) (as a polynomial in eps)
     has no root in [sqrt(a), sqrt(b)] (Sturm count on the tiny interval, exact).
If 1 fails the earlier count is wrong and nothing is recorded. The shared eigenvalue is also
located (reading only, floats) by the gcd of the two polynomials near the root.

Run:  python3 engine/arena/certs/s2/taper_root4.py      (needs SymPy; a few seconds)
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import taper_probe as tp

n = 4
_, _, sigma, _ = tp.sigma_poly(n, lambda s: None)
co = [int(c) for c in sigma.all_coeffs()]         # high to low, integers


def ev(x):                                       # exact sigma_4 at a rational x
    r = Fr(0)
    for c in co:
        r = r * x + c
    return r


sgn = lambda v: (v > 0) - (v < 0)
grid = [Fr(k, 1024) for k in range(1, 1024)]
changes = [(grid[i], grid[i + 1]) for i in range(len(grid) - 1)
           if sgn(ev(grid[i])) * sgn(ev(grid[i + 1])) < 0]
print(f"degree of sigma_4 in t: {sigma.degree()}")
print(f"sign changes of sigma_4 on the grid k/1024 in (0, 1): {len(changes)}")
assert len(changes) == 1, "rule 1: expected exactly one sign change"
a, b = changes[0]
while b - a >= Fr(1, 2 ** 40):
    m = (a + b) / 2
    if sgn(ev(m)) == 0:
        a = b = m
        break
    if sgn(ev(a)) * sgn(ev(m)) < 0:
        b = m
    else:
        a = m
print(f"rule 1: sigma_4(a) and sigma_4(b) have opposite signs: {sgn(ev(a)) * sgn(ev(b)) < 0}")
print(f"  t in [{a}, {b}]")
print(f"  t  ~ {float(a):.12f},  eps ~ {float(a) ** 0.5:.12f}  (decimals for reading only)")

# rule 2: masses positive on the eps interval. Masses are linear in eps: n + eps(2k+1-n) etc.
# Positive at both ends of [0, 1] implies positive on [sqrt a, sqrt b] inside (0, 1).
eps = tp.eps
ok2 = True
for which in "EI":
    M, _ = tp.pencil(n, which, eps)
    for m in M:
        p = sp.Poly(m, eps)
        ok2 = ok2 and p.eval(0) > 0 and p.eval(1) > 0 and p.degree() <= 1
print(f"rule 2: every mass of both pencils is positive on [0, 1]: {ok2}")

# rule 3: constant coefficient of F_E(lam, eps), as a polynomial in eps, nonzero on the interval.
lam = tp.lam
M, K = tp.pencil(n, "E", eps)
N = len(M)
A = sp.Matrix(N, N, lambda i, j: (lam * M[i] if i == j else 0) - K[i][j])
detp = sp.Poly(sp.expand(A.det()), lam)
c1 = sp.Poly(detp.coeff_monomial(lam), eps)      # coefficient of lam in det = constant of F_E
lo_e, hi_e = sp.Rational(int(sp.floor(sp.sqrt(sp.Rational(a.numerator, a.denominator)) * 2**41)), 2**41), \
    sp.Rational(int(sp.ceiling(sp.sqrt(sp.Rational(b.numerator, b.denominator)) * 2**41)), 2**41)
cnt = c1.count_roots(lo_e, hi_e)
print(f"rule 3: roots of the constant coefficient of F_E on [{float(lo_e):.12f}, {float(hi_e):.12f}]: {cnt}")

# reading only: the shared eigenvalue at the midpoint taper
e_mid = float((lo_e + hi_e) / 2)
import numpy as np
def spec(which):
    Mw, Kw = tp.pencil(n, which, e_mid)
    Kw = np.array(Kw, dtype=float); Mw = np.array(Mw, dtype=float)
    return np.sort(np.linalg.eigvals(Kw / Mw[:, None]).real)
sE, sI = spec("E"), spec("I")
d = [(abs(x - y), x) for x in sE for y in sI if abs(x) > 1e-9]
print(f"reading only: closest pair of nonzero eigenvalues at eps ~ {e_mid:.12f}: "
      f"gap {min(d)[0]:.3e} at lam ~ {min(d)[1]:.10f}")
print("VERDICT:", "Rule B2 KILLED at n = 4" if (ok2 and cnt == 0) else "not recorded")
