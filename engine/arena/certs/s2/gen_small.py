"""Generate the Lean certificates for SheetsDisjoint n at small n.

Density form of the two sheet eigen-equations (core/Obelisk/Readings/ConeSpectralPBH.lean,
sheetLE_eigen_density_eq / sheetLIT_eigen_density_eq), on T_n = {(p,q): q <= p < n}:
  E: m(p,q)(2p+1) lam x(p,q) = [p+1<n] 2(p+1)(x(p+1,q)-x) + [q<p] 2p (x(p-1,q)-x)
                               + [q+1<=p](2p+1)(x(p,q+1)-x) + [0<q](2p+1)(x(p,q-1)-x)
  I: m(p,q)(2q+1) lam y(p,q) = [p+1<n](2q+1)(y(p+1,q)-y) + [q<p](2q+1)(y(p-1,q)-y)
                               + [q+1<=p] 2(q+1)(y(p,q+1)-y) + [0<q] 2q (y(p,q-1)-y)
with m = 1/2 on the diagonal and 1 off it.
"""
import sys
import sympy as sp

lam = sp.symbols('lam')

def cells(n):
    return [(p, q) for p in range(n) for q in range(p + 1)]

def pencil(n, which):
    """P(lam) with rows 'LHS - RHS' of the density equations: P x = 0."""
    cs = cells(n); ix = {c: i for i, c in enumerate(cs)}
    N = len(cs)
    P = sp.zeros(N, N)
    for (p, q) in cs:
        i = ix[(p, q)]
        m = sp.Rational(1, 2) if p == q else 1
        if which == 'E':
            mass = m * (2 * p + 1)
            nb = []
            if p + 1 < n: nb.append((2 * (p + 1), (p + 1, q)))
            if q < p: nb.append((2 * p, (p - 1, q)))
            if q + 1 <= p: nb.append((2 * p + 1, (p, q + 1)))
            if 0 < q: nb.append((2 * p + 1, (p, q - 1)))
        else:
            mass = m * (2 * q + 1)
            nb = []
            if p + 1 < n: nb.append((2 * q + 1, (p + 1, q)))
            if q < p: nb.append((2 * q + 1, (p - 1, q)))
            if q + 1 <= p: nb.append((2 * (q + 1), (p, q + 1)))
            if 0 < q: nb.append((2 * q, (p, q - 1)))
        P[i, i] += mass * lam
        for w, c in nb:
            P[i, ix[c]] -= w
            P[i, i] += w
    return P, cs

def data(n, which):
    P, cs = pencil(n, which)
    det = sp.factor(P.det(method='berkowitz'))
    detp = sp.Poly(sp.expand(P.det(method='berkowitz')), lam)
    assert detp.eval(0) == 0
    f = sp.Poly(sp.cancel(detp.as_expr() / lam), lam)
    # scale to primitive integer polynomial with positive leading coefficient
    c, fprim = f.primitive()
    if fprim.LC() < 0: fprim = -fprim; c = -c
    adj = P.adjugate()
    adj = adj.applyfunc(lambda e: sp.expand(e / c))   # so that adj*P = lam*fprim*I
    chk = (adj * P).applyfunc(sp.expand)
    assert chk == sp.eye(len(cs)) * sp.expand(lam * fprim.as_expr())
    return cs, fprim, adj

if __name__ == '__main__':
    for n in (2, 3, 4):
        for w in 'EI':
            cs, f, adj = data(n, w)
            print(n, w, f.as_expr(), 'irreducible' if f.is_irreducible else sp.factor(f.as_expr()))
