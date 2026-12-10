"""Wyner common information of the noisy parity family: exact rational certificates.

Lean (`ObeliskV6.Analysis.Games.ParityWyner`) proves C_n(lam) = G_n(lam) - f(lam) with G_n the lower
convex envelope of g_n(z) = n f(|z|^(1/n)), f(a) = log 2 - h((1+a)/2) (nats), and turns any affine
minorant c + s z <= g_n(z) on [0, 1] (s >= 0) into the lower bound G_n(lam) >= c + s|lam|, any point
z0 into the upper bound G_n(lam) <= (|lam|/z0) g_n(z0) for |lam| <= z0, and G_n <= g_n.

This script supplies those minorants and points with exact rational arithmetic (Fractions,
outward-rounded to 2^-PREC; logarithms bounded by the artanh series with a rigorous tail):

1. The tangent point: H(a) = a f'(a) - n f(a) = sum_k a^(2k) (2k - n) / (2k (2k - 1)) changes sign
   once on (0, 1) for n >= 3; a rational bracket [a_lo, a_hi] of a_n is certified by the signs of H.
2. The linear regime: kappa_lo = rational lower bound of the least slope; c = 0, s = kappa_lo is
   certified a minorant of g_n on [0, 1] (interval subdivision with value, Taylor and monotone
   bounds). kappa_hi = rational upper bound of g_n(z0)/z0 at the rational point z0 = a_lo^n. So for
   |lam| <= z0: kappa_lo |lam| <= G_n(lam) <= kappa_hi |lam|.
3. The curved regime: at grid points a_j in [a_hi, 0.99] a rational supporting line (c_j, s_j) is
   certified a minorant on [0, 1] and touches g_n(a_j^n) within a reported gap; so on [z_n, 1),
   max_j (c_j + s_j |lam|) <= G_n(lam) <= g_n(lam).
4. C_n(1) = n - 1 bits; C_n(1/2) bracketed in bits; for n = 2 the whole range is the curved regime.
Controls: (a) the single source at z = lam costs strictly more than the two-point mixture inside the
linear regime (g_n(lam) > kappa_hi lam at lam = z0/2) for n >= 3; (b) the slope kappa_hi (1 + 1e-6)
is not a minorant (a certified violating point).
"""
from fractions import Fraction as F
import json, os, sys

PREC = 100
ONE = F(1)


def rdown(x):
    m = 1 << PREC
    return F((x.numerator * m) // x.denominator, m)


def rup(x):
    m = 1 << PREC
    return F(-((-x.numerator * m) // x.denominator), m)


def artanh_series(t, terms=None):
    """Bounds of artanh(t) for 0 <= t < 1 (rational t): partial sum and a geometric tail."""
    assert 0 <= t < 1
    s = F(0)
    p = t
    t2 = t * t
    k = 0
    while True:
        s += p / (2 * k + 1)
        p *= t2
        k += 1
        tail = p / ((2 * k + 1) * (1 - t2))
        if tail < F(1, 1 << (PREC + 8)) or (terms and k >= terms):
            break
        s = rdown(s); p = rdown(p) if p > 0 else p
    return rdown(s), rup(s + tail)


_LN2 = None


def ln2():
    global _LN2
    if _LN2 is None:
        lo, hi = artanh_series(F(1, 3))
        _LN2 = (2 * lo, 2 * hi)
    return _LN2


def ln_bounds(x):
    """Bounds of log x for rational x > 0."""
    assert x > 0
    k = 0
    while x > 2:
        x /= 2; k += 1
    while x < F(1, 2):
        x *= 2; k -= 1
    t = (x - 1) / (x + 1)
    if t >= 0:
        lo, hi = artanh_series(t)
        lo, hi = 2 * lo, 2 * hi
    else:
        lo, hi = artanh_series(-t)
        lo, hi = -2 * hi, -2 * lo
    l2lo, l2hi = ln2()
    if k >= 0:
        return rdown(lo + k * l2lo), rup(hi + k * l2hi)
    return rdown(lo + k * l2hi), rup(hi + k * l2lo)


def xlogx_bounds(x):
    """Bounds of x log x for rational x >= 0."""
    if x == 0:
        return F(0), F(0)
    lo, hi = ln_bounds(x)
    return rdown(x * lo), rup(x * hi)


def f_bounds(a):
    """f(a) = ((1+a) log(1+a) + (1-a) log(1-a)) / 2 for rational 0 <= a <= 1 (nats)."""
    a1lo, a1hi = xlogx_bounds(1 + a)
    a2lo, a2hi = xlogx_bounds(1 - a)
    return rdown((a1lo + a2lo) / 2), rup((a1hi + a2hi) / 2)


def fp_bounds(a):
    """f'(a) = artanh(a) for 0 <= a < 1."""
    lo1, hi1 = ln_bounds(1 + a)
    lo2, hi2 = ln_bounds(1 - a)
    return rdown((lo1 - hi2) / 2), rup((hi1 - lo2) / 2)


def H_sign(a, n):
    """Certified sign of H(a) = a f'(a) - n f(a), or 0 if undecided."""
    plo, phi = fp_bounds(a)
    flo, fhi = f_bounds(a)
    lo, hi = a * plo - n * fhi, a * phi - n * flo
    return 1 if lo > 0 else (-1 if hi < 0 else 0)


def tangent_bracket(n, width=F(1, 10 ** 12)):
    lo, hi = F(1, 100), ONE - F(1, 10 ** 15)
    assert H_sign(lo, n) == -1 and H_sign(hi, n) == 1
    while hi - lo > width:
        m = rdown((lo + hi) / 2)
        sg = H_sign(m, n)
        if sg == 0:
            break
        if sg < 0:
            lo = m
        else:
            hi = m
    return lo, hi


def minorant_ok(n, c, s, lo=F(0), hi=ONE, depth=0, stats=None):
    """Certify n f(a) >= c + s a^n for all a in [lo, hi] (s >= 0)."""
    if stats is not None:
        stats["intervals"] += 1
    # monotone bound: f increasing on [0, 1]
    flo, _ = f_bounds(lo)
    if n * flo - c - s * hi ** n >= 0:
        return True
    # Taylor bound about the midpoint (only away from 1)
    if hi < 1:
        m = (lo + hi) / 2
        w = (hi - lo) / 2
        fmlo, fmhi = f_bounds(m)
        plo, phi = fp_bounds(m)
        Fm = n * fmlo - c - s * m ** n
        dlo = n * plo - s * n * m ** (n - 1)
        dhi = n * phi - s * n * m ** (n - 1)
        dabs = max(abs(dlo), abs(dhi))
        M2 = n / (1 - hi * hi) + s * n * (n - 1) * (hi ** (n - 2) if n >= 2 else 1)
        if Fm - dabs * w - M2 * w * w / 2 >= 0:
            return True
    if depth > 60:
        return False
    mid = rdown((lo + hi) / 2)
    return (minorant_ok(n, c, s, lo, mid, depth + 1, stats) and
            minorant_ok(n, c, s, mid, hi, depth + 1, stats))


def near_zero_ok(n, s, eps):
    """On [0, eps]: n f(a) >= n a^2/2 >= s a^n when s eps^(n-2) <= n/2 (n >= 3)."""
    return n >= 3 and s * eps ** (n - 2) <= F(n, 2)


def certify_n(n, grid=12):
    out = {"n": n}
    l2lo, l2hi = ln2()
    stats = {"intervals": 0}
    if n >= 3:
        alo, ahi = tangent_bracket(n)
        out["a_n"] = [float(alo), float(ahi)]
        z0 = alo ** n
        out["z_n"] = [float(alo ** n), float(ahi ** n)]
        # kappa_hi: upper bound of g(z0)/z0 at the rational point z0 = alo^n
        flo, fhi = f_bounds(alo)
        kappa_hi = rup(n * fhi / z0)
        # kappa_lo: shade down and certify the line as a minorant
        kappa_lo = rdown(kappa_hi * (1 - F(1, 10 ** 10)))
        eps = F(1, 20)
        ok0 = near_zero_ok(n, kappa_lo, eps)
        ok1 = minorant_ok(n, F(0), kappa_lo, eps, ONE, stats=stats)
        out["kappa"] = [float(kappa_lo), float(kappa_hi)]
        out["kappa_rel_gap"] = float((kappa_hi - kappa_lo) / kappa_hi)
        out["line_minorant_certified"] = bool(ok0 and ok1)
        # control (b): a slightly steeper line is not a minorant: violation at a = alo
        steep = kappa_hi * (1 + F(1, 10 ** 6))
        out["control_steeper_line_violated"] = bool(steep * alo ** n > n * fhi)
        # control (a): the single source at lam = z0/2 costs more than the mixture
        lam = z0 / 2
        # g(lam) = n f(lam^(1/n)); lam^(1/n) = alo * 2^(-1/n) >= alo / 2^(1/n): use a rational a' <= it
        lo_, hi_ = F(0), ONE
        while hi_ - lo_ > F(1, 10 ** 12):
            m_ = (lo_ + hi_) / 2
            if m_ ** n <= lam:
                lo_ = m_
            else:
                hi_ = m_
        ap = lo_  # a' <= lam^(1/n)
        gl_lo, _ = f_bounds(ap)
        out["control_single_source_dearer"] = bool(n * gl_lo > kappa_hi * lam)
        start = ahi
        top = max(F(99, 100), rup((ahi + 3) / 4))
    else:
        out["a_n"] = None
        out["line_minorant_certified"] = None
        start = F(1, 20)
        top = F(99, 100)
    # curved regime: supporting lines at grid points
    gaps = []
    lines_ok = True
    for j in range(grid):
        aj = rdown(start + (top - start) * F(j, grid - 1))
        flo, fhi = f_bounds(aj)
        plo, phi = fp_bounds(aj)
        zj = aj ** n
        sj = rdown(plo / aj ** (n - 1))           # slope g'(z_j) = f'(a_j) a_j^(1-n), rounded down
        cj = rdown(n * flo - sj * zj - F(1, 10 ** 9))
        ok = minorant_ok(n, cj, sj, F(0), ONE, stats=stats)
        lines_ok = lines_ok and ok
        gaps.append(float(n * fhi - (cj + sj * zj)))
    out["supporting_lines"] = grid
    out["supporting_lines_certified"] = lines_ok
    out["supporting_max_gap"] = max(gaps)
    out["intervals_checked"] = stats["intervals"]
    # C_n(1) = n - 1 bits: G(1) = g(1) = n log 2, f(1) = log 2
    out["C_at_one_bits"] = n - 1
    # C_n(1/2) in bits: bracket
    half = F(1, 2)
    fh_lo, fh_hi = f_bounds(half)
    if n >= 3 and half <= F(out["z_n"][0]):
        Glo, Ghi = kappa_lo * half, kappa_hi * half
    else:
        # curved regime: upper g(1/2) at a rational a_u >= (1/2)^(1/n); lower by the best line
        # bisection for (1/2)^(1/n)
        lo, hi = F(0), ONE
        while hi - lo > F(1, 10 ** 12):
            m = (lo + hi) / 2
            if m ** n < half:
                lo = m
            else:
                hi = m
        _, gu = f_bounds(hi)
        Ghi = n * gu
        best = None
        for j in range(grid):
            aj = rdown(start + (top - start) * F(j, grid - 1))
            flo, _ = f_bounds(aj)
            plo, _ = fp_bounds(aj)
            sj = rdown(plo / aj ** (n - 1))
            cj = rdown(n * flo - sj * aj ** n - F(1, 10 ** 9))
            v = cj + sj * half
            best = v if best is None or v > best else best
        # a tangent line exactly at (1/2): add one more certified line there
        flo, _ = f_bounds(lo)
        plo, _ = fp_bounds(lo)
        sj = rdown(plo / lo ** (n - 1))
        cj = rdown(n * flo - sj * lo ** n - F(1, 10 ** 9))
        if minorant_ok(n, cj, sj, F(0), ONE, stats=stats):
            best = max(best, cj + sj * half)
        Glo = best
    out["C_half_bits"] = [float((Glo - fh_hi) / l2hi), float((Ghi - fh_lo) / l2lo)]
    return out


def run(ns=(2, 3, 4, 5, 6)):
    res = {"prec_bits": PREC, "cases": [certify_n(n) for n in ns]}
    return res


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    out = run()
    json.dump(out, open(os.path.join(here, "certs", "parity_wyner.json"), "w"), indent=2, sort_keys=True)
    print(json.dumps(out, indent=2, sort_keys=True))
