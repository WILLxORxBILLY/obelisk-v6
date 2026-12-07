from fractions import Fraction
def sqfree_part(n):
    d, out = 2, 1
    while d*d <= n:
        e = 0
        while n % d == 0: n //= d; e += 1
        if e % 2: out *= d
        d += 1
    return out*n
def primes_of(n):
    ps, d = [], 2
    while d*d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: ps.append(n)
    return ps
KAPPA1 = 2.17641   # computed earlier: (8/(3*pi*sqrt2)) * zeta(3/2)^2 beta(3/2) / ((1+2^-1.5) zeta(3))
def kappa_pred(alpha):
    a = Fraction(alpha); p, q = a.numerator, a.denominator
    D = sqfree_part(p*q)
    odd = [r for r in primes_of(D) if r != 2]
    if any(r % 4 == 3 for r in odd): return 0.0, D
    w = D**-0.75
    for r in odd: w *= 2/(1 + r**-1.5)
    return KAPPA1*float(a)**0.25*w, D

# brute-force check of the Euler-factor step: sum_j r(D j^2) j^-3/2 should equal 4F(3/2) * prod_{p|D odd} 2/(1+p^-3/2)
def r2(n):
    x = np.arange(0, math.isqrt(n)+1, dtype=np.int64); v = n - x*x
    s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64); s += ((s+1)**2 <= v); s -= (s*s > v)
    hit = (s*s == v); cnt = np.where((x > 0) & (s > 0), 4, 2)*hit   # (+-x,+-y) symmetry
    return int(cnt.sum())
F32 = 3.62608
for D in (2, 5, 10, 13, 3):
    J = 3000
    vals = np.array([r2(D*j*j) for j in range(1, J+1)], dtype=np.float64)
    js = np.arange(1, J+1, dtype=np.float64)
    part = np.sum(vals*js**-1.5)
    # tail estimate from the average of r(Dj^2)/j over the last half
    avg = np.mean(vals[J//2:]/np.log(js[J//2:])) if D != 3 else 0.0
    tail = avg*(2*math.log(J)+4)/math.sqrt(J)
    odd = [r for r in primes_of(D) if r != 2]
    pred = 0.0 if any(r % 4 == 3 for r in odd) else 4*F32*np.prod([2/(1+r**-1.5) for r in odd] or [1.0])
    print(f"D={D:2d}: brute sum to j=3000 (+tail est) = {part+tail:.4f}   closed form = {pred:.4f}   max r(Dj^2) = {int(vals.max())}")
