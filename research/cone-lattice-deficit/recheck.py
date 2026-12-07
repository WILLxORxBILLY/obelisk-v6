"""Independent re-check (7 December 2026) of the lattice-point deficit of rational cones.

Counts N_a(T) = #{(x, y, z) in Z^3 : x^2 + y^2 <= a z^2, 0 <= z <= T} exactly, fits the
remainder N - pi*a*(T^3/3 + T^2/2) to T^(3/2), T log T and T on T = 2,000 ... 20,000, and compares
the T^(3/2) coefficient with -kappa(a) from the closed form in README.md.

Output of the run on 7 December 2026 (numpy, about 6 s in all):
  kappa45 = 2.17641
  a = 1   : fit -2.1761   predicted -2.1764
  a = 2   : fit -1.5371   predicted -1.5390
  a = 3   : fit -0.0003   predicted -0.0000
  a = 5   : fit -1.7867   predicted -1.7868
  a = 4/9 : fit -0.3425   predicted -0.3420

Usage: python3 recheck.py
"""
import math
import numpy as np


def zeta(s, N=2_000_000):
    n = np.arange(1, N, dtype=np.float64)
    return float(np.sum(n**-s) + N**(1 - s) / (s - 1) + 0.5 * N**-s)


def beta(s, N=2_000_000):
    k = np.arange(0, N, dtype=np.float64)
    S = np.cumsum((-1.0)**k / (2 * k + 1)**s)
    return float(0.5 * (S[-1] + S[-2]))


K45 = 8 / (3 * math.pi * math.sqrt(2)) * zeta(1.5)**2 * beta(1.5) / ((1 + 2**-1.5) * zeta(3.0))


def count(p, q, T):
    """Exact N_{p/q}(t) for t = 0..T: per height, lattice points in the disk x^2 + y^2 <= floor(p z^2 / q)."""
    C = np.zeros(T + 1, dtype=np.int64)
    for z in range(T + 1):
        R2 = (p * z * z) // q
        x = np.arange(0, math.isqrt(R2) + 1, dtype=np.int64)
        v = R2 - x * x
        s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
        s -= (s * s > v)
        s += ((s + 1) * (s + 1) <= v)
        C[z] = (2 * s[0] + 1) + 2 * np.sum(2 * s[1:] + 1)
    return np.cumsum(C)


def fitted(p, q, T=20000):
    N = count(p, q, T)
    a = p / q
    Ts = np.arange(2000, T + 1, 250)
    R = N[Ts] - math.pi * a * (Ts**3 / 3 + Ts**2 / 2)
    A = np.vstack([Ts**1.5, Ts * np.log(Ts), Ts]).T.astype(np.float64)
    return np.linalg.lstsq(A, R.astype(np.float64), rcond=None)[0][0]


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def kappa(p, q):
    """kappa(p/q) for p/q in lowest terms."""
    sqf = 1
    for pr, e in factor(p).items():
        if e % 2:
            sqf *= pr
    M = q * sqf
    w = 1.0
    for pr, e in factor(M).items():
        if pr % 4 == 3 and e % 2:
            return 0.0
        if pr % 4 == 1:
            w *= ((e + 1) - (e - 1) * pr**-1.5) / (1 + pr**-1.5)
    return K45 * (p / q)**0.25 * M**-0.75 * w


if __name__ == "__main__":
    print(f"kappa45 = {K45:.5f}")
    for p, q in ((1, 1), (2, 1), (3, 1), (5, 1), (4, 9)):
        print(f"a = {p}/{q}: fit {fitted(p, q):+.4f}   predicted {-kappa(p, q):+.4f}")
