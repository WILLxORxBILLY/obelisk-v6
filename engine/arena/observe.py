"""What does the pooled setpoint reading, followed over time, fail to determine?

Standard library only (zero external dependencies). For a host with generator L
(du/dt = L u) and reading R, the blind space is the largest L-invariant subspace
inside ker R: {v : R L^k v = 0 for all k >= 0}. Two starts give the same reading
at every time exactly when their difference lies in it: dim = N - rank[R; RL; RL^2; ...].

Exact rational entries (Fractions) are reduced modulo two large primes; a rank is
reported only if both primes agree. Note that rank_{F_p} = N implies rank_Q = N
unconditionally, so blind = 0 modulo p is an exact proof of full rational observability.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import evaluate as E
import hosts as H

PRIMES = (1000003, 999983)


def modmat(A, p):
    return [[(x.numerator % p) * pow(x.denominator % p, -1, p) % p for x in row] for row in A]


class Basis:
    def __init__(self, N, p):
        self.N, self.p, self.rows, self.piv = N, p, [], []

    def add(self, v):
        p = self.p
        w = [x % p for x in v]
        for r, c in zip(self.rows, self.piv):
            wc = w[c]
            if wc:
                w = [(wi - wc * ri) % p for wi, ri in zip(w, r)]
        c = next((idx for idx, val in enumerate(w) if val), None)
        if c is None:
            return False
        inv = pow(w[c], -1, p)
        w = [(wi * inv) % p for wi in w]
        self.rows.append(w)
        self.piv.append(c)
        return True


def _mat_mul_mod(rows, Lm, p):
    if not rows:
        return []
    N = len(Lm)
    out = []
    for r in rows:
        nz = [(k, rk) for k, rk in enumerate(r) if rk]
        prod = [0] * N
        for k, rk in nz:
            lk = Lm[k]
            for j in range(N):
                if lk[j]:
                    prod[j] = (prod[j] + rk * lk[j]) % p
        out.append(prod)
    return out


def krylov(L, R, p):
    """Ranks of span{R, RL, ..., RL^k} for k = 0, 1, ... until growth stops."""
    Lm, B = modmat(L, p), modmat(R, p)
    N = len(Lm)
    W = Basis(N, p)
    ranks = []
    while True:
        grew = False
        new = []
        for v in B:
            if W.add(v):
                grew = True
                new.append(v)
        ranks.append(len(W.rows))
        if not grew:
            break
        B = _mat_mul_mod(new, Lm, p)
    return ranks[:-1], W


def blind(L, R):
    out = [krylov(L, R, p) for p in PRIMES]
    assert out[0][0] == out[1][0], f"primes disagree: {out[0][0]} vs {out[1][0]}"
    return out[0][0], out[0][1]


def in_blind(W, v):
    p = W.p
    x = [(a.numerator % p) * pow(a.denominator % p, -1, p) % p for a in v]
    return not any(sum(ri * xi for ri, xi in zip(r, x)) % p for r in W.rows)


if __name__ == "__main__":
    sizes = [int(a) for a in sys.argv[1:]] or [4, 8]
    two = [H.FlatMeridian, H.Cone3D, H.Cone3DExactArea]
    one = [H.OrderedTable, H.OrderedTableHalfDiagonal, H.WeightedTable, H.MatchedCylinder]
    print("host                 n   g    sites  static blind  blind over time   seen-space growth by step        pairing gap seen?")
    for n in sizes:
        for mk in two + one:
            h = mk(n)
            R = E.fine_pooled(h)
            N = len(h.sites)
            for g in ((F(0), F(1), F(3, 7)) if h.has_partner else (F(0),)):
                L = E.generator(h, g)
                ranks, W = blind(L, R)
                try:
                    d = [a - b for a, b in zip(E.prepare(h, E.PREP_I), E.prepare(h, E.PREP_II))]
                    seen = "no" if in_blind(W, d) else "YES"
                except Exception:
                    seen = "n/a"
                print(f"{h.name:20s} {n:2d} {str(g):>4s} {N:5d}  {N - ranks[0]:6d}        {N - ranks[-1]:6d}          {ranks}   {seen}")
        print()
