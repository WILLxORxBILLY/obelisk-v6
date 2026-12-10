#!/usr/bin/env python3
"""Exact shadows of the character transform of small fusion rings (Barandes's sense).

For a fusion ring with self-dual labels and orthogonal characters chi_k, the unitary
U[a][k] = chi_k(a) / |chi_k| carries the label basis to the eigenbasis of the fusion rules (the map
the duality defect acts by). Its shadow G[a][k] = chi_k(a)^2 / |chi_k|^2 is a stochastic table, and
U then U^dagger returns to the identity. The shadow process 1, G, 1 is divisible only if some
stochastic table X has X G = 1. When G is singular no table at all does; when G is invertible the
only candidate is X = G^{-1}.

Numbers live in Q(sqrt d), written a + b sqrt d with Fraction a, b; signs are decided exactly.
Fibonacci (d = 5): characters (1, phi), (1, 1 - phi). Ising (d = 2): (1, 1, sqrt 2), (1, 1, -sqrt 2),
(1, -1, 0). Rep(S3) and Rep(D4) (d = 1, integers) are the cases also proved in Lean,
`ObeliskV6.Bridges.FusionShadow`.
"""
from fractions import Fraction as F


class Q:
    """a + b sqrt(d), exact."""
    def __init__(self, a, b=0, d=1):
        self.a, self.b, self.d = F(a), F(b), d

    def _c(self, o):
        return o if isinstance(o, Q) else Q(o, 0, self.d)

    def __add__(self, o): o = self._c(o); return Q(self.a + o.a, self.b + o.b, self.d)
    __radd__ = __add__
    def __neg__(self): return Q(-self.a, -self.b, self.d)
    def __sub__(self, o): return self + (-self._c(o))
    def __rsub__(self, o): return self._c(o) - self
    def __mul__(self, o):
        o = self._c(o)
        return Q(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)
    __rmul__ = __mul__
    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        return Q(self.a / n, -self.b / n, self.d)
    def __truediv__(self, o): return self * self._c(o).inv()
    def __eq__(self, o): o = self._c(o); return self.a == o.a and self.b == o.b
    def sign(self):
        """Exact sign of a + b sqrt d."""
        a, b, d = self.a, self.b, self.d
        if b == 0 or d == 1:
            v = a + b if d == 1 else a
            return (v > 0) - (v < 0)
        if a >= 0 and b >= 0: return 1 if (a or b) else 0
        if a <= 0 and b <= 0: return -1
        s = (a * a > d * b * b) - (a * a < d * b * b)   # compare |a| with |b| sqrt d
        return s if a > 0 else -s
    def __repr__(self):
        return str(self.a) if self.b == 0 else f"{self.a} + {self.b}*sqrt{self.d}"


def shadow(chi):
    n = len(chi)
    norm = [sum((x * x for x in chi[k]), Q(0, 0, chi[k][0].d)) for k in range(n)]
    return [[chi[k][a] * chi[k][a] / norm[k] for k in range(n)] for a in range(n)]


def inverse(A):
    n = len(A); d = A[0][0].d
    M = [list(r) + [Q(int(i == j), 0, d) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if not M[r][c] == 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c] == 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def report(name, chi):
    G = shadow(chi)
    n = len(G)
    stoch = all(x.sign() >= 0 for r in G for x in r) and all(sum(c, Q(0, 0, G[0][0].d)) == 1 for c in zip(*G))
    orth = all(sum((chi[k][a] * chi[l][a] for a in range(n)), Q(0, 0, G[0][0].d)) == 0
               for k in range(n) for l in range(n) if k != l)
    X = inverse(G)
    if X is None:
        verdict = "indivisible: the shadow is singular, no table joins it back to the identity"
        neg = None
    else:
        neg = min(((X[i][j].sign(), i, j) for i in range(n) for j in range(n)))
        verdict = ("indivisible: the only divider back has a negative entry "
                   f"{X[neg[1]][neg[2]]}" if neg[0] < 0 else "divisible")
    return {"ring": name, "stochastic": stoch, "orthogonal": orth, "singular": X is None,
            "divider": None if X is None else [[repr(x) for x in r] for r in X], "verdict": verdict}


def rings():
    phi = Q(F(1, 2), F(1, 2), 5)
    one5, one2 = Q(1, 0, 5), Q(1, 0, 2)
    r2 = Q(0, 1, 2)
    I = lambda v: [Q(x, 0, 1) for x in v]
    return {
        "Fibonacci": [[one5, phi], [one5, one5 - phi]],
        "Ising": [[one2, one2, r2], [one2, one2, -r2], [one2, -one2, Q(0, 0, 2)]],
        "Rep(S3)": [I([1, 1, 2]), I([1, -1, 0]), I([1, 1, -1])],
        "Rep(D4)": [I([1, 1, 1, 1, 2]), I([1, 1, 1, 1, -2]), I([1, -1, 1, -1, 0]),
                    I([1, 1, -1, -1, 0]), I([1, -1, -1, 1, 0])],
    }


def fusion_tables():
    """N[a][b][c] for each ring, labels as in `core/ObeliskV6/Fusion/Rings.lean`."""
    def fib(a, b, c):
        if a == 0: return int(b == c)
        if b == 0: return int(a == c)
        return 1
    def ising(a, b, c):
        if a == 0: return int(b == c)
        if b == 0: return int(a == c)
        if a == 1 and b == 1: return int(c == 0)
        if a == 2 and b == 2: return 0 if c == 2 else 1
        return int(c == 2)
    def s3(a, b, c):
        if a == 0: return int(b == c)
        if b == 0: return int(a == c)
        if a == 1 and b == 1: return int(c == 0)
        if a == 2 and b == 2: return 1
        return int(c == 2)
    def d4(a, b, c):
        if a < 4 and b < 4: return int(c == (a ^ b))
        if a < 4 or b < 4: return int(c == 4)
        return int(c < 4)
    return {"Fibonacci": fib, "Ising": ising, "Rep(S3)": s3, "Rep(D4)": d4}


def is_character(N, chi):
    n = len(chi)
    return all(chi[k][a] * chi[k][b] == sum((N(a, b, c) * chi[k][c] for c in range(n)), chi[k][0] * 0)
               for k in range(n) for a in range(n) for b in range(n))


def certificate():
    tabs = fusion_tables()
    out = []
    for name, chi in rings().items():
        r = report(name, chi)
        r["characters"] = is_character(tabs[name], chi)
        out.append(r)
    return out


if __name__ == "__main__":
    for r in certificate():
        print(f"{r['ring']:10s} characters={r['characters']} stochastic={r['stochastic']} orthogonal={r['orthogonal']}  {r['verdict']}")
        if r["divider"]:
            print(f"{'':10s} divider = {r['divider']}")
