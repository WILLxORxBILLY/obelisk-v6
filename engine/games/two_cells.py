"""Two agents on two cells, exactly.

Fractions only (Gaussian rationals as pairs where needed). 4x4 matrices on the two cells, index
(i, j) -> 2 i + j; Q = J (x) J.

Checks, on seeded random data:
1. For random rational symmetric two-cell matrices rho, random eps and random real symmetric local
   effects A, B: tr((rho + eps Q)(A (x) B)) = tr(rho (A (x) B)); every local game is blind to Q.
   Over Q(i), the Hermitian effect (I + Y)/2 on each cell gives tr(Q (Pi (x) Pi)) = -1.
2. Product states read in rational orthonormal local bases (from Pythagorean triples) give product
   laws (P00 P11 = P01 P10); the Bell states Phi+, Psi+ read in the Z bases give the laws with
   P00 P11 - P01 P10 = +1/4, -1/4.
3. The coupling U = c I + s (J (x) X) for rational (c, s) on the unit circle: U is orthogonal and
   U Q U^T = (c^2 - s^2) Q - 2cs (I (x) Z); before it the two preparations (I +- Q)/4 give the same
   local Z reading on cell 2, after it the means differ by 4cs.
"""
from fractions import Fraction as F
import random, json, os, sys

J = [[0, -1], [1, 0]]; X = [[0, 1], [1, 0]]; Z = [[1, 0], [0, -1]]; I2 = [[1, 0], [0, 1]]


def kron(A, B): return [[A[i // 2][k // 2] * B[i % 2][k % 2] for k in range(4)] for i in range(4)]
def mul(A, B): n = len(A); return [[sum(A[i][j] * B[j][k] for j in range(n)) for k in range(n)] for i in range(n)]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def tp(A): return [list(r) for r in zip(*A)]
def lin(a, A, b, B): return [[a * A[i][j] + b * B[i][j] for j in range(len(A))] for i in range(len(A))]


Q = kron(J, J)


def run():
    rng = random.Random(20261210)
    R = lambda: F(rng.randint(-6, 6), rng.randint(1, 4))
    st = {"blind_failures": 0, "blind_samples": 0, "Y_sees_Q": 0, "product_failures": 0,
          "bell_failures": 0, "coupling_failures": 0, "orthogonality_failures": 0,
          "uncoupled_differ": 0, "coupled_mean_failures": 0}
    for _ in range(300):
        rho = [[F(0)] * 4 for _ in range(4)]
        for i in range(4):
            for k in range(i, 4):
                rho[i][k] = rho[k][i] = R()
        eps = R()
        a, b, c = R(), R(), R(); A = [[a, b], [b, c]]
        d, e, f = R(), R(), R(); B = [[d, e], [e, f]]
        E = kron(A, B)
        st["blind_samples"] += 1
        if tr(mul(lin(1, rho, eps, Q), E)) != tr(mul(rho, E)):
            st["blind_failures"] += 1
    # Y effect over Q(i): Pi = (I + Y)/2, Y = [[0, -i], [i, 0]]; tr(J Pi) = -i, so tr(Q Pi(x)Pi) = (-i)^2 = -1
    # Gaussian rationals as (re, im); Pi = (I + Y)/2 = [[1/2, -i/2], [i/2, 1/2]]
    cm = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    ca = lambda x, y: (x[0] + y[0], x[1] + y[1])
    Pi = [[(F(1, 2), F(0)), (F(0), F(-1, 2))], [(F(0), F(1, 2)), (F(1, 2), F(0))]]
    Jc = [[(F(v), F(0)) for v in row] for row in J]
    JPi = [[ca(cm(Jc[i][0], Pi[0][k]), cm(Jc[i][1], Pi[1][k])) for k in range(2)] for i in range(2)]
    trJPi = ca(JPi[0][0], JPi[1][1])
    # tr(Q (Pi (x) Pi)) = tr(J Pi)^2 (tr of a Kronecker product), computed and compared
    Pk = [[cm(Pi[i // 2][k // 2], Pi[i % 2][k % 2]) for k in range(4)] for i in range(4)]
    trQP = (F(0), F(0))
    for i in range(4):
        for j in range(4):
            trQP = ca(trQP, cm((F(Q[i][j]), F(0)), Pk[j][i]))
    st["Y_sees_Q"] = int(trJPi == (F(0), F(-1)) and trQP == (F(-1), F(0)))
    # product states in rational orthonormal bases
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25)]
    for _ in range(300):
        u = (R(), R()); v = (R(), R())
        if u == (0, 0) or v == (0, 0):
            continue
        p, q, r = rng.choice(triples); e0, e1 = (F(p, r), F(q, r)), (F(-q, r), F(p, r))
        p, q, r = rng.choice(triples); f0, f1 = (F(p, r), F(q, r)), (F(-q, r), F(p, r))
        dot = lambda x, y: x[0] * y[0] + x[1] * y[1]
        amp = {(i, j): dot(ei, u) * dot(fj, v) for i, ei in enumerate((e0, e1)) for j, fj in enumerate((f0, f1))}
        tot = sum(x * x for x in amp.values())
        P = {k: x * x / tot for k, x in amp.items()}
        if P[(0, 0)] * P[(1, 1)] != P[(0, 1)] * P[(1, 0)]:
            st["product_failures"] += 1
    for psi, want in (({(0, 0): 1, (1, 1): 1, (0, 1): 0, (1, 0): 0}, F(1, 4)),
                      ({(0, 0): 0, (1, 1): 0, (0, 1): 1, (1, 0): 1}, F(-1, 4))):
        tot = sum(F(x * x) for x in psi.values())
        P = {k: F(x * x) / tot for k, x in psi.items()}
        if P[(0, 0)] * P[(1, 1)] - P[(0, 1)] * P[(1, 0)] != want:
            st["bell_failures"] += 1
    # coupling
    K = kron(J, X); IZ = kron(I2, Z); I4 = kron(I2, I2)
    for p, q, r in triples:
        for cc, ss in ((F(p, r), F(q, r)), (F(q, r), F(-p, r))):
            U = lin(cc, I4, ss, K)
            if mul(U, tp(U)) != I4:
                st["orthogonality_failures"] += 1
            if mul(mul(U, Q), tp(U)) != lin(cc * cc - ss * ss, Q, -2 * cc * ss, IZ):
                st["coupling_failures"] += 1
            means = []
            for sigma in (1, -1):
                rho = [[(I4[i][k] + sigma * Q[i][k]) / F(4) for k in range(4)] for i in range(4)]
                before = tr(mul(rho, IZ))
                after = tr(mul(mul(mul(U, rho), tp(U)), IZ))
                means.append((before, after))
            if means[0][0] != means[1][0]:
                st["uncoupled_differ"] += 1
            if means[0][1] - means[1][1] != -4 * cc * ss:
                st["coupled_mean_failures"] += 1
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "two_cells.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
