#!/usr/bin/env python3
"""Exact certificate: closed loops of sharp port readings apply an internal holonomy.

Space C^2 (port) (x) C^2 (internal); entries in Q(i), as pairs of Fractions. Four sharp readings
  U = Z(x)I,  V = X(x)I,  Wz = Y(x)Z,  Wx = Y(x)X,
anticommute pairwise (checked). P(A, +) = (I + A)/2. The selected loop U+ -> V+ -> Wz+ -> U+ has
branch operator Kz = P(U)P(Wz)P(V)P(U) (rightmost first). Checked exactly:
  * 4 Kz = |0><0| (x) (I - iZ), so Kz = 8^(-1/2) |0><0| (x) Rz with Rz = (I - iZ)/sqrt 2 = e^{-i pi Z/4};
  * Kz^dagger Kz = P(U)/8: the loop is selected with chance 1/8 whatever the internal state;
  * the same with Wx gives Rx; with Sa = I - iA (so Ra = Sa/sqrt 2):
    Sx Sz - Sz Sx = 2iY (so Rx Rz - Rz Rx = iY) and Sx Sz Sx = Sz Sx Sz = -2i(X + Z)
    (so Rx Rz Rx = Rz Rx Rz = -(i/sqrt 2)(X + Z): the braid relation);
  * on the internal Bloch vector the selected loop is (x, y, z) -> (-y, x, z)/8: a quarter-turn about
    Z with chance 1/8 (`selected_channel`, on the Pauli basis);
  * discarding the record (summing K rho K^dagger over all eight outcome paths of U -> V -> Wz -> U,
    the first U outcome fixed to +, which is complete: the K^dagger K sum to P(U)) sends
    (x, y, z) to (0, 0, z): the internal map is the full dephasing, not a unitary (`dephasing`);
  * null control: the loop U+ -> U+ -> U+ (a constant projector) applies the identity internally.
"""
import json
from fractions import Fraction as F
from pathlib import Path

CERT = Path(__file__).resolve().parent / "certs" / "port_loops.json"


def c(re, im=0):
    return (F(re), F(im))


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def mat(rows):
    return [[x if isinstance(x, tuple) else c(x) for x in r] for r in rows]


def mm(A, B):
    n, m, k = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(k):
            s = c(0)
            for l in range(m):
                s = cadd(s, cmul(A[i][l], B[l][j]))
            row.append(s)
        out.append(row)
    return out


def madd(A, B, sa=c(1), sb=c(1)):
    return [[cadd(cmul(sa, A[i][j]), cmul(sb, B[i][j])) for j in range(len(A[0]))] for i in range(len(A))]


def dag(A):
    return [[conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def kron(A, B):
    n, m = len(A), len(B)
    return [[cmul(A[i // m][j // m], B[i % m][j % m]) for j in range(n * m)] for i in range(n * m)]


def eye(n):
    return [[c(1) if i == j else c(0) for j in range(n)] for i in range(n)]


def scal(s, A):
    return [[cmul(s, x) for x in r] for r in A]


I2 = eye(2)
X = mat([[0, 1], [1, 0]])
Y = mat([[0, c(0, -1)], [c(0, 1), 0]])
Z = mat([[1, 0], [0, -1]])
P0 = mat([[1, 0], [0, 0]])
P1 = mat([[0, 0], [0, 1]])

U = kron(Z, I2)
V = kron(X, I2)
Wz = kron(Y, Z)
Wx = kron(Y, X)


def proj(A, sign):
    return scal(c(F(1, 2)), madd(eye(4), A, c(1), c(sign)))


def is_zero(A):
    return all(x == c(0) for r in A for x in r)


def eq(A, B):
    return is_zero(madd(A, B, c(1), c(-1)))


def anticommute(A, B):
    return is_zero(madd(mm(A, B), mm(B, A)))


def S(A):
    return madd(I2, A, c(1), c(0, -1))


def internal_channel(K_list):
    """The map on the internal Bloch vector of sigma, with the port prepared in |0>, summed over K."""
    out = {}
    for name, sig in (("I", I2), ("X", X), ("Y", Y), ("Z", Z)):
        rho = kron(P0, sig)
        acc = scal(c(0), eye(4))
        for K in K_list:
            acc = madd(acc, mm(mm(K, rho), dag(K)))
        # internal part: partial trace over the port
        red = [[cadd(acc[i][j], acc[2 + i][2 + j]) for j in range(2)] for i in range(2)]
        # coordinates on Paulis: tr(P red)/2
        out[name] = {
            q: str(sum(((cmul(Pm[a][b], red[b][a])[0]) for a in range(2) for b in range(2)), F(0)) / 2)
            for q, Pm in (("I", I2), ("X", X), ("Y", Y), ("Z", Z))
        }
    return out


def certificate():
    obs = {"U": U, "V": V, "Wz": Wz, "Wx": Wx}
    names = list(obs)
    anti = all(anticommute(obs[a], obs[b]) for i, a in enumerate(names) for b in names[i + 1:])
    PU = proj(U, 1)
    Kz = mm(mm(mm(PU, proj(Wz, 1)), proj(V, 1)), PU)
    Kx = mm(mm(mm(PU, proj(Wx, 1)), proj(V, 1)), PU)
    Sz, Sx = S(Z), S(X)
    kz_form = eq(scal(c(4), Kz), kron(P0, Sz))
    kx_form = eq(scal(c(4), Kx), kron(P0, Sx))
    chance_z = eq(mm(dag(Kz), Kz), scal(c(F(1, 8)), PU))
    chance_x = eq(mm(dag(Kx), Kx), scal(c(F(1, 8)), PU))
    comm = eq(madd(mm(Sx, Sz), mm(Sz, Sx), c(1), c(-1)), scal(c(0, 2), Y))
    braid = eq(mm(mm(Sx, Sz), Sx), mm(mm(Sz, Sx), Sz)) and eq(
        mm(mm(Sx, Sz), Sx), scal(c(0, -2), madd(X, Z)))
    branches = []
    for v in (1, -1):
        for w in (1, -1):
            for u in (1, -1):
                branches.append(mm(mm(mm(proj(U, u), proj(Wz, w)), proj(V, v)), PU))
    complete = eq(sum_ops([mm(dag(K), K) for K in branches]), PU)
    null = mm(mm(PU, PU), PU)
    return {
        "anticommute_pairwise": anti,
        "Kz_is_half_sqrt8_Rz": kz_form,
        "Kx_is_half_sqrt8_Rx": kx_form,
        "chance_one_eighth": chance_z and chance_x,
        "commutator_iY": comm,
        "braid_relation": braid,
        "branches_complete": complete,
        "selected_channel": internal_channel([Kz]),
        "dephasing": internal_channel(branches),
        "null_constant_projector_identity": eq(null, PU),
    }


def sum_ops(Ks):
    acc = scal(c(0), eye(4))
    for K in Ks:
        acc = madd(acc, K)
    return acc


if __name__ == "__main__":
    cert = certificate()
    CERT.write_text(json.dumps(cert, indent=1) + "\n")
    print(json.dumps(cert, indent=1))
