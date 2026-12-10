"""The magic square on the derivation's words, exactly.

Integer matrices. One-cell words I, X, Z, J = XZ; two-cell words are Kronecker products. The
square: XI IX XX / IZ ZI ZZ / XZ ZX Q with Q = J (x) J.

Checks:
1. Within every row and every column the words commute; rows multiply to +I, +I, -I and columns to
   +I, +I, +I.
2. Classical value: over all 64 x 64 deterministic strategies (Alice's answers with the row
   parity, Bob's with the column parity) the best wins 8 of 9.
3. Quantum: on two copies of the real Bell state psi, <psi| O (x) O |psi> / <psi|psi> = 1 for every
   word O of the square, so Alice and Bob agree on the shared word with probability exactly 1.
4. The corner: of the 16 two-cell words only Q closes row 3 to +-I; Q is orthogonal (trace form) to
   all 9 products of the real local readings I, X, Z, and tr(Q Q) = 4.
"""
from itertools import product
import json, os, sys

I = [[1, 0], [0, 1]]; X = [[0, 1], [1, 0]]; Z = [[1, 0], [0, -1]]; J = [[0, -1], [1, 0]]
ONE = {"I": I, "X": X, "Z": Z, "J": J}


def kron(A, B): n, m = len(A), len(B); return [[A[i // m][k // m] * B[i % m][k % m] for k in range(n * m)] for i in range(n * m)]
def mul(A, B): n = len(A); return [[sum(A[i][j] * B[j][k] for j in range(n)) for k in range(n)] for i in range(n)]
def neg(A): return [[-x for x in r] for r in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def w(s): return kron(ONE[s[0]], ONE[s[1]])


SQ = [["XI", "IX", "XX"], ["IZ", "ZI", "ZZ"], ["XZ", "ZX", "JJ"]]


def run():
    st = {"commute_failures": 0, "product_failures": 0}
    I4 = w("II")
    rows_want = [I4, I4, neg(I4)]
    for r in range(3):
        for c in range(3):
            for c2 in range(3):
                if mul(w(SQ[r][c]), w(SQ[r][c2])) != mul(w(SQ[r][c2]), w(SQ[r][c])):
                    st["commute_failures"] += 1
                if mul(w(SQ[c][r]), w(SQ[c2][r])) != mul(w(SQ[c2][r]), w(SQ[c][r])):
                    st["commute_failures"] += 1
        if mul(mul(w(SQ[r][0]), w(SQ[r][1])), w(SQ[r][2])) != rows_want[r]:
            st["product_failures"] += 1
        if mul(mul(w(SQ[0][r]), w(SQ[1][r])), w(SQ[2][r])) != I4:
            st["product_failures"] += 1
    row_sign = [1, 1, -1]; col_sign = [1, 1, 1]
    def strategies(signs):
        out = []
        for bits in product((1, -1), repeat=6):
            out.append([[bits[2 * k], bits[2 * k + 1], signs[k] * bits[2 * k] * bits[2 * k + 1]] for k in range(3)])
        return out
    A, B = strategies(row_sign), strategies(col_sign)
    best = 0
    for a in A:
        for b in B:
            best = max(best, sum(1 for r in range(3) for c in range(3) if a[r][c] == b[c][r]))
    st["classical_max_wins"] = best
    psi = [1 if i // 4 == i % 4 else 0 for i in range(16)]
    norm = sum(x * x for x in psi)
    vals = []
    for r in range(3):
        for c in range(3):
            O = w(SQ[r][c]); M = kron(O, O)
            Mpsi = [sum(M[i][k] * psi[k] for k in range(16)) for i in range(16)]
            vals.append(sum(psi[i] * Mpsi[i] for i in range(16)) == norm)
    st["quantum_agree_all"] = int(all(vals))
    closers = [a + b for a in "IXZJ" for b in "IXZJ"
               if mul(mul(w("XZ"), w("ZX")), w(a + b)) in (I4, neg(I4))]
    st["row3_closers"] = closers
    Q = w("JJ")
    st["Q_orthogonal_to_local"] = int(all(tr(mul(Q, kron(ONE[a], ONE[b]))) == 0 for a in "IXZ" for b in "IXZ"))
    st["trQQ"] = tr(mul(Q, Q))
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "magic_square.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
