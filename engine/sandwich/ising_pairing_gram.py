"""Exact rational Temperley-Lieb pairing Gram matrices, d = 3/2 witness, and 8-endpoint Majorana separation.

Matches PairingGram.lean and PairingSelection.lean 1-for-1:
  1. Exact Q[delta]/(delta^2 - 2) arithmetic:
     - Noncrossing pairings of 2m endpoints for m = 1..5 (Catalan counts 1, 2, 5, 14, 42).
     - Exact loop-Gram matrices G_m(delta) at delta^2 = 2, verifying rank G_m = 2^(m-1)
       (1, 2, 4, 8, 16) and G_3(delta) f_3 = 0 for the 3-strand Jones-Wenzl projector f_3.
  2. Four-cell selection & d = 3/2 negative witness over exact Fraction:
     - G_2(3/2) > 0 (pivots [9/4, 5/4]), G_3(3/2) > 0 (pivots [27/8, 15/8, 15/8, 25/24, 3/8]).
     - G_4(3/2) not PSD: negative LDL^T pivot, and explicit integer vector
       v = [108, -72, -50, 60, -40, -72, 48, 60, -40, -90, 60, 60, -50, 15] gives
       v^T G_4(3/2) v = -2475/16 < 0.
     - Rival controls: d = 2 (G_4(2) > 0, rank 14) and d = 1 (rank 1).
  3. 8-endpoint Majorana pair-mean vs joint-record separation (29 + 35 = 64):
     - Exact Q[i] 8D even-parity Majorana representation: 1 identity + 28 pair parities +
       35 higher-even words = 64 linearly independent operators.
     - rho_+- = (I +- Q)/8 with Q = (i gamma_0 gamma_1)(i gamma_2 gamma_3) gives 0 expectation
       on all 28 pair parities while separated by +-1 on Q (null control Q = 0 gives 0).

Run:  python3 engine/sandwich/ising_pairing_gram.py
"""
from fractions import Fraction as F
import json


# ============================================================================
# Exact Q[delta]/(delta^2 - 2) arithmetic
# ============================================================================

class QD:
    """Element a + b*delta in Q[delta]/(delta^2 - 2), with a, b in Fraction."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = F(a)
        self.b = F(b)

    def __add__(self, o):
        return QD(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QD(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QD(-self.a, -self.b)

    def __mul__(self, o):
        return QD(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        denom = self.a * self.a - 2 * self.b * self.b
        if denom == 0:
            raise ZeroDivisionError("Zero in Q[delta]/(delta^2 - 2)")
        return QD(self.a / denom, -self.b / denom)

    def __truediv__(self, o):
        return self * o.inv()

    def __eq__(self, o):
        if isinstance(o, int):
            return self.a == o and self.b == 0
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __repr__(self):
        return f"({self.a}, {self.b})"


QD_ZERO = QD(0, 0)
QD_ONE = QD(1, 0)
QD_DELTA = QD(0, 1)


def qd_pow_delta(k):
    """delta^k in Q[delta]/(delta^2 - 2)."""
    half, rem = divmod(k, 2)
    p = F(1 << half)
    return QD(0, p) if rem else QD(p, 0)


def qd_rank(mat):
    """Exact Gaussian elimination rank over Q[delta]/(delta^2 - 2)."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    A = [row[:] for row in mat]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not A[i][c].is_zero():
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = A[r][c].inv()
        for j in range(c, n):
            A[r][j] = A[r][j] * inv_p
        for i in range(r + 1, m):
            factor = A[i][c]
            if not factor.is_zero():
                for j in range(c, n):
                    A[i][j] = A[i][j] - factor * A[r][j]
        r += 1
    return r


# ============================================================================
# Noncrossing pairings & loop counting (matching PairingGram.lean)
# ============================================================================

def nc_pairings(n):
    """Generate all noncrossing pairings of 0..n-1 in lexicographic partner-list order."""
    if n == 0:
        return [()]

    def gen(avail):
        if not avail:
            yield ()
            return
        a = avail[0]
        rest = avail[1:]
        for idx in range(0, len(rest), 2):
            b = rest[idx]
            inside = rest[:idx]
            outside = rest[idx + 1:]
            for p_in in gen(inside):
                for p_out in gen(outside):
                    yield ((a, b),) + p_in + p_out

    out = []
    for arcs in gen(tuple(range(n))):
        p = [0] * n
        for a, b in arcs:
            p[a] = b
            p[b] = a
        out.append(tuple(p))
    out.sort()
    return out


def loops(p, q):
    """Number of closed loops when gluing pairing p to mirror image of q (orbits of <p, q>)."""
    n = len(p)
    visited = [False] * n
    cnt = 0
    for i in range(n):
        if visited[i]:
            continue
        cnt += 1
        cur = i
        while not visited[cur]:
            visited[cur] = True
            nxt = q[cur]
            visited[nxt] = True
            cur = p[nxt]
    return cnt


def loop_table(ps):
    return [[loops(p, q) for q in ps] for p in ps]


# ============================================================================
# Exact Fraction LDL^T & rank
# ============================================================================

def ldlt_pivots(G):
    """Exact LDL^T pivots of a symmetric rational matrix G (raises if zero pivot encountered)."""
    n = len(G)
    L = [[F(0)] * n for _ in range(n)]
    D = [F(0)] * n
    for i in range(n):
        s = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        D[i] = s
        L[i][i] = F(1)
        if s == 0:
            continue
        for j in range(i + 1, n):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / s
    return D


def frac_rank(mat):
    m = len(mat)
    n = len(mat[0]) if m else 0
    A = [[F(x) for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = F(1) / A[r][c]
        for j in range(c, n):
            A[r][j] *= inv_p
        for i in range(r + 1, m):
            factor = A[i][c]
            if factor != 0:
                for j in range(c, n):
                    A[i][j] -= factor * A[r][j]
        r += 1
    return r


def quad_form(G, v):
    n = len(v)
    return sum(F(v[i]) * G[i][j] * F(v[j]) for i in range(n) for j in range(n))


# ============================================================================
# 8-endpoint Majorana even-parity space (Q[i] exact)
# ============================================================================

class QI:
    """Exact a + b*i in Q[i]."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = F(re)
        self.im = F(im)

    def __add__(self, o):
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return QI(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def is_zero(self):
        return self.re == 0 and self.im == 0


def mat_mul_qi(A, B):
    n = len(A)
    out = [[QI() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik.is_zero():
                continue
            for j in range(n):
                bkj = B[k][j]
                if not bkj.is_zero():
                    out[i][j] = out[i][j] + aik * bkj
    return out


def mat_trace_qi(A):
    t = QI()
    for i in range(len(A)):
        t = t + A[i][i]
    return t


def popcount(x):
    return bin(x).count("1")


def majorana_ops_even8():
    """Build gamma_0..gamma_7 on 4 qubits (16x16), then project onto 8D even-parity sector."""
    even_states = [s for s in range(16) if popcount(s) % 2 == 0]
    odd_states = [s for s in range(16) if popcount(s) % 2 == 1]
    assert len(even_states) == 8 and len(odd_states) == 8

    # Full 16x16 Jordan-Wigner gamma_0..gamma_7
    gammas16 = []
    for mode in range(8):
        k, typ = divmod(mode, 2)
        bit = 3 - k
        M = [[QI() for _ in range(16)] for _ in range(16)]
        for s in range(16):
            # Z on bits > bit (i.e. qubits 0..k-1)
            z_parity = 1
            for q in range(k):
                if (s >> (3 - q)) & 1:
                    z_parity *= -1
            s_new = s ^ (1 << bit)
            if typ == 0:  # X
                M[s_new][s] = QI(z_parity, 0)
            else:  # Y: |0> -> i|1>, |1> -> -i|0>
                b_val = (s >> bit) & 1
                im_sign = -1 if b_val else 1
                M[s_new][s] = QI(0, z_parity * im_sign)
        gammas16.append(M)

    # Verify Clifford relations on 16x16
    I16 = [[QI(1 if i == j else 0, 0) for j in range(16)] for i in range(16)]
    for a in range(8):
        g2 = mat_mul_qi(gammas16[a], gammas16[a])
        assert g2 == I16

    def restrict_even(M16):
        return [[M16[r][c] for c in even_states] for r in even_states]

    def even_word_op(mask):
        """i^(|mask|/2) * prod_{m in mask} gamma_m restricted to 8D even-parity space."""
        op = I16
        bits = [m for m in range(8) if (mask >> m) & 1]
        for m in bits:
            op = mat_mul_qi(op, gammas16[m])
        # Multiply by i^(len(bits)//2) so every operator is Hermitian (since gamma_a gamma_b is anti-Hermitian)
        k = len(bits) // 2
        phase = [QI(1, 0), QI(0, 1), QI(-1, 0), QI(0, -1)][k % 4]
        res = restrict_even(op)
        return [[res[r][c] * phase for c in range(8)] for r in range(8)]

    return even_word_op


def qi_rank(rows):
    """Exact Gaussian elimination rank over Q[i]."""
    m = len(rows)
    n = len(rows[0]) if m else 0
    A = [row[:] for row in rows]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not A[i][c].is_zero():
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        p = A[r][c]
        norm = p.re * p.re + p.im * p.im
        inv_p = QI(p.re / norm, -p.im / norm)
        for j in range(c, n):
            A[r][j] = A[r][j] * inv_p
        for i in range(r + 1, m):
            factor = A[i][c]
            if not factor.is_zero():
                for j in range(c, n):
                    A[i][j] = A[i][j] - factor * A[r][j]
        r += 1
    return r


def run():
    # 1. Exact Q[delta]/(delta^2 - 2) loop-Gram ranks for m = 1..5
    catalan_expected = {1: 1, 2: 2, 3: 5, 4: 14, 5: 42}
    rank_expected = {1: 1, 2: 2, 3: 4, 4: 8, 5: 16}
    gram_ising = {}
    tables = {}
    for m in range(1, 6):
        ps = nc_pairings(2 * m)
        assert len(ps) == catalan_expected[m]
        T = loop_table(ps)
        tables[m] = T
        Gm = [[qd_pow_delta(T[i][j]) for j in range(len(ps))] for i in range(len(ps))]
        rk = qd_rank(Gm)
        assert rk == rank_expected[m], f"m={m}: rank {rk} != {rank_expected[m]}"
        gram_ising[str(m)] = {"catalan": len(ps), "rank": rk}

    # Explicit 3-strand Jones-Wenzl projector f_3 in ker G_3(delta)
    # nc_pairings(6) = [(1,0,3,2,5,4), (1,0,5,4,3,2), (3,2,1,0,5,4), (5,2,1,4,3,0), (5,4,3,2,1,0)]
    f3 = [-QD_DELTA, QD_ONE, QD_ONE, -QD_DELTA, QD_ONE]
    G3_qd = [[qd_pow_delta(tables[3][i][j]) for j in range(5)] for i in range(5)]
    G3_f3 = [sum((G3_qd[i][j] * f3[j] for j in range(5)), QD_ZERO) for i in range(5)]
    assert all(x.is_zero() for x in G3_f3)

    # 2. Four-cell selection & d = 3/2 negative witness
    d_32 = F(3, 2)
    G2_32 = [[d_32 ** tables[2][i][j] for j in range(2)] for i in range(2)]
    G3_32 = [[d_32 ** tables[3][i][j] for j in range(5)] for i in range(5)]
    G4_32 = [[d_32 ** tables[4][i][j] for j in range(14)] for i in range(14)]

    piv2 = ldlt_pivots(G2_32)
    piv3 = ldlt_pivots(G3_32)
    piv4 = ldlt_pivots(G4_32)
    assert piv2 == [F(9, 4), F(5, 4)] and all(p > 0 for p in piv2)
    assert piv3 == [F(27, 8), F(15, 8), F(15, 8), F(25, 24), F(3, 8)] and all(p > 0 for p in piv3)
    assert any(p < 0 for p in piv4)

    v_neg = [108, -72, -50, 60, -40, -72, 48, 60, -40, -90, 60, 60, -50, 15]
    q_neg = quad_form(G4_32, v_neg)
    assert q_neg == F(-2475, 16)

    # Rival controls: d = 2 (G_4(2) > 0, full rank 14) and d = 1 (rank 1)
    G4_2 = [[F(2) ** tables[4][i][j] for j in range(14)] for i in range(14)]
    piv4_2 = ldlt_pivots(G4_2)
    assert all(p > 0 for p in piv4_2)
    rk4_2 = frac_rank(G4_2)
    assert rk4_2 == 14

    G4_1 = [[F(1) ** tables[4][i][j] for j in range(14)] for i in range(14)]
    rk4_1 = frac_rank(G4_1)
    assert rk4_1 == 1

    # 3. 8-endpoint Majorana pair-mean vs joint-record separation (29 + 35 = 64)
    even_word_op = majorana_ops_even8()
    id_mask = [0]
    pair_masks = [m for m in range(256) if popcount(m) == 2]
    assert len(pair_masks) == 28
    # Canonical 35 representatives of weight-4 masks modulo complement (m < (~m & 255))
    quartic_masks = [m for m in range(256) if popcount(m) == 4 and m < (m ^ 255)]
    assert len(quartic_masks) == 35
    assert 1 + len(pair_masks) + len(quartic_masks) == 64

    all_64_ops = [even_word_op(m) for m in id_mask + pair_masks + quartic_masks]
    flat_64 = [[op[r][c] for r in range(8) for c in range(8)] for op in all_64_ops]
    assert qi_rank(flat_64) == 64

    I8 = even_word_op(0)
    Q_op = even_word_op(0b00001111)  # (i gamma_0 gamma_1)(i gamma_2 gamma_3)
    rho_plus = [[(I8[r][c] + Q_op[r][c]) * QI(F(1, 8), 0) for c in range(8)] for r in range(8)]
    rho_minus = [[(I8[r][c] - Q_op[r][c]) * QI(F(1, 8), 0) for c in range(8)] for r in range(8)]
    rho_null = [[I8[r][c] * QI(F(1, 8), 0) for c in range(8)] for r in range(8)]

    assert mat_trace_qi(rho_plus) == QI(1, 0)
    assert mat_trace_qi(rho_minus) == QI(1, 0)
    pair_ops = [even_word_op(m) for m in pair_masks]
    assert all(mat_trace_qi(mat_mul_qi(rho_plus, P)) == QI(0, 0) for P in pair_ops)
    assert all(mat_trace_qi(mat_mul_qi(rho_minus, P)) == QI(0, 0) for P in pair_ops)

    exp_Q_plus = mat_trace_qi(mat_mul_qi(rho_plus, Q_op))
    exp_Q_minus = mat_trace_qi(mat_mul_qi(rho_minus, Q_op))
    exp_Q_null = mat_trace_qi(mat_mul_qi(rho_null, Q_op))
    assert exp_Q_plus == QI(1, 0) and exp_Q_minus == QI(-1, 0) and exp_Q_null == QI(0, 0)

    return {
        "gram_ising": gram_ising,
        "jw3_in_ker_G3": True,
        "three_halves_witness": {
            "d": "3/2",
            "G2_pivots": [str(p) for p in piv2],
            "G3_pivots": [str(p) for p in piv3],
            "G4_has_negative_pivot": True,
            "G4_min_pivot": str(min(piv4)),
            "witness_vector": v_neg,
            "witness_value": str(q_neg),
        },
        "rival_controls": {
            "d_2": {"rank": rk4_2, "positive_definite": True},
            "d_1": {"rank": rk4_1},
        },
        "majorana_even8": {
            "identity_ops": 1,
            "pair_parity_ops": len(pair_masks),
            "quartic_ops": len(quartic_masks),
            "total_basis_rank": 64,
            "pair_parities_vanish": True,
            "Q_expectation_plus": str(exp_Q_plus.re),
            "Q_expectation_minus": str(exp_Q_minus.re),
            "null_control_Q_zero_expectation": str(exp_Q_null.re),
        },
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=1))
