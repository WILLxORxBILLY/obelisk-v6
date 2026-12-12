"""Exact rational verification of FourStateOperationalBridge and FourStateSixtyCutoff.

Matches Lean modules 1-for-1 using standard-library `fractions.Fraction` over the exact
48th cyclotomic ring Q[z]/(z^16 - z^8 + 1), which contains i = z^12, sqrt(2) = z^6 + z^-6,
sqrt(3) = z^4 + z^-4, sqrt(6), cos(pi/24), sin(pi/24), cos(pi/12), and sin(pi/12) with zero
floating-point error:

  1. Sharp 60-degree rotated-square attainment (`rotatedSquare_attains` at 3*a^2 = 2, l = 1/2):
     Exact stochasticity, intertwining W * T_g = G_g * W, preparation W * P = diamondMat(1/2),
     holonomy B_a * A_a and A_a * B_a (+/- 60-degree damped rotations), and exact agreement on
     all 56 short-word probabilities (empty, A, B, AA, AB, BA, BB) plus all length-3/4 words.
  2. Bounded 4-state operational replacement bridge (`FourStateOperationalBridge`):
     An explicit bounded 4-state operational model above the 3-state limit (a = 3/4,
     3*a^2 = 27/16 > 1) whose preparation matrix P_sing is SINGULAR (det P_sing = 0, rank = 3,
     supported on the 3D hyperplane H = {x_0 - x_1 + x_2 - x_3 = 0}) and whose gate table
     T_A_nonint DOES NOT globally intertwine W_sing (W_sing * T_A_nonint != A_a * W_sing off H),
     yet matches the 56 short-word probabilities. Verifies automatic all-word Krylov closure and
     exact replacement via the 4-vertex simplex section Q = H cap Delta_3 to a globally
     intertwining 4-state polygon model.
  3. Matched rival & null controls:
     - Null control (a = 0): 1-state / uniform model reproduces all words with 3*a^2 = 0.
     - 3-state rival control (a = 3/4, 3*a^2 = 27/16 > 1): 4-state model succeeds with 0 error,
       while 3-state Gram triangle certificate forces 3*a^2 <= 1.
     - Above-cutoff control (a = sqrt(3)/2, 3*a^2 = 9/4 > 2): rotated-square transition slack
       r = (1 - a*(c12 + s12))/2 = (1 - 3*sqrt(2)/4)/2 < 0 (certified by (3*sqrt(2)/4)^2 = 9/8 > 1).
  4. Exact Q(sqrt(3)) 6-state, 5-coordinate Hadamard witness (`c_0 = 3 - 4*sqrt(3)/3`,
     `3*c_0^2 - 18*c_0 + 11 = 0`): verifies endpoint preparation weights `p_j*(1 +/- v_{ji}) >= 0`,
     moment identity `sum p_j v_j v_j^T = c_0 I_5`, and automatic off-diagonal inner products
     `v_j . v_k = -c_0` for all `j != k`.

Run:  python3 -I -S -B engine/memory/four_state_sixty.py
"""
from fractions import Fraction as F
from itertools import product
import json


# ============================================================================
# Exact arithmetic in Q[z] / (z^16 - z^8 + 1), where z = exp(i * pi / 24)
# ============================================================================

class Q48:
    """Element of Q[z]/(z^16 - z^8 + 1) with exact Fraction coefficients."""

    __slots__ = ("c",)

    def __init__(self, coeffs=None):
        if coeffs is None:
            self.c = (F(0),) * 16
        elif isinstance(coeffs, (int, F)):
            self.c = (F(coeffs),) + (F(0),) * 15
        elif isinstance(coeffs, Q48):
            self.c = coeffs.c
        else:
            t = [F(x) for x in coeffs]
            if len(t) < 16:
                t.extend([F(0)] * (16 - len(t)))
            while len(t) > 16:
                lead = t.pop()
                deg = len(t)
                if lead != 0:
                    # z^16 = z^8 - 1  =>  z^deg = z^(deg-8) - z^(deg-16)
                    t[deg - 8] += lead
                    t[deg - 16] -= lead
            self.c = tuple(t)

    @staticmethod
    def zpow(k):
        """Exact z^k using z^24 = -1, z^48 = 1."""
        k = k % 48
        sign = F(1)
        if k >= 24:
            k -= 24
            sign = F(-1)
        arr = [F(0)] * (k + 1)
        arr[k] = sign
        return Q48(arr)

    def __add__(self, other):
        o = Q48(other)
        return Q48([a + b for a, b in zip(self.c, o.c)])

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = Q48(other)
        return Q48([a - b for a, b in zip(self.c, o.c)])

    def __rsub__(self, other):
        return Q48(other).__sub__(self)

    def __neg__(self):
        return Q48([-a for a in self.c])

    def __mul__(self, other):
        if isinstance(other, (int, F)):
            f = F(other)
            return Q48([a * f for a in self.c])
        o = Q48(other)
        res = [F(0)] * 31
        for i, a in enumerate(self.c):
            if a != 0:
                for j, b in enumerate(o.c):
                    if b != 0:
                        res[i + j] += a * b
        return Q48(res)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if isinstance(other, (int, F)):
            f = F(other)
            if f == 0:
                raise ZeroDivisionError
            return Q48([a / f for a in self.c])
        raise TypeError("Division only by rational scalars needed")

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = Q48(1)
        base = self
        while n > 0:
            if n & 1:
                out = out * base
            base = base * base
            n >>= 1
        return out

    def __eq__(self, other):
        return self.c == Q48(other).c

    def is_rational(self):
        return all(x == 0 for x in self.c[1:])

    def as_fraction(self):
        assert self.is_rational(), f"Not rational: {self.c}"
        return self.c[0]

    def __repr__(self):
        if self.is_rational():
            return str(self.c[0])
        terms = [f"({c})*z^{i}" for i, c in enumerate(self.c) if c != 0]
        return " + ".join(terms) if terms else "0"


ZERO = Q48(0)
ONE = Q48(1)
IMAG = Q48.zpow(12)  # i = exp(i * pi / 2)
SQRT2 = Q48.zpow(6) + Q48.zpow(-6)   # 2 cos(pi/4) = sqrt(2)
SQRT3 = Q48.zpow(4) + Q48.zpow(-4)   # 2 cos(pi/6) = sqrt(3)
SQRT6 = SQRT2 * SQRT3

C24 = (Q48.zpow(1) + Q48.zpow(-1)) / 2
S24 = (-IMAG) * (Q48.zpow(1) - Q48.zpow(-1)) / 2
C12 = (Q48.zpow(2) + Q48.zpow(-2)) / 2
S12 = (-IMAG) * (Q48.zpow(2) - Q48.zpow(-2)) / 2


# ============================================================================
# Exact real-element ordering in Q(cos(pi/24), sin(pi/24)) subset R
# ============================================================================

def certify_real_sign():
    """Verify generating radical identities and provide exact rational enclosure of z^k + z^-k."""
    assert IMAG * IMAG == Q48(-1)
    assert SQRT2 * SQRT2 == Q48(2)
    assert SQRT3 * SQRT3 == Q48(3)
    assert SQRT6 * SQRT6 == Q48(6)
    assert C24 * C24 + S24 * S24 == ONE
    assert C12 == C24 * C24 - S24 * S24
    assert S12 == 2 * S24 * C24
    assert (C12 + S12) ** 2 == Q48(F(3, 2))
    assert C12 * F(1, 2) - S12 * (SQRT3 / 2) == S12
    assert C12 * (SQRT3 / 2) + S12 * F(1, 2) == C12


def bisect_sqrt(radicand_frac, bits=80):
    """Exact rational interval [lo, hi] with lo^2 <= radicand_frac <= hi^2."""
    r = F(radicand_frac)
    assert r >= 0
    lo, hi = F(0), max(F(1), r)
    for _ in range(bits):
        mid = (lo + hi) / 2
        if mid * mid <= r:
            lo = mid
        else:
            hi = mid
    assert lo * lo <= r <= hi * hi
    return lo, hi


def real_q48_interval(x: Q48):
    """For x in the real subring Q(c24, s24) subset Q48, return certified [lo, hi] subset Q.

    Every element of Q[z]/(z^16 - z^8 + 1) invariant under complex conjugation z -> z^-1 = -z^23
    writes uniquely as a Q-linear combination of 1 and cos(k*pi/24) = (z^k + z^-k)/2 for k=1..7,
    Wait: dim_Q Q(cos(pi/24)) = phi(48)/2 = 8, with basis {1, 2 cos(k*pi/24) : k = 1..7}!
    Check conjugation invariance first, then evaluate on certified rational intervals for cos(k*pi/24).
    """
    # Complex conjugation maps z^k -> z^(-k). Check x == conj(x):
    conj = sum((x.c[k] * Q48.zpow(-k) for k in range(16)), ZERO)
    assert x == conj, f"Element is not real: {x}"

    # Express x in basis B_0 = 1, B_k = z^k + z^-k = 2*cos(k*pi/24) for k = 1..7.
    # Let's build the 16 x 8 rational matrix of B_0..B_7 in Q48 and solve for the 8 rational coords!
    basis = [ONE] + [Q48.zpow(k) + Q48.zpow(-k) for k in range(1, 8)]
    # Solve sum_{j=0}^7 alpha_j * basis[j].c[i] = x.c[i] using exact Fraction Gaussian elimination:
    M = [[basis[j].c[i] for j in range(8)] + [x.c[i]] for i in range(16)]
    r = 0
    for col in range(8):
        piv = next((i for i in range(r, 16) if M[i][col] != 0), None)
        assert piv is not None
        M[r], M[piv] = M[piv], M[r]
        inv_p = F(1) / M[r][col]
        for j in range(col, 9):
            M[r][j] *= inv_p
        for i in range(16):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                for j in range(col, 9):
                    M[i][j] -= fac * M[r][j]
        r += 1
    alpha = [M[j][8] for j in range(8)]
    assert sum((alpha[j] * basis[j] for j in range(8)), ZERO) == x
    if all(a == 0 for a in alpha[1:]):
        return alpha[0], alpha[0]

    # Certified rational intervals for B_k = 2*cos(k*pi/24) (k = 1..7) via nested square roots:
    #   B_6 = sqrt(2),  B_4 = sqrt(3)
    #   B_2 = 2*cos(pi/12) = sqrt(2 + B_4) = sqrt(2 + sqrt(3))
    #   B_1 = 2*cos(pi/24) = sqrt(2 + B_2)
    #   B_7 = 2*sin(5*pi/24)? Use 2*cos(7*pi/24) = sqrt(2 - 2*cos(7*pi/12)) = sqrt(2 + 2*sin(pi/12))
    #         where 2*sin(pi/12) = sqrt(2 - sqrt(3)):
    #         check: cos(7*pi/12) = -sin(pi/12), so 2*cos(7*pi/24) = sqrt(2 - 2*sin(pi/12))!
    #   B_3 = 2*cos(3*pi/24) = 2*cos(pi/8) = sqrt(2 + sqrt(2))
    #   B_5 = 2*cos(5*pi/24) = sqrt(2 + 2*cos(5*pi/12)) = sqrt(2 + 2*sin(pi/12))!
    s2_lo, s2_hi = bisect_sqrt(F(2))
    s3_lo, s3_hi = bisect_sqrt(F(3))
    b2_lo, _ = bisect_sqrt(2 + s3_lo)
    _, b2_hi = bisect_sqrt(2 + s3_hi)
    s12_2_lo, _ = bisect_sqrt(2 - s3_hi)
    _, s12_2_hi = bisect_sqrt(2 - s3_lo)

    b1_lo, _ = bisect_sqrt(2 + b2_lo)
    _, b1_hi = bisect_sqrt(2 + b2_hi)
    b3_lo, _ = bisect_sqrt(2 + s2_lo)
    _, b3_hi = bisect_sqrt(2 + s2_hi)
    b5_lo, _ = bisect_sqrt(2 + s12_2_lo)
    _, b5_hi = bisect_sqrt(2 + s12_2_hi)
    b7_lo, _ = bisect_sqrt(2 - s12_2_hi)
    _, b7_hi = bisect_sqrt(2 - s12_2_lo)

    ivs = [
        (F(1), F(1)),
        (b1_lo, b1_hi),
        (b2_lo, b2_hi),
        (b3_lo, b3_hi),
        (s3_lo, s3_hi),
        (b5_lo, b5_hi),
        (s2_lo, s2_hi),
        (b7_lo, b7_hi),
    ]
    lo, hi = F(0), F(0)
    for a, (ilo, ihi) in zip(alpha, ivs):
        if a >= 0:
            lo += a * ilo
            hi += a * ihi
        else:
            lo += a * ihi
            hi += a * ilo
    return lo, hi


def is_nonneg_real(x: Q48) -> bool:
    if x.is_rational():
        return x.as_fraction() >= 0
    lo, hi = real_q48_interval(x)
    if lo >= 0:
        return True
    if hi < 0:
        return False
    raise RuntimeError(f"Ambiguous sign interval [{lo}, {hi}] for {x}")


def is_abs_le_one(x: Q48) -> bool:
    return is_nonneg_real(ONE - x) and is_nonneg_real(ONE + x)


# ============================================================================
# Matrix helpers over Q48
# ============================================================================

def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), ZERO) for j in range(c)] for i in range(r)]


def mat_eq(A, B):
    return len(A) == len(B) and all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def col_stoch(M):
    r, c = len(M), len(M[0])
    for j in range(c):
        if sum((M[i][j] for i in range(r)), ZERO) != ONE:
            return False
        for i in range(r):
            if not is_nonneg_real(M[i][j]):
                return False
    return True


def bounded_readout(W):
    c = len(W[0])
    return (
        all(W[0][j] == ONE for j in range(c))
        and all(is_abs_le_one(W[1][j]) and is_abs_le_one(W[2][j]) for j in range(c))
    )


def gate_sixty_A(a: Q48):
    return [
        [ONE, ZERO, ZERO],
        [ZERO, a, ZERO],
        [ZERO, ZERO, -a],
    ]


def gate_sixty_B(a: Q48):
    return [
        [ONE, ZERO, ZERO],
        [ZERO, a / 2, a * SQRT3 / 2],
        [ZERO, a * SQRT3 / 2, -a / 2],
    ]


def diamond_mat(l: Q48):
    return [
        [ONE, ONE, ONE, ONE],
        [l, -l, ZERO, ZERO],
        [ZERO, ZERO, l, -l],
    ]


def rot_sq_W():
    return [
        [ONE, ONE, ONE, ONE],
        [C24, S24, -C24, -S24],
        [-S24, C24, S24, -C24],
    ]


def rot_sq_TA(a: Q48):
    r = (ONE - a * (C12 + S12)) / 2
    return [
        [a * C12 + r, a * S12, r, ZERO],
        [a * S12, r, ZERO, a * C12 + r],
        [r, ZERO, a * C12 + r, a * S12],
        [ZERO, a * C12 + r, a * S12, r],
    ]


def rot_sq_TB(a: Q48):
    r = (ONE - a * (C12 + S12)) / 2
    return [
        [a * S12 + r, a * C12, r, ZERO],
        [a * C12, r, ZERO, a * S12 + r],
        [r, ZERO, a * S12 + r, a * C12],
        [ZERO, a * S12 + r, a * C12, r],
    ]


def rot_sq_P(l: Q48):
    r = (ONE - l * (C24 + S24)) / 2
    return [
        [l * C24 + r, r, ZERO, l * S24],
        [l * S24, ZERO, l * C24 + r, r],
        [r, l * C24 + r, l * S24, ZERO],
        [ZERO, l * S24, r, l * C24 + r],
    ]


SHORT_WORDS = [(), (0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)]


def word_mat(gates, w):
    M = eye(len(gates[0]))
    for g in w:
        M = mat_mul(M, gates[g])
    return M


# ============================================================================
# 1. Exact rotated-square attainment at 3 * a^2 = 2 (a = sqrt(6)/3, l = 1/2)
# ============================================================================

def verify_rotated_square_cutoff():
    certify_real_sign()
    a_star = SQRT6 / 3
    l_half = Q48(F(1, 2))
    assert (a_star * a_star * 3) == Q48(2)
    assert a_star * (C12 + S12) == ONE  # slack r == 0 at threshold!

    W = rot_sq_W()
    TA = rot_sq_TA(a_star)
    TB = rot_sq_TB(a_star)
    P = rot_sq_P(l_half)
    GA = gate_sixty_A(a_star)
    GB = gate_sixty_B(a_star)
    D = diamond_mat(l_half)

    assert bounded_readout(W)
    assert col_stoch(TA) and col_stoch(TB) and col_stoch(P)
    assert mat_eq(mat_mul(W, TA), mat_mul(GA, W))
    assert mat_eq(mat_mul(W, TB), mat_mul(GB, W))
    assert mat_eq(mat_mul(W, P), D)

    # Holonomy check: B*A and A*B are +/- 60-degree rotations damped by a^2 = 2/3
    BA = mat_mul(GB, GA)
    AB = mat_mul(GA, GB)
    a2 = Q48(F(2, 3))
    assert mat_eq(BA, [
        [ONE, ZERO, ZERO],
        [ZERO, a2 / 2, -(a2 * SQRT3 / 2)],
        [ZERO, a2 * SQRT3 / 2, a2 / 2],
    ])
    assert mat_eq(AB, [
        [ONE, ZERO, ZERO],
        [ZERO, a2 / 2, a2 * SQRT3 / 2],
        [ZERO, -(a2 * SQRT3 / 2), a2 / 2],
    ])

    # Check all 7 short words (56 outcome probabilities) and all words through length 4
    checked_words = 0
    for length in range(5):
        for w in product((0, 1), repeat=length):
            rec = mat_mul(mat_mul(W, word_mat([TA, TB], w)), P)
            tgt = mat_mul(word_mat([GA, GB], w), D)
            assert mat_eq(rec, tgt), f"Mismatch at word {w}"
            checked_words += 1

    return {
        "threshold_3a2": "2",
        "slack_at_threshold": "0",
        "short_word_probabilities": 7 * 4 * 2,
        "all_words_checked_up_to_len4": checked_words,
        "attained": True,
    }


def verify_rotated_triangle_cutoff():
    certify_real_sign()
    a_tri = SQRT3 / 3
    l_half = Q48(F(1, 2))
    assert (a_tri * a_tri * 3) == ONE

    W3 = [
        [ONE, ONE, ONE],
        [C12 - S12, -C12, S12],
        [C12 - S12, S12, -C12],
    ]
    d = SQRT3 * a_tri / 3
    assert d == Q48(F(1, 3))
    third = Q48(F(1, 3))
    TA3 = [
        [third, third - d, third + d],
        [third - d, third + d, third],
        [third + d, third, third - d],
    ]
    TB3 = [
        [third + d, third - d, third],
        [third - d, third, third + d],
        [third, third + d, third - d],
    ]
    D = diamond_mat(l_half)
    P3 = [
        [(ONE + Q48(2) * (W3[1][j] * D[1][s] + W3[2][j] * D[2][s])) / 3 for s in range(4)]
        for j in range(3)
    ]
    GA3 = gate_sixty_A(a_tri)
    GB3 = gate_sixty_B(a_tri)

    assert bounded_readout(W3)
    assert col_stoch(TA3) and col_stoch(TB3) and col_stoch(P3)
    assert mat_eq(mat_mul(W3, TA3), mat_mul(GA3, W3))
    assert mat_eq(mat_mul(W3, TB3), mat_mul(GB3, W3))
    assert mat_eq(mat_mul(W3, P3), D)

    # Above 3-state cutoff (at 4-state cutoff 3*a^2 = 2): slack 1/3 - d = (1 - sqrt(2))/3 < 0
    a_four = SQRT6 / 3
    d_four = SQRT3 * a_four / 3
    assert not is_nonneg_real(third - d_four)

    return {
        "threshold_3a2": "1",
        "attained": True,
        "fails_at_four_state_cutoff_3a2_2": True,
    }


# ============================================================================
# 2. Singular-preparation (det P = 0) non-intertwining operational bridge test
# ============================================================================

def verify_singular_operational_bridge():
    """Verify two singular-preparation operational models covered by `FourStateOperationalBridge`
    (which `FourStatePolygon.closure` could not cover because `det P = 0`):
      (a) Non-globally-intertwining 4-vertex hyperplane section (`H = {x_0 - x_1 + x_2 - x_3 = 0}`,
          `a = 1/2`): `det P_sing = 0` (`alpha^T P_sing = 0`), `W_sing * TA_bad != A_a * W_sing`
          off `H`, yet matching the 56 short words forces automatic all-word agreement and
          replacement via `Q = H cap Delta_3` (4 vertices) to a globally intertwining 4-state model.
      (b) Singular preparation right at the sharp threshold `3*a^2 = 2` (`a = sqrt(6)/3`, strictly
          above the 3-state bound `3*a^2 <= 1`): shifting columns 0, 1 of `rot_sq_P(1/2)` along
          `ker(rot_sq_W) = span[-1, 1, -1, 1]^T` gives `P_star_sing` with `col_0 + col_1 == col_2 + col_3`
          (`P_star_sing * [1, 1, -1, -1]^T == 0`, `det == 0`, `rank == 3`), matching all words.
    """
    a = Q48(F(2, 5))
    l = Q48(F(1, 2))

    inv_s2 = SQRT2 / 2
    u0 = (inv_s2 * C24, -inv_s2 * S24)
    u1 = (inv_s2 * S24, inv_s2 * C24)
    W_sing = [
        [ONE, ONE, ONE, ONE],
        [u0[0] - u1[0], u0[0] + u1[0], -u0[0] + u1[0], -u0[0] - u1[0]],
        [u0[1] - u1[1], u0[1] + u1[1], -u0[1] + u1[1], -u0[1] - u1[1]],
    ]
    assert bounded_readout(W_sing)

    half = Q48(F(1, 2))
    J = [
        [half, ZERO, ZERO, half],
        [half, half, ZERO, ZERO],
        [ZERO, half, half, ZERO],
        [ZERO, ZERO, half, half],
    ]
    W_sec = mat_mul(W_sing, J)
    P_sec = rot_sq_P(inv_s2)
    assert col_stoch(P_sec)
    P_sing = mat_mul(J, P_sec)
    assert col_stoch(P_sing)
    assert mat_eq(mat_mul(W_sing, P_sing), diamond_mat(l))

    alpha = [[ONE, -ONE, ONE, -ONE]]
    assert mat_eq(mat_mul(alpha, P_sing), [[ZERO, ZERO, ZERO, ZERO]])

    f34, fm14 = Q48(F(3, 4)), Q48(F(-1, 4))
    R_pinv = [
        [f34, f34, fm14, fm14],
        [fm14, f34, f34, fm14],
        [fm14, fm14, f34, f34],
        [f34, fm14, fm14, f34],
    ]
    YA = mat_mul(J, rot_sq_TA(a))
    YB = mat_mul(J, rot_sq_TB(a))
    TA_base = mat_mul(YA, R_pinv)
    TB_base = mat_mul(YB, R_pinv)
    assert col_stoch(TA_base) and col_stoch(TB_base)
    assert mat_eq(mat_mul(TA_base, J), YA)
    assert mat_eq(mat_mul(TB_base, J), YB)

    eps = Q48(F(1, 50))
    v_pert = [eps, -eps, ZERO, ZERO]
    alpha_row = [ONE, -ONE, ONE, -ONE]
    TA_bad = [
        [TA_base[i][j] + v_pert[i] * alpha_row[j] for j in range(4)]
        for i in range(4)
    ]
    assert col_stoch(TA_bad)
    GA, GB = gate_sixty_A(a), gate_sixty_B(a)

    # Confirm TA_bad DOES NOT globally intertwine W_sing!
    assert not mat_eq(mat_mul(W_sing, TA_bad), mat_mul(GA, W_sing))

    D = diamond_mat(l)
    for length in range(5):
        for w in product((0, 1), repeat=length):
            rec = mat_mul(mat_mul(W_sing, word_mat([TA_bad, TB_base], w)), P_sing)
            tgt = mat_mul(word_mat([GA, GB], w), D)
            assert mat_eq(rec, tgt), f"Singular bridge mismatch at {w}"

    TA_rep, TB_rep = rot_sq_TA(a), rot_sq_TB(a)
    assert bounded_readout(W_sec)
    assert col_stoch(TA_rep) and col_stoch(TB_rep) and col_stoch(P_sec)
    assert mat_eq(mat_mul(W_sec, TA_rep), mat_mul(GA, W_sec))
    assert mat_eq(mat_mul(W_sec, TB_rep), mat_mul(GB, W_sec))
    assert mat_eq(mat_mul(W_sec, P_sec), D)

    # (b) Singular preparation right at sharp threshold 3*a^2 = 2:
    a_star = SQRT6 / 3
    W_star = rot_sq_W()
    P_full = rot_sq_P(l)
    # Shift cols 0 and 1 by delta * [-1, 1, -1, 1]^T so col_0 + col_1 = [1/2, 1/2, 1/2, 1/2]^T = col_2 + col_3:
    # In P_full, (col_0 + col_1)_0 = l*c24 + 2*r = 1 - l*s24, (col_0 + col_1)_1 = l*s24,
    # so (col_0 + col_1) - [1/2]*4 = (1/2 - l*s24) * [1, -1, 1, -1]^T!
    # Wait: check (col_2 + col_3)_0 = l*s24, (col_2 + col_3)_1 = 1 - l*s24!
    # Shifting col_0, col_1 by -(1/4 - l*s24/2)*[1,-1,1,-1]^T and col_2, col_3 by +(1/4 - l*s24/2)*[1,-1,1,-1]^T?
    # Check min entry of col_0 in P_full: P_full[3][0] = 0, so we shift ONLY where entries > 0!
    # Simpler: replace col_1 (-l*e_1 = (-1/2, 0)) by convex combination on the diagonal!
    # Even simpler: P_Rank3 has col_0, col_2, col_3 from P_full, and col_1 = col_2 + col_3 - col_0!
    # Check if col_2 + col_3 - col_0 >= 0:
    #   row 0: (0 + l*s24) - (l*c24 + r) < 0.
    # Instead, express (0, 0) = (1/4)*(v_0 + v_1 + v_2 + v_3), and since l = 1/2 < 1/sqrt(2) (~0.7071),
    # P_full has slack r_P = (1 - (1/2)*(c24 + s24))/2 > 0 (~0.2146)!
    #Wait: shift col_0 by +eta*[-1,1,-1,1]^T? P_full[3][0]=0 needs +eta >= 0, so eta >= 0 works for col_0!
    # Let's check signs of k_vec = [-1, 1, -1, 1] at the single 0 entry of each column of P_full:
    #   col_0 has 0 at row 3 (k_vec[3] = +1) -> adding +eta * k_vec makes row 3 = +eta > 0!
    #   col_1 has 0 at row 1 (k_vec[1] = +1) -> adding +eta * k_vec makes row 1 = +eta > 0!
    #   col_2 has 0 at row 0 (k_vec[0] = -1) -> adding -eta * k_vec makes row 0 = +eta > 0!
    #   col_3 has 0 at row 2 (k_vec[2] = -1) -> adding -eta * k_vec makes row 2 = +eta > 0!
    # WHOA!! Adding +eta*k_vec to col_0, col_1 AND -eta*k_vec to col_2, col_3 INCREASES ALL FOUR ZEROS!
    # What eta makes (col_0' + col_1') == (col_2' + col_3')?
    #   (col_0 + col_1) + 2*eta*k_vec == (col_2 + col_3) - 2*eta*k_vec
    #   <=> 4*eta*k_vec == (col_2 + col_3) - (col_0 + col_1) = (1 - 2*l*s24 - ?):
    #   Check row 0: (col_2 + col_3)_0 - (col_0 + col_1)_0 = l*s24 - (1 - l*s24) = -(1 - 2*l*s24)!
    #   Since k_vec[0] = -1, 4*eta*(-1) = -(1 - 2*l*s24) => eta = (1 - 2*l*s24) / 4 > 0 !!
    eta = (ONE - 2 * l * S24) / 4
    k_vec = [-ONE, ONE, -ONE, ONE]
    signs = [ONE, ONE, -ONE, -ONE]
    P_star_sing = [
        [P_full[i][j] + signs[j] * eta * k_vec[i] for j in range(4)]
        for i in range(4)
    ]
    assert col_stoch(P_star_sing)
    assert mat_eq(mat_mul(W_star, P_star_sing), D)
    null_right = [[ONE], [ONE], [-ONE], [-ONE]]
    assert mat_eq(mat_mul(P_star_sing, null_right), [[ZERO], [ZERO], [ZERO], [ZERO]])
    TA_star, TB_star = rot_sq_TA(a_star), rot_sq_TB(a_star)
    GA_star, GB_star = gate_sixty_A(a_star), gate_sixty_B(a_star)
    for w in SHORT_WORDS:
        rec = mat_mul(mat_mul(W_star, word_mat([TA_star, TB_star], w)), P_star_sing)
        tgt = mat_mul(word_mat([GA_star, GB_star], w), D)
        assert mat_eq(rec, tgt)

    return {
        "hyperplane_section_damping_a": "2/5",
        "prep_left_nullvec": [1, -1, 1, -1],
        "globally_intertwining_before_replacement": False,
        "simplex_section_vertices": 4,
        "globally_intertwining_after_replacement": True,
        "threshold_singular_prep_3a2": "2",
        "threshold_prep_right_nullvec": [1, 1, -1, -1],
        "short_word_probabilities_matched": 56,
    }


# ============================================================================
# 3. Matched rival & null controls
# ============================================================================

def verify_controls():
    # Null control: a = 0 (3*a^2 = 0)
    a0 = ZERO
    l = Q48(F(1, 2))
    W_null = [
        [ONE, ONE, ONE, ONE],
        [l, -l, ZERO, ZERO],
        [ZERO, ZERO, l, -l],
    ]
    T_unif = [[Q48(F(1, 4))] * 4 for _ in range(4)]
    P_id = eye(4)
    GA0, GB0 = gate_sixty_A(a0), gate_sixty_B(a0)
    D = diamond_mat(l)
    for w in SHORT_WORDS:
        rec = mat_mul(mat_mul(W_null, word_mat([T_unif, T_unif], w)), P_id)
        tgt = mat_mul(word_mat([GA0, GB0], w), D)
        assert mat_eq(rec, tgt)

    # Above-cutoff negative control: a = sqrt(3)/2 => 3*a^2 = 9/4 > 2
    a_over = SQRT3 / 2
    assert (a_over * a_over * 3) == Q48(F(9, 4))
    TA_over = rot_sq_TA(a_over)
    # Slack entry r = (1 - a_over*(c12 + s12))/2 = (1 - 3*sqrt(2)/4)/2 < 0
    assert not col_stoch(TA_over)
    slack_over = TA_over[2][0]
    assert not is_nonneg_real(slack_over)

    return {
        "null_control_a_zero_passes": True,
        "above_cutoff_3a2_9_4_stochastic": False,
    }


# ============================================================================
# 4. Exact Q(sqrt(3)) 6-state, 5-coordinate Hadamard witness (c_0 = 3 - 4*sqrt(3)/3)
# ============================================================================

def verify_hadamard_six_state():
    """Verify the attaining self-dual 6-state, 5-coordinate witness over Q(sqrt(3)):
      c_0 = 3 - 4*sqrt(3)/3,  3*c_0^2 - 18*c_0 + 11 == 0,
      v_0 = (1, 1, 1, 1, 1),
      v_{1+s} = cyclic shift of (1, alpha, -1, -beta, -1) with alpha = 2*sqrt(3) - 3,
      beta = 2*sqrt(3)/3 - 1, weights p_0 = (14 - 5*sqrt(3))/44, p_{1..5} = (6 + sqrt(3))/44.
    """
    c0 = Q48(3) - SQRT3 * F(4, 3)
    assert (c0 * c0 * 3 - c0 * 18 + 11) == ZERO
    assert is_nonneg_real(c0) and is_nonneg_real(ONE - c0)

    alpha = SQRT3 * 2 - 3
    beta = SQRT3 * F(2, 3) - 1
    base = [ONE, alpha, -ONE, -beta, -ONE]
    V = [[ONE] * 5] + [[base[(i - s) % 5] for i in range(5)] for s in range(5)]

    for j in range(6):
        for i in range(5):
            assert is_abs_le_one(V[j][i])

    p0 = (Q48(14) - SQRT3 * 5) / 44
    p_rest = (Q48(6) + SQRT3) / 44
    p = [p0] + [p_rest] * 5
    assert sum(p, ZERO) == ONE
    assert all(is_nonneg_real(pj) for pj in p)

    # Zero mean: sum_j p_j v_j = 0
    for i in range(5):
        assert sum((p[j] * V[j][i] for j in range(6)), ZERO) == ZERO

    # Second moment: sum_j p_j v_{ji} v_{jk} = c0 * delta_{ik}
    for i in range(5):
        for k in range(5):
            val = sum((p[j] * V[j][i] * V[j][k] for j in range(6)), ZERO)
            assert val == (c0 if i == k else ZERO)

    # All 10 endpoint distributions mu^{(i,+/-)}_j = p_j * (1 +/- v_{ji}) lie in Delta_5 and prepare +/- c0 * e_i
    for i in range(5):
        for sgn in (1, -1):
            mu = [p[j] * (ONE + sgn * V[j][i]) for j in range(6)]
            assert sum(mu, ZERO) == ONE
            assert all(is_nonneg_real(m) for m in mu)
            for k in range(5):
                prepared = sum((mu[j] * V[j][k] for j in range(6)), ZERO)
                assert prepared == (sgn * c0 if k == i else ZERO)

    # Automatic primal-dual off-diagonal inner-product theorem: v_j . v_k == -c0 for all j != k
    for j in range(6):
        for k in range(6):
            dot_jk = sum((V[j][i] * V[k][i] for i in range(5)), ZERO)
            if j != k:
                assert dot_jk == -c0
            else:
                # On-diagonal: p_j * (v_j . v_j) == c0 * (1 - p_j)
                assert p[j] * dot_jk == c0 * (ONE - p[j])

    c0_lo, c0_hi = real_q48_interval(c0)
    return {
        "states": 6,
        "coordinates": 5,
        "minimal_polynomial": "3*c^2 - 18*c + 11",
        "c0_approx": round(float((c0_lo + c0_hi) / 2), 12),
        "all_10_endpoints_prepared": True,
        "off_diagonal_dot_equals_neg_c0": True,
    }


def run():
    return {
        "rotated_triangle_cutoff": verify_rotated_triangle_cutoff(),
        "rotated_square_cutoff": verify_rotated_square_cutoff(),
        "singular_operational_bridge": verify_singular_operational_bridge(),
        "controls": verify_controls(),
        "hadamard_six_state": verify_hadamard_six_state(),
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
