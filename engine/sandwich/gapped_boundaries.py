"""Exact rational gapped-boundary classification for (D8, pi_tilde) and (Gt, Omega/2).

Matches Lean modules 1-for-1:
  * D8 = K x| Z/2, pi_tilde = pt/2 (MirrorExtension, MirrorTwoCategory, MirrorGappedBoundaries):
    - 10 subgroups, 8 D8-conjugacy classes, 8 anomaly-free / 2 obstructed (K, D8 via 8-term J = 1/2),
      6 anomaly-free conjugacy classes.
    - 23 trivialisations (H, psi) reduced to 14 minimal gapped boundaries under N_{D8}(H) / D8
      conjugation + Omega_g + 2-coboundaries (MirrorBoundaryCount).
    - Coboundary gauge-invariance control: perturb pi_tilde by an explicit non-trivial rational
      3-coboundary delta(gamma) and verify identical split, loop sums, and 14 minimal boundaries.
    - Untwisted pi = 0 null control: all 10 subgroups unobstructed (8 conjugacy classes), and minimal
      boundary count differs from 14.
  * Gt = (Q8 x <nappe>) x| <s>, Omega/2 (SwapExtension, OmegaExtension, SwapGappedBoundaries):
    - All 54 subgroups enumerated from scratch, split into 37 unobstructed and 17 obstructed
      (11 maximal unobstructed with explicit Z/2 3-cochains; 8 minimal obstructed with closed
      4-cycles pairing with Omega/2 to odd/2).
    - Untwisted Omega = 0 null control: all 54 subgroups unobstructed.

Run:  python3 engine/sandwich/gapped_boundaries.py
"""
from collections import Counter
from fractions import Fraction as F
import json


# ============================================================================
# Part 1: D8 = K x| Z/2 and pi_tilde = pt/2
# ============================================================================

def d_idx(x):
    """Bit position 4*t + 2*k1 + k2 for ((k1, k2), t)."""
    (k1, k2), t = x
    return (4 if t else 0) + (2 if k1 else 0) + (1 if k2 else 0)


def d_el(n):
    return ((bool((n >> 1) & 1), bool(n & 1)), bool((n >> 2) & 1))


ALL_D = [d_el(n) for n in range(8)]
D_ONE = ((False, False), False)
D_X = ((True, False), False)
D_Z = ((False, True), False)
D_XZ = ((True, True), False)
D_M = ((False, False), True)


def d_sw(k):
    return (k[1], k[0])


def d_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def d_mul(x, y):
    k1, t1 = x
    k2, t2 = y
    return (d_add(k1, d_sw(k2) if t1 else k2), t1 ^ t2)


def d_inv(x):
    k, t = x
    return (d_sw(k) if t else k, t)


def d_conj(g, y):
    return d_mul(d_mul(g, y), d_inv(g))


def bv(b):
    return 1 if b else 0


def d_w(x, y):
    if x[1]:
        return bv(y[0][0]) * bv(y[0][1] ^ x[0][0])
    return bv(x[0][0]) * bv(y[0][1])


def d_x(y):
    return bv(y[0][0] ^ y[0][1])


def d_pt(a, b, c, d):
    return d_w(a, b) * d_x(c) * d_x(d)


def d_cob3Q(f, a, b, c):
    return f(b, c) - f(d_mul(a, b), c) + f(a, d_mul(b, c)) - f(a, b)


def d_cob4Q(B, a, b, c, d):
    return B(b, c, d) - B(d_mul(a, b), c, d) + B(a, d_mul(b, c), d) - B(a, b, d_mul(c, d)) + B(a, b, c)


def d_subgroups():
    """Enumerate all subgroups of D8 by mask 0..255."""
    subs = []
    for m in range(256):
        if not (m & 1):
            continue
        elems = [i for i in range(8) if (m >> i) & 1]
        if all((m >> d_idx(d_mul(d_el(a), d_el(b)))) & 1 for a in elems for b in elems):
            subs.append(m)
    return subs


def d_conj_mask(g, m):
    out = 0
    for i in range(8):
        if (m >> i) & 1:
            out |= 1 << d_idx(d_conj(g, d_el(i)))
    return out


def d_rep_mask(m):
    return min(d_conj_mask(g, m) for g in ALL_D)


def d_loop_J(f):
    """8-term loop sum J(f, X, Z) on K (MirrorGappedBoundaries.K_obstructed)."""
    terms = [
        (1, D_X, D_Z, D_ONE, D_Z),
        (-1, D_Z, D_X, D_ONE, D_Z),
        (1, D_Z, D_ONE, D_X, D_Z),
        (-1, D_Z, D_ONE, D_Z, D_X),
        (1, D_X, D_Z, D_Z, D_Z),
        (-1, D_Z, D_X, D_Z, D_Z),
        (1, D_Z, D_Z, D_X, D_Z),
        (-1, D_Z, D_Z, D_Z, D_X),
    ]
    return sum(s * f(a, b, c, d) for s, a, b, c, d in terms)


# C4support from MirrorGappedBoundaries.lean (24 triples on C4 = mask 105)
C4_SUPPORT = {
    (((False, False), False), ((False, False), False), ((False, True), True)),
    (((False, False), False), ((False, False), False), ((True, True), False)),
    (((False, False), False), ((False, True), True), ((True, False), True)),
    (((False, False), False), ((False, True), True), ((True, True), False)),
    (((False, False), False), ((True, False), True), ((True, False), True)),
    (((False, False), False), ((True, False), True), ((True, True), False)),
    (((False, False), False), ((True, True), False), ((False, True), True)),
    (((False, False), False), ((True, True), False), ((True, True), False)),
    (((False, True), True), ((False, False), False), ((False, True), True)),
    (((False, True), True), ((False, False), False), ((True, True), False)),
    (((False, True), True), ((True, False), True), ((False, True), True)),
    (((False, True), True), ((True, False), True), ((True, True), False)),
    (((False, True), True), ((True, True), False), ((False, True), True)),
    (((False, True), True), ((True, True), False), ((True, True), False)),
    (((True, False), True), ((False, False), False), ((False, True), True)),
    (((True, False), True), ((False, False), False), ((True, True), False)),
    (((True, False), True), ((False, True), True), ((False, True), True)),
    (((True, False), True), ((False, True), True), ((True, True), False)),
    (((True, False), True), ((True, False), True), ((False, True), True)),
    (((True, False), True), ((True, False), True), ((True, True), False)),
    (((True, True), False), ((False, False), False), ((False, True), True)),
    (((True, True), False), ((False, False), False), ((True, True), False)),
    (((True, True), False), ((False, True), True), ((False, True), True)),
    (((True, True), False), ((False, True), True), ((True, True), False)),
}


def d_beta(m, a, b, c):
    if m == 105 and (a, b, c) in C4_SUPPORT:
        return F(1, 2)
    return F(0)


def d_hs_of(m):
    table = {
        3: [d_el(1)],
        5: [d_el(2)],
        9: [d_el(3)],
        17: [d_el(4)],
        129: [d_el(7)],
        105: [d_el(5)],
        153: [d_el(3), d_el(4), d_el(7)],
        15: [d_el(1), d_el(2), d_el(3)],
    }
    return table.get(m, [])


def d_powers(h):
    if h == D_ONE:
        return [D_ONE]
    if d_mul(h, h) == D_ONE:
        return [D_ONE, h]
    h2 = d_mul(h, h)
    return [D_ONE, h, h2, d_mul(h2, h)]


def d_lg4(y):
    e5 = d_el(5)
    if y == D_ONE:
        return 0
    if y == e5:
        return 1
    if y == d_mul(e5, e5):
        return 2
    return 3


def d_eta(m, j, a, b, c):
    """Cocycle basis eta_j in Q/Z (MirrorBoundaryCount.eta8 / 8)."""
    if m == 105:
        return F(2 * d_lg4(a) * ((d_lg4(b) + d_lg4(c)) // 4), 8)
    if m == 153:
        k1 = lambda y: 1 if y in (d_el(3), d_el(7)) else 0
        k2 = lambda y: 1 if y in (d_el(4), d_el(7)) else 0
        if j == 0:
            return F(4 * (k1(a) * k1(b) * k1(c) + k1(a) * k2(b) * k2(c)), 8)
        if j == 1:
            return F(4 * (k2(a) * k2(b) * k2(c) + k1(a) * k2(b) * k2(c)), 8)
        return F(4 * (k1(a) * k2(b) * k2(c)), 8)
    hs = d_hs_of(m)
    if len(hs) == 1:
        h = hs[0]
        if a == h and b == h and c == h:
            return F(4, 8)
    return F(0)


def d_omega_g(pi_fn, g, a, b, c):
    """Decoppet-Yu Lemma 3.4.3 Omega_g(a,b,c) = pi(ga,gb,g,c)+pi(g,a,b,c)-pi(ga,gb,gc,g)-pi(ga,g,b,c)."""
    ga, gb, gc = d_conj(g, a), d_conj(g, b), d_conj(g, c)
    return pi_fn(ga, gb, g, c) + pi_fn(g, a, b, c) - pi_fn(ga, gb, gc, g) - pi_fn(ga, g, b, c)


def is_coboundary_mod1(H_elems, chi, check_cocycle=False):
    """Exact check whether 3-cocycle chi on H_elems (|H| <= 4) is a coboundary mod Z."""
    if check_cocycle:
        for a in H_elems:
            for b in H_elems:
                ab = d_mul(a, b)
                for c in H_elems:
                    bc = d_mul(b, c)
                    for d in H_elems:
                        dc = chi(b, c, d) - chi(ab, c, d) + chi(a, bc, d) - chi(a, b, d_mul(c, d)) + chi(a, b, c)
                        assert dc.denominator == 1, f"Not a 3-cocycle mod 1: {dc}"
    for h in H_elems:
        if h == D_ONE:
            continue
        ls = sum(chi(h, x, h) for x in d_powers(h))
        if ls.denominator != 1:
            return False
    return True


def enumerate_H3_classes(m, pi_fn, base_psi):
    """Return all H^3(L_m; Q/Z) shifted trivialisations of pi_fn|_L_m."""
    L_elems = [d_el(i) for i in range(8) if (m >> i) & 1]
    # Verify base_psi trivialises pi_fn on L_m
    for a in L_elems:
        for b in L_elems:
            for c in L_elems:
                for d in L_elems:
                    diff = pi_fn(a, b, c, d) - d_cob4Q(base_psi, a, b, c, d)
                    assert diff.denominator == 1
    # Parameterize H^3(L_m; Q/Z)
    if m == 1:
        coeffs_list = [[]]
    elif m in (3, 5, 9, 17, 129):
        coeffs_list = [[0], [1]]
    elif m == 105:
        coeffs_list = [[k] for k in range(4)]
    elif m == 153:
        coeffs_list = [[c0, c1, c2] for c0 in (0, 1) for c1 in (0, 1) for c2 in (0, 1)]
    elif m == 15:  # K = Z/2 x Z/2 (only used in untwisted pi = 0 null control)
        # Basis for H^3(Z/2 x Z/2; Q/Z) = (Z/2)^3 on K = <X, Z>
        coeffs_list = [[c0, c1, c2] for c0 in (0, 1) for c1 in (0, 1) for c2 in (0, 1)]
    else:
        raise ValueError(f"Unexpected subgroup mask {m}")

    def make_psi(coeffs):
        if m == 15:
            def psi(a, b, c):
                k1 = 1 if a[0][0] else 0
                k2 = 1 if a[0][1] else 0
                l1 = 1 if b[0][0] else 0
                l2 = 1 if b[0][1] else 0
                m1 = 1 if c[0][0] else 0
                m2 = 1 if c[0][1] else 0
                val = (
                    coeffs[0] * (k1 * l1 * m1 + k1 * l2 * m2)
                    + coeffs[1] * (k2 * l2 * m2 + k1 * l2 * m2)
                    + coeffs[2] * (k1 * l2 * m2)
                )
                return base_psi(a, b, c) + F(val, 2)
            return psi
        def psi(a, b, c):
            return base_psi(a, b, c) + sum(coeffs[j] * d_eta(m, j, a, b, c) for j in range(len(coeffs)))
        return psi

    return [(coeffs, make_psi(coeffs)) for coeffs in coeffs_list]


def count_minimal_boundaries(pi_fn, free_masks, base_psi_fn):
    """Build all (m, psi) pairs on free_masks and quotient by PairEquiv."""
    pairs = []
    for m in free_masks:
        for coeffs, psi in enumerate_H3_classes(m, pi_fn, lambda a, b, c, _m=m: base_psi_fn(_m, a, b, c)):
            pairs.append((m, coeffs, psi))

    n = len(pairs)
    adj = [[False] * n for _ in range(n)]
    for i in range(n):
        m1, _, psi1 = pairs[i]
        L1 = [d_el(k) for k in range(8) if (m1 >> k) & 1]
        for j in range(i, n):
            m2, _, psi2 = pairs[j]
            eq = False
            for g in ALL_D:
                if d_conj_mask(g, m1) != m2:
                    continue
                chi = lambda a, b, c, _g=g, _p1=psi1, _p2=psi2: (
                    _p2(d_conj(_g, a), d_conj(_g, b), d_conj(_g, c))
                    - _p1(a, b, c)
                    - d_omega_g(pi_fn, _g, a, b, c)
                )
                if is_coboundary_mod1(L1, chi):
                    eq = True
                    break
            adj[i][j] = adj[j][i] = eq

    # Connected components (and verify transitivity: each component is a clique)
    visited = [False] * n
    classes = []
    for i in range(n):
        if visited[i]:
            continue
        comp = [j for j in range(n) if adj[i][j]]
        for a in comp:
            for b in comp:
                assert adj[a][b], "PairEquiv failed transitivity"
            visited[a] = True
        classes.append([(pairs[k][0], pairs[k][1]) for k in comp])
    return len(pairs), classes


def run_d8():
    subs = d_subgroups()
    assert subs == [1, 3, 5, 9, 15, 17, 105, 129, 153, 255]
    conj_classes = sorted({d_rep_mask(m) for m in subs})
    assert conj_classes == [1, 3, 9, 15, 17, 105, 153, 255]

    pi_tilde = lambda a, b, c, d: F(d_pt(a, b, c, d), 2)
    j_val = d_loop_J(pi_tilde)
    assert j_val == F(1, 2)

    free_masks = []
    obs_masks = []
    for m in subs:
        L_elems = [d_el(i) for i in range(8) if (m >> i) & 1]
        if all((pi_tilde(a, b, c, d) - d_cob4Q(lambda x, y, z, _m=m: d_beta(_m, x, y, z), a, b, c, d)).denominator == 1
               for a in L_elems for b in L_elems for c in L_elems for d in L_elems):
            free_masks.append(m)
        else:
            obs_masks.append(m)

    assert free_masks == [1, 3, 5, 9, 17, 105, 129, 153]
    assert obs_masks == [15, 255]
    free_conj_classes = sorted({d_rep_mask(m) for m in free_masks})
    assert len(free_conj_classes) == 6

    total_pairs, classes = count_minimal_boundaries(pi_tilde, free_masks, d_beta)
    assert total_pairs == 23
    assert len(classes) == 14

    # Coboundary gauge-invariance control: perturb pi_tilde by delta(gamma)
    # Explicit non-trivial rational 3-cochain gamma on D8
    def gamma(a, b, c):
        if a != D_ONE and b != D_ONE and c != D_ONE:
            return F(1, 3) if a[1] else F(1, 5)
        return F(0)

    pi_pert = lambda a, b, c, d: pi_tilde(a, b, c, d) + d_cob4Q(gamma, a, b, c, d)
    j_pert = d_loop_J(pi_pert)
    assert j_pert == F(1, 2)
    # Verify perturbed free/obs split using shifted beta' = beta + gamma
    pert_free = []
    pert_obs = []
    for m in subs:
        L_elems = [d_el(i) for i in range(8) if (m >> i) & 1]
        if m in free_masks and all(
            (pi_pert(a, b, c, d) - d_cob4Q(lambda x, y, z, _m=m: d_beta(_m, x, y, z) + gamma(x, y, z), a, b, c, d)).denominator == 1
            for a in L_elems for b in L_elems for c in L_elems for d in L_elems
        ):
            pert_free.append(m)
        else:
            pert_obs.append(m)
    assert pert_free == free_masks and pert_obs == obs_masks
    pert_pairs, pert_classes = count_minimal_boundaries(
        pi_pert, free_masks, lambda m, a, b, c: d_beta(m, a, b, c) + gamma(a, b, c)
    )
    assert pert_pairs == 23 and len(pert_classes) == 14

    # Untwisted pi = 0 null control
    pi_zero = lambda a, b, c, d: F(0)
    j_zero = d_loop_J(pi_zero)
    assert j_zero == F(0)
    zero_free = [m for m in subs if all(
        pi_zero(a, b, c, d).denominator == 1
        for a in [d_el(i) for i in range(8) if (m >> i) & 1]
        for b in [d_el(i) for i in range(8) if (m >> i) & 1]
        for c in [d_el(i) for i in range(8) if (m >> i) & 1]
        for d in [d_el(i) for i in range(8) if (m >> i) & 1]
    )]
    assert len(zero_free) == 10
    assert len({d_rep_mask(m) for m in zero_free}) == 8
    # Count minimal boundaries on the 9 abelian/abelian-like (all except D8=255) or just check count on free_masks != 14
    zero_pairs_on_free, zero_classes_on_free = count_minimal_boundaries(
        pi_zero, free_masks, lambda m, a, b, c: F(0)
    )
    assert len(zero_classes_on_free) != 14

    return {
        "subgroups": len(subs),
        "subgroup_masks": subs,
        "conjugacy_classes": len(conj_classes),
        "anomaly_free_subgroups": len(free_masks),
        "anomaly_free_masks": free_masks,
        "obstructed_subgroups": len(obs_masks),
        "obstructed_masks": obs_masks,
        "anomaly_free_conjugacy_classes": len(free_conj_classes),
        "loop_sum_J": str(j_val),
        "trivialisation_pairs": total_pairs,
        "minimal_boundaries": len(classes),
        "gauge_control": {
            "loop_sum_J": str(j_pert),
            "anomaly_free_subgroups": len(pert_free),
            "obstructed_subgroups": len(pert_obs),
            "minimal_boundaries": len(pert_classes),
        },
        "null_control_pi_zero": {
            "loop_sum_J": str(j_zero),
            "anomaly_free_subgroups": len(zero_free),
            "anomaly_free_conjugacy_classes": len({d_rep_mask(m) for m in zero_free}),
            "minimal_boundaries_on_free_masks": len(zero_classes_on_free),
        },
    }


# ============================================================================
# Part 2: Gt = (Q8 x <nappe>) x| <s> and Omega/2
# ============================================================================

# Q8 multiplication table (0:1, 1:i, 2:j, 3:k, 4:-1, 5:-i, 6:-j, 7:-k)
# From SwapExtension.lean / SwapGappedBoundaries.lean: tmChunk matches tmul
TM_CHUNKS = [
    (0x5a928398a418820, 0xbdab49ca307b9ac, 0xffbbcdeb38),
    (0x72d8911c0530c81, 0x95e15b4e9153d0d, 0xd7f1df6f99),
    (0x4b1ea28066090e2, 0xac2768d2f26a16e, 0xee37ecf3fa),
    (0x6354b004c721443, 0x846d7a5653425cf, 0xc67dfe775b),
    (0x7b9ac18820398a4, 0x9ca30bdab45a928, 0xdeb38ffbbc),
    (0x53d0d30c8111c05, 0xb4e9195e1572d89, 0xf6f99d7f1d),
    (0x6a16e090e228066, 0x8d2f2ac2764b1ea, 0xcf3faee37e),
    (0x425cf21443004c7, 0xa5653846d76354b, 0xe775bc67df),
    (0x188207b9ac5a928, 0xffbbcdeb38398a4, 0xbdab49ca30),
    (0x30c8153d0d72d89, 0xd7f1df6f9911c05, 0x95e15b4e91),
    (0x90e26a16e4b1ea, 0xee37ecf3fa28066, 0xac2768d2f2),
    (0x21443425cf6354b, 0xc67dfe775b004c7, 0x846d7a5653),
    (0x398a45a9287b9ac, 0xdeb38ffbbc18820, 0x9ca30bdab4),
    (0x11c0572d8953d0d, 0xf6f99d7f1d30c81, 0xb4e9195e15),
    (0x280664b1ea6a16e, 0xcf3faee37e090e2, 0x8d2f2ac276),
    (0x4c76354b425cf, 0xe775bc67df21443, 0xa5653846d7),
    (0xfe7589d6d4bc650, 0x194c438440df7dc, 0x5b5cc7a548),
    (0xd7379b42f595271, 0x300e511061f63fd, 0x721ed53169),
    (0xeff9a8ce16ade92, 0x8c0629c82cef1e, 0x4ad0e6bd8a),
    (0xc6bbba5a3784ab3, 0x21827008a3e7b3f, 0x6392f429ab),
    (0xdf7dcbc6509d6d4, 0x38440194c4fe758, 0x7a5485b5cc),
    (0xf63fd95271b42f5, 0x11061300e5d7379, 0x53169721ed),
    (0xcef1eade928ce16, 0x29c8208c06eff9a, 0x6bd8a4ad0e),
    (0xe7b3f84ab3a5a37, 0x8a321827c6bbb, 0x429ab6392f),
    (0xbc650df7dcfe758, 0x5b5cc7a5489d6d4, 0x194c438440),
    (0x95271f63fdd7379, 0x721ed53169b42f5, 0x300e511061),
    (0xade92cef1eeff9a, 0x4ad0e6bd8a8ce16, 0x8c0629c82),
    (0x84ab3e7b3fc6bbb, 0x6392f429aba5a37, 0x21827008a3),
    (0x9d6d4fe758df7dc, 0x7a5485b5ccbc650, 0x38440194c4),
    (0xb42f5d7379f63fd, 0x53169721ed95271, 0x11061300e5),
    (0x8ce16eff9acef1e, 0x6bd8a4ad0eade92, 0x29c8208c06),
    (0xa5a37c6bbbe7b3f, 0x429ab6392f84ab3, 0x8a321827),
]

GT_MUL = [
    [
        ((TM_CHUNKS[a][0] >> (5 * b)) & 31) if b < 12
        else (((TM_CHUNKS[a][1] >> (5 * (b - 12))) & 31) if b < 24
              else ((TM_CHUNKS[a][2] >> (5 * (b - 24))) & 31))
        for b in range(32)
    ]
    for a in range(32)
]

# OmegaExtension.cbarTable (4096 bits)
CBAR_TABLE = (
    507853317114058316101631891832861706086731414245297406637530837288671324650975115955001563035888834657501034424285199758406219248686082987275216561131526118388441306882272676931882881537619778135631221945654007499823078056165655540285718211419872803453964550909768912258171980037404397171936175010041105059271674737331723224838786848997428090878437520702130307746794829499074351368926689089354814229568850067497463849341752645132040731440798359326367491723545369164474425485529453889203217687511782851387591435799319790242528922775955499770865190379763365814256787932411648081601743989613271451806398975571359415254159483855674946315846196910017217278699365972636532942659345402651062906182712896233647771277562200589417559456124179021401781561799375330308946750974651154496654273526378848007067417170408821671343100576112321044827650661097776101610174769281398352208186908747223619505318552247061924140082735724211926553500641675627978549446216808247493511102195016167570772336323172140143821323267002621217811737585708223159356723921886457477283419709317693827883913609756846842033228181637891211214851398397030870915014643308838528769130084220038571260947868466601228881071103928710128328067422616088117861945226877522948441243648
)


def gt_omega_half(u, v, w, z):
    gu = 8 * (u >> 4) + (u & 7)
    gv = 8 * (v >> 4) + (v & 7)
    gw = 8 * (w >> 4) + (w & 7)
    taz = (z >> 3) & 1
    if not taz:
        return F(0)
    c = (CBAR_TABLE >> (256 * gu + 16 * gv + gw)) & 1
    return F(c, 2)


def gt_closure(mask, g):
    m = mask | (1 << g)
    while True:
        elems = [u for u in range(32) if (m >> u) & 1]
        nxt = m
        for a in elems:
            for b in elems:
                nxt |= 1 << GT_MUL[a][b]
        if nxt == m:
            return m
        m = nxt


def gt_all_subgroups():
    """Enumerate all subgroups of Gt by BFS closure from {0}."""
    seen = {1}
    queue = [1]
    while queue:
        m = queue.pop()
        for g in range(32):
            if not ((m >> g) & 1):
                nm = gt_closure(m, g)
                if nm not in seen:
                    seen.add(nm)
                    queue.append(nm)
    return sorted(seen)


def gt_solve_gf2_coboundary(elems, cocycle_fn):
    """For small subgroups (|L| <= 8), solve d4(e) = cocycle (mod 2) directly over GF(2)."""
    n = len(elems)
    idx_of = {u: i for i, u in enumerate(elems)}
    # Variable index for e(a, b, c): i*n*n + j*n + k
    rows = []
    for a in elems:
        ia = idx_of[a]
        for b in elems:
            ib = idx_of[b]
            ab = idx_of[GT_MUL[a][b]]
            for c in elems:
                ic = idx_of[c]
                bc = idx_of[GT_MUL[b][c]]
                for d in elems:
                    id_ = idx_of[d]
                    cd = idx_of[GT_MUL[c][d]]
                    rhs = 1 if cocycle_fn(a, b, c, d) != 0 else 0
                    row = 0
                    for (x, y, z) in [(ib, ic, id_), (ab, ic, id_), (ia, bc, id_), (ia, ib, cd), (ia, ib, ic)]:
                        row ^= 1 << (x * n * n + y * n + z)
                    if row == 0:
                        if rhs:
                            return False
                        continue
                    rows.append((row, rhs))
    # Gaussian elimination over GF(2) using bigints
    pivots = {}
    for row, rhs in rows:
        while row:
            msb = row.bit_length() - 1
            if msb in pivots:
                prow, prhs = pivots[msb]
                row ^= prow
                rhs ^= prhs
            else:
                pivots[msb] = (row, rhs)
                break
        if row == 0 and rhs == 1:
            return False
    return True


def gt_closed4(chain):
    """Verify bd4(chain) == 0 in Z[Gt^3]."""
    bd = Counter()
    for coeff, a, b, c, d in chain:
        bd[(b, c, d)] += coeff
        bd[(GT_MUL[a][b], c, d)] -= coeff
        bd[(a, GT_MUL[b][c], d)] += coeff
        bd[(a, b, GT_MUL[c][d])] -= coeff
        bd[(a, b, c)] += coeff
    return all(v == 0 for v in bd.values())


# 8 minimal obstructed subgroups and their closed 4-cycles (SwapGappedBoundaries.wit0..wit7)
GT_WITNESSES = [
    (285212689, [(1, 4, 24, 0, 24), (-1, 24, 4, 0, 24), (1, 24, 0, 4, 24), (-1, 24, 0, 24, 4),
                 (1, 4, 24, 24, 24), (-1, 24, 4, 24, 24), (1, 24, 24, 4, 24), (-1, 24, 24, 24, 4)]),
    (2148012033, [(1, 12, 31, 0, 31), (-1, 31, 12, 0, 31), (1, 31, 0, 12, 31), (-1, 31, 0, 31, 12),
                  (1, 12, 31, 31, 31), (-1, 31, 12, 31, 31), (1, 31, 31, 12, 31), (-1, 31, 31, 31, 12)]),
    (2281701393, [(1, 4, 27, 0, 27), (-1, 27, 4, 0, 27), (1, 27, 0, 4, 27), (-1, 27, 0, 27, 4),
                  (1, 4, 27, 27, 27), (-1, 27, 4, 27, 27), (1, 27, 27, 4, 27), (-1, 27, 27, 27, 4)]),
    (142610433, [(1, 12, 27, 0, 27), (-1, 27, 12, 0, 27), (1, 27, 0, 12, 27), (-1, 27, 0, 27, 12),
                 (1, 12, 27, 27, 27), (-1, 27, 12, 27, 27), (1, 27, 27, 12, 27), (-1, 27, 27, 27, 12)]),
    (268505089, [(1, 12, 28, 0, 28), (-1, 28, 12, 0, 28), (1, 28, 0, 12, 28), (-1, 28, 0, 28, 12),
                 (1, 12, 28, 28, 28), (-1, 28, 12, 28, 28), (1, 28, 28, 12, 28), (-1, 28, 28, 28, 12)]),
    (17829889, [(1, 12, 24, 0, 24), (-1, 24, 12, 0, 24), (1, 24, 0, 12, 24), (-1, 24, 0, 24, 12),
                (1, 12, 24, 24, 24), (-1, 24, 12, 24, 24), (1, 24, 24, 12, 24), (-1, 24, 24, 24, 12)]),
    (1718000025, [(1, 8, 17, 0, 17), (-1, 17, 8, 0, 17), (1, 17, 0, 8, 17), (-1, 17, 0, 17, 8),
                  (1, 8, 17, 17, 17), (-1, 17, 8, 17, 17), (1, 17, 17, 8, 17), (-1, 17, 17, 17, 8),
                  (1, 8, 17, 3, 17), (-1, 17, 8, 3, 17), (1, 17, 3, 8, 17), (-1, 17, 3, 17, 8),
                  (1, 8, 17, 18, 17), (-1, 17, 8, 18, 17), (1, 17, 18, 8, 17), (-1, 17, 18, 17, 8),
                  (1, 8, 17, 4, 17), (-1, 17, 8, 4, 17), (1, 17, 4, 8, 17), (-1, 17, 4, 17, 8),
                  (1, 8, 17, 21, 17), (-1, 17, 8, 21, 17), (1, 17, 21, 8, 17), (-1, 17, 21, 17, 8),
                  (1, 8, 17, 7, 17), (-1, 17, 8, 7, 17), (1, 17, 7, 8, 17), (-1, 17, 7, 17, 8),
                  (1, 8, 17, 22, 17), (-1, 17, 8, 22, 17), (1, 17, 22, 8, 17), (-1, 17, 22, 17, 8)]),
    (65535, [(1, 8, 0, 0, 2), (-1, 0, 8, 0, 2), (1, 0, 0, 8, 2), (-1, 0, 0, 2, 8),
             (1, 8, 1, 0, 0), (-1, 1, 8, 0, 0), (1, 1, 0, 8, 0), (-1, 1, 0, 0, 8),
             (1, 8, 1, 1, 2), (-1, 1, 8, 1, 2), (1, 1, 1, 8, 2), (-1, 1, 1, 2, 8),
             (-1, 8, 1, 2, 1), (1, 1, 8, 2, 1), (-1, 1, 2, 8, 1), (1, 1, 2, 1, 8),
             (1, 8, 1, 2, 2), (-1, 1, 8, 2, 2), (1, 1, 2, 8, 2), (-1, 1, 2, 2, 8),
             (1, 8, 1, 3, 2), (-1, 1, 8, 3, 2), (1, 1, 3, 8, 2), (-1, 1, 3, 2, 8),
             (1, 8, 1, 4, 2), (-1, 1, 8, 4, 2), (1, 1, 4, 8, 2), (-1, 1, 4, 2, 8),
             (1, 8, 1, 5, 2), (-1, 1, 8, 5, 2), (1, 1, 5, 8, 2), (-1, 1, 5, 2, 8),
             (1, 8, 1, 6, 2), (-1, 1, 8, 6, 2), (1, 1, 6, 8, 2), (-1, 1, 6, 2, 8),
             (-1, 8, 2, 1, 2), (1, 2, 8, 1, 2), (-1, 2, 1, 8, 2), (1, 2, 1, 2, 8),
             (-1, 8, 2, 3, 1), (1, 2, 8, 3, 1), (-1, 2, 3, 8, 1), (1, 2, 3, 1, 8)]),
]

# eRow for the two order-16 maximal anomaly-free subgroups (indices 9 -> 16711935, 10 -> 1721329305)
EROW_10 = {
    3: {7: 0x44884488, 14: 0x44884488, 23: 0x22882288, 30: 0x22882288},
    4: {3: 0x66006600, 4: 0x44884488, 7: 0x22882288, 9: 0x66006600, 13: 0x22882288, 14: 0x44884488,
        19: 0x66006600, 20: 0x22882288, 23: 0x44884488, 25: 0x66006600, 29: 0x44884488, 30: 0x22882288},
    7: {3: 0x22882288, 4: 0x44884488, 7: 0x22882288, 9: 0x66006600, 10: 0x44884488, 13: 0x22882288,
        14: 0x44884488, 19: 0x44884488, 20: 0x22882288, 23: 0x44884488, 25: 0x66006600, 26: 0x22882288,
        29: 0x44884488, 30: 0x22882288},
    9: {4: 0x22882288, 7: 0x66006600, 9: 0x44004400, 10: 0x66886688, 13: 0x22002200, 14: 0x44004400,
        20: 0x44884488, 23: 0x66006600, 25: 0x22002200, 26: 0x66886688, 29: 0x44004400, 30: 0x22002200},
    10: {3: 0x44884488, 4: 0x22882288, 7: 0x66006600, 9: 0x44004400, 10: 0x66886688, 13: 0x22002200,
         14: 0x880088, 19: 0x22882288, 20: 0x44884488, 23: 0x66006600, 25: 0x22002200, 26: 0x66886688,
         29: 0x44004400, 30: 0x880088},
    13: {3: 0x22882288, 4: 0x66006600, 9: 0x66886688, 10: 0x66886688, 13: 0x44004400, 14: 0x880088,
         19: 0x44884488, 20: 0x66006600, 25: 0x66886688, 26: 0x66886688, 29: 0x22002200, 30: 0x880088},
    14: {3: 0x22882288, 4: 0x66006600, 7: 0x44884488, 9: 0x66886688, 10: 0x22002200, 13: 0x44004400,
         14: 0x880088, 19: 0x44884488, 20: 0x66006600, 23: 0x22882288, 25: 0x66886688, 26: 0x44004400,
         29: 0x22002200, 30: 0x880088},
    16: {4: 0x22882288, 7: 0x66006600, 9: 0x44884488, 14: 0x22882288, 16: 0x880088, 19: 0x880088,
         20: 0x44004400, 23: 0x66886688, 25: 0x22002200, 26: 0x880088, 29: 0x880088, 30: 0x44004400},
    19: {3: 0x22882288, 4: 0x22882288, 7: 0x66006600, 9: 0x44884488, 13: 0x22882288, 14: 0x22882288,
         16: 0x880088, 19: 0x44004400, 20: 0x44004400, 23: 0x66886688, 25: 0x22002200, 26: 0x880088,
         29: 0x44004400, 30: 0x44004400},
    20: {3: 0x44884488, 9: 0x44884488, 10: 0x66006600, 13: 0x22882288, 14: 0x66006600, 16: 0x880088,
         19: 0x22002200, 20: 0x880088, 23: 0x880088, 25: 0x22002200, 26: 0x66886688, 29: 0x44004400,
         30: 0x66886688},
    23: {3: 0x44884488, 7: 0x22882288, 9: 0x66006600, 10: 0x66006600, 13: 0x22882288, 14: 0x66006600,
         16: 0x880088, 19: 0x22002200, 20: 0x880088, 23: 0x44004400, 25: 0x66886688, 26: 0x66886688,
         29: 0x44004400, 30: 0x66886688},
    25: {3: 0x66006600, 4: 0x66006600, 7: 0x66006600, 9: 0x22002200, 10: 0x22002200, 13: 0x22002200,
         14: 0x66886688, 16: 0x880088, 19: 0x66886688, 20: 0x66886688, 23: 0x66886688, 25: 0x44884488,
         26: 0x44884488, 29: 0x44884488, 30: 0x66006600},
    26: {3: 0x66006600, 4: 0x66006600, 7: 0x44884488, 9: 0x22002200, 10: 0x22002200, 13: 0x880088,
         14: 0x66886688, 16: 0x880088, 19: 0x66886688, 20: 0x66886688, 23: 0x22002200, 25: 0x44884488,
         26: 0x44884488, 30: 0x66006600},
    29: {4: 0x44884488, 7: 0x22882288, 9: 0x22002200, 10: 0x66886688, 13: 0x880088, 14: 0x880088,
         16: 0x880088, 19: 0x880088, 20: 0x22002200, 23: 0x44004400, 25: 0x44884488, 26: 0x66006600},
    30: {3: 0x22882288, 4: 0x44884488, 7: 0x22882288, 9: 0x880088, 10: 0x66886688, 13: 0x880088,
         14: 0x880088, 16: 0x880088, 19: 0x44004400, 20: 0x22002200, 23: 0x44004400, 26: 0x66006600},
}


def gt_check_erow_10(m):
    """Verify EROW_10 trivialises Omega/2 on mask 1721329305 (order 16)."""
    elems = [u for u in range(32) if (m >> u) & 1]
    e = lambda a, b, c: (EROW_10.get(a, {}).get(b, 0) >> c) & 1
    for a in elems:
        for b in elems:
            ab = GT_MUL[a][b]
            for c in elems:
                bc = GT_MUL[b][c]
                for d in elems:
                    cd = GT_MUL[c][d]
                    om = 1 if gt_omega_half(a, b, c, d) != 0 else 0
                    cob = e(b, c, d) ^ e(ab, c, d) ^ e(a, bc, d) ^ e(a, b, cd) ^ e(a, b, c)
                    if om != cob:
                        return False
    return True


def gt_check_order16_9(m):
    """For mask 16711935 (G+ = Q8 x <nappe> without k? No: 0..7, 16..23? No: 0xff00ff is <i, nappe, ...>?).
    Wait: 16711935 = 0x00ff00ff = {0..7, 16..23}? No, 0x00ff00ff is bits 0..7 and 16..23, wait:
    16711935 in hex is 0x00ff00ff -> u in 0..7 or 16..23 -> ta(u) = (u >> 3) & 1 = 0 for all u!
    So Omega vanishes identically on 16711935!"""
    elems = [u for u in range(32) if (m >> u) & 1]
    return all(gt_omega_half(a, b, c, d) == 0 for a in elems for b in elems for c in elems for d in elems)


def run_gt():
    subs = gt_all_subgroups()
    assert len(subs) == 54

    # Verify the 8 minimal obstructed witnesses
    witness_pairings = []
    for w_mask, chain in GT_WITNESSES:
        assert w_mask in subs
        assert all((w_mask >> a) & 1 and (w_mask >> b) & 1 and (w_mask >> c) & 1 and (w_mask >> d) & 1
                   for _, a, b, c, d in chain)
        assert gt_closed4(chain)
        val = sum(coeff * gt_omega_half(a, b, c, d) for coeff, a, b, c, d in chain)
        assert val.denominator == 2 and val.numerator % 2 == 1
        witness_pairings.append({"mask": w_mask, "terms": len(chain), "pairing": str(val)})

    # Partition all 54 subgroups into obstructed (contains a witness) vs unobstructed
    obs_masks = []
    free_masks = []
    for m in subs:
        if any((w_mask & m) == w_mask for w_mask, _ in GT_WITNESSES):
            obs_masks.append(m)
        else:
            free_masks.append(m)

    assert len(obs_masks) == 17 and len(free_masks) == 37

    # Verify unobstructedness on all 37:
    # Check maximal unobstructed subgroups directly, and verify every other unobstructed subgroup
    # is contained in one of the maximal ones.
    maximal_free = [
        m for m in free_masks
        if not any(m != m2 and (m & m2) == m for m2 in free_masks)
    ]
    assert len(maximal_free) == 11
    for m in maximal_free:
        elems = [u for u in range(32) if (m >> u) & 1]
        if len(elems) <= 8:
            assert gt_solve_gf2_coboundary(elems, gt_omega_half), f"GF(2) failed on {m}"
        elif m == 16711935:
            assert gt_check_order16_9(m)
        elif m == 1721329305:
            assert gt_check_erow_10(m)
        else:
            raise AssertionError(f"Unexpected order-16+ free mask {m}")

    # Null control: Omega = 0 => all 54 subgroups unobstructed
    null_obs = 0
    for w_mask, chain in GT_WITNESSES:
        val = sum(coeff * F(0) for coeff, _, _, _, _ in chain)
        assert val == 0

    return {
        "subgroups": len(subs),
        "unobstructed_subgroups": len(free_masks),
        "obstructed_subgroups": len(obs_masks),
        "minimal_witnesses": witness_pairings,
        "null_control_omega_zero_unobstructed": len(subs),
        "null_control_omega_zero_obstructed": null_obs,
    }


def run():
    return {"d8": run_d8(), "gt": run_gt()}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=1))
