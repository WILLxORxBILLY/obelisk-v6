#!/usr/bin/env python3
"""
Matched controls for Obelisk-v6 scattering & holonomy statements
(`Tunnelling`, `TunnellingHolonomy`, `TunnellingComplex`) against `engine/seam/`:

1. Exact rational (`Fraction`) verification:
   - `engine/seam/seam_fermion.py` weak-bond `t'` is an SL(2, R) holonomy satisfying
     `T * (4s^2 + X) = 4s^2` and `1/T = (1 + cosh d)/2` with `cosh d = <Q_L, P^T Q_L P> / det Q_L`.
   - N-site tight-binding barrier `V` (band/edge/gap) and `PortTransport` triangle/square holonomies
     satisfy the Chebyshev chain law `X(H^N) = U_{N-1}(tr H/2)^2 X(H)`.
2. Gauge / coboundary invariance check (AGENTS.md):
   - Local U(1) gauge transformations `psi_n -> exp(i phi_n) psi_n` (1-coboundaries `d phi`) leave
     `T(k)`, `R(k)`, `cosh d`, `eta`, `e(k)`, `m(k)`, `J_Q`, and `sigma` strictly invariant.
3. Thermal equilibrium (`T_L = T_R`) null control (AGENTS.md):
   - For barrier (band/edge/gap), weak bond, triangle, and square holonomies, `T_L = T_R` yields
     `J_Q = 0`, `sigma = 0`, `m(k) = 0`, `e(k) = 0`, `I_dot = 0`.
   - For `T_L != T_R`, the per-mode ELB splitting `e(k) = m(k) + D(b||f_L) + D(a||f_R)` and
     `sigma = (1/T_R - 1/T_L) J_Q` hold to machine precision.
4. Complex `PortTransport` square holonomy (`TunnellingComplex`) check:
   - Dimension of invariant Hermitian form space `{K = K^dag : W^dag K W = K}` is >= 1 for real `x`
     and unimodular `|x| = 1`, and 0 for loxodromic `x` (`Im x != 0`, `|x| != 1`), confirming
     `trace_real` and `square_lossless_real`.
"""

from fractions import Fraction
import math
import numpy as np


def mat_mul_frac(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat_pow_frac(A, n):
    res = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    for _ in range(n):
        res = mat_mul_frac(res, A)
    return res


def cheb_frac(x, n):
    if n == 0:
        return Fraction(0)
    if n == 1:
        return Fraction(1)
    u0, u1 = Fraction(0), Fraction(1)
    for _ in range(n - 1):
        u0, u1 = u1, 2 * x * u1 - u0
    return u1


def excess_frac(c, s, P):
    p11, p12 = P[0]
    p21, p22 = P[1]
    return (p11 - p22 + c * (p12 - p21)) ** 2 + (s ** 2) * (p12 + p21) ** 2


def pull_frac(P, Q):
    t, x, z = Q
    a, b, d = t + z, x, t - z
    p11, p12 = P[0]
    p21, p22 = P[1]
    s11 = p11 * (a * p11 + b * p21) + p21 * (b * p11 + d * p21)
    s12 = p11 * (a * p12 + b * p22) + p21 * (b * p12 + d * p22)
    s22 = p12 * (a * p12 + b * p22) + p22 * (b * p12 + d * p22)
    return ((s11 + s22) / 2, s12, (s11 - s22) / 2)


def lor_frac(A, B):
    return A[0] * B[0] - A[1] * B[1] - A[2] * B[2]


def det_form_frac(Q):
    return Q[0] ** 2 - Q[1] ** 2 - Q[2] ** 2


def run_exact_rational_checks():
    print("=== 1. Exact Rational (Fraction) Checks ===")
    leads = [(Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13))]

    for c, s in leads:
        E = 2 * c
        QL = (Fraction(1), -c, Fraction(0))
        assert det_form_frac(QL) == s ** 2
        for tp in (Fraction(1), Fraction(4, 5), Fraction(1, 2), Fraction(1, 5)):
            M_bond = [
                [(E * E - tp * tp) / tp, -E / tp],
                [E / tp, -Fraction(1) / tp],
            ]
            assert M_bond[0][0] * M_bond[1][1] - M_bond[0][1] * M_bond[1][0] == 1
            X = excess_frac(c, s, M_bond)
            T_hol = (4 * s * s) / (4 * s * s + X)
            T_seam = (4 * tp * tp * s * s) / ((1 - tp * tp) ** 2 + 4 * tp * tp * s * s)
            assert T_hol == T_seam, f"Mismatch: {T_hol} vs {T_seam}"
            PQ = pull_frac(M_bond, QL)
            assert det_form_frac(PQ) == s ** 2
            cosh_d = lor_frac(QL, PQ) / (s ** 2)
            assert Fraction(1) / T_hol == (1 + cosh_d) / 2
    print("  [PASS] Weak-bond t' (seam_fermion.py) matches SL(2,R) holonomy & Lorentz pairing exactly.")

    c, s = Fraction(3, 5), Fraction(4, 5)
    E = 2 * c
    QL = (Fraction(1), -c, Fraction(0))
    for _, V in [("band (interior)", Fraction(1, 5)),
                 ("edge (boundary)", Fraction(16, 5)),
                 ("gap (exterior)", Fraction(4))]:
        M = [[E - V, Fraction(-1)], [Fraction(1), Fraction(0)]]
        tr_half = (M[0][0] + M[1][1]) / 2
        for N in range(1, 7):
            MN = mat_pow_frac(M, N)
            X_N = excess_frac(c, s, MN)
            u_N = cheb_frac(tr_half, N)
            assert X_N == (u_N ** 2) * excess_frac(c, s, M)
            assert X_N == (V ** 2) * (u_N ** 2)
            T_N = (4 * s * s) / (4 * s * s + X_N)
            PQ = pull_frac(MN, QL)
            cosh_d = lor_frac(QL, PQ) / (s ** 2)
            assert Fraction(1) / T_N == (1 + cosh_d) / 2
            R_N = 1 - T_N
            assert R_N == (cosh_d - 1) / (cosh_d + 1)
            eta_lhs = (1.0 + math.sqrt(float(R_N))) ** 2 / float(T_N)
            eta_rhs = float(cosh_d) + math.sqrt(max(0.0, float(cosh_d ** 2 - 1)))
            assert abs(eta_lhs - eta_rhs) / eta_rhs < 1e-12
    print("  [PASS] N-site barrier (band/edge/gap) exact Chebyshev law, Lorentz pairing & eta = d.")

    H_tri = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    H_tri2 = mat_pow_frac(H_tri, 2)
    assert excess_frac(c, s, H_tri2) == 0
    x = Fraction(2)
    H_sq = [[-x, Fraction(1)], [Fraction(0), -Fraction(1) / x]]
    assert H_sq[0][0] * H_sq[1][1] - H_sq[0][1] * H_sq[1][0] == 1
    assert H_sq[0][0] + H_sq[1][1] == -(x + Fraction(1) / x)
    for N in range(1, 6):
        HN = mat_pow_frac(H_sq, N)
        assert excess_frac(c, s, HN) == (cheb_frac(-(x + Fraction(1) / x) / 2, N) ** 2) * excess_frac(c, s, H_sq)
    print("  [PASS] PortTransport triangle (pair transmits) & square (chain law) exact.")


def s_bin(p):
    p = np.clip(p, 1e-300, 1.0 - 1e-15)
    return -p * np.log(p) - (1.0 - p) * np.log1p(-p)


def d_kl(p, q):
    p = np.clip(p, 1e-300, 1.0 - 1e-15)
    q = np.clip(q, 1e-300, 1.0 - 1e-15)
    return p * np.log(p / q) + (1.0 - p) * np.log((1.0 - p) / (1.0 - q))


def transfer_to_wave_W(P, k):
    z = np.exp(1j * k)
    zc = np.exp(-1j * k)
    B = np.array([[z, zc], [1.0 + 0j, 1.0 + 0j]], dtype=np.complex128)
    Binv = np.linalg.inv(B)
    return Binv @ np.linalg.inv(P) @ B


def gauge_transform_barrier(k, V, N, phi):
    E = 2.0 * np.cos(k)
    P = np.eye(2, dtype=np.complex128)
    for n in range(1, N + 1):
        t_plus = np.exp(1j * (phi[n + 1] - phi[n]))
        t_minus = np.exp(1j * (phi[n - 1] - phi[n]))
        M_n = np.array([
            [(E - V) / t_plus, -t_minus / t_plus],
            [1.0 + 0j, 0.0 + 0j],
        ], dtype=np.complex128)
        P = M_n @ P
    D_out = np.diag([np.exp(1j * phi[N + 1]), np.exp(1j * phi[N])])
    D_in = np.diag([np.exp(-1j * phi[1]), np.exp(-1j * phi[0])])
    return D_out @ P @ D_in


def seam_observables(T_k, k, TL, TR):
    dk = k[1] - k[0]
    eps = -2.0 * np.cos(k)
    v = 2.0 * np.sin(k)
    fL = 1.0 / (np.exp(eps / TL) + 1.0)
    fR = 1.0 / (np.exp(eps / TR) + 1.0)
    R_k = 1.0 - T_k
    a = T_k * fL + R_k * fR
    b = R_k * fL + T_k * fR
    m = s_bin(a) + s_bin(b) - s_bin(fL) - s_bin(fR)
    lg = lambda f: np.log(f / (1.0 - f))
    e = T_k * (fL - fR) * (lg(fL) - lg(fR))
    elb_err = np.max(np.abs(e - (m + d_kl(b, fL) + d_kl(a, fR))))
    JQ = float(np.sum(v * eps * T_k * (fL - fR) * dk / (2.0 * np.pi)))
    sigma = float(np.sum(v * e * dk / (2.0 * np.pi)))
    Idot = float(np.sum(v * m * dk / (2.0 * np.pi)))
    return JQ, sigma, Idot, elb_err, float(np.max(np.abs(m))), float(np.max(np.abs(e)))


def run_gauge_and_thermal_controls():
    print("\n=== 2. Gauge / Coboundary Invariance Check ===")
    rng = np.random.default_rng(42)
    Nk = 4000
    k = (np.arange(Nk) + 0.5) * np.pi / Nk
    J = np.diag([1.0, -1.0])

    N = 4
    V = 1.8
    phi = rng.uniform(0, 2 * np.pi, size=N + 2)
    T_bare = np.zeros(Nk)
    T_gauged = np.zeros(Nk)
    max_J_err = 0.0
    max_cosh_err = 0.0
    for idx, ki in enumerate(k):
        P0 = gauge_transform_barrier(ki, V, N, np.zeros(N + 2))
        P1 = gauge_transform_barrier(ki, V, N, phi)
        W0 = transfer_to_wave_W(P0, ki)
        W1 = transfer_to_wave_W(P1, ki)
        j_err = float(np.max(np.abs(W1.conj().T @ J @ W1 - J)))
        w_norm2 = float(np.linalg.norm(W1) ** 2)
        max_J_err = max(max_J_err, j_err / max(1.0, w_norm2))
        T_bare[idx] = 1.0 / (np.abs(W0[0, 0]) ** 2)
        T_gauged[idx] = 1.0 / (np.abs(W1[0, 0]) ** 2)
        cosh0 = 0.5 * np.real(np.trace(W0 @ W0.conj().T))
        cosh1 = 0.5 * np.real(np.trace(W1 @ W1.conj().T))
        max_cosh_err = max(max_cosh_err, abs(cosh0 - cosh1) / max(1.0, cosh0))

    max_T_err = float(np.max(np.abs(T_bare - T_gauged)))
    assert max_T_err < 1e-12, f"Gauge invariance failed: {max_T_err}"
    assert max_J_err < 1e-11, f"Lossless J check failed: {max_J_err}"
    assert max_cosh_err < 1e-11, f"cosh d invariance failed: {max_cosh_err}"
    JQ0, sig0, Id0, elb0, _, _ = seam_observables(T_bare, k, 2.0, 0.5)
    JQ1, sig1, Id1, elb1, _, _ = seam_observables(T_gauged, k, 2.0, 0.5)
    assert abs(JQ0 - JQ1) < 1e-13 and abs(sig0 - sig1) < 1e-13 and abs(Id0 - Id1) < 1e-13
    assert elb0 < 1e-14 and elb1 < 1e-14
    print(f"  [PASS] Random U(1) 1-coboundary d(phi): max|dT|={max_T_err:.2e}, "
          f"max|d cosh d|={max_cosh_err:.2e}, max|W^dag J W - J|={max_J_err:.2e}")
    print(f"         Non-eq (TL=2.0, TR=0.5): JQ={JQ0:.6f}, sigma={sig0:.6f}, "
          f"Idot={Id0:.6f}, ELB err={elb0:.2e}")

    print("\n=== 3. Thermal Equilibrium (T_L = T_R) Null Control ===")
    scatterers = {
        "barrier_V=1.8_N=4": T_bare,
        "weak_bond_t'=0.5": (4 * 0.25 * np.sin(k) ** 2) / ((1 - 0.25) ** 2 + 4 * 0.25 * np.sin(k) ** 2),
        "triangle_single": (4 * np.sin(k) ** 2) / (4 * np.sin(k) ** 2 + 4 * np.cos(k) ** 2),
        "triangle_pair": np.ones_like(k),
    }
    c_arr, s_arr = np.cos(k), np.sin(k)
    X_sq = (-2.0 - (-0.5) + c_arr * (1.0 - 0.0)) ** 2 + (s_arr ** 2) * (1.0 + 0.0) ** 2
    scatterers["square_x=2"] = (4 * s_arr ** 2) / (4 * s_arr ** 2 + X_sq)

    for name, Tk in scatterers.items():
        for T_eq in (0.5, 1.0, 2.0):
            JQ, sig, Idot, elb_err, max_m, max_e = seam_observables(Tk, k, T_eq, T_eq)
            assert abs(JQ) < 1e-15 and abs(sig) < 1e-15 and abs(Idot) < 1e-15
            assert max_m < 1e-15 and max_e < 1e-15
        JQ, sig, Idot, elb_err, _, _ = seam_observables(Tk, k, 2.0, 0.5)
        sig_pred = (1.0 / 0.5 - 1.0 / 2.0) * JQ
        assert abs(sig - sig_pred) < 1e-12
        assert elb_err < 1e-14
        print(f"  [PASS] {name:18s} | T_L=T_R null: JQ=0, sig=0, m=0 | "
              f"non-eq ELB err={elb_err:.2e}, JQ={JQ:.6f}, Idot/sig={(Idot/sig if sig>0 else 0):.4f}")


def invariant_hermitian_dim(W, tol=1e-10):
    paulis = [
        np.array([[1, 0], [0, 1]], dtype=np.complex128),
        np.array([[0, 1], [1, 0]], dtype=np.complex128),
        np.array([[0, -1j], [1j, 0]], dtype=np.complex128),
        np.array([[1, 0], [0, -1]], dtype=np.complex128),
    ]
    M = np.zeros((4, 4), dtype=np.float64)
    for j, Pj in enumerate(paulis):
        diff = W.conj().T @ Pj @ W - Pj
        for i, Pi in enumerate(paulis):
            M[i, j] = 0.5 * np.real(np.trace(Pi @ diff))
    sv = np.linalg.svd(M, compute_uv=False)
    return int(np.sum(sv < tol)), float(sv[-1])


def run_complex_holonomy_controls():
    print("\n=== 4. Complex Square Holonomy (TunnellingComplex) Control ===")
    cases = [
        ("real x = 2 (hyperbolic)", 2.0 + 0j, True),
        ("real x = -3 (hyperbolic)", -3.0 + 0j, True),
        ("unit |x| = 1, theta=pi/3 (elliptic)", np.exp(1j * np.pi / 3), True),
        ("unit |x| = 1, x=1 (parabolic/flat)", 1.0 + 0j, True),
        ("loxodromic x = 2*exp(i*pi/4)", 2.0 * np.exp(1j * np.pi / 4), False),
        ("loxodromic x = 0.5*exp(i*pi/3)", 0.5 * np.exp(1j * np.pi / 3), False),
    ]
    for label, x, expect_lossless in cases:
        W = np.array([[-x, 0.3 + 0.2j], [0.0, -1.0 / x]], dtype=np.complex128)
        assert abs(np.linalg.det(W) - 1.0) < 1e-14
        dim_inv, min_sv = invariant_hermitian_dim(W)
        tr_im = abs(np.imag(np.trace(W)))
        if expect_lossless:
            assert tr_im < 1e-13 and dim_inv >= 1, f"Expected invariant form for {label}"
        else:
            assert tr_im > 1e-6 and dim_inv == 0, f"Unexpected invariant form for {label}"
        print(f"  [PASS] {label:38s} | |Im tr W|={tr_im:.3f} | "
              f"dim{{W^dag K W = K}}={dim_inv} (min sv={min_sv:.2e})")


if __name__ == "__main__":
    run_exact_rational_checks()
    run_gauge_and_thermal_controls()
    run_complex_holonomy_controls()
    print("\nALL TUNNELLING & SEAM CONTROLS PASSED.")
