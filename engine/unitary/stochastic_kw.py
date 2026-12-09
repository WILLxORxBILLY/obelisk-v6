"""Two toy checks: indivisible stochastic maps from unitaries, and the Kramers-Wannier defect.

1. Unitary -> stochastic dictionary (Barandes): Gamma_ij(t) = |U_ij(t)|^2.
   For a qubit with H = sigma_x, Gamma(t) = [[c^2, s^2], [s^2, c^2]], c = cos t, s = sin t.
   The would-be Markov step Gamma(t2 <- t1) = Gamma(t2) Gamma(t1)^-1 has eigenvalues
   1 and r = cos(2 t2) / cos(2 t1); it has a negative entry exactly when |r| > 1.
   So indivisibility shows up only for some time pairs (e.g. t1=0.7, t2=0.9),
   not for all (t1=0.4, t2=0.9 gives a valid stochastic step).

2. Kramers-Wannier duality defect on an N-site periodic Ising chain (Z basis, bit=1 is down):
       <s'|D|s> = 2^{-N/2} (-1)^{sum_j s'_j (s_j xor s_{j+1})}
   It commutes with the critical H = -sum Z_j Z_{j+1} - sum X_j, annihilates states odd
   under eta = prod X_j, maps X_j -> Z_{j-1} Z_j and Z_j Z_{j+1} -> X_j, and obeys
   D^dag D = 1 + eta and D^2 = (1 + eta) T (T = lattice translation).
   |D|^2 is the uniform doubly stochastic matrix (every entry 2^{-N}): the defect's
   "stochastic shadow" forgets everything, while D itself keeps the phases.
"""
from __future__ import annotations

import numpy as np
from scipy.linalg import expm

SX = np.array([[0.0, 1.0], [1.0, 0.0]])
SZ = np.diag([1.0, -1.0])


def stochastic_map(t, H=SX):
    return np.abs(expm(-1j * H * t)) ** 2


def markov_step(t1, t2, H=SX):
    return stochastic_map(t2, H) @ np.linalg.inv(stochastic_map(t1, H))


def configs(N):
    return [tuple((i >> b) & 1 for b in range(N)) for i in range(2**N)]


def site_op(op, j, N):
    out = np.array([[1.0]])
    for b in reversed(range(N)):
        out = np.kron(out, op if b == j else np.eye(2))
    return out


def eta(N):
    return np.linalg.multi_dot([site_op(SX, j, N) for j in range(N)]) if N > 1 else SX.copy()


def translation(N):
    cs = configs(N)
    T = np.zeros((2**N, 2**N))
    for a, s in enumerate(cs):
        T[cs.index(tuple(s[(j + 1) % N] for j in range(N))), a] = 1.0
    return T


def critical_ising(N):
    zz = sum(site_op(SZ, j, N) @ site_op(SZ, (j + 1) % N, N) for j in range(N))
    return -zz - sum(site_op(SX, j, N) for j in range(N))


def kramers_wannier(N):
    cs = configs(N)
    D = np.empty((2**N, 2**N))
    for a, s in enumerate(cs):
        for b, sp in enumerate(cs):
            D[b, a] = (-1) ** sum(sp[j] * (s[j] ^ s[(j + 1) % N]) for j in range(N))
    return D / 2 ** (N / 2)


if __name__ == "__main__":
    for t1, t2 in [(0.4, 0.9), (0.7, 0.9)]:
        print(f"Gamma({t2} <- {t1}) min entry: {markov_step(t1, t2).min():+.3f}")
    N = 3
    D, I = kramers_wannier(N), np.eye(2**N)
    print("||[D, H]||           ", np.abs(D @ critical_ising(N) - critical_ising(N) @ D).max())
    print("||D^2 - (1+eta)T||   ", np.abs(D @ D - (I + eta(N)) @ translation(N)).max())
    print("rank D               ", np.linalg.matrix_rank(D), "of", 2**N)
