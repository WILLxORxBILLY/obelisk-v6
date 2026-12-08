# `engine/arena/` — Exact Rational Transport, Rival Controls, & Kalman Observability

Zero-dependency `Fraction` and dual-prime modular Krylov testbench (`PRIMES = (1000003, 999983)`), paired with optional `numpy`/`scipy` continuum and Barandes indivisibility diagnostics.

## Core Modules (Pure Python 3 Stdlib)
- [`hosts.py`](hosts.py): Eight two-sided and one-sided finite hosts (`Cone3D`, `Cone3DExactArea`, `FlatMeridian`, `MatchedCylinder`, `OrderedTableHalfDiagonal`, `OrderedTable`, `WeightedTable`, `MonotoneNull`).
- [`evaluate.py`](evaluate.py): Exact `Fraction` generator `L(g) = L_0 + g L_1`, 4-bin and `n`-bin pooled sensors, preparation discrepancy `δ = u_I − u_{II}`, strong-exchange lumping certificate (`certs/transport_n4.json`, `certs/transport_n8.json`).
- [`observe.py`](observe.py): Exact dual-prime Krylov observability ranks (`dim ker[R; RL; RL^2; ...]`), establishing **0 blind dimensions** on `Cone3D(n)` and `Cone3DExactArea(n)` (`n ≥ 2`) against `n^2` blind on `FlatMeridian(n)`, `(n − 1)^2` on `MatchedCylinder(n)`, and `C(n, 2)` on `OrderedTableHalfDiagonal(n)`.
- [`controls.py`](controls.py): Factorial control isolating the two required ingredients (`order seal x ≤ y` ∧ `Legendre radial asymmetry K_r ≠ K_z`), plus exterior-only 1D pooled reconstruction of both exterior and interior sheets for any `g > 0`.
- [`checks2.py`](checks2.py): Legendre radial recurrence `(2k+1) x P_k = (k+1) P_{k+1} + k P_{k-1}`, sensor ablation (`4-bin`, `depth-only`, `exterior-only`), and volume-vs-conductance ablation.
- [`check_certs.py`](check_certs.py): Fast stdlib certificate gate run by `scripts/check.sh`.

## Verified Observability & Spectral Certificates (`certs/`)
- [`certs/exactC/`](certs/exactC/RESULTS.md) (`exact over Q at sizes`): Corrected cumulative exact-`Fraction` Krylov rank staircase `min(n + k(n−1), n(n+1))` with blind dim `0` for `Cone3D(n)` (`n = 4..8, g = 0`; `n = 4..6, g = 1`) and `Cone3DExactArea(n)` (`n = 4..8, g = 0`), asserted at every step against plain stacked `evaluate.rank`.
- [`certs/evenclosure/`](certs/evenclosure/CLOSURE.md) (`proved for all n` + `exact over Q at sizes`): General-`n` (`n ≥ 4, g = 0`) closure proving the order-2 image of the even part of `ker R` on `Cone3D(n)` has exact rank `n − 1` via explicit apex/plaquette bond formulas and positive quartic residual `48m^4 + 544m^3 + 2152m^2 + 3416m + 1779 > 0` (`n = m + 5`), verified in exact `Fraction`s for `n = 4..12`.
- [`certs/symg-verified/`](certs/symg-verified/RESULTS.md) (`exact over Q at sizes`, fixed `n = 4`, all `g ∈ ℚ`): Explicit `20 × 20` minor of `[R; RL(g); …; RL(g)^6]` on `Cone3D(4)` whose determinant is a degree-31 integer polynomial irreducible mod `113` (hence no rational roots), independently verified via SymPy Bareiss elimination.
- [`certs/conespectral/`](certs/conespectral/REPORT.md) (`exact over Q at sizes`): Exact volume-symmetrized sheet spectra for `Cone3D(n)` (`n = 2..7, g = 0`): squarefree nonzero characteristic polynomials, coprime across sheets (`n = 2..7`), and PBH/adjugate gcd degree `0` (`n = 2..4`).

## Continuum & Information-Geometry Probes (`numpy` / `scipy`)
- [`refine_hosts.py`](refine_hosts.py) & [`modes.py`](modes.py): Continuum `t = 1` convergence (`Cone3D` and `Cone3DExactArea` pinching to `0.002839 ± 2e-6` while `OrderedTable` decays `O(1/n) → 0`) and eigenmode visibilities.
- [`align_arena.py`](align_arena.py) & [`align_cut.py`](align_cut.py): Detailed balance / link-wise Jeffreys dissipation, Lemma 1 `Q(t)` vs second-order mutual information, and Barandes intermediate-time cut test `G(t) G(s)^{-1}` (`FlatMeridian` divisible to `3.9e-16`; `Cone3D(8)` stochastically indivisible with `min G(t) G(s)^{-1} = -5.990` at `g = 0`, `-0.1648` at `g = 1`).
