# `engine/seam/` — Quantum Free-Fermion Scattering Across a Weak Bond & Non-Thermal Modular Commutator

Replaces coboundary-variant classical cochain seam-heat averages (retired per `AGENTS.md`) with gauge-invariant quantum free-fermion scattering steady states across a weak bond `t'` between leads at temperatures `(T_L, T_R)`.

## Modules
- [`seam_fermion.py`](seam_fermion.py): Per-mode Esposito–Lindenberg–Van den Broeck splitting `e(k) = T(k) J_Jeffreys(f_L, f_R) = m(k) + D(b || f_L) + D(a || f_R)` (floating-point check to `1e-15` numerical residual; not yet formalized in Lean) and volume-law mutual information across the bond for `0 < t' < 1`.
- [`modcomm2.py`](modcomm2.py): 70-digit `mpmath` verification of the two-temperature chiral modular commutator `J_mod(A, B, C) = i <[K_{AB}, K_{BC}]> = (π c / 3) [η(β_R) − η(β_L)]` (`c = 1`, `T_L = T_R` null control `0`).
- [`firstlaw2.py`](firstlaw2.py): 60-digit `mpmath` verification that in **non-thermal** scattering states past the bond (`a(k) = T(k) f_L + R(k) f_R`, `b(k) = f_R`), small-interval `J_mod` tracks `(4 π² / 3 v²) · [a b c (a+b+c) / ((a+b)(b+c))] · J_E` to `0.99956`.
- [`tunnelling_controls.py`](tunnelling_controls.py): Exact `Fraction` and steady-state scattering controls for `Tunnelling`, `TunnellingHolonomy`, and `TunnellingComplex` — verifies `seam_fermion.py`'s weak bond `t'` as an `SL(2, ℝ)` holonomy, random `U(1)` 1-coboundary gauge invariance, `T_L = T_R` thermal equilibrium null control, and invariant Hermitian form dimension for real/unimodular vs loxodromic complex square holonomies.
- [`NOTES.md`](NOTES.md): Primary numerical record and literature audit.
