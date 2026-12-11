# `engine/unitary/` — Legacy-Free `ApexReference` Unitary System, Polarized Dirac Ring, & Holonomy

Clean, legacy-free port of the unitary field, gauge, wave, and non-Abelian holonomy engines (requires `numpy` and `scipy`; `reference=None` cell-span fallback is permanently retired).

## Modules
- [`obelisk_system.py`](obelisk_system.py), [`apex_engine.py`](apex_engine.py), [`apex_resolved.py`](apex_resolved.py), [`apex_reference.py`](apex_reference.py), [`smooth_profiles.py`](smooth_profiles.py), [`roughness.py`](roughness.py): `ApexReference`-mandatory unitary realization of the two fields in three dimensions (`H_A`, `J_theta`, bounded internal port residuals, Loewdin native/cell ports).
- [`wilczek_zee_holonomy.py`](wilczek_zee_holonomy.py): Converged SVD Wilson-loop Wilczek–Zee non-Abelian holonomy numerical probe (`float sampled`) exhibiting the `SO(2)` (real rank-2 Abelian zero) / `U(2)` (complex rank-2 `4.84x` `apex_alpha` shift) / `SO(3)` (real rank-3 `24.0x` `apex_alpha` shift) selection-rule trichotomy with constant-projector null control (`0.0`).
- [`topological_polarity.py`](topological_polarity.py) & [`test_topological_polarity.py`](test_topological_polarity.py): Polarized two-field ring (`B_0, B_+, B_-`) scaling to 1+1D massive Dirac `i ∂_t Ψ = (−i c σ_y ∂_x ± m σ_x) Ψ`, `U(1)` link-gauge covariance, and Zak holonomy parity.
- [`lightcone_phi4.py`](lightcone_phi4.py) & [`test_lightcone_phi4.py`](test_lightcone_phi4.py): Second-order vectorized Goursat null-diamond 1+1D nonlinear `φ⁴` wave solver.
- [`stochastic_kw.py`](stochastic_kw.py) & [`test_stochastic_kw.py`](test_stochastic_kw.py): Lattice Kramers–Wannier defect operator (`D†D = 1 + η`, uniform doubly-stochastic shadow `|D|² = 2^{-N}`) and 1-qubit unistochastic Barandes indivisibility probe.
