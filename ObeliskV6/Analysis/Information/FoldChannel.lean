import Mathlib
import ObeliskV6.Analysis.FoldBit

/-!
# The fold as a conditional expectation in any algebra; the defect channel factors through it

Mathlib. For an involution `η` (`η * η = 1`) in an `ℝ`-algebra `A`, the **fold** is
`E x = ½ (x + η x η)`.

Proved:
* `cond_sq`: `(1 + η)(1 + η) = 2 (1 + η)`: the condensation defect is twice a projector.
* `fold_idem`: `E (E x) = E x`; `fold_comm`: `E x` commutes with `η`; `fold_eq_self_iff`:
  `E x = x` exactly when `x` commutes with `η`; `fold_mul_left`, `fold_mul_right`: `E` is a
  bimodule map over the `η`-even part (`E (a x) = a E x` when `a` commutes with `η`): `E` is the
  conditional expectation onto the commutant of `η` (the `ℤ/2` case of JHEP06(2026)083 eq. 2.6).
* `defect_factors_through_fold`: if `d η = d` and `η d' = d'` (as for the Kramers–Wannier defect
  `D` and its transpose, `Fusion.KramersWannier.kills_odd_three/four`), then
  `d (E x) d' = d x d'` for every `x`: **the defect's action on operators only sees the fold of
  its input.**
* `foldBit_is_fold`: `Analysis.FoldBit.fold` is `E` with `η = Z` in the real 2×2 matrices.
-/

namespace ObeliskV6.Analysis.Information.FoldChannel

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The fold `E x = ½ (x + η x η)`. -/
noncomputable def fold (η x : A) : A := (1 / 2 : ℝ) • (x + η * x * η)

omit [Algebra ℝ A] in
theorem cond_sq (η : A) (h : η * η = 1) : (1 + η) * (1 + η) = 2 * (1 + η) := by
  rw [add_mul, mul_add, mul_add, h]; noncomm_ring

theorem fold_comm (η : A) (h : η * η = 1) (x : A) : η * fold η x = fold η x * η := by
  unfold fold
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [mul_add, add_mul, show η * (η * x * η) = (η * η) * x * η by noncomm_ring,
    show η * x * η * η = η * x * (η * η) by noncomm_ring, h, one_mul, mul_one, add_comm]

theorem fold_idem (η : A) (h : η * η = 1) (x : A) : fold η (fold η x) = fold η x := by
  have hc := fold_comm η h x
  have e : η * fold η x * η = fold η x := by
    rw [hc, mul_assoc, h, mul_one]
  show (1 / 2 : ℝ) • (fold η x + η * fold η x * η) = fold η x
  rw [e, ← two_smul ℝ (fold η x), smul_smul]; norm_num

theorem fold_eq_self_iff (η : A) (h : η * η = 1) (x : A) : fold η x = x ↔ η * x = x * η := by
  constructor
  · intro hx; rw [← hx]; exact fold_comm η h x
  · intro hx
    unfold fold
    rw [hx, mul_assoc, h, mul_one, ← two_smul ℝ x, smul_smul]; norm_num

theorem fold_mul_left (η : A) (_h : η * η = 1) (a x : A) (ha : η * a = a * η) :
    fold η (a * x) = a * fold η x := by
  unfold fold
  rw [mul_smul_comm]
  congr 1
  have : η * (a * x) * η = a * (η * x * η) := by
    calc η * (a * x) * η = (η * a) * x * η := by noncomm_ring
      _ = (a * η) * x * η := by rw [ha]
      _ = a * (η * x * η) := by noncomm_ring
  rw [this, mul_add]

theorem fold_mul_right (η : A) (_h : η * η = 1) (a x : A) (ha : η * a = a * η) :
    fold η (x * a) = fold η x * a := by
  unfold fold
  rw [smul_mul_assoc]
  congr 1
  have : η * (x * a) * η = (η * x * η) * a := by
    have ha' : a * η = η * a := ha.symm
    calc η * (x * a) * η = η * x * (a * η) := by noncomm_ring
      _ = η * x * (η * a) := by rw [ha']
      _ = (η * x * η) * a := by noncomm_ring
  rw [this, add_mul]

/-- **The defect channel factors through the fold.** -/
theorem defect_factors_through_fold (η d d' x : A) (hd : d * η = d) (hd' : η * d' = d') :
    d * fold η x * d' = d * x * d' := by
  unfold fold
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    show d * (η * x * η) * d' = (d * η) * x * (η * d') by noncomm_ring, hd, hd', ← two_smul ℝ,
    smul_smul]
  norm_num

/-- `Analysis.FoldBit.fold` is the fold with `η = Z`. -/
theorem foldBit_is_fold (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    ObeliskV6.Analysis.FoldBit.fold ρ = fold ObeliskV6.Analysis.FoldBit.Z ρ := by
  unfold fold ObeliskV6.Analysis.FoldBit.fold
  rfl

end ObeliskV6.Analysis.Information.FoldChannel
