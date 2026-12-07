import Mathlib
import ObeliskV6.Analysis.V3.CoherentMixture

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ApexEmbedding.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The apex-enriched state space: embedding, ledger, silence, damping floor, mixtures, transfers

Not canon. This machine-checks the finite-dimensional algebra the adopted apex realization of A relies on
(`theory/dynamics/apex-reference-extension.md` §7, `engine/coherent_bridge/apex_engine.py`,
`obelisk_system.py`, `constitutive_memory.py`, `constitutive_mixture.py`). The state space is `d`-dimensional;
the cell space is `n`-dimensional and enters through an isometric embedding `J` (`Jᴴ J = 1`; the engine uses
`J = [I; 0]`). Analytic facts about the apex extension itself (deficiency indices, the closed form, the
negative mode) are NOT here: they are hand proofs in the theory note.

## What is proved

1. `lift_sum`, `lift_parseval`: lifting is linear, so effects summing to `P` lift to effects summing to `J P Jᴴ`.
   `lift_idempotent`: the lifted cell projector is a projector.
2. `ledger`: `Tr(R A) + Tr(R (B − A)) = Tr(R B)`; with `A = P_c`, `B = Π` this is the intensity ledger
   (cell intensities + non-cell intensity = total), with nothing redistributed.
3. `lifted_activity`: `(J u)ᴴ R (J v) = uᴴ (Jᴴ R J) v`: a lifted port reads the compressed state.
4. `silence_right`, `silence_left`: for `R ⪰ 0`, zero activity `uᴴ R u = 0` forces zero coactivity with every
   vector, on either side. (One-way: two active endpoints can still have zero coactivity.)
5. `damping_floor`: if the cell block satisfies `Re xᴴ K_c x ≥ κ |x|²`, the enriched block-diagonal damping
   `fromBlocks K_c 0 0 (k I)` satisfies `Re xᴴ K x ≥ min(κ, k) |x|²` on the whole support.
6. `aggregate_posSemidef`, `aggregate_coactivity`: the mixture's aggregate moment
   `R = Σ w_k (m_k m_kᴴ + C_k)` is `⪰ 0` for `w ≥ 0`, `C_k ⪰ 0`, and every coactivity is the weighted sum of the
   components' coactivities (the common-z write uses the full aggregate moment).
7. `transfer_coactivity`: for an isometric transfer `Tᴴ T = 1`, if the carried ports are the new ports
   (`v = T u`) the coactivity of the transferred state `T R Tᴴ` equals the old one. This is the exact condition
   the engine's relationship guard checks; a lossy transfer (`Tᴴ T ≠ 1`) is not covered.
8. `step_posSemidef`: a Gaussian step `X P Xᴴ + Q` keeps the covariance `⪰ 0` for any transition `X`.
-/

set_option linter.unusedSectionVars false

namespace ObeliskV3M.ApexEmbedding

open Matrix
open scoped ComplexOrder

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-! ## 1–2. Lifted effects and the intensity ledger -/

theorem lift_sum {ι : Type*} (s : Finset ι) (J : Matrix d n ℂ) (E : ι → Matrix n n ℂ) :
    (∑ e ∈ s, J * E e * Jᴴ) = J * (∑ e ∈ s, E e) * Jᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem lift_parseval {ι : Type*} (s : Finset ι) (J : Matrix d n ℂ) (E : ι → Matrix n n ℂ)
    (P : Matrix n n ℂ) (hE : ∑ e ∈ s, E e = P) :
    (∑ e ∈ s, J * E e * Jᴴ) = J * P * Jᴴ := by
  rw [lift_sum, hE]

theorem lift_idempotent (J : Matrix d n ℂ) (hJ : Jᴴ * J = 1) (P : Matrix n n ℂ) (hP : P * P = P) :
    (J * P * Jᴴ) * (J * P * Jᴴ) = J * P * Jᴴ := by
  calc (J * P * Jᴴ) * (J * P * Jᴴ) = J * P * (Jᴴ * J) * P * Jᴴ := by
        simp only [Matrix.mul_assoc]
    _ = J * (P * P) * Jᴴ := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc J P P]
    _ = J * P * Jᴴ := by rw [hP]

theorem ledger (R A B : Matrix d d ℂ) : (R * A).trace + (R * (B - A)).trace = (R * B).trace := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  ring

/-! ## 3–4. Lifted activity and silence -/

theorem lifted_activity (J : Matrix d n ℂ) (R : Matrix d d ℂ) (u v : n → ℂ) :
    star (J *ᵥ u) ⬝ᵥ (R *ᵥ (J *ᵥ v)) = star u ⬝ᵥ ((Jᴴ * R * J) *ᵥ v) := by
  rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
    Matrix.mul_assoc]

theorem silence_right (R : Matrix d d ℂ) (hR : R.PosSemidef) (u w : d → ℂ)
    (hu : star u ⬝ᵥ (R *ᵥ u) = 0) : star w ⬝ᵥ (R *ᵥ u) = 0 := by
  rw [(hR.dotProduct_mulVec_zero_iff).mp hu, dotProduct_zero]

theorem silence_left (R : Matrix d d ℂ) (hR : R.PosSemidef) (u w : d → ℂ)
    (hu : star u ⬝ᵥ (R *ᵥ u) = 0) : star u ⬝ᵥ (R *ᵥ w) = 0 := by
  have h0 : R *ᵥ u = 0 := (hR.dotProduct_mulVec_zero_iff).mp hu
  have hv : star u ᵥ* R = 0 := by
    have : star (Rᴴ *ᵥ u) = star u ᵥ* R := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hR.isHermitian.eq, h0, star_zero]
  rw [dotProduct_mulVec, hv, zero_dotProduct]

/-! ## 5. Damping floor on the whole enriched support -/

private theorem re_star_self_nonneg {k : Type*} [Fintype k] (x : k → ℂ) : 0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.le_def.mp (dotProduct_star_self_nonneg x)).1

private theorem split_dot {m : Type*} [Fintype m] (x : n ⊕ m → ℂ) (a : n → ℂ) (b : m → ℂ) :
    star x ⬝ᵥ Sum.elim a b = star (x ∘ Sum.inl) ⬝ᵥ a + star (x ∘ Sum.inr) ⬝ᵥ b := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem split_self {m : Type*} [Fintype m] (x : n ⊕ m → ℂ) :
    star x ⬝ᵥ x = star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem damping_floor {m : Type*} [Fintype m] [DecidableEq m] (Kc : Matrix n n ℂ) (κ k : ℝ)
    (hKc : ∀ x : n → ℂ, κ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (Kc *ᵥ x)).re) (x : n ⊕ m → ℂ) :
    min κ k * (star x ⬝ᵥ x).re ≤
      (star x ⬝ᵥ (fromBlocks Kc 0 0 ((k : ℂ) • (1 : Matrix m m ℂ)) *ᵥ x)).re := by
  rw [fromBlocks_mulVec, split_dot, split_self]
  simp only [zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec, dotProduct_smul,
    Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  set a := x ∘ Sum.inl
  set b := x ∘ Sum.inr
  have ha := re_star_self_nonneg a
  have hb := re_star_self_nonneg b
  have h1 := hKc a
  have hmk : min κ k ≤ κ := min_le_left κ k
  have hmk2 : min κ k ≤ k := min_le_right κ k
  nlinarith [mul_le_mul_of_nonneg_right hmk ha, mul_le_mul_of_nonneg_right hmk2 hb]

/-! ## 6. Mixtures: the aggregate moment -/

theorem aggregate_posSemidef {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mu : ι → d → ℂ) (C : ι → Matrix d d ℂ) (hC : ∀ i, (C i).PosSemidef) :
    (∑ i ∈ s, (w i : ℂ) • (vecMulVec (mu i) (star (mu i)) + C i)).PosSemidef := by
  refine posSemidef_sum s (fun i _ => ?_)
  exact (ObeliskV3M.CoherentMixture.state_posSemidef (mu i) (hC i)).smul
    (Complex.zero_le_real.mpr (hw i))

theorem aggregate_coactivity {ι : Type*} (s : Finset ι) (w : ι → ℂ) (Rk : ι → Matrix d d ℂ)
    (u v : d → ℂ) :
    star u ⬝ᵥ ((∑ i ∈ s, w i • Rk i) *ᵥ v) = ∑ i ∈ s, w i * (star u ⬝ᵥ (Rk i *ᵥ v)) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ## 7–8. Relationship-preserving transfer; covariance positivity under a step -/

theorem transfer_coactivity {d' : Type*} [Fintype d'] [DecidableEq d'] (T : Matrix d' d ℂ) (hT : Tᴴ * T = 1)
    (R : Matrix d d ℂ) (u v : d → ℂ) :
    star (T *ᵥ u) ⬝ᵥ ((T * R * Tᴴ) *ᵥ (T *ᵥ v)) = star u ⬝ᵥ (R *ᵥ v) := by
  rw [lifted_activity]
  have : Tᴴ * (T * R * Tᴴ) * T = (Tᴴ * T) * R * (Tᴴ * T) := by simp only [Matrix.mul_assoc]
  rw [this, hT, Matrix.one_mul, Matrix.mul_one]

theorem step_posSemidef (X P Q : Matrix d d ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (X * P * Xᴴ + Q).PosSemidef :=
  (hP.mul_mul_conjTranspose_same X).add hQ

end ObeliskV3M.ApexEmbedding
