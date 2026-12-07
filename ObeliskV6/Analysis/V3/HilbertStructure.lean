import Mathlib
import ObeliskV6.Analysis.V3.PolarBridge

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/HilbertStructure.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Hilbert-space structure: G-weighted isometry, the 45° joint sector, whitened roughness, soft prior

Not canon. This machine-checks four statements from
`theory/lenses/hilbert-space-and-cell-configuration.md`, including the soft-prior bias–variance law
of §7, and the roughness quadratic of `theory/dynamics/learned-hamiltonian-and-roughness.md` §2.

## How the objects are represented

* Complex matrices and vectors, as in `PolarBridge`. `nsq v = ∑ ‖vᵢ‖²` is the squared norm, and
  `star u ⬝ᵥ v` the inner product. `star v ⬝ᵥ v = nsq v` (`star_dot_self`).
* The polar data are `PolarBridge.PolarData`. A joint state lives on `T ⊕ m`, written
  `Sum.elim x a`.
* The pseudo-inverse `S⁺` is any matrix `Sp`. For the Hermitian `S⁺`, `L = S⁺ A S⁺`.
* The soft-prior risk is a real function of the shrinkage weight `α`.

## What is proved

1. `inner_mulVec`: `⟨B c, B e⟩ = ⟨c, G e⟩` with `G = B†B`. `readout_decode`: for `x = Q a` with
   `a` on the active space, `Q† x = a` (decoding) while `B† x = S a` (native readout).
2. `sector_norms`, `sector_ratio`, `sector_cos`: for `z = (Q a, a)` with `Q†Q a = a`,
   `‖Q a‖² = ‖a‖²` and `‖z‖² = 2‖a‖²`. Hence `‖Q a‖²/‖z‖² = 1/2`, and the angle between `z` and
   its exterior part `(0, a)` has cosine `1/√2`.
3. `whitened_quadratic`: for `c = S⁺ a`, `c† A c = a† L a` with `L = (S⁺)† A S⁺`.
   `whitened_psd`: `L` is positive semidefinite whenever `A` is.
4. `risk`: `R(α) = dτ² + (1 − α)² E⊥ + α² (D − d) τ²`.
   * `hard_lt_full_iff`: `R(0) < R(1) ↔ E⊥ < (D − d) τ²`.
   * `risk_sub_alphaStar`: `R(α) − R(α*) = (E⊥ + (D − d)τ²)(α − α*)²`.
   * For `τ² > 0`, `E⊥ > 0` and `D > d`: `alphaStar_mem` gives `α* ∈ (0, 1)`, `alphaStar_optimal`
     gives `R(α*) ≤ R(α)` for all real `α`, `alphaStar_unique` gives uniqueness, and
     `alphaStar_strict` gives a strict improvement on both `R(0)` and `R(1)`.

## What is not covered

* The statistical model behind `R(α)` (isotropic noise, the risk computation). This file starts from
  the risk formula.
* Constructing `S⁺`; any matrix works for the quadratic identity.
-/

namespace ObeliskV3M.HilbertStructure

open Matrix
open scoped ComplexOrder
open ObeliskV3M.PolarBridge

/-! ## Norms -/

/-- Squared norm of a complex vector. -/
noncomputable def nsq {n : Type*} [Fintype n] (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem star_dot_self {n : Type*} [Fintype n] (v : n → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, nsq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem nsq_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem nsq_elim {T m : Type*} [Fintype T] [Fintype m] (x : T → ℂ) (a : m → ℂ) :
    nsq (Sum.elim x a) = nsq x + nsq a := by
  simp [nsq, Fintype.sum_sum_type]

theorem star_elim {T m : Type*} (x : T → ℂ) (a : m → ℂ) :
    star (Sum.elim x a) = Sum.elim (star x) (star a) := by
  funext i
  cases i <;> rfl

variable {T m : Type*} [Fintype T] [Fintype m]

/-! ## 1. The G-weighted isometry, readout and decoding -/

/-- **Native G-weighted isometry.** `⟨B c, B e⟩ = ⟨c, G e⟩` with `G = B†B`. -/
theorem inner_mulVec (B : Matrix T m ℂ) (c e : m → ℂ) :
    star (B *ᵥ c) ⬝ᵥ (B *ᵥ e) = star c ⬝ᵥ ((Bᴴ * B) *ᵥ e) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- **Readout versus decoding.** For `x = Q a` with `a` on the active space, decoding gives back
`Q† x = a`, while the native readout returns `B† x = S a`. -/
theorem readout_decode (d : PolarData T m) (a : m → ℂ) (ha : d.Pc *ᵥ a = a) :
    d.Qᴴ *ᵥ (d.Q *ᵥ a) = a ∧ d.Bᴴ *ᵥ (d.Q *ᵥ a) = d.S *ᵥ a := by
  constructor
  · rw [mulVec_mulVec, d.hPc, ha]
  · rw [mulVec_mulVec, d.BH_mul_Q]

/-! ## 2. The 45° joint sector -/

/-- For `z = (Q a, a)` with `Q†Q a = a`: `‖Q a‖² = ‖a‖²` and `‖z‖² = 2‖a‖²`. -/
theorem sector_norms (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Qᴴ * Q) *ᵥ a = a) :
    nsq (Q *ᵥ a) = nsq a ∧ nsq (Sum.elim (Q *ᵥ a) a) = 2 * nsq a := by
  have h1 : nsq (Q *ᵥ a) = nsq a := by
    have h := star_dot_self (Q *ᵥ a)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ha, star_dot_self] at h
    exact_mod_cast h.symm
  refine ⟨h1, ?_⟩
  rw [nsq_elim, h1]
  ring

/-- The interior half carries exactly half the joint weight: `‖Q a‖² / ‖z‖² = 1/2`. -/
theorem sector_ratio (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Qᴴ * Q) *ᵥ a = a)
    (ha0 : nsq a ≠ 0) : nsq (Q *ᵥ a) / nsq (Sum.elim (Q *ᵥ a) a) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := sector_norms Q a ha
  rw [h1, h2]
  field_simp

/-- **The 45° angle.** The paired state `z = (Q a, a)` makes the angle with cosine `1/√2` with its
exterior part `(0, a)`. -/
theorem sector_cos (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Qᴴ * Q) *ᵥ a = a) (ha0 : 0 < nsq a) :
    (star (Sum.elim (Q *ᵥ a) a) ⬝ᵥ Sum.elim (0 : T → ℂ) a).re
        / (Real.sqrt (nsq (Sum.elim (Q *ᵥ a) a)) * Real.sqrt (nsq (Sum.elim (0 : T → ℂ) a)))
      = 1 / Real.sqrt 2 := by
  have hz := (sector_norms Q a ha).2
  have h0 : nsq (Sum.elim (0 : T → ℂ) a) = nsq a := by
    rw [nsq_elim]
    simp [nsq]
  have hinner : (star (Sum.elim (Q *ᵥ a) a) ⬝ᵥ Sum.elim (0 : T → ℂ) a).re = nsq a := by
    rw [star_elim, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add, star_dot_self,
      Complex.ofReal_re]
  rw [hinner, hz, h0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
    Real.mul_self_sqrt ha0.le]
  have hs : 0 < Real.sqrt 2 := by positivity
  field_simp

/-! ## 3. Whitened roughness -/

/-- **Whitened roughness quadratic.** For `c = S⁺ a`, `c† A c = a† L a` with `L = (S⁺)† A S⁺`. -/
theorem whitened_quadratic {n : Type*} [Fintype n] (A Sp : Matrix n n ℂ) (a : n → ℂ) :
    star (Sp *ᵥ a) ⬝ᵥ (A *ᵥ (Sp *ᵥ a)) = star a ⬝ᵥ ((Spᴴ * A * Sp) *ᵥ a) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- `L = (S⁺)† A S⁺` is positive semidefinite whenever `A` is. -/
theorem whitened_psd {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (Sp : Matrix n n ℂ) : (Spᴴ * A * Sp).PosSemidef :=
  hA.conjTranspose_mul_mul_same Sp

/-- For Hermitian `S⁺`, `L = S⁺ A S⁺` is positive semidefinite whenever `A` is. -/
theorem whitened_psd_herm {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {Sp : Matrix n n ℂ} (hSp : Spᴴ = Sp) : (Sp * A * Sp).PosSemidef := by
  simpa [hSp] using hA.conjTranspose_mul_mul_same Sp

/-! ## 4. The soft-prior bias–variance law -/

/-- Soft-prior risk `R(α) = dτ² + (1 − α)² E⊥ + α² (D − d) τ²`, with `τsq = τ²` and `E = E⊥`. -/
def risk (d D τsq E α : ℝ) : ℝ := d * τsq + (1 - α) ^ 2 * E + α ^ 2 * (D - d) * τsq

/-- The hard prior beats unrestricted estimation iff the lost signal is below the avoided noise. -/
theorem hard_lt_full_iff (d D τsq E : ℝ) :
    risk d D τsq E 0 < risk d D τsq E 1 ↔ E < (D - d) * τsq := by
  simp only [risk]
  constructor <;> intro h <;> nlinarith [h]

/-- The optimal shrinkage weight `α* = E⊥ / (E⊥ + (D − d) τ²)`. -/
noncomputable def alphaStar (d D τsq E : ℝ) : ℝ := E / (E + (D - d) * τsq)

/-- `R(α) − R(α*) = (E⊥ + (D − d) τ²)(α − α*)²`. -/
theorem risk_sub_alphaStar {d D τsq E : ℝ} (hsum : E + (D - d) * τsq ≠ 0) (α : ℝ) :
    risk d D τsq E α - risk d D τsq E (alphaStar d D τsq E)
      = (E + (D - d) * τsq) * (α - alphaStar d D τsq E) ^ 2 := by
  have key : ∀ V : ℝ, E + V ≠ 0 →
      ((1 - α) ^ 2 * E + α ^ 2 * V) - ((1 - E / (E + V)) ^ 2 * E + (E / (E + V)) ^ 2 * V)
        = (E + V) * (α - E / (E + V)) ^ 2 := by
    intro V hV
    have hx : E / (E + V) * (E + V) = E := div_mul_cancel₀ E hV
    linear_combination (2 * α - 2 * (E / (E + V))) * hx
  simp only [risk, alphaStar]
  linear_combination key ((D - d) * τsq) hsum

variable {d D τsq E : ℝ}

theorem sum_pos (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) : 0 < E + (D - d) * τsq := by
  have : 0 < (D - d) * τsq := mul_pos (sub_pos.mpr hDd) hτ
  linarith

/-- `α* ∈ (0, 1)`. -/
theorem alphaStar_mem (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) :
    0 < alphaStar d D τsq E ∧ alphaStar d D τsq E < 1 := by
  have hV : 0 < (D - d) * τsq := mul_pos (sub_pos.mpr hDd) hτ
  have hS := sum_pos hτ hE hDd
  refine ⟨div_pos hE hS, ?_⟩
  rw [alphaStar, div_lt_one hS]
  linarith

/-- `α*` minimizes the risk over all real `α`. -/
theorem alphaStar_optimal (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) (α : ℝ) :
    risk d D τsq E (alphaStar d D τsq E) ≤ risk d D τsq E α := by
  have hS := sum_pos hτ hE hDd
  have h := risk_sub_alphaStar hS.ne' α
  have : 0 ≤ (E + (D - d) * τsq) * (α - alphaStar d D τsq E) ^ 2 := by positivity
  linarith

/-- `α*` is the only minimizer. -/
theorem alphaStar_unique (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) (α : ℝ)
    (h : risk d D τsq E α = risk d D τsq E (alphaStar d D τsq E)) : α = alphaStar d D τsq E := by
  have hS := sum_pos hτ hE hDd
  have hx := risk_sub_alphaStar hS.ne' α
  rw [h, sub_self] at hx
  have hsq : (α - alphaStar d D τsq E) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hx.symm with h0 | h0
    · exact absurd h0 hS.ne'
    · exact h0
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)

/-- `α*` strictly beats both the hard prior `α = 0` and unrestricted estimation `α = 1`. -/
theorem alphaStar_strict (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) :
    risk d D τsq E (alphaStar d D τsq E) < risk d D τsq E 0 ∧
      risk d D τsq E (alphaStar d D τsq E) < risk d D τsq E 1 := by
  have hS := sum_pos hτ hE hDd
  obtain ⟨h0, h1⟩ := alphaStar_mem hτ hE hDd
  have e0 := risk_sub_alphaStar hS.ne' 0
  have e1 := risk_sub_alphaStar hS.ne' 1
  have p0 : 0 < (E + (D - d) * τsq) * (0 - alphaStar d D τsq E) ^ 2 := by
    have : (0 - alphaStar d D τsq E) ^ 2 > 0 := by
      have : 0 - alphaStar d D τsq E ≠ 0 := by linarith
      positivity
    positivity
  have p1 : 0 < (E + (D - d) * τsq) * (1 - alphaStar d D τsq E) ^ 2 := by
    have : (1 - alphaStar d D τsq E) ^ 2 > 0 := by
      have : 1 - alphaStar d D τsq E ≠ 0 := by linarith
      positivity
    positivity
  constructor <;> linarith

end ObeliskV3M.HilbertStructure
