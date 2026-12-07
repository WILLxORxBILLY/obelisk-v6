import Mathlib
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Canon.Contraction

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/MediatedAcquisition.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Mediated acquisition, loop sign, and reflection/recovery: the finite algebra

Not canon. This machine-checks the algebraic steps of three conditional results:

* `theory/dynamics/mediated-relations-and-reflection-memory.md` §1.10 (two-site potential →
  acquired association → calibrated response) and §2.11 (recovery and the cocycle limit);
* `theory/dynamics/stationary-identifiability-and-loop-sign.md` §§4–5 (hidden-variable elimination
  and its sign-reversing counterexample).

Every statement is an identity or inequality about given real numbers, maps or group elements.
None fixes a rule of change in time. The probabilistic inputs (Sheppard's orthant law, the Gibbs law,
the paired-Poisson source, uniform reference measures and their Kullback–Leibler divergences) are
**not** formalized here: they are proved by hand in the notes and checked numerically in
`engine/checks_2031/check_mediated_acquisition_and_reflection.py`.

## How the objects are represented

* A pooled or endpoint-resolved association block is four reals `K++, K+-, K-+, K--`, built as
  `λ · d1_a · J_ab · d2_b` from given gains and given mark-table entries.
* The five-setting readout is the explicit quadratic `v(g) = -(a₁g₁ + a₂g₂) + gᵀKg` with symmetric
  `K`, written out in coordinates.
* The four-site counterexample is its quadratic form, written out in coordinates.
* Logarithmic coordinates are `s = -log D(h)` and `ℓ = log(r / D(h))` on canon points `Pt ℝ Θ`,
  with canon's `swap` (Φ) and `contract` (T_c).

## What is proved

1. `five_setting_*`, `blank_removes_offset`: the five distinct settings `he₁, (h/2)e₁, he₂, (h/2)e₂,
   h(e₁+e₂)` reconstruct `a₁, a₂, K₁₁, K₂₂, K₁₂` exactly when `v(0) = 0`; a blank removes a constant.
2. `endpoint_invariant_gain_free`: `K++·K-- / (K+-·K-+) = J++·J-- / (J+-·J-+)` for any nonzero gains.
   `pooled_invariant_gain_free`: the squared-denominator ratio is gain-free when both endpoints share
   the same gains and `J+- = J-+`. `pooling_failure`: the `(1, ½), (½, 1)` example gives `16/25`
   although the true invariant is `1`. `quadratic_form_blind_to_antisymmetric`: a pooled quadratic
   readout sees only `K+- + K-+`.
3. `sign_table_*`: the mark table `¼[[1+t, 1−t], [1−t, 1+t]]` has eigenvalues `½` and `t/2`, and any
   `D J D` with positive gains is entrywise positive and indefinite when `−1 < t < 0`.
4. `two_site_inverse`, `mean_coactivity_ne_zero`: the inverse of `[[k, −c], [−c, k]]`, hence
   `E[q₁q₂ | z] = β⁻¹ c/(k² − c²)`, which is nonzero whenever `c ≠ 0`.
5. `eliminate_one_hidden`: completing the square over one hidden coordinate gives the Schur
   complement (for every real precision with `Q₄₄ ≠ 0`). `hidden_example_pos_def` and
   `hidden_example_signs`: the stated four-site precision is positive definite, the direct observed
   loop product is negative, and the effective one is positive.
6. `s_contract`, `ell_contract`, `s_swap`, `ell_swap`, `swap_contract_comm`,
   `swap_contract_swap`: `T_c(s, ℓ) = (s − log c, ℓ)`, `Φ(s, ℓ) = (s − ℓ, −ℓ)`, `ΦT_c = T_cΦ`, and
   `ΦT_cΦ = T_c` (not `T_{1/c}`).
7. `cocycle_flat_ordered`, `cocycle_flat`, `cocycle_loop`: an invertible interval cocycle is a
   coboundary `Q(a)Q(b)⁻¹`, so closed loops compose to the identity.
8. `decoder_forces_injective`, `fibre_card_le`: exact recovery from `(C(x), M(x))` forces the pair
   map to be injective, and then every fibre of `C` has at most `|M|` points.
9. `gibbs_lyapunov_defect`, `gibbs_solves_iff`: with isotropic noise `2τ I`, the candidate `τK⁻¹`
   misses the Lyapunov equation for `𝒦 = K + iH` by exactly `iτ(HK⁻¹ − K⁻¹H)`, and (for `τ ≠ 0`)
   it solves that equation iff `H` commutes with `K⁻¹`. `posdef_generator_eigenvalue_re`: if `K`
   and `H` are Hermitian and `K` is positive definite, an eigenvalue `μ` of `K + iH` with
   eigenvector `v` has `re μ = (vᴴ K v) / (vᴴ v) > 0`. Uniqueness of the Lyapunov solution is not
   proved: the spectrum of `X ↦ 𝒦 X + X 𝒦ᴴ` is not identified here.

## Not covered

Orthant probabilities, Gibbs or Poisson laws, the Lipschitz bound `π/8`, the operator-norm
perturbation lemma, volume Jacobians, KL values, every statistical (finite-sample) statement,
the spectrum of the Lyapunov map, and the reduction of a general positive definite covariance
to the diagonal case.
-/

namespace ObeliskV3M.MediatedAcquisition

open ObeliskV3
open scoped ComplexOrder

/-! ### 1. Five-setting reconstruction -/

/-- The declared quadratic readout `v(g) = -(a₁g₁ + a₂g₂) + gᵀKg` with symmetric `K`. -/
def quadV (a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ : ℝ) : ℝ :=
  -(a₁ * g₁ + a₂ * g₂) + (k₁₁ * g₁ ^ 2 + 2 * k₁₂ * g₁ * g₂ + k₂₂ * g₂ ^ 2)

theorem quadV_zero (a₁ a₂ k₁₁ k₁₂ k₂₂ : ℝ) : quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 0 = 0 := by
  unfold quadV; ring

theorem five_setting_K11 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
    2 * (quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 - 2 * quadV a₁ a₂ k₁₁ k₁₂ k₂₂ (h / 2) 0) / h ^ 2 = k₁₁ := by
  unfold quadV; field_simp; ring

theorem five_setting_a1 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
    (quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 - 4 * quadV a₁ a₂ k₁₁ k₁₂ k₂₂ (h / 2) 0) / h = a₁ := by
  unfold quadV; field_simp; ring

theorem five_setting_K22 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
    2 * (quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h - 2 * quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 (h / 2)) / h ^ 2 = k₂₂ := by
  unfold quadV; field_simp; ring

theorem five_setting_a2 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
    (quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h - 4 * quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 (h / 2)) / h = a₂ := by
  unfold quadV; field_simp; ring

theorem five_setting_K12 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
    (quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h h - quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 - quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h)
      / (2 * h ^ 2) = k₁₂ := by
  unfold quadV; field_simp; ring

/-- A constant offset `v₀` is removed by subtracting the blank (`g = 0`) reading. -/
theorem blank_removes_offset (v₀ a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ : ℝ) :
    (v₀ + quadV a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂) - (v₀ + quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 0)
      = quadV a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ := by
  rw [quadV_zero]; ring

/-! ### 2. Gain cancellation and the pooling failure -/

/-- Endpoint-resolved block `K_ab = λ d1_a J_ab d2_b`: the nonsymmetric cross-ratio is gain-free. -/
theorem endpoint_invariant_gain_free (lam d1p d1m d2p d2m jpp jpm jmp jmm : ℝ)
    (hl : lam ≠ 0) (h1 : d1p ≠ 0) (h2 : d1m ≠ 0) (h3 : d2p ≠ 0) (h4 : d2m ≠ 0)
    (hpm : jpm ≠ 0) (hmp : jmp ≠ 0) :
    (lam * d1p * jpp * d2p) * (lam * d1m * jmm * d2m) / ((lam * d1p * jpm * d2m) * (lam * d1m * jmp * d2p))
      = jpp * jmm / (jpm * jmp) := by
  field_simp

/-- Pooled block (same gains at both ends, `J+- = J-+`): `K++·K-- / K+-²` is gain-free. -/
theorem pooled_invariant_gain_free (lam ep em jpp jpm jmm : ℝ)
    (hl : lam ≠ 0) (h1 : ep ≠ 0) (h2 : em ≠ 0) (hpm : jpm ≠ 0) :
    (lam * ep * jpp * ep) * (lam * em * jmm * em) / (lam * ep * jpm * em) ^ 2 = jpp * jmm / jpm ^ 2 := by
  field_simp

/-- Zero true coupling (`J_ab = ¼`) with endpoint gains `(1, ½)` and `(½, 1)`: the true invariant is
`1`, the pooled squared-denominator ratio is `16/25`. -/
theorem pooling_failure :
    let J : ℝ := 1 / 4
    let Kpp := 1 * J * (1 / 2); let Kpm := 1 * J * 1; let Kmp := (1 / 2) * J * (1 / 2)
    let Kmm := (1 / 2) * J * 1
    Kpp = 1 / 8 ∧ Kmm = 1 / 8 ∧ (Kpm + Kmp) / 2 = 5 / 32 ∧ Kpp * Kmm / (Kpm * Kmp) = 1 ∧
      Kpp * Kmm / ((Kpm + Kmp) / 2) ^ 2 = 16 / 25 := by
  norm_num

/-- A pooled quadratic readout `g ↦ gᵀ K g` depends on `K+-` and `K-+` only through their sum. -/
theorem quadratic_form_blind_to_antisymmetric (kpp kpm kmp kmm δ g₁ g₂ : ℝ) :
    g₁ * (kpp * g₁ + (kpm + δ) * g₂) + g₂ * ((kmp - δ) * g₁ + kmm * g₂)
      = g₁ * (kpp * g₁ + kpm * g₂) + g₂ * (kmp * g₁ + kmm * g₂) := by
  ring

/-! ### 3. The sign-mark table and indefiniteness of `D J D` -/

theorem sign_table_eig_even (t : ℝ) :
    (1 + t) / 4 * 1 + (1 - t) / 4 * 1 = 1 / 2 * 1 ∧ (1 - t) / 4 * 1 + (1 + t) / 4 * 1 = 1 / 2 * 1 := by
  constructor <;> ring

theorem sign_table_eig_odd (t : ℝ) :
    (1 + t) / 4 * 1 + (1 - t) / 4 * (-1) = t / 2 * 1 ∧
      (1 - t) / 4 * 1 + (1 + t) / 4 * (-1) = t / 2 * (-1) := by
  constructor <;> ring

/-- With positive gains `η₁, η₂`, rate `λ > 0` and `−1 < t < 0`, the block `λ D J D` is entrywise
positive, yet its quadratic form is negative at `(1/η₁, −1/η₂)` and positive at `(1/η₁, 1/η₂)`. -/
theorem sign_table_indefinite (lam η₁ η₂ t : ℝ) (hl : 0 < lam) (h1 : 0 < η₁) (h2 : 0 < η₂)
    (ht1 : -1 < t) (ht0 : t < 0) :
    let kpp := lam * η₁ * ((1 + t) / 4) * η₁
    let kpm := lam * η₁ * ((1 - t) / 4) * η₂
    let kmm := lam * η₂ * ((1 + t) / 4) * η₂
    (0 < kpp ∧ 0 < kpm ∧ 0 < kmm) ∧
      kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * (-(1 / η₂)) + kmm * (1 / η₂) ^ 2 < 0 ∧
      0 < kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * (1 / η₂) + kmm * (1 / η₂) ^ 2 := by
  intro kpp kpm kmm
  have e1 : kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * (-(1 / η₂)) + kmm * (1 / η₂) ^ 2 = lam * t := by
    simp only [kpp, kpm, kmm]; field_simp; ring
  have e2 : kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * (1 / η₂) + kmm * (1 / η₂) ^ 2 = lam := by
    simp only [kpp, kpm, kmm]; field_simp; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [kpp]; have : 0 < (1 + t) / 4 := by linarith
    positivity
  · simp only [kpm]; have : 0 < (1 - t) / 4 := by linarith
    positivity
  · simp only [kmm]; have : 0 < (1 + t) / 4 := by linarith
    positivity
  · rw [e1]; nlinarith
  · rw [e2]; exact hl

/-! ### 4. Two-site inverse and the nonzero mean write force -/

/-- `[[k, −c], [−c, k]] · [[k, c], [c, k]] / (k² − c²) = I`, entrywise. -/
theorem two_site_inverse (k c : ℝ) (h : k ^ 2 - c ^ 2 ≠ 0) :
    (k * k + (-c) * c) / (k ^ 2 - c ^ 2) = 1 ∧ (k * c + (-c) * k) / (k ^ 2 - c ^ 2) = 0 ∧
      ((-c) * k + k * c) / (k ^ 2 - c ^ 2) = 0 ∧ ((-c) * c + k * k) / (k ^ 2 - c ^ 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Under the frozen-`z` Gibbs law, `E[q₁q₂ | z] = β⁻¹ c/(k² − c²)`; it vanishes only if `c = 0`. -/
theorem mean_coactivity_ne_zero (β k c : ℝ) (hβ : 0 < β) (hkc : c ^ 2 < k ^ 2) (hc : c ≠ 0) :
    β⁻¹ * (c / (k ^ 2 - c ^ 2)) ≠ 0 := by
  have : k ^ 2 - c ^ 2 ≠ 0 := by linarith
  exact mul_ne_zero (inv_ne_zero hβ.ne') (div_ne_zero hc this)

/-! ### 5. Hidden-variable elimination and the four-site counterexample -/

/-- Quadratic form of a symmetric 4 × 4 precision with entries `q i j`. -/
def form4 (q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  q₁₁ * x₁ ^ 2 + q₂₂ * x₂ ^ 2 + q₃₃ * x₃ ^ 2 + q₄₄ * x₄ ^ 2 +
    2 * (q₁₂ * x₁ * x₂ + q₁₃ * x₁ * x₃ + q₂₃ * x₂ * x₃ + q₁₄ * x₁ * x₄ + q₂₄ * x₂ * x₄ + q₃₄ * x₃ * x₄)

/-- Completing the square in the hidden coordinate `x₄`: the form equals the Schur-complement form
in `(x₁, x₂, x₃)` plus `q₄₄ (x₄ + (q₁₄x₁ + q₂₄x₂ + q₃₄x₃)/q₄₄)²`. Hence the observed marginal
precision is the Schur complement `Q_OO − Q_OH Q_HH⁻¹ Q_HO`. -/
theorem eliminate_one_hidden (q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ : ℝ) (h : q₄₄ ≠ 0) :
    form4 q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ =
      ((q₁₁ - q₁₄ ^ 2 / q₄₄) * x₁ ^ 2 + (q₂₂ - q₂₄ ^ 2 / q₄₄) * x₂ ^ 2 + (q₃₃ - q₃₄ ^ 2 / q₄₄) * x₃ ^ 2 +
        2 * ((q₁₂ - q₁₄ * q₂₄ / q₄₄) * x₁ * x₂ + (q₁₃ - q₁₄ * q₃₄ / q₄₄) * x₁ * x₃ +
          (q₂₃ - q₂₄ * q₃₄ / q₄₄) * x₂ * x₃)) +
        q₄₄ * (x₄ + (q₁₄ * x₁ + q₂₄ * x₂ + q₃₄ * x₃) / q₄₄) ^ 2 := by
  unfold form4; field_simp; ring

/-- The counterexample precision: stiffness `2`, `c₁₂ = −1/50`, `c₁₃ = c₂₃ = 3/10`, `c₁₄ = c₂₄ = 1/2`,
`c₃₄ = 0`, `Q_ij = −c_ij`. -/
noncomputable def exForm (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  form4 2 2 2 2 (1 / 50) (-(3 / 10)) (-(3 / 10)) (-(1 / 2)) (-(1 / 2)) 0 x₁ x₂ x₃ x₄

/-- Exact `LDLᵀ` of the counterexample precision. -/
theorem exForm_ldl (x₁ x₂ x₃ x₄ : ℝ) :
    exForm x₁ x₂ x₃ x₄ =
      2 * (x₁ + (1 / 100) * x₂ - (3 / 20) * x₃ - (1 / 4) * x₄) ^ 2 +
        (9999 / 5000) * (x₂ - (15 / 101) * x₃ - (25 / 101) * x₄) ^ 2 +
        (193 / 101) * (x₃ - (15 / 193) * x₄) ^ 2 + (336 / 193) * x₄ ^ 2 := by
  unfold exForm form4; ring

theorem hidden_example_pos_def (x₁ x₂ x₃ x₄ : ℝ) (hx : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0)) :
    0 < exForm x₁ x₂ x₃ x₄ := by
  rw [exForm_ldl]
  set y₁ := x₁ + (1 / 100) * x₂ - (3 / 20) * x₃ - (1 / 4) * x₄
  set y₂ := x₂ - (15 / 101) * x₃ - (25 / 101) * x₄
  set y₃ := x₃ - (15 / 193) * x₄
  by_contra hle
  push Not at hle
  have h4 : x₄ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg y₃, sq_nonneg x₄]
  have h3 : y₃ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg y₃, sq_nonneg x₄]
  have h2 : y₂ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg y₃, sq_nonneg x₄]
  have h1 : y₁ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg y₃, sq_nonneg x₄]
  apply hx
  have e3 : x₃ = 0 := by simp only [y₃] at h3; rw [h4] at h3; linarith
  have e2 : x₂ = 0 := by simp only [y₂] at h2; rw [h4, e3] at h2; linarith
  have e1 : x₁ = 0 := by simp only [y₁] at h1; rw [h4, e3, e2] at h1; linarith
  exact ⟨e1, e2, e3, h4⟩

/-- Direct observed loop `c₁₂c₁₃c₂₃ < 0`; after eliminating site 4 the effective couplings are
`c₁₂' = −1/50 + (1/2)(1/2)/2 = 21/200`, `c₁₃' = c₂₃' = 3/10`, and their product is positive. -/
theorem hidden_example_signs :
    (-(1 / 50 : ℝ)) * (3 / 10) * (3 / 10) < 0 ∧
      -((1 / 50 : ℝ) - (-(1 / 2)) * (-(1 / 2)) / 2) = 21 / 200 ∧
      -((-(3 / 10) : ℝ) - (-(1 / 2)) * 0 / 2) = 3 / 10 ∧
      0 < (21 / 200 : ℝ) * (3 / 10) * (3 / 10) := by
  norm_num

/-! ### 6. Logarithmic coordinates, Φ and T_c -/

/-- Scale coordinate `s = −log D(h)` (canon geometry 4.1). -/
noncomputable def sCoord {Θ : Type} (p : Pt ℝ Θ) : ℝ := -Real.log (D p.h)

/-- Relational coordinate `ℓ = log(r / D(h))`. -/
noncomputable def ellCoord {Θ : Type} (p : Pt ℝ Θ) : ℝ := Real.log (p.r / D p.h)

variable {Θ : Type}

theorem D_contract (c h : ℝ) : D (1 - c * (1 - h)) = c * D h := by unfold D; ring

theorem s_contract (c : ℝ) (p : Pt ℝ Θ) (hc : 0 < c) (hh : p.h < 1) :
    sCoord (contract c p) = sCoord p - Real.log c := by
  have hD : D p.h ≠ 0 := by unfold D; linarith
  simp only [sCoord, contract, D_contract]
  rw [Real.log_mul hc.ne' hD]; ring

theorem ell_contract (c : ℝ) (p : Pt ℝ Θ) (hc : 0 < c) :
    ellCoord (contract c p) = ellCoord p := by
  simp only [ellCoord, contract, D_contract]
  rw [mul_div_mul_left _ _ hc.ne']

theorem s_swap (p : Pt ℝ Θ) (hr : 0 < p.r) (hh : p.h < 1) :
    sCoord (swap p) = sCoord p - ellCoord p := by
  have hD : D p.h ≠ 0 := by unfold D; linarith
  have hsr : D (swap p).h = p.r := by simp [swap, D]
  simp only [sCoord, ellCoord, hsr]
  rw [Real.log_div hr.ne' hD]; ring

theorem ell_swap (p : Pt ℝ Θ) (hr : 0 < p.r) (hh : p.h < 1) :
    ellCoord (swap p) = -ellCoord p := by
  have hD : D p.h ≠ 0 := by unfold D; linarith
  have hsr : D (swap p).h = p.r := by simp [swap, D]
  have hsD : (swap p).r = D p.h := by simp [swap, D]
  simp only [ellCoord, hsr, hsD]
  rw [Real.log_div hD hr.ne', Real.log_div hr.ne' hD]; ring

/-- `Φ T_c = T_c Φ` on all of `Pt`. -/
theorem swap_contract_comm (c : ℝ) (p : Pt ℝ Θ) : swap (contract c p) = contract c (swap p) := by
  simp only [swap, contract]; congr 1 <;> ring

/-- Conjugating `T_c` by Φ returns `T_c` itself: reflection does not invert apex contraction. -/
theorem swap_contract_swap (c : ℝ) (p : Pt ℝ Θ) : swap (contract c (swap p)) = contract c p := by
  rw [← swap_contract_comm, swap_swap]

/-! ### 7. Endpoint cocycles are flat -/

/-- Interval cocycle on a preorder with a least element `o`: if `U a b = U a c * U c b` whenever
`b ≤ c ≤ a`, then `U a b = U a o * (U b o)⁻¹` for every `b ≤ a`. -/
theorem cocycle_flat_ordered {G ι : Type} [Group G] [Preorder ι] (U : ι → ι → G) (o : ι)
    (ho : ∀ x, o ≤ x) (hU : ∀ a b c, b ≤ c → c ≤ a → U a b = U a c * U c b) (a b : ι) (hab : b ≤ a) :
    U a b = U a o * (U b o)⁻¹ := by
  have := hU a o b (ho b) hab
  rw [this, mul_inv_cancel_right]

/-- All-triples cocycle: `U a b = Q a * (Q b)⁻¹` with `Q a = U a o`. -/
theorem cocycle_flat {G ι : Type} [Group G] (U : ι → ι → G) (hU : ∀ a b c, U a b = U a c * U c b)
    (o a b : ι) : U a b = U a o * (U b o)⁻¹ := by
  have hbb : U b b = 1 := by
    have := hU b b b
    exact (mul_eq_left.mp this.symm)
  have hob : U o b = (U b o)⁻¹ := by
    have := hU b b o
    rw [hbb] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  rw [hU a b o, hob]

/-- Closed loops of an all-triples cocycle compose to the identity: no path memory. -/
theorem cocycle_loop {G ι : Type} [Group G] (U : ι → ι → G) (hU : ∀ a b c, U a b = U a c * U c b)
    (a b c : ι) : U a b * U b c * U c a = 1 := by
  rw [← hU a c b, ← hU a a c]
  exact mul_eq_left.mp (hU a a a).symm

/-! ### 8. Exact recovery needs injectivity and fibre-sized side memory -/

theorem decoder_forces_injective {X Z M : Type} (C : X → Z) (Mf : X → M) (dec : Z × M → X)
    (hdec : ∀ x, dec (C x, Mf x) = x) : Function.Injective (fun x => (C x, Mf x)) := by
  intro x y hxy
  have := congrArg dec hxy
  simpa [hdec] using this

theorem fibre_card_le {X Z M : Type} [Fintype X] [Fintype M] [DecidableEq Z] (C : X → Z) (Mf : X → M)
    (hinj : Function.Injective (fun x => (C x, Mf x))) (z : Z) :
    (Finset.univ.filter (fun x => C x = z)).card ≤ Fintype.card M := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Mf (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  exact hinj (Prod.ext (hx.trans hy.symm) hxy)

/-! ### 9. Gibbs inverse versus the Lyapunov equation with a Hamiltonian -/

/-- For `𝒦 = K + iH` (not canon's `A`) and isotropic noise `2τ I`, the Gibbs candidate `τK⁻¹` satisfies
`𝒦(τK⁻¹) + (τK⁻¹)(K − iH) = 2τ I + iτ(H K⁻¹ − K⁻¹ H)`. Hermiticity is not used. The engine's
adjoint is `K − iH` only because it hermitizes `K` and `H` before the step. -/
theorem gibbs_lyapunov_defect {n : Type} [Fintype n] [DecidableEq n] (K H : Matrix n n ℂ)
    (hK : IsUnit K.det) (τ : ℂ) :
    (K + Complex.I • H) * (τ • K⁻¹) + (τ • K⁻¹) * (K - Complex.I • H)
      = (2 * τ) • (1 : Matrix n n ℂ) + (Complex.I * τ) • (H * K⁻¹ - K⁻¹ * H) := by
  have h1 : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK
  have h2 : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, h1, h2, smul_sub, smul_smul]
  module

/-- For `τ ≠ 0`, `τK⁻¹` solves the isotropic Lyapunov equation iff `[H, K⁻¹] = 0`.
`posdef_generator_eigenvalue_re` is the real-part step toward uniqueness. It does not prove
that the solution is the only one. -/
theorem gibbs_solves_iff {n : Type} [Fintype n] [DecidableEq n] (K H : Matrix n n ℂ)
    (hK : IsUnit K.det) (τ : ℂ) (hτ : τ ≠ 0) :
    (K + Complex.I • H) * (τ • K⁻¹) + (τ • K⁻¹) * (K - Complex.I • H)
      = (2 * τ) • (1 : Matrix n n ℂ) ↔ H * K⁻¹ = K⁻¹ * H := by
  constructor
  · intro hsolve
    have hdef := gibbs_lyapunov_defect K H hK τ
    have hsum : (2 * τ) • (1 : Matrix n n ℂ)
        = (2 * τ) • (1 : Matrix n n ℂ) + (Complex.I * τ) • (H * K⁻¹ - K⁻¹ * H) :=
      hsolve.symm.trans hdef
    have hsub := congrArg (fun M : Matrix n n ℂ => M - (2 * τ) • (1 : Matrix n n ℂ)) hsum
    rw [sub_self, add_sub_cancel_left] at hsub
    have h0 : (Complex.I * τ) • (H * K⁻¹ - K⁻¹ * H) = 0 := hsub.symm
    rcases smul_eq_zero.mp h0 with hc | hm
    · exact absurd hc (mul_ne_zero Complex.I_ne_zero hτ)
    · exact sub_eq_zero.mp hm
  · intro hcomm
    simpa [hcomm] using gibbs_lyapunov_defect K H hK τ

section

open scoped ComplexOrder Matrix

/-- If `K` and `H` are Hermitian and `K` is positive definite, an eigenvalue `μ` of
`𝒦 = K + iH` with eigenvector `v ≠ 0` satisfies `(re μ : ℂ) = (vᴴ K v) / (vᴴ v)` and
`0 < re μ`. Here `vᴴ M v` is `star v ⬝ᵥ (M *ᵥ v)`, and `vᴴ v` is the squared Euclidean norm.
Hermiticity makes `vᴴ K v` and `vᴴ H v` real, so the imaginary Hamiltonian drops out of the
real part, and positive-definiteness makes that real part positive.

This is the Rayleigh step of the hand uniqueness argument. It does not identify the spectrum
of the Lyapunov map `X ↦ 𝒦 X + X 𝒦ᴴ`, and it does not transport the diagonal-covariance
quotient across `Matrix.IsHermitian.spectral_theorem`. -/
theorem posdef_generator_eigenvalue_re {n : Type} [Fintype n]
    (K H : Matrix n n ℂ) (hK : K.PosDef) (hH : H.IsHermitian)
    {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : (K + Complex.I • H) *ᵥ v = μ • v) :
    (μ.re : ℂ) = (star v ⬝ᵥ (K *ᵥ v)) / (star v ⬝ᵥ v) ∧ 0 < μ.re := by
  let qK : ℂ := star v ⬝ᵥ (K *ᵥ v)
  let qH : ℂ := star v ⬝ᵥ (H *ᵥ v)
  let nv : ℂ := star v ⬝ᵥ v
  have hqK_im : RCLike.im qK = 0 := hK.isHermitian.im_star_dotProduct_mulVec_self v
  have hqH_im : RCLike.im qH = 0 := hH.im_star_dotProduct_mulVec_self v
  have hnv_pos : 0 < nv := Matrix.dotProduct_star_self_pos_iff.mpr hv
  have hnv_re : 0 < RCLike.re nv := (RCLike.pos_iff.mp hnv_pos).1
  have hnv_im : RCLike.im nv = 0 := (RCLike.pos_iff.mp hnv_pos).2
  have hnv_ne : nv ≠ 0 := hnv_pos.ne'
  have hqK_zim : qK.im = 0 := by rw [← RCLike.im_eq_complex_im]; exact hqK_im
  have hqH_zim : qH.im = 0 := by rw [← RCLike.im_eq_complex_im]; exact hqH_im
  have hnv_zim : nv.im = 0 := by rw [← RCLike.im_eq_complex_im]; exact hnv_im
  have hqK_coe : qK = (qK.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hqK_zim)).symm
  have hqH_coe : qH = (qH.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hqH_zim)).symm
  have hnv_coe : nv = (nv.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hnv_zim)).symm
  have hsplit : μ = qK / nv + Complex.I * (qH / nv) := by
    have hdot : star v ⬝ᵥ ((K + Complex.I • H) *ᵥ v) = μ * nv := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hleft : star v ⬝ᵥ ((K + Complex.I • H) *ᵥ v) = qK + Complex.I * qH := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [← mul_div_cancel_right₀ μ hnv_ne, ← hdot, hleft, add_div, mul_div_assoc]
  have hqK_div : qK / nv = (qK.re : ℂ) / nv.re := by
    conv_lhs => rw [hqK_coe, hnv_coe]
  have hqH_div : qH / nv = (qH.re : ℂ) / nv.re := by
    conv_lhs => rw [hqH_coe, hnv_coe]
  have him : ((qH.re : ℂ) / nv.re).im = 0 := by
    rw [← Complex.ofReal_div]
    exact Complex.ofReal_im _
  have hreK : (qK / nv).re = qK.re / nv.re := by
    rw [hqK_div, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre : μ.re = qK.re / nv.re := by
    have hμre := congrArg Complex.re hsplit
    rw [Complex.add_re, Complex.I_mul_re, hqH_div, him, neg_zero, add_zero, hreK] at hμre
    exact hμre
  have hqK_re : 0 < qK.re := by
    rw [← RCLike.re_eq_complex_re]
    exact hK.re_dotProduct_pos hv
  have hnv_re' : 0 < nv.re := by
    rw [← RCLike.re_eq_complex_re]
    exact hnv_re
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun r : ℝ => (r : ℂ)) hre).trans
      ((Complex.ofReal_div qK.re nv.re).trans hqK_div.symm)
  · rw [hre]
    exact div_pos hqK_re hnv_re'

end

/-- Rearrangement. For Hermitian `K` and `H`, stationarity `(K+iH)Σ + Σ(K−iH) = D` is the real
Sylvester equation `KΣ + ΣK = D − i[H, Σ]`. Failure of `Σ ∝ K⁻¹` is not failure of this equation. -/
theorem stationary_coupling_rearrangement {n : Type} [Fintype n] [DecidableEq n]
    (K H C D : Matrix n n ℂ) :
    (K + Complex.I • H) * C + C * (K - Complex.I • H) = D ↔
      K * C + C * K = D - Complex.I • (H * C - C * H) := by
  constructor
  · intro h
    have hcalc :
        (K + Complex.I • H) * C + C * (K - Complex.I • H)
          = K * C + C * K + Complex.I • (H * C - C * H) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      module
    rw [hcalc] at h
    have := congrArg (fun M => M - Complex.I • (H * C - C * H)) h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  · intro h
    have hcalc :
        (K + Complex.I • H) * C + C * (K - Complex.I • H)
          = K * C + C * K + Complex.I • (H * C - C * H) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      module
    rw [hcalc, h]
    module

/-- In a basis where `Σ = diag(s)` with `s i > 0`, each entry of a Hermitian `K` is the
corresponding entry of `KΣ + ΣK` divided by `s i + s j`. The denominator never vanishes, so `K`
is the unique Hermitian solution. -/
theorem coupling_entries_from_diagonal_covariance {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ i, 0 < s i) (i j : n) :
    ((K * Matrix.diagonal (fun k => (s k : ℂ)) + Matrix.diagonal (fun k => (s k : ℂ)) * K) i j)
        / ((s i + s j : ℝ) : ℂ)
      = K i j := by
  have hden : ((s i + s j : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos (hs i) (hs j)))
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have : K i j * (s j : ℂ) + (s i : ℂ) * K i j = ((s i + s j : ℝ) : ℂ) * K i j := by
    push_cast
    ring
  rw [this]
  field_simp

/-- Two Hermitian matrices with the same `KΣ + ΣK`, for `Σ = diag(s)` and `s i > 0`, are equal. -/
theorem coupling_unique_for_diagonal_covariance {n : Type} [Fintype n] [DecidableEq n]
    (K₁ K₂ : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ i, 0 < s i)
    (h : K₁ * Matrix.diagonal (fun k => (s k : ℂ)) + Matrix.diagonal (fun k => (s k : ℂ)) * K₁
        = K₂ * Matrix.diagonal (fun k => (s k : ℂ)) + Matrix.diagonal (fun k => (s k : ℂ)) * K₂) :
    K₁ = K₂ := by
  ext i j
  have h1 := coupling_entries_from_diagonal_covariance K₁ s hs i j
  have h2 := coupling_entries_from_diagonal_covariance K₂ s hs i j
  have := congrFun (congrFun h i) j
  rw [← h1, ← h2, this]

/-! A 2×2 witness. `Σ = diag(1, 2)` and `H = [[0,1],[1,0]]` do not commute, so `Σ` is not a
scalar multiple of `K⁻¹` for `K = [[1, 1/2],[1/2, 1]]`. The Sylvester quotient still returns `K`. -/

def witnessCov : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]

def witnessCoupling : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1/2; 1/2, 1]

def witnessHamiltonian : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

theorem witness_hamiltonian_does_not_commute :
    (witnessHamiltonian * witnessCov) 0 1 ≠ (witnessCov * witnessHamiltonian) 0 1 := by
  simp [witnessHamiltonian, witnessCov, Matrix.mul_apply, Fin.sum_univ_two]

theorem witness_naive_inverse_is_not_the_coupling :
    witnessCoupling 1 1 ≠ (1 : ℚ) / 2 := by
  simp [witnessCoupling]

theorem witness_sylvester_recovers_the_coupling :
    (witnessCoupling * witnessCov + witnessCov * witnessCoupling) 0 1 / (1 + 2)
      = witnessCoupling 0 1 := by
  simp [witnessCoupling, witnessCov, Matrix.add_apply]
  norm_num

end ObeliskV3M.MediatedAcquisition
