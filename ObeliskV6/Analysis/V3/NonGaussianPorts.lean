import Mathlib
import ObeliskV6.Analysis.V3.CoherentMixture

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/NonGaussianPorts.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Non-Gaussian coherent mixtures: counting, the parity cube, port design, reduction

Not canon. This machine-checks the finite algebra behind
`theory/dynamics/non-gaussian-coherent-mixtures-and-active-ports.md` (status `candidate-model`).
Every statement is an identity or inequality about given numbers, vectors or matrices. None fixes
a rule of change in time; where a statement mentions two successive readings it is read as "for any
two readings with these parameters".

## How the objects are represented

* Count likelihoods are the real numbers `exp(−q) qⁿ / n!` for an intensity `q ≥ 0`. A finitely
  supported prior is a `Finset` of intensities `q i` with weights `w i`.
* Field amplitudes, ports and covariances are as in `ObeliskV3M.CoherentMixture`: complex
  vectors `k → ℂ`, `star b ⬝ᵥ v` for `⟨b, v⟩`, `vecMulVec m (star m)` for `m m†`, PSD matrices `C`.
* The parity cube is the list of the eight sign triples `ℤ × ℤ × ℤ`, split into `Splus`
  (`x₁x₂x₃ = 1`) and `Sminus` (`x₁x₂x₃ = −1`). A "statistic" is any function on triples; class
  averages are list sums divided by 4.
* Port-design quantities are real scalars: prior variances `p`, noise `ν`, tap parameter `ζ`,
  eigenvalues `λ` with weights `π`.

## What is proved

1. **Counting.** `robbins_pointwise`, `robbins_finite` (Robbins' identity for any finitely
   supported prior), `same_port_counts_sufficient` (product of two same-port likelihoods depends on
   the intensity only through the total count), `mixture_silence` (zero mixture port intensity
   forces `⟨b, m_i⟩ = 0` and `C_i b = 0` in every positive-weight component), `noclick_port_mean`
   (`H μ₀ = S⁻¹ H μ` for the no-click mean).
2. **Parity cube.** `sminus_eq_neg`, `splus_parity`, `sminus_parity`, `parity_partition`,
   `even_statistic_blind`, `pair_products_equal`, `separation_is_top_walsh`, `linear_moments`,
   `triple_port_product`, `posterior_mean_cubic` (class sums of `Π xᵢ/(1+ν)`),
   `native_triple_product_perm` (class sums of `Π_j (M x)_j` are `±4 perm M`).
3. **Port design.** `trace_reduction_le`, `zeta_schedules`, `zeta_star_foc`,
   `helstrom_ge_quarter`, and the declared-port counterexample `declared_port_eig_quotient`,
   `declared_port_trace_quotient`, `counterexample_blocks` (for the stated `4 × 4` matrix the
   EIG-best and the trace-reduction-best directions in the plane `(q₁, p₁)` differ).
4. **Reduction.** `ring_cancel`, `ring_phase_moment_vanishes`, `merge_second_moment`,
   `runnalls_trace`, `predictive_merge_commutes` (the predictive variance of a merged component
   equals the moment-matched merge of the components' predictive variances).

## What is not covered

* Gaussian conditioning, coherent states, Fock space, the beam-splitter dilation and the Poisson
  count law are used, not formalized. So are Helstrom's theorem, the joint convexity of KL, the
  `W₂` coupling bound, mutual information and the Kolchinsky–Tracey bounds.
* Integrals: Robbins is proved for finitely supported priors only; the general case is linearity
  of the integral, a hand step.
* The non-Gaussianity of the click posterior, the Laguerre law, the ring KL formula, the
  staircase energy bounds and the truncation certificate for count information are hand proofs
  with numerical or exact-rational checks in `engine/coherent_bridge/test_non_gaussian_ports.py`.
-/

namespace ObeliskV3M.NonGaussianPorts

open Matrix Finset Real
open scoped ComplexOrder

/-! ## §1 Counting -/

/-- Pointwise Robbins step: `q · Poi(n; q) = (n+1) · Poi(n+1; q)`. -/
theorem robbins_pointwise (q : ℝ) (n : ℕ) :
    q * (Real.exp (-q) * q ^ n / n.factorial)
      = (n + 1) * (Real.exp (-q) * q ^ (n + 1) / (n + 1).factorial) := by
  rw [Nat.factorial_succ]
  push_cast
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

/-- Robbins identity for any finitely supported prior over intensities `q i` with weights `w i`:
`E[q · 1{N = n}] = (n+1) p(n+1)`, i.e. `E[q | n] = (n+1) p(n+1) / p(n)`. -/
theorem robbins_finite {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (n : ℕ) :
    ∑ i ∈ s, w i * (q i * (Real.exp (-q i) * q i ^ n / n.factorial))
      = (n + 1) * ∑ i ∈ s, w i * (Real.exp (-q i) * q i ^ (n + 1) / (n + 1).factorial) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [robbins_pointwise]
  ring

/-- The pushed-through count posterior: repeated taps on the same port with no evolution
in between multiply the likelihood into `exp(-c q) q^N`: the total count `N` is sufficient. -/
theorem same_port_counts_sufficient (q a₁ a₂ : ℝ) (n₁ n₂ : ℕ) :
    (Real.exp (-(a₁ * q)) * (a₁ * q) ^ n₁) * (Real.exp (-(a₂ * q)) * (a₂ * q) ^ n₂)
      = (a₁ ^ n₁ * a₂ ^ n₂) * (Real.exp (-((a₁ + a₂) * q)) * q ^ (n₁ + n₂)) := by
  rw [show -((a₁ + a₂) * q) = -(a₁ * q) + -(a₂ * q) by ring, Real.exp_add]
  ring

section Silence

variable {k ι : Type*} [Fintype k]

/-- **R-026 silence in a K-component mixture.** If the mixture's port intensity
`⟨b, (Σ w_i (m_i m_i† + C_i)) b⟩` vanishes, every component of positive weight has
`⟨b, m_i⟩ = 0` and `C_i b = 0`. -/
theorem mixture_silence (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (m : ι → k → ℂ) (C : ι → Matrix k k ℂ) (hC : ∀ i ∈ s, (C i).PosSemidef) (b : k → ℂ)
    (h0 : star b ⬝ᵥ ((∑ i ∈ s, (w i : ℂ) • (vecMulVec (m i) (star (m i)) + C i)) *ᵥ b) = 0) :
    ∀ i ∈ s, 0 < w i → star b ⬝ᵥ m i = 0 ∧ C i *ᵥ b = 0 := by
  set x : ι → ℂ := fun i => star b ⬝ᵥ ((vecMulVec (m i) (star (m i)) + C i) *ᵥ b) with hx
  have hxnn : ∀ i ∈ s, 0 ≤ x i := fun i hi =>
    (ObeliskV3M.CoherentMixture.state_posSemidef (m i) (hC i hi)).dotProduct_mulVec_nonneg b
  have hsum : ∑ i ∈ s, (w i : ℂ) * x i = 0 := by
    rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hterm : ∀ i ∈ s, 0 ≤ (w i : ℂ) * x i := fun i hi =>
    mul_nonneg (Complex.zero_le_real.mpr (hw i hi)) (hxnn i hi)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum
  intro i hi hwi
  have hwi' : (w i : ℂ) ≠ 0 := by exact_mod_cast hwi.ne'
  have hxi : x i = 0 := (mul_eq_zero.mp (hz i hi)).resolve_left hwi'
  exact ObeliskV3M.CoherentMixture.port_silence (m i) b (hC i hi) hxi

end Silence

section NoClick

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- **No-click contracts the port mean.** With `S = 1 + H P Hᵀ` invertible and
`μ₀ = μ − P Hᵀ S⁻¹ H μ`, the port-plane mean becomes `H μ₀ = S⁻¹ H μ`. -/
theorem noclick_port_mean (H : Matrix p n ℝ) (P : Matrix n n ℝ) (μ : n → ℝ)
    (hS : IsUnit (1 + H * P * Hᵀ).det) :
    H *ᵥ (μ - (P * Hᵀ * (1 + H * P * Hᵀ)⁻¹) *ᵥ (H *ᵥ μ)) = (1 + H * P * Hᵀ)⁻¹ *ᵥ (H *ᵥ μ) := by
  set S := 1 + H * P * Hᵀ with hSdef
  have hHPH : H * P * Hᵀ = S - 1 := by rw [hSdef]; abel
  have key : H * (P * Hᵀ * S⁻¹) = (H * P * Hᵀ) * S⁻¹ := by simp only [Matrix.mul_assoc]
  rw [mulVec_sub, mulVec_mulVec, key, hHPH, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hS,
    Matrix.one_mul, sub_mulVec, one_mulVec]
  abel

end NoClick

/-! ## §2 Order-3 parity on the cube -/

/-- The four points with `x₁x₂x₃ = +1`. -/
def Splus : List (ℤ × ℤ × ℤ) := [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
/-- The four points with `x₁x₂x₃ = −1`: exactly the global sign flip of `Splus`. -/
def Sminus : List (ℤ × ℤ × ℤ) := [(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]

/-- `Sminus` is exactly the global sign flip of `Splus`. -/
theorem sminus_eq_neg : Sminus = Splus.map (fun x => -x) := by decide

theorem splus_parity : ∀ x ∈ Splus, x.1 * x.2.1 * x.2.2 = 1 := by decide
theorem sminus_parity : ∀ x ∈ Sminus, x.1 * x.2.1 * x.2.2 = -1 := by decide
/-- The two parity classes partition the cube. -/
theorem parity_partition :
    (Splus ++ Sminus).Perm
      [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)] := by
  decide

/-- **Phase-insensitive blindness.** Any statistic invariant under the global flip `x ↦ −x`
(every intensity, count law, purity / SWAP functional) has the same average on both classes. -/
theorem even_statistic_blind (F : ℤ × ℤ × ℤ → ℝ) (hF : ∀ x, F (-x) = F x) :
    (Splus.map F).sum = (Sminus.map F).sum := by
  simp [sminus_eq_neg, List.map_map, Function.comp_def, hF]

/-- Pairwise products `(x₁x₂, x₂x₃)` have the same multiset on both classes. -/
theorem pair_products_equal :
    (Splus.map fun x => (x.1 * x.2.1, x.2.1 * x.2.2)).Perm
      (Sminus.map fun x => (x.1 * x.2.1, x.2.1 * x.2.2)) := by
  decide

/-- **Exact separation criterion.** For any effect symbol `Q` on the cube,
`Σ_{S₊} Q − Σ_{S₋} Q = Σ_{all x} x₁x₂x₃ Q(x)`: a reading separates the classes iff the
top Walsh coefficient of its Husimi symbol is nonzero. -/
theorem separation_is_top_walsh (Q : ℤ × ℤ × ℤ → ℝ) :
    (Splus.map Q).sum - (Sminus.map Q).sum
      = Q (1, 1, 1) - Q (1, 1, -1) - Q (1, -1, 1) + Q (1, -1, -1)
        - Q (-1, 1, 1) + Q (-1, 1, -1) + Q (-1, -1, 1) - Q (-1, -1, -1) := by
  simp [Splus, Sminus]
  ring

/-- Moments of a single-port homodyne signal `Σ c_i x_i` over each class (sums over 4 points):
first and second agree, the third is `± 24 c₁c₂c₃`, i.e. mean `± 6 c₁c₂c₃`. -/
theorem linear_moments (c₁ c₂ c₃ : ℝ) :
    let L : ℤ × ℤ × ℤ → ℝ := fun x => c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2
    (Splus.map L).sum = 0 ∧ (Sminus.map L).sum = 0 ∧
    (Splus.map fun x => L x ^ 2).sum = (Sminus.map fun x => L x ^ 2).sum ∧
    (Splus.map fun x => L x ^ 3).sum = 24 * c₁ * c₂ * c₃ ∧
    (Sminus.map fun x => L x ^ 3).sum = -24 * c₁ * c₂ * c₃ := by
  simp only [Splus, Sminus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- Three orthogonal cell ports: the conditional product mean is `amp³ x₁x₂x₃`, so its class
average is `amp³ χ` (sums over 4 points give `4 amp³ χ`). -/
theorem triple_port_product (amp : ℝ) :
    (Splus.map fun x => (amp * x.1) * (amp * x.2.1) * (amp * x.2.2)).sum = 4 * amp ^ 3 ∧
    (Sminus.map fun x => (amp * x.1) * (amp * x.2.1) * (amp * x.2.2)).sum = -4 * amp ^ 3 := by
  simp only [Splus, Sminus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor <;> push_cast <;> ring

/-! ## §3 Active ports -/

/-- **A-optimal port.** For weights `π ≥ 0` summing to 1 over eigenvalues `0 ≤ λ ≤ L` and `c > 0`,
the trace reduction `E[λ²]/(E[λ] + c)` is at most `L²/(L + c)`, attained at the top eigenvector. -/
theorem trace_reduction_le {ι : Type*} (s : Finset ι) (wt lam : ι → ℝ) (L c : ℝ)
    (hwt : ∀ i ∈ s, 0 ≤ wt i) (hsum : ∑ i ∈ s, wt i = 1)
    (hl0 : ∀ i ∈ s, 0 ≤ lam i) (hlL : ∀ i ∈ s, lam i ≤ L) (hc : 0 < c) :
    (∑ i ∈ s, wt i * lam i ^ 2) / (∑ i ∈ s, wt i * lam i + c) ≤ L ^ 2 / (L + c) := by
  set A := ∑ i ∈ s, wt i * lam i
  set B := ∑ i ∈ s, wt i * lam i ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (hwt i hi) (hl0 i hi)
  have hAL : A ≤ L := by
    calc A ≤ ∑ i ∈ s, wt i * L := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlL i hi) (hwt i hi)
      _ = L := by rw [← Finset.sum_mul, hsum, one_mul]
  have hBA : B ≤ L * A := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hlL i hi) (mul_nonneg (hwt i hi) (hl0 i hi))
    nlinarith
  have hL0 : 0 ≤ L := le_trans hA0 hAL
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hL0 hA0, mul_nonneg hL0 (sub_nonneg.mpr hAL), mul_nonneg hc.le (sub_nonneg.mpr hAL)]

/-- **ζ only schedules parallel information.** Posterior variance after a tap read of
`√(1−ζ) x` then a full read of the retained `√ζ x` (both with noise `ν`) equals that of one
full read: `pν/(ν + p)`, for every `ζ ∈ [0, 1]`. -/
theorem zeta_schedules (p ν ζ : ℝ) (hp : 0 < p) (hν : 0 < ν) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    let v₁ := p * ν / (ν + (1 - ζ) * p)
    v₁ * ν / (ν + ζ * v₁) = p * ν / (ν + p) := by
  intro v₁
  have h1 : 0 < ν + (1 - ζ) * p := by nlinarith
  have hv : 0 < v₁ := div_pos (mul_pos hp hν) h1
  have h2 : 0 < ν + ζ * v₁ := by nlinarith
  have h3 : 0 < ν + p := by linarith
  have hD : (ν + (1 - ζ) * p) ≠ 0 := h1.ne'
  have hsum : ν + ζ * v₁ = ν * (ν + p) / (ν + (1 - ζ) * p) := by
    simp only [v₁]
    rw [eq_div_iff hD, add_mul, mul_assoc ζ, div_mul_cancel₀ _ hD]
    ring
  rw [hsum]
  simp only [v₁]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc]
  field_simp
  all_goals (have hD' : ν + p * (1 - ζ) ≠ 0 := by rw [mul_comm]; exact hD
             exact div_self hD')

/-- **First-order condition for ζ\*.** At `ζ* = (w p⊥ (ν + p) − p ν) / ((1 + w) p p⊥)` the
derivatives of `½ log(1 + (1−ζ)p/ν)` and `w·½ log(1 + ζ p⊥/ν)` balance:
`w p⊥ (ν + (1−ζ*) p) = p (ν + ζ* p⊥)`. -/
theorem zeta_star_foc (p pp ν w : ℝ) (hp : 0 < p) (hpp : 0 < pp) (hw : 0 < w) :
    let z := (w * pp * (ν + p) - p * ν) / ((1 + w) * p * pp)
    w * pp * (ν + (1 - z) * p) = p * (ν + z * pp) := by
  intro z
  have hd : (1 + w) * p * pp ≠ 0 := by positivity
  simp only [z]
  field_simp
  ring

/-- Helstrom lower bound used in Thm 3.5: `½(1 − √(1 − F)) ≥ F/4` for `F ∈ [0, 1]`. -/
theorem helstrom_ge_quarter (F : ℝ) (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    F / 4 ≤ (1 - Real.sqrt (1 - F)) / 2 := by
  have : Real.sqrt (1 - F) ≤ 1 - F / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-! ## §4 Reduction -/

/-- Roots-of-unity cancellation behind ring reductions: if `x^K = 1` and `x ≠ 1` then
`Σ_{j<K} x^j = 0`. -/
theorem ring_cancel (x : ℂ) (K : ℕ) (hK : x ^ K = 1) (hx : x ≠ 1) :
    ∑ j ∈ Finset.range K, x ^ j = 0 := by
  rw [geom_sum_eq hx K, hK, sub_self, zero_div]

/-- A `K`-fold ring is faithful below order `K`: for `ω = exp(2πi/K)` and `K ∤ d`,
`Σ_j (ω^j)^d = 0`. -/
theorem ring_phase_moment_vanishes (K d : ℕ) (hK : K ≠ 0) (hd : ¬ K ∣ d) :
    ∑ j ∈ Finset.range K, (Complex.exp (2 * Real.pi * Complex.I / K) ^ j) ^ d = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp K hK
  have hne : Complex.exp (2 * Real.pi * Complex.I / K) ^ d ≠ 1 := by
    intro h; exact hd ((hprim.pow_eq_one_iff_dvd d).mp h)
  have hpow : (Complex.exp (2 * Real.pi * Complex.I / K) ^ d) ^ K = 1 := by
    rw [← pow_mul, mul_comm d K, pow_mul, hprim.pow_eq_one, one_pow]
  simp_rw [← pow_mul, mul_comm _ d, pow_mul]
  exact ring_cancel _ K hpow hne

/-- **Moment-matched merge keeps the second moment.** With `W = w₁ + w₂ > 0`,
`μ = (w₁μ₁ + w₂μ₂)/W` and `P = (w₁(P₁ + δ₁δ₁ᵀ) + w₂(P₂ + δ₂δ₂ᵀ))/W`:
`w₁(P₁ + μ₁μ₁ᵀ) + w₂(P₂ + μ₂μ₂ᵀ) = W (P + μμᵀ)`. -/
theorem merge_second_moment {n : Type*} (w₁ w₂ : ℝ) (hW : w₁ + w₂ ≠ 0) (μ₁ μ₂ : n → ℝ)
    (P₁ P₂ : Matrix n n ℝ) :
    let W := w₁ + w₂
    let μ := (1 / W) • (w₁ • μ₁ + w₂ • μ₂)
    let P := (1 / W) • (w₁ • (P₁ + vecMulVec (μ₁ - μ) (μ₁ - μ)) + w₂ • (P₂ + vecMulVec (μ₂ - μ) (μ₂ - μ)))
    w₁ • (P₁ + vecMulVec μ₁ μ₁) + w₂ • (P₂ + vecMulVec μ₂ μ₂) = W • (P + vecMulVec μ μ) := by
  intro W μ P
  ext i j
  simp only [W, μ, P, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The Runnalls trace cancellation: if `w₁ X₁ + w₂ X₂ = W • P` with `P` invertible then
`trace(P⁻¹ (w₁ X₁ + w₂ X₂)) = W · dim`. -/
theorem runnalls_trace {n : Type*} [Fintype n] [DecidableEq n] (P X₁ X₂ : Matrix n n ℝ)
    (w₁ w₂ : ℝ) (hP : IsUnit P.det) (h : w₁ • X₁ + w₂ • X₂ = (w₁ + w₂) • P) :
    (P⁻¹ * (w₁ • X₁ + w₂ • X₂)).trace = (w₁ + w₂) * Fintype.card n := by
  rw [h, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hP, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]

/-! ## Additions for the correction pass -/

/-- Posterior means `mᵢ = yᵢ/(1+ν)` of independent unit-prior readings: the class sums of
`m₁ m₂ m₃` evaluated at the noise-free readings `yᵢ = xᵢ` are `± 4/(1+ν)³`. (With independent
zero-mean noise the expectation over noise of the product equals this value; that step is a hand
step.) -/
theorem posterior_mean_cubic (ν : ℝ) :
    (Splus.map fun x => (x.1 / (1 + ν)) * (x.2.1 / (1 + ν)) * (x.2.2 / (1 + ν))).sum
        = 4 * (1 / (1 + ν)) ^ 3 ∧
    (Sminus.map fun x => (x.1 / (1 + ν)) * (x.2.1 / (1 + ν)) * (x.2.2 / (1 + ν))).sum
        = -4 * (1 / (1 + ν)) ^ 3 := by
  simp only [Splus, Sminus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor <;> push_cast <;> ring

/-- Native (non-orthogonal) ports: if the three readings are `y_j = Σᵢ M j i · xᵢ`, the class sums
of `y₁ y₂ y₃` are `± 4 · perm M`. So the triple product carries the parity iff `perm M ≠ 0`. -/
theorem native_triple_product_perm (M : Fin 3 → Fin 3 → ℝ) :
    let y : ℤ × ℤ × ℤ → Fin 3 → ℝ := fun x j => M j 0 * x.1 + M j 1 * x.2.1 + M j 2 * x.2.2
    let perm : ℝ := M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2
      + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0
    (Splus.map fun x => y x 0 * y x 1 * y x 2).sum = 4 * perm ∧
    (Sminus.map fun x => y x 0 * y x 1 * y x 2).sum = -4 * perm := by
  simp only [Splus, Sminus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor <;> push_cast <;> ring

/-- The counterexample covariance, in quadrature order `(q₁, q₂, p₁, p₂)`. -/
def Pce : Matrix (Fin 4) (Fin 4) ℚ := !![2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3; 0, 0, 3, 10]

/-- On the port plane `(q₁, p₁)` (indices `0, 2`): `BᵀPB = diag(2, 1)` and `BᵀP²B = diag(4, 10)`. -/
theorem counterexample_blocks :
    Pce 0 0 = 2 ∧ Pce 0 2 = 0 ∧ Pce 2 2 = 1 ∧
    (Pce * Pce) 0 0 = 4 ∧ (Pce * Pce) 0 2 = 0 ∧ (Pce * Pce) 2 2 = 10 := by
  simp [Pce, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- EIG quotient on the plane: for a unit direction `(v₁, v₂)`, `vᵀ diag(2,1) v ≤ 2`, with
equality at `(1, 0)`. -/
theorem declared_port_eig_quotient (v₁ v₂ : ℝ) (h : v₁ ^ 2 + v₂ ^ 2 = 1) :
    2 * v₁ ^ 2 + v₂ ^ 2 ≤ 2 := by nlinarith [sq_nonneg v₂]

/-- Trace-reduction quotient with `c = 1`: `vᵀBᵀP²Bv / vᵀ(BᵀPB + I)v = (4v₁² + 10v₂²)/(3v₁² + 2v₂²)`
is at most `5`, attained at `(0, 1)`, while `(1, 0)` gives `4/3`. -/
theorem declared_port_trace_quotient (v₁ v₂ : ℝ) (h : v₁ ^ 2 + v₂ ^ 2 = 1) :
    (4 * v₁ ^ 2 + 10 * v₂ ^ 2) / (3 * v₁ ^ 2 + 2 * v₂ ^ 2) ≤ 5 ∧
    (4 * (0 : ℝ) ^ 2 + 10 * 1 ^ 2) / (3 * 0 ^ 2 + 2 * 1 ^ 2) = 5 ∧
    (4 * (1 : ℝ) ^ 2 + 10 * 0 ^ 2) / (3 * 1 ^ 2 + 2 * 0 ^ 2) = 4 / 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hpos : 0 < 3 * v₁ ^ 2 + 2 * v₂ ^ 2 := by nlinarith [sq_nonneg v₁, sq_nonneg v₂]
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg v₁]

/-- Merging commutes with the homodyne predictive law: if `aₖ = h Pₖ hᵀ` and `dₖ = h μₖ` are the
components' port variance and mean, the merged component's port variance
`(w₁(a₁ + (d₁ − d)²) + w₂(a₂ + (d₂ − d)²))/W` plus `ν` equals the moment-matched merge of the
predictive variances `aₖ + ν` (both with mean `d = (w₁d₁ + w₂d₂)/W`). -/
theorem predictive_merge_commutes (w₁ w₂ a₁ a₂ d₁ d₂ ν : ℝ) (hW : w₁ + w₂ ≠ 0) :
    let d := (w₁ * d₁ + w₂ * d₂) / (w₁ + w₂)
    (w₁ * (a₁ + (d₁ - d) ^ 2) + w₂ * (a₂ + (d₂ - d) ^ 2)) / (w₁ + w₂) + ν
      = (w₁ * ((a₁ + ν) + (d₁ - d) ^ 2) + w₂ * ((a₂ + ν) + (d₂ - d) ^ 2)) / (w₁ + w₂) := by
  intro d
  field_simp
  ring

end ObeliskV3M.NonGaussianPorts

