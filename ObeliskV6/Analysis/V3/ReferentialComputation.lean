import Mathlib
import ObeliskV6.Analysis.V3.ApexEmbedding

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ReferentialComputation.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Reference-dependent relational computation: dual encoding, orthogonal agreement/violation
# projectors, metric-compensated POVM, Alice/Bob mixture separation, linear-mode no-go, and
# Heisenberg pullback preservation

Not canon. This machine-checks the finite-dimensional algebra behind
`theory/dynamics/referential-computation-and-a-meaning.md` and
`engine/coherent_bridge/referential_computation.py`:

1. `sum_diff_orthogonal`: for any two vectors `be, bf` with equal norm `⟨be, be⟩ = ⟨bf, bf⟩` and
   symmetric overlap `⟨be, bf⟩ = ⟨bf, be⟩`, and any rule sign `σ : ℝ` (`σ² = 1`), the agreement
   direction `be + σ • bf` and violation direction `be - σ • bf` are orthogonal (`⟨b+, b-⟩ = 0`),
   even when the cells overlap (`⟨be, bf⟩ ≠ 0`).
2. `dual_encode_ports`, `encode_sum_proj`, `encode_diff_proj`, `agree_kills_viol`, `viol_kills_agree`,
   `weighted_effect_identities`: for dual preparation vectors `(fe, ff)` (`⟨be, fe⟩ = 1`,
   `⟨bf, fe⟩ = 0`, `⟨be, ff⟩ = 0`, `⟨bf, ff⟩ = 1`), the separate encoding `m(x, c) = x • fe + c • ff`
   puts `x` on `be` and `c` on `bf` without pre-multiplying `x` and `c`, yet projects to `x + σ c`
   along `be + σ • bf` and `x - σ c` along `be - σ • bf`. Moreover, for any `x² = 1, c² = 1, σ² = 1`,
   `¼(x + σ c)² = (1 + σ x c)/2`, `¼(x - σ c)² = (1 - σ x c)/2`, and their sum is identically `1`,
   so the metric-compensated effects `W± = ¼(be ± σ bf)(be ± σ bf)†` have constant total weight across
   all records `(x, c) ∈ {-1, +1}²` and therefore preserve exact mixture probabilities for all overlaps `γ`.
3. `unitary_preserves_inner`, `evolved_agree_kills_viol`, `evolved_viol_kills_agree`: evolving both
   the encoded state and the reference readout directions by any unitary `U` (`Uᴴ U = 1`, e.g.
   `exp(-i τ H_A)`) preserves all inner products and exact agreement/violation separation.
4. `alice_bob_zero_mean`, `alice_bob_equal_marginals`, `alice_bob_opposite_coactivity`,
   `alice_bob_viol_port_zero`, `alice_bob_agree_port_zero`: the 50/50 agreeing mixture
   `R_agree = ½(m(1, σ)m(1, σ)† + m(-1, -σ)m(-1, -σ)†)` and violating mixture
   `R_disagree = ½(m(1, -σ)m(1, -σ)† + m(-1, σ)m(-1, σ)†)` have zero mean amplitude and identical
   single-port intensities at `be` and at `bf`, yet opposite relational coactivities (`+σ` vs `-σ`)
   and exact `0` intensity on the violation / agreement port respectively.
5. `linear_mode_sum_zero`, `linear_mode_agreement_no_go`: for any linear functional `L` on the first-
   moment amplitude space, `L(m(1, σ)) + L(m(-1, -σ)) = 0`, so no linear readout of the first moment
   alone can assign a nonzero constant `v ≠ 0` to both agreeing inputs `(1, σ)` and `(-1, -σ)`.
   An intensity `|b† m|²` is outside this class.
6. `heisenberg_pullback_trace`, `pullback_exact_preserves_question`: for any reduction map
   `R ↦ T R Tᴴ` and reduced observable `F`, `Tr(F (T R Tᴴ)) = Tr((Tᴴ F T) R)`; when `Tᴴ F T = E`,
   the reduced readout equals `Tr(E R)` for every state `R`.
7. `fixed_port_interference_after_evolve` holds for every matrix `X` with nonzero pitch
   transfer. It is the amplitude identity behind the fixed-port comparison. The normalized
   ratio also needs a nonzero retained-call amplitude, which this statement does not divide by.
8. `rule_rotation_call_amplitude`, `rule_rotation_tracks_rule_sign`: on an orthogonal pair,
   the rotation `U(θ) = cos θ • I + sin θ • !![0, 1; -1, 0]` puts amplitude `-sin θ` on the
   call mode. For `σ² = 1` and angle `σ θ₀`, that amplitude is `-σ sin θ₀`. `H_A` is not
   in this statement. The overlapping-port fixture is numerical.
-/

set_option linter.unusedSectionVars false

namespace ObeliskV3M.ReferentialComputation

open Matrix
open scoped ComplexOrder

variable {d d' : Type*} [Fintype d] [Fintype d'] [DecidableEq d] [DecidableEq d']

/-! ## 1. Orthogonal agreement/violation directions for overlapping ports -/

/-- The encoded amplitude vector from separate fact `x` on `fe` and call `c` on `ff`. -/
def dualEncode (fe ff : d → ℂ) (x c : ℝ) : d → ℂ :=
  (x : ℂ) • fe + (c : ℂ) • ff

/-- The unnormalized agreement (`+σ`) and violation (`-σ`) directions for ports `be, bf`. -/
def sumDir (be bf : d → ℂ) (σ : ℝ) : d → ℂ :=
  be + (σ : ℂ) • bf

def diffDir (be bf : d → ℂ) (σ : ℝ) : d → ℂ :=
  be - (σ : ℂ) • bf

theorem sum_diff_orthogonal (be bf : d → ℂ) (σ : ℝ)
    (hnorm : star be ⬝ᵥ be = star bf ⬝ᵥ bf)
    (hsym : star be ⬝ᵥ bf = star bf ⬝ᵥ be)
    (hσ : σ * σ = 1) :
    star (sumDir be bf σ) ⬝ᵥ diffDir be bf σ = 0 := by
  have hσc : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ
  simp only [sumDir, diffDir, star_add, star_smul, RCLike.star_def, Complex.conj_ofReal,
    add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hnorm, hsym]
  linear_combination (norm := ring) -(star bf ⬝ᵥ bf) * hσc

/-! ## 2. Separate dual encoding and exact relational projections -/

theorem dual_encode_ports (be bf fe ff : d → ℂ)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1)
    (x c : ℝ) :
    star be ⬝ᵥ dualEncode fe ff x c = (x : ℂ) ∧
      star bf ⬝ᵥ dualEncode fe ff x c = (c : ℂ) := by
  constructor <;>
    simp [dualEncode, dotProduct_add, dotProduct_smul, hee, hfe, hef, hff]

theorem encode_sum_proj (be bf fe ff : d → ℂ) (σ x c : ℝ)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (sumDir be bf σ) ⬝ᵥ dualEncode fe ff x c = ((x + σ * c : ℝ) : ℂ) := by
  have h := dual_encode_ports be bf fe ff hee hfe hef hff x c
  simp only [sumDir, star_add, star_smul, RCLike.star_def, Complex.conj_ofReal,
    add_dotProduct, smul_dotProduct, smul_eq_mul, h.1, h.2, Complex.ofReal_add, Complex.ofReal_mul]

theorem encode_diff_proj (be bf fe ff : d → ℂ) (σ x c : ℝ)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (diffDir be bf σ) ⬝ᵥ dualEncode fe ff x c = ((x - σ * c : ℝ) : ℂ) := by
  have h := dual_encode_ports be bf fe ff hee hfe hef hff x c
  simp only [diffDir, star_sub, star_smul, RCLike.star_def, Complex.conj_ofReal,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, h.1, h.2, Complex.ofReal_sub, Complex.ofReal_mul]

/-- When `c = σ x` (`σ² = 1`), the violation projection vanishes and the agreement projection is `2x`. -/
theorem agree_kills_viol (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (diffDir be bf σ) ⬝ᵥ dualEncode fe ff x (σ * x) = 0 ∧
      star (sumDir be bf σ) ⬝ᵥ dualEncode fe ff x (σ * x) = ((2 * x : ℝ) : ℂ) := by
  rw [encode_diff_proj be bf fe ff σ x (σ * x) hee hfe hef hff,
      encode_sum_proj be bf fe ff σ x (σ * x) hee hfe hef hff]
  have h1 : x - σ * (σ * x) = 0 := by calc x - σ * (σ * x) = x - (σ * σ) * x := by ring
    _ = 0 := by rw [hσ]; ring
  have h2 : x + σ * (σ * x) = 2 * x := by calc x + σ * (σ * x) = x + (σ * σ) * x := by ring
    _ = 2 * x := by rw [hσ]; ring
  rw [h1, h2, Complex.ofReal_zero]
  exact ⟨rfl, rfl⟩

/-- When `c = -σ x` (`σ² = 1`), the agreement projection vanishes and the violation projection is `2x`. -/
theorem viol_kills_agree (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (sumDir be bf σ) ⬝ᵥ dualEncode fe ff x (-(σ * x)) = 0 ∧
      star (diffDir be bf σ) ⬝ᵥ dualEncode fe ff x (-(σ * x)) = ((2 * x : ℝ) : ℂ) := by
  rw [encode_sum_proj be bf fe ff σ x (-(σ * x)) hee hfe hef hff,
      encode_diff_proj be bf fe ff σ x (-(σ * x)) hee hfe hef hff]
  have h1 : x + σ * -(σ * x) = 0 := by calc x + σ * -(σ * x) = x - (σ * σ) * x := by ring
    _ = 0 := by rw [hσ]; ring
  have h2 : x - σ * -(σ * x) = 2 * x := by calc x - σ * -(σ * x) = x + (σ * σ) * x := by ring
    _ = 2 * x := by rw [hσ]; ring
  rw [h1, h2, Complex.ofReal_zero]
  exact ⟨rfl, rfl⟩

/-- Metric-compensated effect weights `¼(x ± σ c)²` equal `(1 ± σ x c)/2` and sum to `1` for all
`x² = 1, c² = 1, σ² = 1`. -/
theorem weighted_effect_identities (σ x c : ℝ) (hσ : σ * σ = 1) (hx : x * x = 1) (hc : c * c = 1) :
    (x + σ * c) ^ 2 / 4 = (1 + σ * x * c) / 2 ∧
      (x - σ * c) ^ 2 / 4 = (1 - σ * x * c) / 2 ∧
      (x + σ * c) ^ 2 / 4 + (x - σ * c) ^ 2 / 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := ring) (1 / 4 : ℝ) * hx + ((c * c) / 4) * hσ + (1 / 4 : ℝ) * hc
  · linear_combination (norm := ring) (1 / 4 : ℝ) * hx + ((c * c) / 4) * hσ + (1 / 4 : ℝ) * hc
  · linear_combination (norm := ring) (1 / 2 : ℝ) * hx + ((c * c) / 2) * hσ + (1 / 2 : ℝ) * hc

/-! ## 3. Unitary evolution under `H_A` preserves exact relational separation -/

theorem unitary_preserves_inner (U : Matrix d d ℂ) (hU : Uᴴ * U = 1) (u v : d → ℂ) :
    star (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]

theorem evolved_agree_kills_viol (U : Matrix d d ℂ) (hU : Uᴴ * U = 1)
    (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (U *ᵥ diffDir be bf σ) ⬝ᵥ (U *ᵥ dualEncode fe ff x (σ * x)) = 0 := by
  rw [unitary_preserves_inner U hU]
  exact (agree_kills_viol be bf fe ff σ x hσ hee hfe hef hff).1

theorem evolved_viol_kills_agree (U : Matrix d d ℂ) (hU : Uᴴ * U = 1)
    (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (U *ᵥ sumDir be bf σ) ⬝ᵥ (U *ᵥ dualEncode fe ff x (-(σ * x))) = 0 := by
  rw [unitary_preserves_inner U hU]
  exact (viol_kills_agree be bf fe ff σ x hσ hee hfe hef hff).1

/-! ## 4. Alice/Bob uncertain mixtures: identical marginals, opposite relational readout -/

/-- Unnormalized rank-1 state matrix `m m†` for a single encoded record `(x, c)`. -/
def recordMatrix (fe ff : d → ℂ) (x c : ℝ) : Matrix d d ℂ :=
  vecMulVec (dualEncode fe ff x c) (star (dualEncode fe ff x c))

/-- 50/50 agreeing mixture `(x = +1, c = +σ)` and `(x = -1, c = -σ)`. -/
noncomputable def agreeMixture (fe ff : d → ℂ) (σ : ℝ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (recordMatrix fe ff 1 σ + recordMatrix fe ff (-1) (-σ))

/-- 50/50 violating mixture `(x = +1, c = -σ)` and `(x = -1, c = +σ)`. -/
noncomputable def disagreeMixture (fe ff : d → ℂ) (σ : ℝ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (recordMatrix fe ff 1 (-σ) + recordMatrix fe ff (-1) σ)

theorem alice_bob_zero_mean (fe ff : d → ℂ) (σ : ℝ) :
    dualEncode fe ff 1 σ + dualEncode fe ff (-1) (-σ) = 0 ∧
      dualEncode fe ff 1 (-σ) + dualEncode fe ff (-1) σ = 0 := by
  constructor <;> { ext i; simp [dualEncode]; ring }

private theorem quad_vecMulVec (u m : d → ℂ) :
    star u ⬝ᵥ (vecMulVec m (star m) *ᵥ u) = (star u ⬝ᵥ m) * star (star u ⬝ᵥ m) :=
  ObeliskV3M.CoherentMixture.mean_part m u

private theorem bilinear_vecMulVec (u v m : d → ℂ) :
    star u ⬝ᵥ (vecMulVec m (star m) *ᵥ v) = (star u ⬝ᵥ m) * star (star v ⬝ᵥ m) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Both mixtures have identical single-port intensities (`1`) at `be` and at `bf` (`σ² = 1`). -/
theorem alice_bob_equal_marginals (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star be ⬝ᵥ (agreeMixture fe ff σ *ᵥ be) = 1 ∧
      star be ⬝ᵥ (disagreeMixture fe ff σ *ᵥ be) = 1 ∧
      star bf ⬝ᵥ (agreeMixture fe ff σ *ᵥ bf) = 1 ∧
      star bf ⬝ᵥ (disagreeMixture fe ff σ *ᵥ bf) = 1 := by
  have hσc : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ
  have h1 := dual_encode_ports be bf fe ff hee hfe hef hff 1 σ
  have h2 := dual_encode_ports be bf fe ff hee hfe hef hff (-1) (-σ)
  have h3 := dual_encode_ports be bf fe ff hee hfe hef hff 1 (-σ)
  have h4 := dual_encode_ports be bf fe ff hee hfe hef hff (-1) σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [agreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, quad_vecMulVec, h1.1, h2.1, Complex.ofReal_one, Complex.ofReal_neg,
      star_neg, star_one, smul_eq_mul]
    ring
  · simp only [disagreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, quad_vecMulVec, h3.1, h4.1, Complex.ofReal_one, Complex.ofReal_neg,
      star_neg, star_one, smul_eq_mul]
    ring
  · simp only [agreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, quad_vecMulVec, h1.2, h2.2, Complex.ofReal_neg, map_neg,
      RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    linear_combination (norm := ring) (1 : ℂ) * hσc
  · simp only [disagreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, quad_vecMulVec, h3.2, h4.2, Complex.ofReal_neg, map_neg,
      RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    linear_combination (norm := ring) (1 : ℂ) * hσc

/-- Despite identical marginals and zero means, the relational coactivity is `+σ` vs `-σ`. -/
theorem alice_bob_opposite_coactivity (be bf fe ff : d → ℂ) (σ : ℝ)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star be ⬝ᵥ (agreeMixture fe ff σ *ᵥ bf) = (σ : ℂ) ∧
      star be ⬝ᵥ (disagreeMixture fe ff σ *ᵥ bf) = -(σ : ℂ) := by
  have h1 := dual_encode_ports be bf fe ff hee hfe hef hff 1 σ
  have h2 := dual_encode_ports be bf fe ff hee hfe hef hff (-1) (-σ)
  have h3 := dual_encode_ports be bf fe ff hee hfe hef hff 1 (-σ)
  have h4 := dual_encode_ports be bf fe ff hee hfe hef hff (-1) σ
  constructor
  · simp only [agreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, bilinear_vecMulVec, h1.1, h1.2, h2.1, h2.2, Complex.ofReal_one,
      Complex.ofReal_neg, map_neg, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    ring
  · simp only [disagreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
      dotProduct_add, bilinear_vecMulVec, h3.1, h3.2, h4.1, h4.2, Complex.ofReal_one,
      Complex.ofReal_neg, map_neg, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    ring

/-- On `agreeMixture`, the violation direction `diffDir` has identically zero intensity. -/
theorem alice_bob_viol_port_zero (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (diffDir be bf σ) ⬝ᵥ (agreeMixture fe ff σ *ᵥ diffDir be bf σ) = 0 := by
  have hp1 : σ * 1 = σ := mul_one σ
  have hm1 : σ * (-1) = -σ := by ring
  have a1 := (agree_kills_viol be bf fe ff σ 1 hσ hee hfe hef hff).1
  have a2 := (agree_kills_viol be bf fe ff σ (-1) hσ hee hfe hef hff).1
  rw [hp1] at a1
  rw [hm1] at a2
  simp only [agreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
    dotProduct_add, quad_vecMulVec, a1, a2, star_zero, mul_zero, add_zero, smul_zero]

/-- On `disagreeMixture`, the agreement direction `sumDir` has identically zero intensity. -/
theorem alice_bob_agree_port_zero (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1)
    (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
    (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star (sumDir be bf σ) ⬝ᵥ (disagreeMixture fe ff σ *ᵥ sumDir be bf σ) = 0 := by
  have hp1 : -(σ * 1) = -σ := by ring
  have hm1 : -(σ * (-1)) = σ := by ring
  have v1 := (viol_kills_agree be bf fe ff σ 1 hσ hee hfe hef hff).1
  have v2 := (viol_kills_agree be bf fe ff σ (-1) hσ hee hfe hef hff).1
  rw [hp1] at v1
  rw [hm1] at v2
  simp only [disagreeMixture, recordMatrix, smul_mulVec, add_mulVec, dotProduct_smul,
    dotProduct_add, quad_vecMulVec, v1, v2, star_zero, mul_zero, add_zero, smul_zero]

/-! ## 5. Linear first-moment readout no-go for bilinear agreement -/

theorem linear_mode_sum_zero (fe ff : d → ℂ) (L : (d → ℂ) →ₗ[ℂ] ℂ) (σ : ℝ) :
    L (dualEncode fe ff 1 σ) + L (dualEncode fe ff (-1) (-σ)) = 0 := by
  rw [← map_add, (alice_bob_zero_mean fe ff σ).1, map_zero]

/-- No linear functional `L` on the first-moment amplitude vector can assign the same nonzero
value `v ≠ 0` to both agreeing inputs `(1, σ)` and `(-1, -σ)`. -/
theorem linear_mode_agreement_no_go (fe ff : d → ℂ) (L : (d → ℂ) →ₗ[ℂ] ℂ) (σ : ℝ)
    (v : ℂ) (hv : v ≠ 0) :
    ¬ (L (dualEncode fe ff 1 σ) = v ∧ L (dualEncode fe ff (-1) (-σ)) = v) := by
  rintro ⟨h1, h2⟩
  have hsum := linear_mode_sum_zero fe ff L σ
  rw [h1, h2] at hsum
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  exact hv ((mul_eq_zero.mp (by linear_combination hsum)).resolve_left h2ne)

/-! ## 6. Heisenberg pullback criterion for state reductions -/

theorem heisenberg_pullback_trace (T : Matrix d' d ℂ) (F : Matrix d' d' ℂ) (R : Matrix d d ℂ) :
    (F * (T * R * Tᴴ)).trace = ((Tᴴ * F * T) * R).trace := by
  calc (F * (T * R * Tᴴ)).trace = ((F * T * R) * Tᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Tᴴ * (F * T * R)).trace := Matrix.trace_mul_comm _ _
    _ = ((Tᴴ * F * T) * R).trace := by simp only [Matrix.mul_assoc]

theorem pullback_exact_preserves_question (T : Matrix d' d ℂ) (F : Matrix d' d' ℂ)
    (E : Matrix d d ℂ) (hPull : Tᴴ * F * T = E) (R : Matrix d d ℂ) :
    (F * (T * R * Tᴴ)).trace = (E * R).trace := by
  rw [heisenberg_pullback_trace, hPull]

/-! ## 7. Single-fixed-port dynamical interference (`b_f` unrotated) -/

/-- Calibrated separate encoding: pitch `x` weighted by the reference transfer factor `w_e` on `fe`,
and call `c` on `ff`. -/
def calibratedEncode (fe ff : d → ℂ) (we : ℂ) (x c : ℝ) : d → ℂ :=
  ((x : ℂ) * we) • fe + (c : ℂ) • ff

/-- At `τ = 0`, the fixed call port `bf` sees only `c` (`⟨bf, fe⟩ = 0`) and is completely blind to `x`. -/
theorem fixed_port_blind_at_zero (bf fe ff : d → ℂ) (we : ℂ) (x c : ℝ)
    (hfe : star bf ⬝ᵥ fe = 0) (hff : star bf ⬝ᵥ ff = 1) :
    star bf ⬝ᵥ calibratedEncode fe ff we x c = (c : ℂ) := by
  simp [calibratedEncode, dotProduct_add, dotProduct_smul, hfe, hff]

/-- After a linear map `X` (`α_fe = ⟨bf, X fe⟩ ≠ 0`, `α_ff = ⟨bf, X ff⟩`), with calibration
`we = σ * α_ff / α_fe` taken from that same `X`, the fixed port `bf` reads
`α_ff * (σ x + c)`. The hypothesis is any matrix `X`, so the identity does not
distinguish `H_A` from any other generator. -/
theorem fixed_port_interference_after_evolve (X : Matrix d d ℂ) (bf fe ff : d → ℂ)
    (σ x c : ℝ) (hfe_ne : star bf ⬝ᵥ (X *ᵥ fe) ≠ 0) :
    let αfe := star bf ⬝ᵥ (X *ᵥ fe)
    let αff := star bf ⬝ᵥ (X *ᵥ ff)
    let we := (σ : ℂ) * αff / αfe
    star bf ⬝ᵥ (X *ᵥ calibratedEncode fe ff we x c) = αff * ((σ * x + c : ℝ) : ℂ) := by
  intro αfe αff we
  have hmul :
      X *ᵥ calibratedEncode fe ff we x c =
        ((x : ℂ) * we) • (X *ᵥ fe) + (c : ℂ) • (X *ᵥ ff) := by
    simp [calibratedEncode, mulVec_add, mulVec_smul]
  rw [hmul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  change (x : ℂ) * ((σ : ℂ) * αff / αfe) * αfe + (c : ℂ) * αff = αff * ((σ * x + c : ℝ) : ℂ)
  push_cast
  have hdiv : (σ : ℂ) * αff / αfe * αfe = (σ : ℂ) * αff := div_mul_cancel₀ _ hfe_ne
  linear_combination (norm := ring) (x : ℂ) * hdiv

/-! ## 8. Orthogonal two-mode rule rotation, fixed call mode -/

/-- Rotation sending the pitch mode toward the negative call mode:
`U(θ) = cos θ • I + sin θ • !![0, 1; -1, 0]`. -/
noncomputable def ruleRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • !![0, 1; -1, 0]

theorem sin_mul_sign (θ₀ σ : ℝ) (hσ : σ * σ = 1) : Real.sin (σ * θ₀) = σ * Real.sin θ₀ := by
  have hσ2 : σ ^ 2 = 1 := by simpa [pow_two] using hσ
  rcases sq_eq_one_iff.mp hσ2 with rfl | rfl
  · simp
  · simp [Real.sin_neg]

/-- The call-mode entry of `U(θ)` applied to the pitch mode is `-sin θ`. -/
theorem rule_rotation_call_amplitude (θ : ℝ) :
    (ruleRotation θ) 1 0 = (-Real.sin θ : ℂ) := by
  simp [ruleRotation, Matrix.add_apply, Matrix.smul_apply]

theorem rule_rotation_tracks_rule_sign (θ₀ σ : ℝ) (hσ : σ * σ = 1) :
    (ruleRotation (σ * θ₀)) 1 0 = ((-σ * Real.sin θ₀ : ℝ) : ℂ) := by
  rw [rule_rotation_call_amplitude, sin_mul_sign θ₀ σ hσ]
  push_cast
  ring

end ObeliskV3M.ReferentialComputation
