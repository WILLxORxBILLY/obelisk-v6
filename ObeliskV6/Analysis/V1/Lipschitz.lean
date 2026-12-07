import ObeliskV6.Analysis.V1.CircleSegment

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Lipschitz.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Sharp global Lipschitz bound for the single-expression interior share

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* `F` (defined as `iotaE` of the canonical expression) and the results
stated with it: `F_eq_G`, `F_eq_G'`, `F_zero`, `interior_share_lipschitz`,
`interior_share_lipschitz_optimal`, `interior_share_zero`. *Do not rest on it:* `relDepPlace` and
its lemmas, `aOf`, `g`, `G`, `L`, `ρstar` and the calculus for `G` (`hasDerivAt_G`, `deriv_G_le_L`,
`G_slope_le_L`, `G_lipschitz`, ...): the Lipschitz bound for the analytic function `G` stands
without the pairing.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Let `F(ρ)` be the interior share of a single expression of *relative departure* `ρ ≥ 0`
(the canonical expression at height `0` with departure `ρ`). This file proves

  `|F ρ₂ - F ρ₁| ≤ (4 / (3 * √3 * π)) * |ρ₂ - ρ₁|`

for all `ρ₁, ρ₂ ≥ 0`, that the constant is optimal (it is attained as the derivative at
`ρ = √(3/2) - 1`), and that `F 0 = 0` (zero departure carves nothing).

The interior share `F` is defined through the Obelisk quantity `iotaE` of the canonical
expression; the analytic formula `G` is then shown to agree with `F` on `[0, ∞)`.
No existing file is edited.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

open scoped Pointwise Topology

noncomputable section

/-! ## 1. Relative departure and the canonical expression -/

/-- The canonical expression of relative departure `ρ`: height `0`, global direction, and
axis distance `1 + ρ` (so that its departure is `ρ`). The absolute value keeps `dist_nonneg`
automatic; for `ρ ≥ 0` it equals `1 + ρ`. -/
def relDepPlace (ρ : ℝ) : Place := {
  height := 0
  direction := globalDir
  axisDist := |1 + ρ|
  height_mem := by norm_num [Set.mem_Icc]
  dist_nonneg := abs_nonneg _
}

lemma relDepPlace_height (ρ : ℝ) : (relDepPlace ρ).height = 0 := rfl

lemma relDepPlace_axisDist (ρ : ℝ) (hρ : 0 ≤ ρ) : (relDepPlace ρ).axisDist = 1 + ρ := by
  unfold relDepPlace
  exact abs_of_nonneg (by linarith)

lemma relDepPlace_departure (ρ : ℝ) (hρ : 0 ≤ ρ) : (relDepPlace ρ).departure = ρ := by
  simp [Place.departure, coneRadius, relDepPlace]
  rw [abs_of_nonneg (show 0 ≤ 1 + ρ by linarith)]
  ring

lemma relDepPlace_Outside (ρ : ℝ) (hρ : 0 ≤ ρ) : (relDepPlace ρ).Outside := by
  unfold Place.Outside
  simp [coneRadius, relDepPlace]
  rw [abs_of_nonneg (show 0 ≤ 1 + ρ by linarith)]
  linarith

/-- The reduced parameter as a function of relative departure. -/
def aOf (ρ : ℝ) : ℝ := 1 / (1 + ρ)

/-- The segment-area term `arccos a - a√(1-a²)`. -/
def g (a : ℝ) : ℝ := Real.arccos a - a * Real.sqrt (1 - a ^ 2)

/-- The analytic interior share as a function of relative departure. -/
def G (ρ : ℝ) : ℝ := g (aOf ρ) / π

/-- The interior share of the canonical expression (the Obelisk quantity). -/
def F (ρ : ℝ) : ℝ := iotaE {toPoint (relDepPlace ρ)}

/-- The sharp constant. -/
def L : ℝ := 4 / (3 * Real.sqrt 3 * π)

/-- The maximizer of the derivative. -/
def ρstar : ℝ := Real.sqrt (3 / 2) - 1

/-! ## 2. `F` agrees with the analytic formula `G` on `[0, ∞)` -/

lemma relDepPlace_segA (ρ : ℝ) (hρ : 0 ≤ ρ) :
    segA (relDepPlace ρ).height (relDepPlace ρ).departure = aOf ρ := by
  unfold segA aOf
  rw [relDepPlace_height, relDepPlace_departure ρ hρ]
  norm_num

lemma G_zero : G 0 = 0 := by
  unfold G g aOf
  norm_num [Real.arccos_one]

lemma F_eq_G (ρ : ℝ) (hρ : 0 < ρ) : F ρ = G ρ := by
  unfold F G g
  have hp := relDepPlace_Outside ρ hρ.le
  have hh : (relDepPlace ρ).height < 1 := by
    rw [relDepPlace_height ρ]
    norm_num
  have hd : 0 < (relDepPlace ρ).departure := by
    rw [relDepPlace_departure ρ hρ.le]
    exact hρ
  have hmain := interior_share_single (relDepPlace ρ) hp hh hd
  rw [hmain, relDepPlace_segA ρ hρ.le]

lemma F_zero : F 0 = 0 := by
  unfold F iotaE irv
  have hcarved : cone \ exprInterior {toPoint (relDepPlace 0)} = ∅ := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨hq_cone, hq_opp⟩
      have hpair_not_ge : ¬ 0 ≤ pair (fromA q) (fromA (toPoint (relDepPlace 0))) := by
        intro h
        apply hq_opp
        unfold exprInterior
        refine ⟨hq_cone, ?_⟩
        intro p hp
        rw [Set.mem_singleton_iff.mp hp]
        exact h
      have hpair_neg : pair (fromA q) (fromA (toPoint (relDepPlace 0))) < 0 :=
        lt_of_not_ge hpair_not_ge
      have hcs : |inner ℝ q.1 (dirVec globalDir)| ≤ ‖q.1‖ := by
        have h := norm_inner_le_norm (𝕜 := ℝ) q.1 (dirVec globalDir)
        simpa [norm_dirVec globalDir, Real.norm_eq_abs] using h
      have hnorm : ‖q.1‖ ≤ 1 - q.2 := hq_cone.2.2
      have hlower : q.2 - 1 ≤ inner ℝ q.1 (dirVec globalDir) := by
        have : -‖q.1‖ ≤ inner ℝ q.1 (dirVec globalDir) := by
          exact neg_le_of_abs_le hcs
        nlinarith
      have hnn : 0 ≤ inner ℝ q.1 (dirVec globalDir) + 1 - q.2 := by
        linarith [hlower]
      -- now contradict hpair_neg by simplifying the pair
      have hpair_eq : pair (fromA q) (fromA (toPoint (relDepPlace 0))) =
          inner ℝ q.1 (dirVec globalDir) + 1 - q.2 := by
        simp [pair, fromA, toPoint, relDepPlace]
        ring
      rw [hpair_eq] at hpair_neg
      linarith
    · intro h
      cases h
  rw [hcarved, measure_empty]
  norm_num

lemma F_eq_G' (ρ : ℝ) (hρ : 0 ≤ ρ) : F ρ = G ρ := by
  by_cases h : ρ = 0
  · subst h
    rw [F_zero, G_zero]
  · exact F_eq_G ρ (lt_of_le_of_ne hρ (Ne.symm h))

/-! ## 3. The derivative of `G` -/

lemma aOf_pos (ρ : ℝ) (hρ : 0 ≤ ρ) : 0 < aOf ρ := by
  unfold aOf
  positivity

lemma aOf_lt_one (ρ : ℝ) (hρ : 0 < ρ) : aOf ρ < 1 := by
  unfold aOf
  rw [div_lt_one (by linarith : 0 < 1 + ρ)]
  linarith

lemma hasDerivAt_aOf (ρ : ℝ) (hρ : ρ ≠ -1) : HasDerivAt aOf (-(aOf ρ ^ 2)) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 ρ := (hasDerivAt_id ρ).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => y⁻¹) (-((1 + ρ) ^ 2)⁻¹) (1 + ρ) :=
    hasDerivAt_inv (by intro h; exact hρ (by linarith))
  have h3 := h2.comp ρ h1
  have hfun : (fun y : ℝ => y⁻¹) ∘ (HAdd.hAdd 1) = aOf := by
    ext x
    simp [aOf, one_div]
  have hder : -((1 + ρ) ^ 2)⁻¹ * 1 = -(aOf ρ ^ 2) := by
    rw [aOf]
    rw [one_div, inv_pow]
    ring
  simpa [hfun, hder] using h3

lemma hasDerivAt_g (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt g (-2 * Real.sqrt (1 - a ^ 2)) a := by
  have hane1 : a ≠ 1 := ne_of_lt ha1
  have hane_neg1 : a ≠ -1 := ne_of_gt (by linarith)
  have hsq1 : a ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    rw [abs_of_pos ha0]
    exact ha1
  have h1sub : 0 < 1 - a ^ 2 := by linarith
  have hs_ne : Real.sqrt (1 - a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1sub)
  have harccos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - a ^ 2))) a :=
    hasDerivAt_arccos hane_neg1 hane1
  have hsqrt : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-(a / Real.sqrt (1 - a ^ 2))) a := by
    have hf : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * a)) a := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
        simpa using hasDerivAt_pow (n := 2) (x := a)
      simpa using (hx2.const_sub (1 : ℝ))
    have hsqrt_base : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - a ^ 2))) (1 - a ^ 2) :=
      hasDerivAt_sqrt (ne_of_gt h1sub)
    have hcomp := hsqrt_base.comp a hf
    have hfun : (sqrt ∘ fun x : ℝ => 1 - x ^ 2) = fun x => Real.sqrt (1 - x ^ 2) := by
      funext x
      rfl
    have hder : -((Real.sqrt (1 - a ^ 2))⁻¹ * 2⁻¹ * (2 * a)) = -(a / Real.sqrt (1 - a ^ 2)) := by
      field_simp [hs_ne]
    simpa [hfun, hder] using hcomp
  have hprod : HasDerivAt (fun x => x * Real.sqrt (1 - x ^ 2))
      (Real.sqrt (1 - a ^ 2) + a * (-(a / Real.sqrt (1 - a ^ 2)))) a := by
    have hmul := (hasDerivAt_id a).mul hsqrt
    change HasDerivAt (fun x => x * Real.sqrt (1 - x ^ 2))
      (1 * Real.sqrt (1 - a ^ 2) + a * (-(a / Real.sqrt (1 - a ^ 2)))) a at hmul
    simpa [one_mul] using hmul
  have hg := harccos.sub hprod
  unfold g
  convert hg using 1
  have hsq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1sub.le
  field_simp [hs_ne]
  rw [hsq]
  ring

lemma hasDerivAt_G (ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt G (2 * aOf ρ ^ 2 * Real.sqrt (1 - aOf ρ ^ 2) / π) ρ := by
  have ha := hasDerivAt_g (aOf ρ) (aOf_pos ρ hρ.le) (aOf_lt_one ρ hρ)
  have haOf := hasDerivAt_aOf ρ (by linarith : ρ ≠ -1)
  have hcomp := ha.comp ρ haOf
  -- hcomp : HasDerivAt (g ∘ aOf) ((-2√(1-a²)) * (-(a²))) ρ
  convert hcomp.div_const π using 1
  · ext x
    rfl
  · ring_nf

lemma deriv_G (ρ : ℝ) (hρ : 0 < ρ) :
    deriv G ρ = 2 * aOf ρ ^ 2 * Real.sqrt (1 - aOf ρ ^ 2) / π :=
  (hasDerivAt_G ρ hρ).deriv

lemma differentiableAt_G (ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ G ρ :=
  (hasDerivAt_G ρ hρ).differentiableAt

lemma differentiableOn_G_Ioo (ρ₁ ρ₂ : ℝ) (h0 : 0 ≤ ρ₁) :
    DifferentiableOn ℝ G (Set.Ioo ρ₁ ρ₂) :=
  fun x hx => (differentiableAt_G x (lt_of_le_of_lt h0 hx.1)).differentiableWithinAt

lemma continuousOn_G : ContinuousOn G (Set.Ici (0 : ℝ)) := by
  unfold G g
  have hcont_aOf : ContinuousOn aOf (Set.Ici (0 : ℝ)) := by
    unfold aOf
    exact continuousOn_const.div
      (by fun_prop : ContinuousOn (fun ρ : ℝ => 1 + ρ) (Set.Ici (0 : ℝ)))
      (by intro x hx h; linarith [Set.mem_Ici.mp hx, h] : ∀ x ∈ Set.Ici (0 : ℝ), 1 + x ≠ 0)
  have hsqrt_cont : ContinuousOn (fun ρ => Real.sqrt (1 - aOf ρ ^ 2)) (Set.Ici (0 : ℝ)) := by
    have hconst : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici (0 : ℝ)) := continuousOn_const
    exact (hconst.sub (hcont_aOf.pow 2)).sqrt
  have hmain : ContinuousOn (fun ρ => Real.arccos (aOf ρ) - aOf ρ * Real.sqrt (1 - aOf ρ ^ 2))
      (Set.Ici (0 : ℝ)) := by
    refine (continuous_arccos.comp_continuousOn hcont_aOf).sub
      (hcont_aOf.mul hsqrt_cont)
  exact hmain.div_const π

/-! ## 4. The pointwise derivative bound -/

lemma x_sq_mul_one_sub_le (x : ℝ) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    x ^ 2 * (1 - x) ≤ 4 / 27 := by
  have hfac : (3 * x - 2) ^ 2 * (3 * x + 1) = 4 - 27 * (x ^ 2 * (1 - x)) := by ring
  have hnonneg : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) := by
    exact mul_nonneg (sq_nonneg _) (by linarith)
  rw [hfac] at hnonneg
  nlinarith

lemma a_sq_sqrt_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ 2 * Real.sqrt (1 - a ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hsq1 : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).mpr (by
    rw [abs_of_nonneg ha0]
    exact ha1)
  have h1sub : 0 ≤ 1 - a ^ 2 := by linarith
  have hsq_le : (a ^ 2 * Real.sqrt (1 - a ^ 2)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1sub]
    have hrhs : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
      rw [div_pow, mul_pow]
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
      norm_num
    rw [hrhs]
    exact x_sq_mul_one_sub_le (a ^ 2) (sq_nonneg a) hsq1
  have hnonneg_lhs : 0 ≤ a ^ 2 * Real.sqrt (1 - a ^ 2) :=
    mul_nonneg (sq_nonneg a) (Real.sqrt_nonneg _)
  have hnonneg_rhs : 0 ≤ 2 / (3 * Real.sqrt 3) := by positivity
  have habs : |a ^ 2 * Real.sqrt (1 - a ^ 2)| ≤ |2 / (3 * Real.sqrt 3)| := by
    exact sq_le_sq.mp hsq_le
  simpa [abs_of_nonneg hnonneg_lhs, abs_of_nonneg hnonneg_rhs] using habs

lemma deriv_G_nonneg (ρ : ℝ) (hρ : 0 < ρ) : 0 ≤ deriv G ρ := by
  rw [deriv_G ρ hρ]
  positivity

lemma deriv_G_le_L (ρ : ℝ) (hρ : 0 < ρ) : deriv G ρ ≤ L := by
  rw [deriv_G ρ hρ]
  have ha0 : 0 ≤ aOf ρ := le_of_lt (aOf_pos ρ hρ.le)
  have ha1 : aOf ρ ≤ 1 := le_of_lt (aOf_lt_one ρ hρ)
  have hbound := a_sq_sqrt_le (aOf ρ) ha0 ha1
  have hπ : 0 < (π : ℝ) := Real.pi_pos
  have hmain : 2 * (aOf ρ ^ 2 * Real.sqrt (1 - aOf ρ ^ 2)) ≤ 4 / (3 * Real.sqrt 3) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : 0 ≤ (2 : ℝ))
    have h2 : 2 * (2 / (3 * Real.sqrt 3)) = 4 / (3 * Real.sqrt 3) := by ring_nf
    rwa [h2] at hmul
  rw [div_le_iff₀ hπ]
  unfold L
  rw [show (4 / (3 * Real.sqrt 3 * π)) * π = 4 / (3 * Real.sqrt 3) from by
    field_simp [show (π : ℝ) ≠ 0 from Real.pi_ne_zero,
      show (3 : ℝ) * Real.sqrt 3 ≠ 0 from by positivity]]
  simpa [mul_assoc] using hmain

/-! ## 5. The Lipschitz bound -/

lemma G_slope_le_L (ρ₁ ρ₂ : ℝ) (h : ρ₁ ≤ ρ₂) (h0 : 0 ≤ ρ₁) :
    G ρ₂ - G ρ₁ ≤ L * (ρ₂ - ρ₁) := by
  by_cases hlt : ρ₁ < ρ₂
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope G hlt
      (continuousOn_G.mono (by intro x hx; exact le_trans h0 hx.1))
      (differentiableOn_G_Ioo ρ₁ ρ₂ h0)
    have hξpos : 0 < ξ := lt_of_le_of_lt h0 hξ.1
    have hd : deriv G ξ ≤ L := deriv_G_le_L ξ hξpos
    have hsub : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
    have hξeq' : G ρ₂ - G ρ₁ = deriv G ξ * (ρ₂ - ρ₁) := by
      rw [hξeq]
      field_simp [sub_ne_zero.mpr hlt.ne']
    nlinarith
  · have hEq : ρ₁ = ρ₂ := le_antisymm h (not_lt.mp hlt)
    subst hEq
    simp

lemma G_lipschitz (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    |G ρ₂ - G ρ₁| ≤ L * |ρ₂ - ρ₁| := by
  by_cases h : ρ₁ ≤ ρ₂
  · have hnonneg := G_slope_le_L ρ₁ ρ₂ h hρ₁
    have hmono : 0 ≤ G ρ₂ - G ρ₁ := by
      -- G is increasing on [0,∞): use the slope lemma with a subinterval? Simpler: MVT + deriv ≥ 0
      by_cases hlt : ρ₁ < ρ₂
      · obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope G hlt
          (continuousOn_G.mono (by intro x hx; exact le_trans hρ₁ hx.1))
          (differentiableOn_G_Ioo ρ₁ ρ₂ hρ₁)
        have hξpos : 0 < ξ := lt_of_le_of_lt hρ₁ hξ.1
        have hd : 0 ≤ deriv G ξ := deriv_G_nonneg ξ hξpos
        have hsub : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
        have : G ρ₂ - G ρ₁ = deriv G ξ * (ρ₂ - ρ₁) := by
          rw [hξeq]
          field_simp [sub_ne_zero.mpr hlt.ne']
        nlinarith
      · have hEq : ρ₁ = ρ₂ := le_antisymm h (not_lt.mp hlt)
        subst hEq; norm_num
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hmono]
    exact hnonneg
  · have h' : ρ₂ ≤ ρ₁ := le_of_not_ge h
    have hnonneg := G_slope_le_L ρ₂ ρ₁ h' hρ₂
    have hmono : 0 ≤ G ρ₁ - G ρ₂ := by
      by_cases hlt : ρ₂ < ρ₁
      · obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope G hlt
          (continuousOn_G.mono (by intro x hx; exact le_trans hρ₂ hx.1))
          (differentiableOn_G_Ioo ρ₂ ρ₁ hρ₂)
        have hξpos : 0 < ξ := lt_of_le_of_lt hρ₂ hξ.1
        have hd : 0 ≤ deriv G ξ := deriv_G_nonneg ξ hξpos
        have hsub : 0 < ρ₁ - ρ₂ := sub_pos.mpr hlt
        have : G ρ₁ - G ρ₂ = deriv G ξ * (ρ₁ - ρ₂) := by
          rw [hξeq]
          field_simp [sub_ne_zero.mpr hlt.ne']
        nlinarith
      · have hEq : ρ₂ = ρ₁ := le_antisymm h' (not_lt.mp hlt)
        subst hEq; norm_num
    have h1 : |G ρ₂ - G ρ₁| = G ρ₁ - G ρ₂ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hmono
    have h2 : |ρ₂ - ρ₁| = ρ₁ - ρ₂ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr h')
    rw [h1, h2]
    exact hnonneg

/-! ## 6. The Lipschitz bound and optimality for `F` -/

theorem interior_share_lipschitz (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    |F ρ₂ - F ρ₁| ≤ L * |ρ₂ - ρ₁| := by
  rw [F_eq_G' ρ₁ hρ₁, F_eq_G' ρ₂ hρ₂]
  exact G_lipschitz ρ₁ ρ₂ hρ₁ hρ₂

theorem interior_share_zero : F 0 = 0 := F_zero

/-! ## 7. Optimality -/

lemma ρstar_pos : 0 < ρstar := by
  unfold ρstar
  have h : 1 < Real.sqrt (3 / 2) := by
    exact (Real.lt_sqrt (by norm_num : 0 ≤ (1 : ℝ))).mpr (by norm_num : (1 : ℝ) ^ 2 < 3 / 2)
  linarith

lemma aOf_ρstar_sq : aOf ρstar ^ 2 = 2 / 3 := by
  have haOf : aOf ρstar = 1 / Real.sqrt (3 / 2) := by
    unfold aOf ρstar
    ring_nf
  rw [haOf, div_pow]
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ) / 2)
  field_simp [show Real.sqrt (3 / 2) ≠ 0 from
    ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ) / 2))]
  rw [hsq]
  norm_num

lemma deriv_G_ρstar : deriv G ρstar = L := by
  rw [deriv_G ρstar ρstar_pos]
  have h1sub : 0 ≤ 1 - aOf ρstar ^ 2 := by rw [aOf_ρstar_sq]; norm_num
  have hsqrt : Real.sqrt (1 - aOf ρstar ^ 2) = 1 / Real.sqrt 3 := by
    have h : (Real.sqrt (1 - aOf ρstar ^ 2)) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt h1sub, div_pow]
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
      rw [aOf_ρstar_sq]
      norm_num
    have hpos₁ : 0 < Real.sqrt (1 - aOf ρstar ^ 2) := by
      rw [aOf_ρstar_sq]
      norm_num
    have hpos₂ : 0 < 1 / Real.sqrt 3 := by positivity
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun hneg => by nlinarith)
  rw [hsqrt, aOf_ρstar_sq]
  unfold L
  field_simp [show (π : ℝ) ≠ 0 from Real.pi_ne_zero,
    show Real.sqrt 3 ≠ 0 from ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ)))]
  ring

theorem interior_share_lipschitz_optimal (c : ℝ)
    (hc : ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ → |F ρ₂ - F ρ₁| ≤ c * |ρ₂ - ρ₁|) :
    L ≤ c := by
  have hcnonneg : 0 ≤ c := by
    have hc0 := hc 0 ρstar (by norm_num) ρstar_pos.le
    have hFpos : 0 < F ρstar := by
      rw [F_eq_G' ρstar ρstar_pos.le]
      have hlt : 0 < ρstar := ρstar_pos
      obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope G hlt
        (continuousOn_G.mono (by intro x hx; exact hx.1))
        (differentiableOn_G_Ioo 0 ρstar (by norm_num))
      have hξpos : 0 < ξ := hξ.1
      have hd : 0 < deriv G ξ := by
        rw [deriv_G ξ hξpos]
        have ha : 0 < aOf ξ := aOf_pos ξ hξpos.le
        have ha1 : aOf ξ < 1 := aOf_lt_one ξ hξpos
        have hsq : 0 < 1 - aOf ξ ^ 2 := by
          have hlt : aOf ξ ^ 2 < 1 := by
            rw [sq_lt_one_iff_abs_lt_one, abs_of_pos ha]
            exact ha1
          linarith
        have hsqrt : 0 < Real.sqrt (1 - aOf ξ ^ 2) := Real.sqrt_pos.2 hsq
        positivity
      have : G ρstar - G 0 = deriv G ξ * (ρstar - 0) := by
        rw [hξeq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hG0 : G 0 = 0 := G_zero
      nlinarith
    have hρpos : 0 < ρstar := ρstar_pos
    have hle : F ρstar ≤ c * ρstar := by
      have h1 : |F ρstar - F 0| = F ρstar := by
        rw [F_zero, sub_zero]
        exact abs_of_nonneg hFpos.le
      have h2 : |ρstar - 0| = ρstar := by
        rw [sub_zero]
        exact abs_of_nonneg hρpos.le
      rwa [h1, h2] at hc0
    have hpos : 0 < c * ρstar := lt_of_lt_of_le hFpos hle
    nlinarith
  have hlip : LipschitzOnWith ⟨c, hcnonneg⟩ F (Set.Ici (0 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hxy := hc y x hy hx
    change dist (F x) (F y) ≤ (c : ℝ) * dist x y
    simpa [Real.dist_eq] using hxy
  have hs : Set.Ici (0 : ℝ) ∈ 𝓝 ρstar := Ici_mem_nhds ρstar_pos
  have hnear : F =ᶠ[𝓝 ρstar] G := by
    have hIoi : ∀ᶠ x in 𝓝 ρstar, x ∈ Set.Ioi (0 : ℝ) := Ioi_mem_nhds ρstar_pos
    exact hIoi.mono (fun x hx => F_eq_G x hx)
  have hderF : deriv F ρstar = deriv G ρstar := hnear.deriv_eq
  have hder_norm : ‖deriv F ρstar‖ ≤ c := by
    have hle := norm_deriv_le_of_lipschitzOn hs hlip
    exact hle
  have hL_norm : ‖deriv F ρstar‖ = L := by
    rw [hderF, deriv_G_ρstar]
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (by unfold L; positivity)
  exact le_trans (by rw [hL_norm]) hder_norm

end

end ObeliskV1.Interior
