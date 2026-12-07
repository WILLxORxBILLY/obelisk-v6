import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, finalist D03 (file G8). PROPOSED research, NOT Obelisk theory.

"Ceilings of the interior": what part of the ruled interior residual (CANON 3b) can never be carved,
and exactly when all of it can. Dossier: `deep-pass-2/W3/D03.md`.

ADDED names (no ruling supplies them): `protectedSet`, `innerCone`, `quadrantCone`, `e1` (the
output pole's unit vector, a label only, like Breakthrough's `e0`), `Ra`, `Rb` (the two coordinate
reflections), `topDirs`, `InOpenHalfPlane`. Nothing selects a driving law, drawing rule,
normalization, measurement method or work law. Nothing computes or sets A. `iotaE` is never a
reading and enters no L3, V or State Law.

Copied verbatim (no `.olean` exists for the pass-2 wave-1 files): `innerCone`, `innerCone_isClosed`,
`innerCone_subset_cone`, `innerCone_subset_interior`, `volume_innerCone`, `irv_le_never_full`
(P02DynamicsClass.lean, P02-c), `exprInterior_isClosed` (P07Stigmergy.lean).

New here:
* `protectedSet_subset_interior`: one lemma that contains the protected core and the protected wedge.
* `iotaE_eq`: ι = 1 − vol(I)/vol(cone); `iotaE_le_of_subset`: every protected set gives a ceiling.
* `iotaE_le_radial`, `iotaE_le_relDeparture`: the radial ceiling ι ≤ 1 − 1/(1 + ρ_max)², real form,
  and on the approved `Placement` in relative departure.
* `volume_cone_le_four`, `iotaE_le_three_quarters`, `iotaE_le_three_quarters_poles`: the
  quarter-turn ceiling ¾ (the S49 pole grid supplies the reflections).
* `volume_exprInterior_eq_zero`, `iotaE_eq_one_of_not_halfPlane`, `iotaE_lt_one_of_halfPlane`,
  `iotaE_eq_one_iff`: the exact exhaustion criterion (ι = 1 iff the A-level directions lie in no
  open half-plane), with `iotaE_lt_one_below_A` and `iotaE_eq_one_of_opposed` as corollaries, and
  `pole_exhaustion` (ADDED names `IsPole`, `PoleAt`): with A-level places on poles only, ι = 1 iff
  an opposed pole pair is present at A's level.
* `silenced_of_mem_Cdir`: silencing as a corollary of the ruled certificate (not new).
* Models: `model_full`, `model_quarter`, `model_radial`.
-/

namespace Obelisk.Deep2.G8

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough Filter Topology

noncomputable section

variable {Ct Ex : Type*}

/-! ## 0. Shared facts about the interior -/

lemma exprInterior_isClosed (X : Set Point) : IsClosed (exprInterior X) := by
  rw [exprInterior_eq_dualIn]; exact dualIn_isClosed _

lemma exprInterior_subset_cone (X : Set Point) : exprInterior X ⊆ cone := fun _ hq => hq.1

/-- The interior is convex (an intersection of the cone with half-spaces). -/
theorem convex_exprInterior (X : Set Point) : Convex ℝ (exprInterior X) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_cone hq₁.1 hq₂.1 ha hb hab, fun p hp => ?_⟩
  have h1 := hq₁.2 p hp
  have h2 := hq₂.2 p hp
  rw [pair_comm] at h1 h2 ⊢
  rw [pair_fromA_comb p q₁ q₂ a b hab]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

lemma volume_exprInterior_ne_top (X : Set Point) : volume (exprInterior X) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
    (measure_mono (exprInterior_subset_cone X))

lemma volume_cone_toReal : (volume cone).toReal = π / 3 := by
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)]

lemma vol_carved_add (X : Set Point) :
    volume (cone \ exprInterior X) + volume (exprInterior X) = volume cone := by
  rw [← measure_union Set.disjoint_sdiff_left (exprInterior_isClosed X).measurableSet,
    Set.sdiff_union_of_subset (exprInterior_subset_cone X)]

lemma irv_add (X : Set Point) : irv X + (volume (exprInterior X)).toReal = π / 3 := by
  have h := congrArg ENNReal.toReal (vol_carved_add X)
  rwa [ENNReal.toReal_add (carved_finite X) (volume_exprInterior_ne_top X),
    volume_cone_toReal] at h

/-- ι is one minus the uncarved share: `ι = 1 − vol(I)/vol(cone)`. -/
theorem iotaE_eq (X : Set Point) :
    iotaE X = 1 - (volume (exprInterior X)).toReal / (π / 3) := by
  have hpi : (π / 3) ≠ 0 := by positivity
  unfold iotaE
  rw [eq_sub_iff_add_eq, ← add_div, irv_add, div_self hpi]

/-- Every protected set (a set of places no expression of `X` opposes) gives a ceiling. -/
theorem iotaE_le_of_subset {S X : Set Point} (hS : S ⊆ exprInterior X) :
    iotaE X ≤ 1 - (volume S).toReal / (π / 3) := by
  have hpi : 0 < π / 3 := by positivity
  have key : (volume S).toReal ≤ (volume (exprInterior X)).toReal :=
    ENNReal.toReal_mono (volume_exprInterior_ne_top X) (measure_mono hS)
  rw [iotaE_eq]
  have := div_le_div_of_nonneg_right key hpi.le
  linarith

/-! ## 1. The joint protected set: one lemma for the core and the wedge -/

/-- ADDED name. For a set `U` of horizontal directions and a level `a`: the places `q` of the cone
with `⟨x_q, u⟩ ≥ −a·(1 − h_q)` for every `u ∈ U`. (`a = 0`: the protected wedge of `U`; `U` = the
unit circle: the inner cone of slope `a`.) -/
def protectedSet (U : Set Plane) (a : ℝ) : Set Point :=
  {q | q ∈ cone ∧ ∀ u ∈ U, -(a * (1 - q.2)) ≤ inner ℝ q.1 u}

/-- **Joint protection.** If every place of `X` is either on/inside the surface, or departs along
a direction `u ∈ U` with `a · axisDist ≤ 1 − h` (relative departure at most `1/a − 1` when
`‖u‖ = 1`), then the protected set of `(U, a)` is never carved. -/
theorem protectedSet_subset_interior {U : Set Plane} {a : ℝ} (X : Set Point)
    (hX : ∀ p ∈ X, p ∈ cone ∨
      (p.2 ≤ 1 ∧ ∃ r : ℝ, ∃ u ∈ U, 0 ≤ r ∧ p.1 = r • u ∧ a * r ≤ 1 - p.2)) :
    protectedSet U a ⊆ exprInterior X := by
  rintro q ⟨hq, hU⟩
  refine ⟨hq, fun p hp => ?_⟩
  rcases hX p hp with hpc | ⟨_, r, u, hu, hr, hpu, har⟩
  · exact cone_accepts hq hpc
  · change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
    rw [hpu, real_inner_smul_right]
    have h1 := hU u hu
    have hs : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left har hs]

/-! ## 2. The radial ceiling (P02-c / P07-c core, assembled) -/

/-- ADDED name (P02, verbatim): the inner cone of slope `ρ` about the axis, apex at A. -/
def innerCone (ρ : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ ρ * (1 - p.2)}

lemma innerCone_isClosed (ρ : ℝ) : IsClosed (innerCone ρ) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_const.sub continuous_snd))))

lemma innerCone_subset_cone {ρ : ℝ} (hρ1 : ρ ≤ 1) : innerCone ρ ⊆ cone := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨h0, h1, ?_⟩
  have : ρ * (1 - q.2) ≤ 1 * (1 - q.2) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
  show ‖q.1‖ ≤ 1 - q.2
  linarith

/-- Protected core (P02-c, verbatim). -/
theorem innerCone_subset_interior {ρ : ℝ} (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : innerCone ρ ⊆ exprInterior X := by
  intro q hqI
  have hq := innerCone_subset_cone hρ1 hqI
  obtain ⟨_, _, hqr⟩ := hqI
  refine ⟨hq, fun p hp => ?_⟩
  obtain ⟨_, hpr⟩ := hX p hp
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have hcs := abs_real_inner_le_norm q.1 p.1
  have hn := neg_abs_le (inner ℝ q.1 p.1)
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hkey : ‖q.1‖ * ‖p.1‖ ≤ (1 - q.2) * (1 - p.2) :=
    calc ‖q.1‖ * ‖p.1‖ ≤ ρ * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hqr (norm_nonneg _)
      _ = (1 - q.2) * (ρ * ‖p.1‖) := by ring
      _ ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hpr hq1
  linarith

theorem volume_innerCone {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    volume (innerCone ρ) = ENNReal.ofReal (ρ ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => ρ * (1 - z)) (continuous_const.mul (continuous_const.sub
    continuous_id)) (fun z hz => mul_nonneg hρ0 (by linarith [hz.2]))
  rw [show innerCone ρ = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => ρ * (1 - z)) p.2}
    from rfl, this]
  congr 1
  have hI : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  have hf : (fun z : ℝ => (ρ * (1 - z)) ^ 2 * π) = fun z => ρ ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [hf, intervalIntegral.integral_const_mul, hI]

/-- **Radial ceiling, real form** (the assembly P07 left open as `iotaE_le_ceiling`): if every
place's ray from A is at least as steep as slope `ρ ∈ [0,1]`, then `ι ≤ 1 − ρ²`. -/
theorem iotaE_le_radial {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : iotaE X ≤ 1 - ρ ^ 2 := by
  have h := iotaE_le_of_subset (innerCone_subset_interior hρ1 X hX)
  have hpi : (π / 3) ≠ 0 := by positivity
  rwa [volume_innerCone hρ0, ENNReal.toReal_ofReal (by positivity), mul_div_assoc,
    div_self hpi, mul_one] at h

/-- **Radial ceiling on the approved `Placement`, in relative departure.** If every expression's
departure is at most `m` times the cone's radius at its height (relative departure ≤ `m`), then
`ι ≤ 1 − 1/(1 + m)²`. -/
theorem iotaE_le_relDeparture (P : Placement Ct Ex) (S : Set Ex) {m : ℝ} (hm : 0 ≤ m)
    (hS : ∀ e ∈ S, (P.place e).departure ≤ m * coneRadius (P.place e).height) :
    iotaE (placesOf P S) ≤ 1 - 1 / (1 + m) ^ 2 := by
  have hpos : 0 < 1 + m := by linarith
  have hρ0 : 0 ≤ 1 / (1 + m) := by positivity
  have hρ1 : 1 / (1 + m) ≤ 1 := by rw [div_le_one hpos]; linarith
  have h := iotaE_le_radial hρ0 hρ1 (placesOf P S) ?_
  · rwa [div_pow, one_pow] at h
  · rintro _ ⟨e, he, rfl⟩
    have hd := hS e he
    have hm1 := (P.place e).height_mem
    refine ⟨hm1.2, ?_⟩
    have hn : ‖(pt P e).1‖ = (P.place e).axisDist := toPoint_axisDist _
    have h2 : (pt P e).2 = (P.place e).height := rfl
    rw [hn, h2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    unfold Place.departure coneRadius at hd
    nlinarith

/-! ## 3. The quarter-turn ceiling: contents between adjacent poles carve at most ¾ -/

/-- ADDED label: the output pole's unit vector (90°). Breakthrough's `e0` is the global pole (0°).
Which pole sits at 0° is labelling only (G29/S49). -/
def e1 : Plane := EuclideanSpace.single 1 1

lemma inner_e0 (y : Plane) : inner ℝ y e0 = y 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

lemma inner_e1 (y : Plane) : inner ℝ y e1 = y 1 := by
  simp [e1, EuclideanSpace.inner_single_right]

lemma inner_coords (y z : Plane) : inner ℝ y z = y 0 * z 0 + y 1 * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Reflection in the global axis (flips the output coordinate). -/
def Ra : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ e0).reflection

/-- Reflection in the output axis (flips the global coordinate). -/
def Rb : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ e1).reflection

lemma Ra_apply0 (y : Plane) : (Ra y) 0 = y 0 := by
  simp [Ra, Submodule.reflection_singleton_apply, e0, EuclideanSpace.inner_single_left]; ring

lemma Ra_apply1 (y : Plane) : (Ra y) 1 = -(y 1) := by
  simp [Ra, Submodule.reflection_singleton_apply, e0, EuclideanSpace.inner_single_left]

lemma Rb_apply0 (y : Plane) : (Rb y) 0 = -(y 0) := by
  simp [Rb, Submodule.reflection_singleton_apply, e1, EuclideanSpace.inner_single_left]

lemma Rb_apply1 (y : Plane) : (Rb y) 1 = y 1 := by
  simp [Rb, Submodule.reflection_singleton_apply, e1, EuclideanSpace.inner_single_left]; ring

/-- ADDED name. The quarter of the cone between the global and output poles. -/
def quadrantCone : Set Point := {q | q ∈ cone ∧ 0 ≤ inner ℝ q.1 e0 ∧ 0 ≤ inner ℝ q.1 e1}

lemma quadrantCone_isClosed : IsClosed quadrantCone := by
  show IsClosed (cone ∩ ({q : Point | 0 ≤ inner ℝ q.1 e0} ∩ {q : Point | 0 ≤ inner ℝ q.1 e1}))
  exact cone_isClosed.inter ((isClosed_le continuous_const (continuous_fst.inner continuous_const)).inter
    (isClosed_le continuous_const (continuous_fst.inner continuous_const)))

lemma quadrantCone_subset_cone : quadrantCone ⊆ cone := fun _ hq => hq.1

lemma mp_Ra : MeasurePreserving (Prod.map Ra (id : ℝ → ℝ)) volume volume :=
  (Ra.measurePreserving).prod (MeasurePreserving.id (volume : Measure ℝ))

lemma mp_Rb : MeasurePreserving (Prod.map Rb (id : ℝ → ℝ)) volume volume :=
  (Rb.measurePreserving).prod (MeasurePreserving.id (volume : Measure ℝ))

/-- The four reflected copies of the quarter cover the cone. -/
lemma cone_subset_cover : cone ⊆ ((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
    (Prod.map Rb id ⁻¹' quadrantCone)) ∪ (mirror ⁻¹' quadrantCone) := by
  intro q hq
  obtain ⟨h0, h1, hn⟩ := hq
  rcases le_or_gt 0 (q.1 0) with ha | ha <;> rcases le_or_gt 0 (q.1 1) with hb | hb
  · refine Or.inl (Or.inl (Or.inl ⟨⟨h0, h1, hn⟩, ?_, ?_⟩))
    · rw [inner_e0]; exact ha
    · rw [inner_e1]; exact hb
  · refine Or.inl (Or.inl (Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩))
    · show ‖Ra q.1‖ ≤ 1 - q.2
      rw [LinearIsometryEquiv.norm_map]; exact hn
    · show 0 ≤ inner ℝ (Ra q.1) e0
      rw [inner_e0, Ra_apply0]; exact ha
    · show 0 ≤ inner ℝ (Ra q.1) e1
      rw [inner_e1, Ra_apply1]; linarith
  · refine Or.inl (Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩)
    · show ‖Rb q.1‖ ≤ 1 - q.2
      rw [LinearIsometryEquiv.norm_map]; exact hn
    · show 0 ≤ inner ℝ (Rb q.1) e0
      rw [inner_e0, Rb_apply0]; linarith
    · show 0 ≤ inner ℝ (Rb q.1) e1
      rw [inner_e1, Rb_apply1]; exact hb
  · refine Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩
    · show ‖-q.1‖ ≤ 1 - q.2
      rw [norm_neg]; exact hn
    · show 0 ≤ inner ℝ (-q.1) e0
      rw [inner_neg_left, inner_e0]; linarith
    · show 0 ≤ inner ℝ (-q.1) e1
      rw [inner_neg_left, inner_e1]; linarith

/-- The quarter holds at least a quarter of the cone's volume. -/
theorem volume_cone_le_four : volume cone ≤ 4 * volume quadrantCone := by
  have hm := quadrantCone_isClosed.measurableSet
  have hA : volume (Prod.map Ra id ⁻¹' quadrantCone) = volume quadrantCone :=
    mp_Ra.measure_preimage hm.nullMeasurableSet
  have hB : volume (Prod.map Rb id ⁻¹' quadrantCone) = volume quadrantCone :=
    mp_Rb.measure_preimage hm.nullMeasurableSet
  have hC : volume (mirror ⁻¹' quadrantCone) = volume quadrantCone :=
    mirror_measurePreserving.measure_preimage hm.nullMeasurableSet
  calc volume cone ≤ volume (((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
        (Prod.map Rb id ⁻¹' quadrantCone)) ∪ (mirror ⁻¹' quadrantCone)) :=
        measure_mono cone_subset_cover
    _ ≤ volume ((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
        (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) :=
        measure_union_le _ _
    _ ≤ (volume (quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) +
        volume (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) := by
        gcongr; exact measure_union_le _ _
    _ ≤ ((volume quadrantCone + volume (Prod.map Ra id ⁻¹' quadrantCone)) +
        volume (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) := by
        gcongr; exact measure_union_le _ _
    _ = 4 * volume quadrantCone := by rw [hA, hB, hC]; ring

/-- **Quarter-turn ceiling (set form, then ¾).** If every departing place of `X` has its direction
in the closed quarter-turn between the global and output poles, the quarter of the cone on that
side is never carved, and `ι ≤ ¾`. -/
theorem iotaE_le_three_quarters (X : Set Point) (hX : ∀ p ∈ X, p.2 ≤ 1)
    (hdir : ∀ p ∈ X, p ∉ cone → 0 ≤ inner ℝ p.1 e0 ∧ 0 ≤ inner ℝ p.1 e1) :
    iotaE X ≤ 3 / 4 := by
  have hsub : quadrantCone ⊆ exprInterior X := by
    rintro q ⟨hq, hq0, hq1⟩
    refine ⟨hq, fun p hp => ?_⟩
    by_cases hpc : p ∈ cone
    · exact cone_accepts hq hpc
    · obtain ⟨hp0, hp1⟩ := hdir p hp hpc
      change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
      rw [inner_e0] at hq0 hp0
      rw [inner_e1] at hq1 hp1
      rw [inner_coords]
      have := mul_nonneg (sub_nonneg.2 hq.2.1) (sub_nonneg.2 (hX p hp))
      nlinarith [mul_nonneg hq0 hp0, mul_nonneg hq1 hp1]
  have h := iotaE_le_of_subset hsub
  have hQ : volume quadrantCone ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono quadrantCone_subset_cone)
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hQ) volume_cone_le_four
  rw [ENNReal.toReal_mul, volume_cone_toReal] at h4
  norm_num at h4
  have hpi : 0 < π / 3 := by positivity
  have h5 : 1 / 4 ≤ (volume quadrantCone).toReal / (π / 3) := by
    rw [le_div_iff₀ hpi]; linarith
  linarith

/-- **Quarter-turn ceiling on the approved `Placement`.** If every departing expression's
direction lies between the global pole (0°) and the output pole (90°), then `ι ≤ ¾`. -/
theorem iotaE_le_three_quarters_poles (P : Placement Ct Ex) (S : Set Ex)
    (hS : ∀ e ∈ S, 0 < (P.place e).departure →
      0 ≤ Real.Angle.cos (P.place e).direction ∧ 0 ≤ Real.Angle.sin (P.place e).direction) :
    iotaE (placesOf P S) ≤ 3 / 4 := by
  apply iotaE_le_three_quarters
  · rintro _ ⟨e, -, rfl⟩
    exact (P.place e).height_mem.2
  · rintro _ ⟨e, he, rfl⟩ hnc
    have hdep : 0 < (P.place e).departure := by
      rcases lt_or_eq_of_le ((P.place e).departure_nonneg (P.outside e)) with h | h
      · exact h
      · exact absurd ((toPoint_mem_cone_iff _ (P.outside e)).2 h.symm) hnc
    obtain ⟨hc, hs⟩ := hS e he hdep
    have hd := (P.place e).dist_nonneg
    have hc' : (dirVec (P.place e).direction) 0 = Real.Angle.cos (P.place e).direction := by
      simp [dirVec]
    have hs' : (dirVec (P.place e).direction) 1 = Real.Angle.sin (P.place e).direction := by
      simp [dirVec]
    refine ⟨?_, ?_⟩
    · show 0 ≤ inner ℝ ((P.place e).axisDist • dirVec (P.place e).direction) e0
      rw [real_inner_smul_left, inner_e0, hc']
      exact mul_nonneg hd hc
    · show 0 ≤ inner ℝ ((P.place e).axisDist • dirVec (P.place e).direction) e1
      rw [real_inner_smul_left, inner_e1, hs']
      exact mul_nonneg hd hs

/-! ## 4. Exhaustion: ι = 1 exactly when the A-level directions lie in no open half-plane -/

/-- ADDED name. The horizontal parts of the places of `X` at A's own level, off the axis (the apex
is reserved for A: review item 3). -/
def topDirs (X : Set Point) : Set Plane := {y | y ≠ 0 ∧ ((y, (1 : ℝ)) : Point) ∈ X}

/-- ADDED name. A set of horizontal vectors lies in an open half-plane bounded by a line through
the axis. -/
def InOpenHalfPlane (D : Set Plane) : Prop := ∃ v : Plane, ∀ y ∈ D, 0 < inner ℝ v y

/-- A closed convex set with no interior point has volume zero. -/
lemma volume_eq_zero_of_interior_empty {s : Set Point} (hc : Convex ℝ s) (hcl : IsClosed s)
    (hi : interior s = ∅) : volume s = 0 := by
  have hf : frontier s = s := by
    simp only [frontier, hcl.closure_eq, hi, Set.sdiff_empty]
  have h := hc.addHaar_frontier ((volume : Measure Plane).prod (volume : Measure ℝ))
  rw [hf] at h
  exact h

/-- **Exhaustion, sufficiency.** If the A-level directions lie in no open half-plane, the
uncarved interior has volume zero. No finiteness is needed. -/
theorem volume_exprInterior_eq_zero (X : Set Point) (hD : ¬ InOpenHalfPlane (topDirs X)) :
    volume (exprInterior X) = 0 := by
  apply volume_eq_zero_of_interior_empty (convex_exprInterior X) (exprInterior_isClosed X)
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hne
  apply hD
  refine ⟨q.1, fun y hy => ?_⟩
  obtain ⟨hy0, hyX⟩ := hy
  have hnhds : exprInterior X ∈ 𝓝 q := mem_interior_iff_mem_nhds.mp hq
  have hc : Continuous (fun t : ℝ => q - t • (((y, (0 : ℝ)) : Point))) := by fun_prop
  have hcont : Tendsto (fun t : ℝ => q - t • (((y, (0 : ℝ)) : Point))) (𝓝 0) (𝓝 q) := by
    simpa using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q - t • (((y, (0 : ℝ)) : Point)) ∈ exprInterior X :=
    (tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually_mem hnhds
  obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have htpos' : 0 < t := htpos
  have h := ht.2 _ hyX
  change 0 ≤ inner ℝ (q - t • ((y, (0 : ℝ)) : Point)).1 y +
    (1 - (q - t • ((y, (0 : ℝ)) : Point)).2) * (1 - 1) at h
  simp only [Prod.fst_sub, Prod.smul_fst, sub_self, mul_zero, add_zero, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hn : 0 < ‖y‖ ^ 2 := by
    have := norm_pos_iff.mpr hy0
    positivity
  nlinarith [mul_pos htpos' hn]

theorem iotaE_eq_one_of_not_halfPlane (X : Set Point) (hD : ¬ InOpenHalfPlane (topDirs X)) :
    iotaE X = 1 := by
  rw [iotaE_eq, volume_exprInterior_eq_zero X hD]
  simp

lemma eventually_pos_affine {a b : ℝ} (h : 0 < b ∨ (b = 0 ∧ 0 < a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε * a + b := by
  rcases h with hb | ⟨hb, ha⟩
  · have hc : Continuous (fun ε : ℝ => ε * a + b) := by fun_prop
    have : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε * a + b :=
      (hc.tendsto 0).eventually_const_lt (by simpa using hb)
    exact eventually_nhdsWithin_of_eventually_nhds this
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hb, add_zero]
    exact mul_pos hε ha

lemma continuous_pair_left (p : Point) : Continuous fun q : Point => pair (fromA q) (fromA p) := by
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

/-- **Exhaustion, necessity (finite states).** If the A-level directions lie in some open
half-plane, a nonempty open piece of the cone stays uncarved: `ι < 1`. -/
theorem iotaE_lt_one_of_halfPlane (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0)) (hD : InOpenHalfPlane (topDirs X)) :
    iotaE X < 1 := by
  obtain ⟨v, hv⟩ := hD
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ X, 0 < ε * inner ℝ v p.1 + (1 / 2) * (1 - p.2) := by
    refine (hfin.eventually_all).2 (fun p hp => eventually_pos_affine ?_)
    rcases lt_or_eq_of_le (hX p hp).1 with hlt | heq
    · left; nlinarith
    · right
      refine ⟨by rw [heq]; ring, ?_⟩
      apply hv
      refine ⟨(hX p hp).2 heq, ?_⟩
      rw [show ((p.1, (1 : ℝ)) : Point) = p from Prod.ext rfl heq.symm]
      exact hp
  have hcv : Continuous (fun ε : ℝ => ε * ‖v‖) := by fun_prop
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖v‖ < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hcv.tendsto 0).eventually_lt_const (by norm_num))
  obtain ⟨ε, ⟨hεX, hεv⟩, hεpos⟩ := ((hev.and hsmall).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hεpos
  let U : Set Point := {q | 0 < q.2} ∩ ({q | q.2 < 1} ∩ ({q | ‖q.1‖ < 1 - q.2} ∩
    ⋂ p ∈ X, {q | 0 < pair (fromA q) (fromA p)}))
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_fst)
          (continuous_const.sub continuous_snd)).inter
          (hfin.isOpen_biInter fun p _ => isOpen_lt continuous_const (continuous_pair_left p))))
  have hUsub : U ⊆ exprInterior X := by
    rintro q ⟨h0, h1, h2, h3⟩
    refine ⟨⟨h0.le, h1.le, h2.le⟩, fun p hp => ?_⟩
    have := Set.mem_iInter₂.mp h3 p hp
    exact le_of_lt this
  have hq0 : ((ε • v, (1 / 2 : ℝ)) : Point) ∈ U := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · show ‖ε • v‖ < 1 - 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      linarith
    · refine Set.mem_iInter₂.mpr (fun p hp => ?_)
      show 0 < inner ℝ (ε • v) p.1 + (1 - 1 / 2) * (1 - p.2)
      rw [real_inner_smul_left]
      have := hεX p hp
      linarith
  have hpos : 0 < volume (exprInterior X) :=
    lt_of_lt_of_le (hUo.measure_pos volume ⟨_, hq0⟩) (measure_mono hUsub)
  have hpos' : 0 < (volume (exprInterior X)).toReal :=
    ENNReal.toReal_pos hpos.ne' (volume_exprInterior_ne_top X)
  rw [iotaE_eq]
  have hpi : 0 < π / 3 := by positivity
  have := div_pos hpos' hpi
  linarith

/-- **Exhaustion criterion (finite states).** `ι = 1` exactly when the directions of the places at
A's own level lie in no open half-plane. -/
theorem iotaE_eq_one_iff (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0)) :
    iotaE X = 1 ↔ ¬ InOpenHalfPlane (topDirs X) :=
  ⟨fun h hD => (iotaE_lt_one_of_halfPlane X hfin hX hD).ne h,
    iotaE_eq_one_of_not_halfPlane X⟩

/-- **Never fully carved below A's level** (finite states). -/
theorem iotaE_lt_one_below_A (X : Set Point) (hfin : X.Finite) (hX : ∀ p ∈ X, p.2 < 1) :
    iotaE X < 1 :=
  iotaE_lt_one_of_halfPlane X hfin
    (fun p hp => ⟨(hX p hp).le, fun h => absurd h (hX p hp).ne⟩)
    ⟨0, fun _y hy => absurd (hX _ hy.2) (lt_irrefl _)⟩

/-- **An opposed pair at A's level exhausts the interior** (e.g. input with output, or local with
global, both at A's own level; any departure). -/
theorem iotaE_eq_one_of_opposed (X : Set Point) {y : Plane} (hy : y ≠ 0)
    (h1 : ((y, (1 : ℝ)) : Point) ∈ X) (h2 : ((-y, (1 : ℝ)) : Point) ∈ X) : iotaE X = 1 := by
  apply iotaE_eq_one_of_not_halfPlane
  rintro ⟨v, hv⟩
  have a := hv y ⟨hy, h1⟩
  have b := hv (-y) ⟨neg_ne_zero.mpr hy, h2⟩
  rw [inner_neg_right] at b
  linarith

/-- ADDED name: the four pole unit vectors, a quarter-turn apart (G29/S49 labels): global `e0`,
local `-e0`, output `e1`, input `-e1`. -/
def IsPole (u : Plane) : Prop := u = e0 ∨ u = -e0 ∨ u = e1 ∨ u = -e1

/-- ADDED name: some place of `X` at A's own level departs in pole direction `u`. -/
def PoleAt (X : Set Point) (u : Plane) : Prop := ∃ y ∈ topDirs X, ∃ r : ℝ, 0 < r ∧ y = r • u

lemma inner_v_e0 (s0 s1 : ℝ) : inner ℝ (s0 • e0 + s1 • e1) e0 = s0 := by
  rw [inner_e0]; simp [e0, e1]

lemma inner_v_e1 (s0 s1 : ℝ) : inner ℝ (s0 • e0 + s1 • e1) e1 = s1 := by
  rw [inner_e1]; simp [e0, e1]

/-- **Pole form of exhaustion.** If every place at A's own level lies on a pole direction, then
`ι = 1` exactly when some pole and its opposite pole both carry a place at A's level (global with
local, or output with input). Adjacent poles alone never exhaust. -/
theorem pole_exhaustion (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0))
    (hpole : ∀ y ∈ topDirs X, ∃ r : ℝ, 0 < r ∧ ∃ u, IsPole u ∧ y = r • u) :
    iotaE X = 1 ↔ ∃ u, IsPole u ∧ PoleAt X u ∧ PoleAt X (-u) := by
  rw [iotaE_eq_one_iff X hfin hX]
  constructor
  · intro hD
    by_contra hno
    apply hD
    have hn0 : ¬ (PoleAt X e0 ∧ PoleAt X (-e0)) := fun h => hno ⟨e0, Or.inl rfl, h⟩
    have hn1 : ¬ (PoleAt X e1 ∧ PoleAt X (-e1)) :=
      fun h => hno ⟨e1, Or.inr (Or.inr (Or.inl rfl)), h⟩
    obtain ⟨s0, hs0a, hs0b⟩ : ∃ s0 : ℝ, (PoleAt X e0 → s0 = 1) ∧ (PoleAt X (-e0) → s0 = -1) := by
      by_cases h : PoleAt X (-e0)
      · exact ⟨-1, fun h' => absurd ⟨h', h⟩ hn0, fun _ => rfl⟩
      · exact ⟨1, fun _ => rfl, fun h' => absurd h' h⟩
    obtain ⟨s1, hs1a, hs1b⟩ : ∃ s1 : ℝ, (PoleAt X e1 → s1 = 1) ∧ (PoleAt X (-e1) → s1 = -1) := by
      by_cases h : PoleAt X (-e1)
      · exact ⟨-1, fun h' => absurd ⟨h', h⟩ hn1, fun _ => rfl⟩
      · exact ⟨1, fun _ => rfl, fun h' => absurd h' h⟩
    refine ⟨s0 • e0 + s1 • e1, fun y hy => ?_⟩
    obtain ⟨r, hr, u, hu, rfl⟩ := hpole y hy
    rw [real_inner_smul_right]
    apply mul_pos hr
    rcases hu with rfl | rfl | rfl | rfl
    · rw [inner_v_e0, hs0a ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_neg_right, inner_v_e0, hs0b ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_v_e1, hs1a ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_neg_right, inner_v_e1, hs1b ⟨_, hy, r, hr, rfl⟩]; norm_num
  · rintro ⟨u, -, ⟨y1, hy1, r1, hr1, rfl⟩, ⟨y2, hy2, r2, hr2, rfl⟩⟩ ⟨v, hv⟩
    have a := hv _ hy1
    have b := hv _ hy2
    rw [real_inner_smul_right] at a b
    rw [inner_neg_right] at b
    have h1 : 0 < inner ℝ v u := pos_of_mul_pos_right a hr1.le
    have h2 : 0 < -inner ℝ v u := pos_of_mul_pos_right b hr2.le
    linarith

/-! ## 5. Silencing (a corollary of the ruled certificate; not new) -/

/-- A place whose direction from A is already in `Cdir X` changes nothing: it is silenced. -/
theorem silenced_of_mem_Cdir {X : Set Point} {p : Point} (hp : p ∈ Cdir X) :
    irv (insert p X) = irv X :=
  le_antisymm (irv_certificate (Set.insert_subset hp (Cdir.le_closure X)))
    (irv_le_of_subset (exprInterior_anti (Set.subset_insert p X)))

/-! ## 6. Models (non-vacuity) -/

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h; have := norm_e0; rw [h, norm_zero] at this; norm_num at this

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have : (e1 : Plane) 1 = 0 := by rw [h]; rfl
  simp [e1] at this

/-- Global (0°) at A's own level, distance 1 from the axis. -/
def pG : Point := (e0, 1)
/-- Local (180°) at A's own level. -/
def pL : Point := (-e0, 1)
/-- Output (90°) at A's own level. -/
def pO : Point := (e1, 1)

/-- **Model: full carving.** Global and local at A's own level: `ι = 1`. -/
theorem model_full : iotaE ({pG, pL} : Set Point) = 1 :=
  iotaE_eq_one_of_opposed _ e0_ne_zero (Or.inl rfl) (Or.inr rfl)

/-- **Model: the quarter-turn ceiling and strict non-exhaustion are both satisfiable.** Global and
output at A's own level: `ι ≤ ¾` and `ι < 1`. -/
theorem model_quarter :
    iotaE ({pG, pO} : Set Point) ≤ 3 / 4 ∧ iotaE ({pG, pO} : Set Point) < 1 := by
  have h00 : inner ℝ e0 e0 = 1 := by rw [inner_e0]; simp [e0]
  have h01 : inner ℝ e0 e1 = 0 := by rw [inner_e1]; simp [e0]
  have h10 : inner ℝ e1 e0 = 0 := by rw [inner_e0]; simp [e1]
  have h11 : inner ℝ e1 e1 = 1 := by rw [inner_e1]; simp [e1]
  refine ⟨?_, ?_⟩
  · apply iotaE_le_three_quarters
    · rintro p (rfl | rfl) <;> norm_num [pG, pO]
    · rintro p (rfl | rfl) _
      · show 0 ≤ inner ℝ e0 e0 ∧ 0 ≤ inner ℝ e0 e1
        rw [h00, h01]; norm_num
      · show 0 ≤ inner ℝ e1 e0 ∧ 0 ≤ inner ℝ e1 e1
        rw [h10, h11]; norm_num
  · apply iotaE_lt_one_of_halfPlane _ ((Set.finite_singleton _).insert _)
    · rintro p (rfl | rfl)
      · exact ⟨le_refl _, fun _ => e0_ne_zero⟩
      · exact ⟨le_refl _, fun _ => e1_ne_zero⟩
    · refine ⟨e0 + e1, fun y hy => ?_⟩
      rcases hy.2 with h | h
      · have : y = e0 := (Prod.mk.inj h).1
        rw [this, inner_add_left, h00, h10]
        norm_num
      · have : y = e1 := (Prod.mk.inj h).1
        rw [this, inner_add_left, h01, h11]
        norm_num

/-- **Model: the radial ceiling on the approved `Placement`.** Breakthrough's model `MA` (one
content at height 0, global direction, departure 1 = relative departure 1) has `0 < ι ≤ ¾`. -/
theorem model_radial :
    0 < iotaE (placesOf MA Set.univ) ∧ iotaE (placesOf MA Set.univ) ≤ 3 / 4 := by
  refine ⟨div_pos modelA_irv_start (by positivity), ?_⟩
  have h := iotaE_le_relDeparture MA Set.univ (m := 1) zero_le_one (fun e _ => by
    show plA.departure ≤ 1 * coneRadius plA.height
    rw [plA_dep]; norm_num [coneRadius, plA])
  norm_num at h
  linarith

#print axioms protectedSet_subset_interior
#print axioms iotaE_eq
#print axioms iotaE_le_radial
#print axioms iotaE_le_relDeparture
#print axioms volume_cone_le_four
#print axioms iotaE_le_three_quarters
#print axioms iotaE_le_three_quarters_poles
#print axioms volume_exprInterior_eq_zero
#print axioms iotaE_lt_one_of_halfPlane
#print axioms iotaE_eq_one_iff
#print axioms iotaE_lt_one_below_A
#print axioms iotaE_eq_one_of_opposed
#print axioms pole_exhaustion
#print axioms silenced_of_mem_Cdir
#print axioms model_full
#print axioms model_quarter
#print axioms model_radial

end

end Obelisk.Deep2.G8
