import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, finalist D04 (file G4). PROPOSED research, NOT Obelisk theory.

"Relative departure is the interior's unit of closeness": contraction toward A, the radial
ceiling, the explicit rate under the proposed rule R-a, the gap's control by plain departure, the
single-content reduction of the interior's change, and the exact dichotomy at A's level for the
limit forms of H1's encodings (inside versus outside). Nothing here is a ruling; every assumption
no ruling supplies is marked ADDED. The approved modules and the ruled interior (pass 1,
`Obelisk.Deep.Breakthrough`) are imported unchanged; no existing file is edited.

ADDED, as they appear below:
* ADDED name `depP` (D2's departure read on a point of the ambient space).
* ADDED names `innerCone` (protected core; copied verbatim from Deep2/P02DynamicsClass.lean,
  which has no built `.olean`), `tubeD`, `carvedBy`, `NestedCarve`.
* ADDED (gap lines only): the hull candidate drawing `convexHull ℝ`, never selected.
* ADDED model of a run (`Rays`): a fixed finite content set, each content with its ray fixed
  across moments (A10 across moments, ruled), every expression on its ray; a state is given by a
  departure profile `d : C → ℝ`, `d c ≥ 0`; by pass-1 W9 only the outermost expression of each
  content matters, and an absent content is recorded as departure 0 (ADDED convention: its place
  then lies in the cone and changes neither residual).
* ADDED encodings `LimZero`, `LiminfZero` of the pending H1 question (none is chosen).
* ADDED rule R-a (as a hypothesis only): every content ray has height `< 1`.
No driving law, drawing rule, normalization, measurement or work law is selected. Nothing computes
or sets A (A appears only as the origin of `fromA` and the centre of `towardA`). `iotaE` is never a
reading and never enters L3, V or the State Law.
-/

namespace Obelisk.Deep2.G4

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough Filter Topology

noncomputable section

/-! ## 1. Departure of a point, and the contraction toward A -/

/-- D2's departure, read on a point: distance from the axis minus the cone's radius there. -/
def depP (p : Point) : ℝ := ‖p.1‖ - (1 - p.2)

/-- Pulling toward A by the factor `t` scales departure by `t`. -/
theorem depP_towardA {t : ℝ} (ht : 0 ≤ t) (p : Point) : depP (towardA t p) = t * depP p := by
  simp only [depP, towardA, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring

/-- **Contraction invariance.** Pulling every expression toward A along its line through A leaves
the ruled interior unchanged (degree-0 homogeneity of the ruled pairing). -/
theorem exprInterior_towardA_image (X : Set Point) {t : ℝ} (ht : 0 < t) :
    exprInterior (towardA t '' X) = exprInterior X := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun p hp => ?_⟩
    have h := hall _ ⟨p, hp, rfl⟩
    rw [fromA_towardA, pair_smul_right] at h
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ht hneg
    linarith
  · rintro ⟨hq, hall⟩
    refine ⟨hq, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [fromA_towardA, pair_smul_right]
    exact mul_nonneg ht.le (hall p hp)

theorem iotaE_towardA_image (X : Set Point) {t : ℝ} (ht : 0 < t) :
    iotaE (towardA t '' X) = iotaE X := by
  unfold iotaE irv; rw [exprInterior_towardA_image X ht]

/-! ## 2. The protected core and the radial ceiling (core lemmas copied from P02DynamicsClass) -/

/-- The inner cone of slope `k` under A (verbatim from Deep2/P02DynamicsClass.lean). -/
def innerCone (k : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ k * (1 - p.2)}

lemma innerCone_isClosed (k : ℝ) : IsClosed (innerCone k) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_const.sub continuous_snd))))

lemma innerCone_subset_cone {k : ℝ} (hk1 : k ≤ 1) : innerCone k ⊆ cone := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨h0, h1, ?_⟩
  have : k * (1 - q.2) ≤ 1 * (1 - q.2) := mul_le_mul_of_nonneg_right hk1 (by linarith)
  show ‖q.1‖ ≤ 1 - q.2
  linarith

theorem innerCone_subset_interior {k : ℝ} (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : innerCone k ⊆ exprInterior X := by
  intro q hqI
  have hq := innerCone_subset_cone hk1 hqI
  obtain ⟨_, _, hqr⟩ := hqI
  refine ⟨hq, fun p hp => ?_⟩
  obtain ⟨_, hpr⟩ := hX p hp
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have hcs := abs_real_inner_le_norm q.1 p.1
  have hn := neg_abs_le (inner ℝ q.1 p.1)
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hkey : ‖q.1‖ * ‖p.1‖ ≤ (1 - q.2) * (1 - p.2) :=
    calc ‖q.1‖ * ‖p.1‖ ≤ k * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hqr (norm_nonneg _)
      _ = (1 - q.2) * (k * ‖p.1‖) := by ring
      _ ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hpr hq1
  linarith

theorem volume_innerCone {k : ℝ} (hk0 : 0 ≤ k) :
    volume (innerCone k) = ENNReal.ofReal (k ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => k * (1 - z)) (continuous_const.mul (continuous_const.sub
    continuous_id)) (fun z hz => mul_nonneg hk0 (by linarith [hz.2]))
  rw [show innerCone k = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => k * (1 - z)) p.2}
    from rfl, this]
  congr 1
  have hI : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  have hf : (fun z : ℝ => (k * (1 - z)) ^ 2 * π) = fun z => k ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [hf, intervalIntegral.integral_const_mul, hI]

theorem irv_le_never_full {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : irv X ≤ (1 - k ^ 2) * (π / 3) := by
  have hsub := innerCone_subset_cone hk1
  have hmeas := (innerCone_isClosed k).measurableSet
  have hsplit : volume (cone \ innerCone k) + volume (innerCone k) = volume cone := by
    rw [← measure_union Set.disjoint_sdiff_left hmeas, Set.diff_union_of_subset hsub]
  have hfin1 : volume (cone \ innerCone k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.diff_subset)
  have hfin2 : volume (innerCone k) ≠ ⊤ := by
    rw [volume_innerCone hk0]; exact ENNReal.ofReal_ne_top
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hfin1 hfin2, volume_innerCone hk0, volume_cone,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  have hle : irv X ≤ (volume (cone \ innerCone k)).toReal :=
    ENNReal.toReal_mono hfin1 (measure_mono (Set.diff_subset_diff_right
      (innerCone_subset_interior hk1 X hX)))
  nlinarith

/-- **Radial ceiling, as a share.** If every place's slope from A is at most `1/k`, then
`ι ≤ 1 − k²`. -/
theorem iotaE_le_ceiling {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : iotaE X ≤ 1 - k ^ 2 := by
  have h := irv_le_never_full hk0 hk1 X hX
  unfold iotaE
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem one_sub_inv_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 - (1 / (1 + ρ)) ^ 2 ≤ 2 * ρ := by
  have hpos : 0 < (1 + ρ) ^ 2 := by positivity
  have key : 1 - 2 * ρ ≤ 1 / (1 + ρ) ^ 2 := by
    rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg ρ, mul_nonneg hρ (sq_nonneg ρ)]
  rw [div_pow, one_pow]; linarith

/-- **The rate under R-a (pointwise form).** If every place lies at height at most `hTop < 1` and
has departure at most `D`, then `ι ≤ 2·D/(1 − hTop)`. -/
theorem iotaE_le_rate {X : Set Point} {hTop D : ℝ} (hT : hTop < 1) (hD : 0 ≤ D)
    (hX : ∀ p ∈ X, p.2 ≤ hTop ∧ depP p ≤ D) : iotaE X ≤ 2 * D / (1 - hTop) := by
  have hs : 0 < 1 - hTop := by linarith
  set ρ := D / (1 - hTop) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hD hs.le
  have hDρ : D = ρ * (1 - hTop) := by rw [hρ]; field_simp
  have h1ρ : 0 < 1 + ρ := by linarith
  have hk0 : 0 ≤ 1 / (1 + ρ) := by positivity
  have hk1 : 1 / (1 + ρ) ≤ 1 := by rw [div_le_one h1ρ]; linarith
  have hXk : ∀ p ∈ X, p.2 ≤ 1 ∧ 1 / (1 + ρ) * ‖p.1‖ ≤ 1 - p.2 := by
    intro p hp
    obtain ⟨hh, hd⟩ := hX p hp
    refine ⟨by linarith, ?_⟩
    have hsp : 1 - hTop ≤ 1 - p.2 := by linarith
    have h2 : D ≤ ρ * (1 - p.2) := by rw [hDρ]; exact mul_le_mul_of_nonneg_left hsp hρ0
    have h3 : ‖p.1‖ ≤ (1 + ρ) * (1 - p.2) := by unfold depP at hd; nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h1ρ]
    nlinarith
  have hc := iotaE_le_ceiling hk0 hk1 X hXk
  have hb := one_sub_inv_sq_le hρ0
  have : 2 * D / (1 - hTop) = 2 * ρ := by rw [hρ]; ring
  rw [this]; linarith

/-! ## 3. The gap is controlled by plain departure (hull candidate only) -/

/-- The truncated cone pushed out by `D`: every place of the slab with departure at most `D`. -/
def tubeD (D : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 + D - p.2}

theorem convex_tubeD (D : ℝ) : Convex ℝ (tubeD D) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * (1 + D - p.2) := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * (1 + D - q.2) := mul_le_mul_of_nonneg_left hqx hb
  have hR : a * (1 + D) + b * (1 + D) = 1 + D := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · show ‖(a • p + b • q).1‖ ≤ 1 + D - (a • p + b • q).2
    rw [e1, e2]
    nlinarith

theorem volume_tubeD {D : ℝ} (hD : 0 ≤ D) :
    volume (tubeD D) = ENNReal.ofReal (π * ((1 + D) ^ 3 - D ^ 3) / 3) := by
  have := volume_slices (fun z => 1 + D - z) (continuous_const.sub continuous_id)
    (fun z hz => by linarith [hz.2])
  rw [show tubeD D = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 + D - z) p.2}
    from rfl, this]
  congr 1
  simp only [intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1)
    (1 + D)
  simp only [sub_zero] at h
  rw [h, show (1 + D - 1 : ℝ) = D by ring, integral_pow]; ring

/-- **The gap is controlled by plain departure.** Under the hull candidate, if every place has
departure at most `D`, the gap is at most `π·D·(1 + D)`, at every height (A's level included). -/
theorem gap_hull_le {X : Set Point} {D : ℝ} (hD : 0 ≤ D)
    (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ depP p ≤ D) :
    gapOf (convexHull ℝ) X ≤ π * D * (1 + D) := by
  have hsub : X ∪ cone ⊆ tubeD D := by
    rintro p (hp | ⟨h0, h1, hx⟩)
    · obtain ⟨h0, h1, hd⟩ := hX p hp
      refine ⟨h0, h1, ?_⟩
      show ‖p.1‖ ≤ 1 + D - p.2
      unfold depP at hd; linarith
    · refine ⟨h0, h1, ?_⟩
      show ‖p.1‖ ≤ 1 + D - p.2
      have : ‖p.1‖ ≤ 1 - p.2 := hx
      linarith
  have hhull : drawn (convexHull ℝ) X ⊆ tubeD D := convexHull_min hsub (convex_tubeD D)
  have hfin : volume (tubeD D) ≠ ⊤ := by rw [volume_tubeD hD]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin (measure_mono hhull)
  have hnn : 0 ≤ π * ((1 + D) ^ 3 - D ^ 3) / 3 := by
    have : 0 ≤ (1 + D) ^ 3 - D ^ 3 := by nlinarith [sq_nonneg D]
    exact div_nonneg (mul_nonneg pi_pos.le this) (by norm_num)
  rw [volume_tubeD hD, ENNReal.toReal_ofReal hnn] at hle
  have key : π * ((1 + D) ^ 3 - D ^ 3) / 3 - π / 3 = π * D * (1 + D) := by ring
  unfold gapOf
  linarith

/-! ## 4. Single-content reduction of the interior's change (no drawing rule) -/

/-- ADDED name: the part of the cone that the place `p` alone carves. -/
def carvedBy (p : Point) : Set Point := cone \ exprInterior {p}

lemma carvedBy_measurable (p : Point) : MeasurableSet (carvedBy p) :=
  cone_isClosed.measurableSet.diff
    (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)

lemma carvedBy_ne_top (p : Point) : volume (carvedBy p) ≠ ⊤ := carved_finite {p}

lemma irv_single (p : Point) : irv {p} = (volume (carvedBy p)).toReal := rfl

/-- ADDED word: two places carve nested regions (one carving contains the other). By ray
dominance this holds for two places of one content (A10) and when one place lies in the cone. -/
def NestedCarve (p p' : Point) : Prop := carvedBy p ⊆ carvedBy p' ∨ carvedBy p' ⊆ carvedBy p

theorem nestedCarve_of_rayDom {p p' : Point} (hp : p.2 ≤ 1) (h : RayDom p p') :
    NestedCarve p p' :=
  Or.inl (Set.diff_subset_diff_right (exprInterior_rayDom hp h))

theorem carvedBy_eq_empty {p : Point} (hp : p ∈ cone) : carvedBy p = ∅ := by
  unfold carvedBy
  rw [exprInterior_eq_cone_of_subset (Set.singleton_subset_iff.2 hp), Set.diff_self]

theorem nestedCarve_of_mem_cone_left {p p' : Point} (hp : p ∈ cone) : NestedCarve p p' :=
  Or.inl (by rw [carvedBy_eq_empty hp]; exact Set.empty_subset _)

theorem carved_range {C : Type*} (p : C → Point) :
    cone \ exprInterior (Set.range p) = ⋃ c, carvedBy (p c) := by
  rw [carved_eq_iUnion, Set.biUnion_range]; rfl

lemma abs_toReal_sub_le (A B : Set Point) (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    |(volume A).toReal - (volume B).toReal| ≤ (volume (symmDiff A B)).toReal := by
  have hS : volume (symmDiff A B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hB⟩)
      ((measure_mono (symmDiff_le_sup (a := A) (b := B))).trans (measure_union_le A B))
  have h1 : volume A ≤ volume B + volume (symmDiff A B) := by
    refine (measure_mono (fun x hx => ?_)).trans (measure_union_le B (symmDiff A B))
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hx, hb⟩))
  have h2 : volume B ≤ volume A + volume (symmDiff A B) := by
    refine (measure_mono (fun x hx => ?_)).trans (measure_union_le A (symmDiff A B))
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hx, ha⟩))
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, hS⟩) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hS⟩) h2
  rw [ENNReal.toReal_add hB hS] at r1
  rw [ENNReal.toReal_add hA hS] at r2
  rw [abs_sub_le_iff]; constructor <;> linarith

lemma symmDiff_iUnion_subset {C : Type*} (A B : C → Set Point) :
    symmDiff (⋃ c, A c) (⋃ c, B c) ⊆ ⋃ c, symmDiff (A c) (B c) := by
  intro x hx
  rcases Set.mem_symmDiff.1 hx with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨c, Set.mem_symmDiff.2 (Or.inl ⟨hc, fun h => hb (Set.mem_iUnion.2 ⟨c, h⟩)⟩)⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2 ⟨c, Set.mem_symmDiff.2 (Or.inr ⟨hc, fun h => ha (Set.mem_iUnion.2 ⟨c, h⟩)⟩)⟩

lemma symmDiff_nested_toReal {p p' : Point} (h : NestedCarve p p') :
    (volume (symmDiff (carvedBy p) (carvedBy p'))).toReal = |irv {p'} - irv {p}| := by
  rcases h with h | h
  · rw [symmDiff_of_le h, measure_diff h (carvedBy_measurable p).nullMeasurableSet
      (carvedBy_ne_top p), ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p'),
      irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p') (measure_mono h)
    rw [abs_of_nonneg (by linarith)]
  · rw [symmDiff_of_ge h, measure_diff h (carvedBy_measurable p').nullMeasurableSet
      (carvedBy_ne_top p'), ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p),
      irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p) (measure_mono h)
    rw [abs_of_nonpos (by linarith)]; ring

/-- **Turnover is at most the sum of single-content changes.** For a finite content set whose
places move along their own rays (or start or end in the cone), the volume carved in one record
but not the other is at most the sum over contents of each one's single-place change. -/
theorem turnover_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    ENNReal.toReal (volume (symmDiff (cone \ exprInterior (Set.range p))
      (cone \ exprInterior (Set.range p')))) ≤ ∑ c, |irv {p' c} - irv {p c}| := by
  rw [carved_range, carved_range]
  have hfin : ∀ c, volume (symmDiff (carvedBy (p c)) (carvedBy (p' c))) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨carvedBy_ne_top (p c), carvedBy_ne_top (p' c)⟩)
      ((measure_mono symmDiff_le_sup).trans (measure_union_le _ _))
  have h1 := measure_mono (μ := volume) (symmDiff_iUnion_subset (fun c => carvedBy (p c))
    (fun c => carvedBy (p' c)))
  have h2 := measure_iUnion_fintype_le volume
    (fun c => symmDiff (carvedBy (p c)) (carvedBy (p' c)))
  have hsum : (∑ c, volume (symmDiff (carvedBy (p c)) (carvedBy (p' c)))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun c _ => hfin c)
  have h3 := ENNReal.toReal_mono hsum (h1.trans h2)
  rw [ENNReal.toReal_sum (fun c _ => hfin c)] at h3
  refine h3.trans (le_of_eq (Finset.sum_congr rfl fun c _ => symmDiff_nested_toReal (hN c)))

/-- **Single-content reduction.** The interior residual changes by at most the sum over contents of
each one's single-place change. Multi-content regularity of ι is thus exactly the one-content law
(pass-1 W7, the segment law F(ρ), not formalized) summed. -/
theorem irv_change_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    |irv (Set.range p') - irv (Set.range p)| ≤ ∑ c, |irv {p' c} - irv {p c}| := by
  have hA := carved_finite (Set.range p')
  have hB := carved_finite (Set.range p)
  refine (abs_toReal_sub_le _ _ hA hB).trans ?_
  rw [symmDiff_comm]
  exact turnover_le_sum p p' hN

lemma diff_nested_toReal {p p' : Point} (h : NestedCarve p p') :
    (volume (carvedBy p' \ carvedBy p)).toReal = max 0 (irv {p'} - irv {p}) := by
  rcases h with h | h
  · rw [measure_diff h (carvedBy_measurable p).nullMeasurableSet (carvedBy_ne_top p),
      ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p'), irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p') (measure_mono h)
    rw [max_eq_right (by linarith)]
  · rw [Set.diff_eq_empty.2 h, measure_empty, ENNReal.toReal_zero, irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p) (measure_mono h)
    rw [max_eq_left (by linarith)]

/-- **Quantitative two routes (ℓ¹ form, no drawing rule).** Between two records, the interior
residual rises by at most the sum, over contents, of each one's own single-place rise (an outward
move, or an appearance counted from departure 0). With all those rises zero this is the ruled sign
law; the fall form is the same theorem with the records swapped. -/
theorem irv_rise_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    irv (Set.range p') - irv (Set.range p) ≤ ∑ c, max 0 (irv {p' c} - irv {p c}) := by
  set A := ⋃ c, carvedBy (p c) with hAdef
  set B := ⋃ c, carvedBy (p' c) with hBdef
  have eA : irv (Set.range p) = (volume A).toReal := by
    show (volume (cone \ exprInterior (Set.range p))).toReal = _
    rw [carved_range]
  have eB : irv (Set.range p') = (volume B).toReal := by
    show (volume (cone \ exprInterior (Set.range p'))).toReal = _
    rw [carved_range]
  rw [eA, eB]
  have hA : volume A ≠ ⊤ := by
    have := carved_finite (Set.range p); rwa [carved_range] at this
  have hfin : ∀ c, volume (carvedBy (p' c) \ carvedBy (p c)) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top (carvedBy_ne_top (p' c)) (measure_mono Set.diff_subset)
  have hsub : B ⊆ A ∪ ⋃ c, (carvedBy (p' c) \ carvedBy (p c)) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
      exact Or.inr (Set.mem_iUnion.2 ⟨c, hc, fun h => ha (Set.mem_iUnion.2 ⟨c, h⟩)⟩)
  have h1 : volume B ≤ volume A + ∑ c, volume (carvedBy (p' c) \ carvedBy (p c)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_fintype_le volume _)))
  have hsum : (∑ c, volume (carvedBy (p' c) \ carvedBy (p c))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun c _ => hfin c)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hsum⟩) h1
  rw [ENNReal.toReal_add hA hsum, ENNReal.toReal_sum (fun c _ => hfin c)] at h2
  have h3 : ∑ c, (volume (carvedBy (p' c) \ carvedBy (p c))).toReal =
      ∑ c, max 0 (irv {p' c} - irv {p c}) :=
    Finset.sum_congr rfl fun c _ => diff_nested_toReal (hN c)
  linarith

/-- **Summed Lipschitz law, conditional on the one-content law.** If each content's single-place
share obeys `|Δι| ≤ K·|Δρ|` along its ray, the whole state obeys `|Δι| ≤ K·Σ|Δρ_c|`. (With pass-1
W7's `F`, the best `K` is `4/(3√3π)`, see `segment_rate_max` below.) -/
theorem iota_lipschitz_of_single {C : Type*} [Fintype C] (p p' : C → Point) (ρ ρ' : C → ℝ)
    {K : ℝ} (hN : ∀ c, NestedCarve (p c) (p' c))
    (hS : ∀ c, |iotaE {p' c} - iotaE {p c}| ≤ K * |ρ' c - ρ c|) :
    |iotaE (Set.range p') - iotaE (Set.range p)| ≤ K * ∑ c, |ρ' c - ρ c| := by
  have hπ : 0 < π / 3 := by positivity
  have h := irv_change_le_sum p p' hN
  have e : ∀ X Y : Set Point, iotaE X - iotaE Y = (irv X - irv Y) / (π / 3) := by
    intro X Y; unfold iotaE; ring
  rw [e, abs_div, abs_of_pos hπ, div_le_iff₀ hπ, Finset.mul_sum, Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum fun c _ => ?_)
  have := hS c
  rw [e, abs_div, abs_of_pos hπ, div_le_iff₀ hπ] at this
  exact this

/-- The calculus behind the sharp constant: `a²·√(1 − a²) ≤ 2/(3√3)` on `[0,1]`, with equality at
`a² = 2/3`; so `(2/π)·a²·√(1 − a²) ≤ 4/(3√3π) = K`. -/
theorem segment_rate_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ 2 * Real.sqrt (1 - a ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hs
  have hq0 := Real.sqrt_nonneg (1 - a ^ 2)
  rw [le_div_iff₀ (by positivity)]
  -- square both sides: (a²√(1−a²)·3√3)² = 27·a⁴(1−a²) ≤ 4
  have hx : 27 * (a ^ 2) ^ 2 * (1 - a ^ 2) ≤ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - 2 / 3), sq_nonneg a]
  have hlhs : 0 ≤ a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3) := by positivity
  have hsq : (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3)) ^ 2 ≤ 2 ^ 2 := by
    have : (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3)) ^ 2
        = 9 * 3 * (a ^ 2) ^ 2 * (1 - a ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, hq, h33]; ring
    rw [this]; nlinarith
  nlinarith [sq_nonneg (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3) - 2)]

theorem segment_rate_attained :
    (Real.sqrt (2 / 3)) ^ 2 * Real.sqrt (1 - (Real.sqrt (2 / 3)) ^ 2) =
      2 / (3 * Real.sqrt 3) := by
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [h23, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_one]
  field_simp

/-! ## 5. A fixed finite content set, departure profiles, and runs -/

/-- ADDED model (A10 across moments): a fixed finite content set, each content with its ray
(height `ht c`, unit direction `dir c`). -/
structure Rays (C : Type*) where
  ht : C → ℝ
  dir : C → Plane
  ht_mem : ∀ c, 0 ≤ ht c ∧ ht c ≤ 1
  dir_unit : ∀ c, ‖dir c‖ = 1

variable {C : Type*} [Fintype C]

/-- The place of content `c` at departure `d` on its ray. -/
def Rays.place (R : Rays C) (c : C) (d : ℝ) : Point := ((1 - R.ht c + d) • R.dir c, R.ht c)

/-- The places of a departure profile (one outermost place per content; departure 0 for absent). -/
def Rays.state (R : Rays C) (d : C → ℝ) : Set Point := Set.range fun c => R.place c (d c)

/-- ADDED: admissible profiles (departure is nonnegative, S49/A13). -/
def Adm (d : C → ℝ) : Prop := ∀ c, 0 ≤ d c

/-- The largest departure of a profile. -/
def dmax [Nonempty C] (d : C → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty d

/-- The interior share of a profile. -/
def Rays.iota (R : Rays C) (d : C → ℝ) : ℝ := iotaE (R.state d)

/-- The gap of a profile under the hull candidate (ADDED; never selected). -/
def Rays.gap (R : Rays C) (d : C → ℝ) : ℝ := gapOf (convexHull ℝ) (R.state d)

lemma Rays.place_snd (R : Rays C) (c : C) (d : ℝ) : (R.place c d).2 = R.ht c := rfl

lemma Rays.norm_place (R : Rays C) (c : C) {d : ℝ} (hd : 0 ≤ d) :
    ‖(R.place c d).1‖ = 1 - R.ht c + d := by
  simp only [Rays.place, norm_smul, R.dir_unit c, mul_one, Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith [(R.ht_mem c).2])

lemma Rays.depP_place (R : Rays C) (c : C) {d : ℝ} (hd : 0 ≤ d) : depP (R.place c d) = d := by
  unfold depP; rw [R.norm_place c hd, R.place_snd]; ring

lemma Rays.place_zero_mem_cone (R : Rays C) (c : C) : R.place c 0 ∈ cone := by
  refine ⟨(R.ht_mem c).1, (R.ht_mem c).2, ?_⟩
  show ‖(R.place c 0).1‖ ≤ 1 - (R.place c 0).2
  rw [R.norm_place c le_rfl, R.place_snd]; linarith

lemma Rays.place_not_mem_cone (R : Rays C) (c : C) {d : ℝ} (hd : 0 < d) : R.place c d ∉ cone := by
  rintro ⟨-, -, h⟩
  have h' : ‖(R.place c d).1‖ ≤ 1 - (R.place c d).2 := h
  rw [R.norm_place c hd.le, R.place_snd] at h'
  linarith

lemma Rays.rayDom (R : Rays C) (c : C) {d d' : ℝ} (hd : 0 < 1 - R.ht c + d) (hdd : d ≤ d') :
    RayDom (R.place c d) (R.place c d') := by
  refine ⟨rfl, (1 - R.ht c + d') / (1 - R.ht c + d), (one_le_div hd).2 (by linarith), ?_⟩
  simp only [Rays.place]
  rw [smul_smul, div_mul_cancel₀ _ hd.ne']

lemma Rays.state_slab (R : Rays C) (d : C → ℝ) : ∀ p ∈ R.state d, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rintro _ ⟨c, rfl⟩; exact R.ht_mem c

lemma le_dmax [Nonempty C] (d : C → ℝ) (c : C) : d c ≤ dmax d :=
  Finset.le_sup' d (Finset.mem_univ c)

lemma dmax_nonneg [Nonempty C] {d : C → ℝ} (hd : Adm d) : 0 ≤ dmax d := by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact (hd c).trans (le_dmax d c)

lemma exists_eq_dmax [Nonempty C] (d : C → ℝ) : ∃ c, dmax d = d c := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  exact ⟨c, hc⟩

lemma Rays.iota_nonneg (R : Rays C) (d : C → ℝ) : 0 ≤ R.iota d := (iotaE_mem _).1

lemma Rays.gap_nonneg (R : Rays C) (d : C → ℝ) : 0 ≤ R.gap d := by
  have hfin : volume (drawn (convexHull ℝ) (R.state d)) ≠ ⊤ :=
    hull_volume_ne_top (Set.finite_range _) (R.state_slab d)
  unfold Rays.gap; rw [gapOf_eq _ _ hfin]; exact ENNReal.toReal_nonneg

/-! ### Upper controls -/

/-- **The rate under R-a, for profiles.** -/
theorem Rays.iota_le_rate [Nonempty C] (R : Rays C) {hTop : ℝ} (hT : hTop < 1)
    (hR : ∀ c, R.ht c ≤ hTop) {d : C → ℝ} (hd : Adm d) :
    R.iota d ≤ 2 * dmax d / (1 - hTop) := by
  apply iotaE_le_rate hT (dmax_nonneg hd)
  rintro _ ⟨c, rfl⟩
  exact ⟨hR c, by rw [R.depP_place c (hd c)]; exact le_dmax d c⟩

theorem Rays.gap_le [Nonempty C] (R : Rays C) {d : C → ℝ} (hd : Adm d) :
    R.gap d ≤ π * dmax d * (1 + dmax d) := by
  apply gap_hull_le (dmax_nonneg hd)
  rintro _ ⟨c, rfl⟩
  exact ⟨(R.ht_mem c).1, (R.ht_mem c).2, by rw [R.depP_place c (hd c)]; exact le_dmax d c⟩

/-! ### Lower controls (one content alone already forces a positive residual) -/

lemma iotaE_single_pos {p : Point} (hp : p ∉ cone) (hs : 0 ≤ p.2 ∧ p.2 ≤ 1) : 0 < iotaE {p} := by
  have h0 : volume (cone \ exprInterior {p}) ≠ 0 := by
    intro h
    have := (irvVol_zero_iff {p} (by
      intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact hs)).1 h
    exact hp (this (Set.mem_singleton p))
  have : 0 < irv {p} := ENNReal.toReal_pos h0 (carved_finite _)
  unfold iotaE; positivity

lemma iotaE_le_of_interior {X Y : Set Point} (h : exprInterior Y ⊆ exprInterior X) :
    iotaE X ≤ iotaE Y := by
  unfold iotaE
  exact div_le_div_of_nonneg_right (irv_le_of_subset h) (by positivity)

theorem Rays.iota_ge_single (R : Rays C) {d : C → ℝ} (c : C) {η : ℝ} (hη : 0 < η)
    (hc : η ≤ d c) : iotaE {R.place c η} ≤ R.iota d := by
  apply iotaE_le_of_interior
  have h1 : exprInterior (R.state d) ⊆ exprInterior {R.place c (d c)} :=
    exprInterior_anti (Set.singleton_subset_iff.2 ⟨c, rfl⟩)
  have h2 : exprInterior {R.place c (d c)} ⊆ exprInterior {R.place c η} :=
    exprInterior_rayDom (R.ht_mem c).2 (R.rayDom c (by linarith [(R.ht_mem c).2]) hc)
  exact h1.trans h2

theorem Rays.iota_lower [Nonempty C] (R : Rays C) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ d, Adm d → η ≤ dmax d → κ ≤ R.iota d := by
  obtain ⟨c0, hc0⟩ := Finite.exists_min (fun c => iotaE {R.place c η})
  refine ⟨iotaE {R.place c0 η}, iotaE_single_pos (R.place_not_mem_cone c0 hη) (R.ht_mem c0), ?_⟩
  intro d _ hdm
  obtain ⟨c, hc⟩ := exists_eq_dmax d
  rw [hc] at hdm
  exact (hc0 c).trans (R.iota_ge_single c hη hdm)

lemma Rays.shadow_sub_drawn (R : Rays C) {d : C → ℝ} (c : C) {η : ℝ} (hη : 0 < η)
    (hc : η ≤ d c) : shadowOf (R.place c η) ⊆ drawn (convexHull ℝ) (R.state d) := by
  show convexHull ℝ ({R.place c η} ∪ cone) ⊆ convexHull ℝ (R.state d ∪ cone)
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro q (hq | hq)
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    have hm := mem_hull_of_rayDom (R.ht_mem c).1 (R.ht_mem c).2
      (R.rayDom c (d' := d c) (by linarith [(R.ht_mem c).2]) hc)
    exact convexHull_mono (Set.union_subset_union_left cone
      (Set.singleton_subset_iff.2 (show R.place c (d c) ∈ R.state d from ⟨c, rfl⟩))) hm
  · exact subset_convexHull ℝ _ (Or.inr hq)

theorem Rays.gap_lower [Nonempty C] (R : Rays C) {η : ℝ} (hη : 0 < η) :
    ∃ γ > 0, ∀ d, Adm d → η ≤ dmax d → γ ≤ R.gap d := by
  have hpos : ∀ c, 0 < (volume (shadowOf (R.place c η) \ cone)).toReal := by
    intro c
    refine ENNReal.toReal_pos (vol_shadowOf_diff_pos (R.place_not_mem_cone c hη)).ne' ?_
    have hfin := hull_volume_ne_top (X := {R.place c η}) (Set.finite_singleton _)
      (by intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact R.ht_mem c)
    exact ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)
  obtain ⟨c0, hc0⟩ := Finite.exists_min (fun c => (volume (shadowOf (R.place c η) \ cone)).toReal)
  refine ⟨_, hpos c0, ?_⟩
  intro d _ hdm
  obtain ⟨c, hc⟩ := exists_eq_dmax d
  rw [hc] at hdm
  have hfinX : volume (drawn (convexHull ℝ) (R.state d)) ≠ ⊤ :=
    hull_volume_ne_top (Set.finite_range _) (R.state_slab d)
  unfold Rays.gap
  rw [gapOf_eq _ _ hfinX]
  refine (hc0 c).trans (ENNReal.toReal_mono (ne_top_of_le_ne_top hfinX
    (measure_mono Set.diff_subset)) (measure_mono (Set.diff_subset_diff_left
      (R.shadow_sub_drawn c hη hdm))))

/-! ### A's level: the interior is blind to departure there -/

lemma Rays.fromA_place_top (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ} :
    fromA (R.place c t) = t • fromA (R.place c 1) := by
  simp only [fromA, Rays.place, h1, sub_self, zero_add, one_smul, Prod.smul_mk, smul_zero]

/-- **At A's level a content carves the same region at every departure.** -/
theorem Rays.interior_top_const (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ} (ht : 0 < t) :
    exprInterior {R.place c t} = exprInterior {R.place c 1} :=
  exprInterior_ray (R.place c 1) (R.place c t) ht (R.fromA_place_top c h1)

/-- The profile with only content `c` departing, by `t`. -/
def single [DecidableEq C] (c : C) (t : ℝ) : C → ℝ := fun c' => if c' = c then t else 0

lemma single_adm [DecidableEq C] (c : C) {t : ℝ} (ht : 0 ≤ t) : Adm (single c t) := by
  intro c'; unfold single; split_ifs <;> linarith

lemma dmax_single [Nonempty C] [DecidableEq C] (c : C) {t : ℝ} (ht : 0 ≤ t) :
    dmax (single c t) = t := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun c' _ => by unfold single; split_ifs <;> linarith
  · have := le_dmax (single c t) c
    simpa [single] using this

theorem Rays.interior_single [DecidableEq C] (R : Rays C) (c : C) (t : ℝ) :
    exprInterior (R.state (single c t)) = exprInterior {R.place c t} := by
  apply le_antisymm
  · exact exprInterior_anti (Set.singleton_subset_iff.2 ⟨c, by simp [single]⟩)
  · have hsub : R.state (single c t) ⊆ {R.place c t} ∪ cone := by
      rintro _ ⟨c', rfl⟩
      by_cases h : c' = c
      · subst h; left; simp [single]
      · right; simp only [single, h, if_false]; exact R.place_zero_mem_cone c'
    calc exprInterior {R.place c t} = exprInterior ({R.place c t} ∪ cone) :=
          (exprInterior_union_cone _).symm
      _ ⊆ exprInterior (R.state (single c t)) := exprInterior_anti hsub

/-- **A content at A's level holds the interior share fixed and positive at every departure.** -/
theorem Rays.iota_top_const [DecidableEq C] (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ}
    (ht : 0 < t) : R.iota (single c t) = R.iota (single c 1) := by
  unfold Rays.iota iotaE irv
  rw [R.interior_single, R.interior_single, R.interior_top_const c h1 ht]

theorem Rays.iota_top_pos [DecidableEq C] (R : Rays C) (c : C) : 0 < R.iota (single c 1) := by
  have : iotaE {R.place c 1} ≤ R.iota (single c 1) :=
    R.iota_ge_single c one_pos (by simp [single])
  exact lt_of_lt_of_le (iotaE_single_pos (R.place_not_mem_cone c one_pos) (R.ht_mem c)) this

/-! ## 6. Controls, the dichotomy at A's level, and H1's limit encodings -/

/-- ADDED: `Φ` controls `Ψ` on admissible profiles: `Ψ` is uniformly small wherever `Φ` is. -/
def Ctrl (Φ Ψ : (C → ℝ) → ℝ) : Prop := ∀ ε > 0, ∃ η > 0, ∀ d, Adm d → Φ d < η → Ψ d < ε

theorem Rays.ctrl_gap_dmax [Nonempty C] (R : Rays C) : Ctrl R.gap (dmax (C := C)) := by
  intro ε hε
  obtain ⟨γ, hγ, hk⟩ := R.gap_lower hε
  exact ⟨γ, hγ, fun d hd hg => by by_contra h; push_neg at h; linarith [hk d hd h]⟩

theorem Rays.ctrl_iota_dmax [Nonempty C] (R : Rays C) : Ctrl R.iota (dmax (C := C)) := by
  intro ε hε
  obtain ⟨κ, hκ, hk⟩ := R.iota_lower hε
  exact ⟨κ, hκ, fun d hd hg => by by_contra h; push_neg at h; linarith [hk d hd h]⟩

theorem Rays.ctrl_dmax_gap [Nonempty C] (R : Rays C) : Ctrl (dmax (C := C)) R.gap := by
  intro ε hε
  refine ⟨min 1 (ε / (2 * π)), lt_min one_pos (by positivity), fun d hd hlt => ?_⟩
  have h0 := dmax_nonneg hd
  have h1 : dmax d < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : dmax d < ε / (2 * π) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hg := R.gap_le hd
  have h3 : π * dmax d * (1 + dmax d) ≤ 2 * π * dmax d := by
    nlinarith [mul_nonneg (mul_nonneg pi_pos.le h0) (sub_nonneg.2 h1.le)]
  have h4 : 2 * π * dmax d < ε := by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith
  linarith

theorem Rays.ctrl_dmax_iota_of_Ra [Nonempty C] (R : Rays C) (hRa : ∀ c, R.ht c < 1) :
    Ctrl (dmax (C := C)) R.iota := by
  set hTop := Finset.univ.sup' Finset.univ_nonempty R.ht with hTdef
  have hT : hTop < 1 := (Finset.sup'_lt_iff _).2 fun c _ => hRa c
  have hR : ∀ c, R.ht c ≤ hTop := fun c => Finset.le_sup' R.ht (Finset.mem_univ c)
  have hs : 0 < 1 - hTop := by linarith
  intro ε hε
  refine ⟨ε * (1 - hTop) / 2, by positivity, fun d hd hlt => ?_⟩
  have hb := R.iota_le_rate hT hR hd
  have : 2 * dmax d / (1 - hTop) < ε := by
    rw [div_lt_iff₀ hs]; linarith
  linarith

theorem Rays.not_ctrl_dmax_iota [Nonempty C] (R : Rays C) {c : C} (h1 : R.ht c = 1) :
    ¬ Ctrl (dmax (C := C)) R.iota := by
  classical
  intro h
  obtain ⟨η, hη, hk⟩ := h _ (R.iota_top_pos c)
  have ht : 0 < η / 2 := by positivity
  have := hk (single c (η / 2)) (single_adm c ht.le) (by rw [dmax_single c ht.le]; linarith)
  rw [R.iota_top_const c h1 ht] at this
  exact lt_irrefl _ this

/-- **The dichotomy at A's level.** For a fixed finite content set, the interior share is uniformly
controlled by the largest departure exactly when no content ray lies at A's level (rule R-a for
this content set). The gap (hull candidate) is controlled by it in both directions at every
height, and the interior always controls it. -/
theorem Rays.ctrl_iff [Nonempty C] (R : Rays C) :
    Ctrl (dmax (C := C)) R.iota ↔ ∀ c, R.ht c < 1 := by
  constructor
  · intro h c
    by_contra hc
    exact R.not_ctrl_dmax_iota (le_antisymm (R.ht_mem c).2 (not_lt.1 hc)) h
  · exact R.ctrl_dmax_iota_of_Ra

/-- ADDED encodings of the pending H1 question (none is chosen): a quantity tends to zero along a
run, or comes arbitrarily close to zero infinitely often. -/
def LimZero (g : ℕ → ℝ) : Prop := Tendsto g atTop (𝓝 0)
def LiminfZero (g : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ᶠ s in atTop, g s < ε

theorem limZero_of_ctrl {Φ Ψ : (C → ℝ) → ℝ} (h : Ctrl Φ Ψ) (hΨ : ∀ d, Adm d → 0 ≤ Ψ d)
    (run : ℕ → C → ℝ) (hrun : ∀ s, Adm (run s)) (hΦ : LimZero fun s => Φ (run s)) :
    LimZero fun s => Ψ (run s) := by
  unfold LimZero at *
  rw [tendsto_order] at hΦ ⊢
  refine ⟨fun a ha => Eventually.of_forall fun s => lt_of_lt_of_le ha (hΨ _ (hrun s)),
    fun ε hε => ?_⟩
  obtain ⟨η, hη, hk⟩ := h ε hε
  filter_upwards [hΦ.2 η hη] with s hs
  exact hk _ (hrun s) hs

theorem liminfZero_of_ctrl {Φ Ψ : (C → ℝ) → ℝ} (h : Ctrl Φ Ψ)
    (run : ℕ → C → ℝ) (hrun : ∀ s, Adm (run s)) (hΦ : LiminfZero fun s => Φ (run s)) :
    LiminfZero fun s => Ψ (run s) := by
  intro ε hε
  obtain ⟨η, hη, hk⟩ := h ε hε
  exact (hΦ η hη).mono fun s hs => hk _ (hrun s) hs

/-- **Inside forms always imply outside forms** (any heights, hull candidate). -/
theorem Rays.inside_imp_outside [Nonempty C] (R : Rays C) (run : ℕ → C → ℝ)
    (hrun : ∀ s, Adm (run s)) :
    ((LimZero fun s => R.iota (run s)) → LimZero fun s => R.gap (run s)) ∧
    ((LiminfZero fun s => R.iota (run s)) → LiminfZero fun s => R.gap (run s)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact limZero_of_ctrl R.ctrl_dmax_gap (fun d _ => R.gap_nonneg d) run hrun
      (limZero_of_ctrl R.ctrl_iota_dmax (fun d hd => dmax_nonneg hd) run hrun h)
  · exact liminfZero_of_ctrl R.ctrl_dmax_gap run hrun
      (liminfZero_of_ctrl R.ctrl_iota_dmax run hrun h)

/-- The run that witnesses the split: content `c` alone, departure `1/(s+1)`. -/
def splitRun [DecidableEq C] (c : C) : ℕ → C → ℝ := fun s => single c (1 / ((s : ℝ) + 1))

lemma splitRun_adm [DecidableEq C] (c : C) : ∀ s, Adm (splitRun c s) := fun s =>
  single_adm c (by positivity)

lemma splitRun_dmax [Nonempty C] [DecidableEq C] (c : C) :
    LimZero fun s => dmax (splitRun c s) := by
  unfold LimZero splitRun
  have e : (fun s : ℕ => dmax (single c (1 / ((s : ℝ) + 1)))) = fun s : ℕ => 1 / ((s : ℝ) + 1) := by
    funext s; exact dmax_single c (by positivity)
  rw [e]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Without R-a the outside limit form does not give the inside one.** If some content ray lies
at A's level, there is a run whose gap and whose largest departure tend to zero while the interior
share stays fixed and positive (so it neither tends to zero nor comes near it). -/
theorem Rays.split_at_top [Nonempty C] [DecidableEq C] (R : Rays C) {c : C} (h1 : R.ht c = 1) :
    (LimZero fun s => R.gap (splitRun c s)) ∧ (LimZero fun s => dmax (splitRun c s)) ∧
    (∀ s, R.iota (splitRun c s) = R.iota (single c 1)) ∧ 0 < R.iota (single c 1) ∧
    ¬ (LiminfZero fun s => R.iota (splitRun c s)) := by
  have hconst : ∀ s, R.iota (splitRun c s) = R.iota (single c 1) := fun s =>
    R.iota_top_const c h1 (by positivity)
  refine ⟨limZero_of_ctrl R.ctrl_dmax_gap (fun d _ => R.gap_nonneg d) _ (splitRun_adm c)
    (splitRun_dmax c), splitRun_dmax c, hconst, R.iota_top_pos c, fun h => ?_⟩
  have hp := R.iota_top_pos c
  obtain ⟨s, hs⟩ := (h _ hp).exists
  have hs' : R.iota (splitRun c s) < R.iota (single c 1) := hs
  rw [hconst] at hs'
  exact lt_irrefl _ hs'

lemma liminfZero_of_limZero {g : ℕ → ℝ} (h : LimZero g) : LiminfZero g := by
  intro ε hε
  exact ((tendsto_order.1 h).2 ε hε).frequently

/-- **H1's limit encodings: inside and outside agree for every run iff R-a holds for the content
set.** (`limit zero` form.) -/
theorem Rays.limit_forms_agree_iff [Nonempty C] (R : Rays C) :
    (∀ run : ℕ → C → ℝ, (∀ s, Adm (run s)) →
      ((LimZero fun s => R.gap (run s)) ↔ (LimZero fun s => R.iota (run s)))) ↔
    ∀ c, R.ht c < 1 := by
  classical
  constructor
  · intro H c
    by_contra hc
    have h1 : R.ht c = 1 := le_antisymm (R.ht_mem c).2 (not_lt.1 hc)
    obtain ⟨hg, -, -, -, hno⟩ := R.split_at_top h1
    exact hno (liminfZero_of_limZero ((H _ (splitRun_adm c)).1 hg))
  · intro hRa run hrun
    refine ⟨fun h => ?_, fun h => (R.inside_imp_outside run hrun).1 h⟩
    exact limZero_of_ctrl (R.ctrl_dmax_iota_of_Ra hRa) (fun d _ => R.iota_nonneg d) run hrun
      (limZero_of_ctrl R.ctrl_gap_dmax (fun d hd => dmax_nonneg hd) run hrun h)

/-- The same for the `liminf zero` form. -/
theorem Rays.liminf_forms_agree_iff [Nonempty C] (R : Rays C) :
    (∀ run : ℕ → C → ℝ, (∀ s, Adm (run s)) →
      ((LiminfZero fun s => R.gap (run s)) ↔ (LiminfZero fun s => R.iota (run s)))) ↔
    ∀ c, R.ht c < 1 := by
  classical
  constructor
  · intro H c
    by_contra hc
    have h1 : R.ht c = 1 := le_antisymm (R.ht_mem c).2 (not_lt.1 hc)
    obtain ⟨hg, -, -, -, hno⟩ := R.split_at_top h1
    exact hno ((H _ (splitRun_adm c)).1 (liminfZero_of_limZero hg))
  · intro hRa run hrun
    refine ⟨fun h => ?_, fun h => (R.inside_imp_outside run hrun).2 h⟩
    exact liminfZero_of_ctrl (R.ctrl_dmax_iota_of_Ra hRa) run hrun
      (liminfZero_of_ctrl R.ctrl_gap_dmax run hrun h)

/-! ## 7. Satisfiability models (non-vacuity) -/

/-- Two contents: one below A's level (height ½, global pole), one at A's level (height 1,
output pole). -/
def modelRays : Rays (Fin 2) where
  ht := ![1 / 2, 1]
  dir := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  ht_mem := by intro c; fin_cases c <;> norm_num
  dir_unit := by intro c; fin_cases c <;> simp

/-- The R-a model: only the content below A's level. -/
def modelRa : Rays (Fin 1) where
  ht := fun _ => 1 / 2
  dir := fun _ => EuclideanSpace.single 0 1
  ht_mem := fun _ => by norm_num
  dir_unit := fun _ => by simp

theorem modelRa_agree :
    ∀ run : ℕ → Fin 1 → ℝ, (∀ s, Adm (run s)) →
      ((LimZero fun s => modelRa.gap (run s)) ↔ (LimZero fun s => modelRa.iota (run s))) :=
  (modelRa.limit_forms_agree_iff).2 fun _ => by norm_num [modelRa]

theorem modelRa_rate (d : Fin 1 → ℝ) (hd : Adm d) : modelRa.iota d ≤ 4 * dmax d := by
  have h := modelRa.iota_le_rate (hTop := 1 / 2) (by norm_num) (fun _ => le_rfl) hd
  have e : 2 * dmax d / (1 - 1 / 2) = 4 * dmax d := by ring
  linarith

theorem modelRays_split :
    (LimZero fun s => modelRays.gap (splitRun 1 s)) ∧
    0 < modelRays.iota (single 1 1) ∧
    (∀ s, modelRays.iota (splitRun 1 s) = modelRays.iota (single 1 1)) := by
  obtain ⟨hg, -, hc, hp, -⟩ := modelRays.split_at_top (c := 1) (by simp [modelRays])
  exact ⟨hg, hp, hc⟩

theorem modelRays_no_ctrl : ¬ Ctrl (dmax (C := Fin 2)) modelRays.iota := by
  rw [modelRays.ctrl_iff]
  intro h
  have := h 1
  norm_num [modelRays] at this

/-! ## 8. A's level exactly: one content carves exactly half, an opposite pair carves all -/

lemma plane_null {n : Plane} (hn : n ≠ 0) : volume {q : Point | inner ℝ q.1 n = 0} = 0 := by
  set S : Submodule ℝ Plane := LinearMap.ker (innerₛₗ ℝ n) with hS
  have hne : S ≠ ⊤ := by
    intro h
    have hmem : n ∈ S := by rw [h]; exact Submodule.mem_top
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at hmem
    have := norm_pos_iff.2 hn
    nlinarith
  have h0 : volume (S : Set Plane) = 0 := Measure.addHaar_submodule volume S hne
  have hsub : {q : Point | inner ℝ q.1 n = 0} ⊆ (S : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    intro q hq
    refine ⟨?_, Set.mem_univ _⟩
    show q.1 ∈ S
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_comm]
    exact hq
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]

theorem carved_top_eq {p : Point} (hp : p.2 = 1) :
    cone \ exprInterior {p} = {q | q ∈ cone ∧ inner ℝ q.1 p.1 < 0} := by
  ext q
  rw [mem_carved_single]
  have e : pair (fromA q) (fromA p) = inner ℝ q.1 p.1 := by
    change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) = inner ℝ q.1 p.1
    rw [hp]; ring
  rw [e]; rfl

/-- **At A's level one expression carves exactly half of the interior, at every departure.** -/
theorem iotaE_top_half {p : Point} (hp : p.2 = 1) (hr : p.1 ≠ 0) : iotaE {p} = 1 / 2 := by
  have hK : MeasurableSet (cone \ exprInterior {p}) := carvedBy_measurable p
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {p})) = volume (cone \ exprInterior {p}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hcover : cone ⊆ (cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p})) ∪
      {q : Point | inner ℝ q.1 p.1 = 0} := by
    intro q hq
    rcases lt_trichotomy (inner ℝ q.1 p.1) 0 with h | h | h
    · left; left; rw [carved_top_eq hp]; exact ⟨hq, h⟩
    · right; exact h
    · left; right
      rw [Set.mem_preimage, carved_top_eq hp]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, b, c⟩ := hq
        refine ⟨a, b, ?_⟩
        show ‖-q.1‖ ≤ 1 - q.2
        rw [norm_neg]; exact c
      · show inner ℝ (-q.1) p.1 < 0
        rw [inner_neg_left]; linarith
  have hle : volume cone ≤ 2 * volume (cone \ exprInterior {p}) := by
    calc volume cone ≤ volume ((cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p}))
          ∪ {q : Point | inner ℝ q.1 p.1 = 0}) := measure_mono hcover
      _ ≤ volume (cone \ exprInterior {p}) + volume (mirror ⁻¹' (cone \ exprInterior {p})) +
          volume {q : Point | inner ℝ q.1 p.1 = 0} :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = 2 * volume (cone \ exprInterior {p}) := by rw [hpre, plane_null hr, add_zero, two_mul]
  have hge := carved_single_le_half p (show p ∈ slab from ⟨by rw [hp]; norm_num, le_of_eq hp⟩)
  have heq : 2 * volume (cone \ exprInterior {p}) = volume cone := le_antisymm hge hle
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, volume_cone, ENNReal.toReal_ofReal (by positivity)] at hreal
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at hreal
  unfold iotaE irv
  rw [div_eq_iff (by positivity)]
  linarith

/-- **Two opposite expressions at A's level carve the whole interior, at any departures.** -/
theorem iotaE_top_pair {p p' : Point} (hp : p.2 = 1) (hp' : p'.2 = 1) (hr : p.1 ≠ 0) {c : ℝ}
    (hc : 0 < c) (hopp : p'.1 = (-c) • p.1) : iotaE {p, p'} = 1 := by
  apply le_antisymm (iotaE_mem _).2
  have hcover : cone ⊆ (cone \ exprInterior {p, p'}) ∪ {q : Point | inner ℝ q.1 p.1 = 0} := by
    intro q hq
    by_cases h0 : inner ℝ q.1 p.1 = 0
    · right; exact h0
    · left
      refine ⟨hq, fun hI => ?_⟩
      have h1 := hI.2 p (Set.mem_insert p _)
      have h2 := hI.2 p' (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) at h1
      change 0 ≤ inner ℝ q.1 p'.1 + (1 - q.2) * (1 - p'.2) at h2
      rw [hp, sub_self, mul_zero, add_zero] at h1
      rw [hp', sub_self, mul_zero, add_zero, hopp, real_inner_smul_right] at h2
      have h3 : inner ℝ q.1 p.1 ≤ 0 := by
        by_contra hneg
        push_neg at hneg
        have := mul_pos hc hneg
        linarith
      exact h0 (le_antisymm h3 h1)
  have hle : volume cone ≤ volume (cone \ exprInterior {p, p'}) :=
    calc volume cone ≤ volume ((cone \ exprInterior {p, p'}) ∪ {q : Point | inner ℝ q.1 p.1 = 0}) :=
          measure_mono hcover
      _ ≤ volume (cone \ exprInterior {p, p'}) + volume {q : Point | inner ℝ q.1 p.1 = 0} :=
          measure_union_le _ _
      _ = volume (cone \ exprInterior {p, p'}) := by rw [plane_null hr, add_zero]
  have h := ENNReal.toReal_mono (carved_finite _) hle
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)] at h
  unfold iotaE irv
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **For the content model: a content at A's level holds ι at exactly ½, whatever its
departure** (all other contents absent). -/
theorem Rays.iota_top_half [DecidableEq C] (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ}
    (ht : 0 < t) : R.iota (single c t) = 1 / 2 := by
  have e : R.iota (single c t) = iotaE {R.place c t} := by
    unfold Rays.iota iotaE irv; rw [R.interior_single]
  rw [e]
  apply iotaE_top_half (R.place_snd c t ▸ h1)
  intro h0
  have hn := R.norm_place c ht.le
  rw [h0, norm_zero, h1] at hn
  linarith

#print axioms plane_null
#print axioms iotaE_top_half
#print axioms iotaE_top_pair
#print axioms Rays.iota_top_half

#print axioms exprInterior_towardA_image
#print axioms iotaE_le_rate
#print axioms gap_hull_le
#print axioms irv_change_le_sum
#print axioms iota_lipschitz_of_single
#print axioms irv_rise_le_sum
#print axioms turnover_le_sum
#print axioms segment_rate_max
#print axioms segment_rate_attained
#print axioms Rays.ctrl_iff
#print axioms Rays.inside_imp_outside
#print axioms Rays.split_at_top
#print axioms Rays.limit_forms_agree_iff
#print axioms Rays.liminf_forms_agree_iff
#print axioms modelRa_agree
#print axioms modelRa_rate
#print axioms modelRays_split
#print axioms modelRays_no_ctrl

end

end Obelisk.Deep2.G4
