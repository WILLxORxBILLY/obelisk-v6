import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, finalist D05 (G5). PROPOSED research, NOT Obelisk theory.

"Carving is a coverage, and coupling is the only place where the hull and shadow drawings part
ways." Everything here is a research candidate (dossier `deep-pass-2/W3/D05.md`). Nothing here is a
ruling and nothing is Obelisk's theory.

Main results (all for places in the slab, finitely many where stated):

* `hull_eq_shadow_of_decoupled`: if every two distinct places of a finite state are joined by a
  segment that meets the cone (ADDED word: *decoupled*), the hull drawing equals the shadow drawing.
  Any number of places (the Wave 2 judges asked for the case of three or more).
* `gap_band_of_decoupled`, `change_band_of_decoupled`: every drawing rule lying between the two
  candidates gives the same gap, and the same raw change between two decoupled records.
* `carved_disjoint_of_meets`, `irv_sum_of_decoupled`: on decoupled states the carvings are disjoint
  and the interior residual is exactly the sum of one-place terms.
* `carved_meet_of_miss` (separation): if the segment misses the cone, the two carvings meet in a set
  of positive volume. Together: two places' carvings overlap iff their segment misses the cone.
* `hull_exceeds_shadow_of_coupled`, `gap_hull_gt_shadow_of_coupled`: if the segment misses the
  cone and neither place lies in the other's shadow, the hull drawing strictly exceeds the shadow
  drawing in volume.
* `inside_outside_correspondence`: for two places neither in the other's shadow, the carvings
  overlap in positive volume iff the hull gap strictly exceeds the shadow gap.
* `shadow_sampleLocal`, `hull_not_sampleLocal`; models `model_decoupled`, `model_coupled`.

ADDED (labelled in the dossier): the word *decoupled* in segment form; the *band* of drawing rules
between shadow and hull; the hull and shadow rules stay candidates (§12, S50); finitely many places.
No driving law, drawing rule, normalization, measurement or work law is selected. Nothing computes
or sets A (S41). No interior quantity enters L3, V or the State Law (CANON 3b).
-/

namespace Obelisk.Deep2.D05Attack

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-! ## 0. Words -/

/-- ADDED word. A set of places is *decoupled* when the straight segment joining any two distinct
places of it meets the cone. -/
def Decoupled (X : Set Point) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (segment ℝ p q ∩ cone).Nonempty

/-- ADDED word. A drawing rule lies in the *band* at `X` when its drawing contains the shadow
drawing and is contained in the hull drawing. -/
def InBand (Dr : ClosureOperator (Set Point)) (X : Set Point) : Prop :=
  drawn shadowCl X ⊆ drawn Dr X ∧ drawn Dr X ⊆ drawn (convexHull ℝ) X

/-- ADDED word. A drawing rule is *sample-local* when the drawing of a union is the union of the
drawings. -/
def SampleLocal (Dr : ClosureOperator (Set Point)) : Prop :=
  ∀ X Y : Set Point, drawn Dr (X ∪ Y) = drawn Dr X ∪ drawn Dr Y

/-! ## 1. Splitting a segment at one of its points -/

lemma segment_split {a c p : Point} (hc : c ∈ segment ℝ a p) :
    segment ℝ a p ⊆ segment ℝ a c ∪ segment ℝ c p := by
  rw [segment_eq_image] at hc
  obtain ⟨t, ⟨ht0, ht1⟩, hct⟩ := hc
  simp only at hct
  subst hct
  intro w hw
  rw [segment_eq_image] at hw
  obtain ⟨s, ⟨hs0, hs1⟩, hsw⟩ := hw
  simp only at hsw
  subst hsw
  rcases le_total s t with hst | hts
  · left
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · have hs : s = 0 := le_antisymm (h0 ▸ hst) hs0
      subst hs
      have e : (1 - (0 : ℝ)) • a + (0 : ℝ) • p = a := by simp
      rw [e]; exact left_mem_segment ℝ _ _
    · rw [segment_eq_image]
      obtain ⟨u, hu⟩ : ∃ u, s / t = u := ⟨_, rfl⟩
      have hs : s = u * t := by rw [← hu]; field_simp
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · rw [← hu]; exact div_nonneg hs0 h0.le
      · rw [← hu, div_le_one h0]; exact hst
      · simp only
        rw [hs]; module
  · right
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · have hs : s = 1 := le_antisymm hs1 (h1 ▸ hts)
      subst hs; subst h1
      have e : (1 - (1 : ℝ)) • a + (1 : ℝ) • p = p := by simp
      rw [e]; exact right_mem_segment ℝ _ _
    · rw [segment_eq_image]
      obtain ⟨u, hu⟩ : ∃ u, (s - t) / (1 - t) = u := ⟨_, rfl⟩
      have h1t : 0 < 1 - t := by linarith
      have hs : s = t + u * (1 - t) := by rw [← hu]; field_simp; ring
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · rw [← hu]; exact div_nonneg (by linarith) h1t.le
      · rw [← hu, div_le_one h1t]; linarith
      · simp only
        rw [hs]; module

/-! ## 2. The two-place lemma and the hull-shadow agreement for any finite decoupled state -/

/-- If the segment `[a,p]` meets the cone at `c`, the hull of the cone and the two places is the
union of the two single-place shadows. -/
theorem hull_pair_split {a p c : Point} (hc : c ∈ segment ℝ a p) (hcK : c ∈ cone) :
    convexHull ℝ ({a, p} ∪ cone) ⊆ convexHull ℝ ({a} ∪ cone) ∪ convexHull ℝ ({p} ∪ cone) := by
  have hne : ({a, p} : Set Point).Nonempty := ⟨a, Or.inl rfl⟩
  have hcone_ne : cone.Nonempty := ⟨apexPt, apex_mem_cone⟩
  rw [convexHull_union hne hcone_ne, convexHull_pair, convex_cone.convexHull_eq]
  intro z hz
  rw [mem_convexJoin] at hz
  obtain ⟨w, hw, k, hk, hzk⟩ := hz
  have hkA : k ∈ convexHull ℝ ({a} ∪ cone) := subset_convexHull ℝ _ (Or.inr hk)
  have hkP : k ∈ convexHull ℝ ({p} ∪ cone) := subset_convexHull ℝ _ (Or.inr hk)
  have hcA : c ∈ convexHull ℝ ({a} ∪ cone) := subset_convexHull ℝ _ (Or.inr hcK)
  have hcP : c ∈ convexHull ℝ ({p} ∪ cone) := subset_convexHull ℝ _ (Or.inr hcK)
  have haA : a ∈ convexHull ℝ ({a} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
  have hpP : p ∈ convexHull ℝ ({p} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
  rcases segment_split hc hw with hw' | hw'
  · left
    have hwA : w ∈ convexHull ℝ ({a} ∪ cone) :=
      (convex_convexHull ℝ _).segment_subset haA hcA hw'
    exact (convex_convexHull ℝ _).segment_subset hwA hkA hzk
  · right
    have hwP : w ∈ convexHull ℝ ({p} ∪ cone) :=
      (convex_convexHull ℝ _).segment_subset hcP hpP hw'
    exact (convex_convexHull ℝ _).segment_subset hwP hkP hzk

/-- **Hull inside shadow on decoupled states**, by induction on the number of places. -/
theorem hull_subset_shadow_of_decoupled (X : Set Point) (hX : X.Finite) (hD : Decoupled X) :
    convexHull ℝ (X ∪ cone) ⊆ cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone) := by
  revert hD
  refine Set.Finite.induction_on (motive := fun X _ => Decoupled X →
    convexHull ℝ (X ∪ cone) ⊆ cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone)) X hX ?_ ?_
  · intro _
    rw [Set.empty_union, convex_cone.convexHull_eq]
    exact Set.subset_union_left
  · intro a s ha hs ih hD
    have hDs : Decoupled s := fun p hp q hq hpq =>
      hD p (Set.mem_insert_of_mem a hp) q (Set.mem_insert_of_mem a hq) hpq
    have hsub := ih hDs
    rw [Set.insert_union, convexHull_insert ⟨apexPt, Or.inr apex_mem_cone⟩]
    intro z hz
    rw [convexJoin_singleton_left] at hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 hz
    have haA : a ∈ convexHull ℝ ({a} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
    rcases hsub hy with hyc | hyU
    · have hyA : y ∈ convexHull ℝ ({a} ∪ cone) := subset_convexHull ℝ _ (Or.inr hyc)
      exact Or.inr (Set.mem_iUnion₂.2 ⟨a, Set.mem_insert a s,
        (convex_convexHull ℝ _).segment_subset haA hyA hzy⟩)
    · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hyU
      have hap : a ≠ p := fun h => ha (h ▸ hp)
      obtain ⟨c, hcseg, hcK⟩ :=
        hD a (Set.mem_insert a s) p (Set.mem_insert_of_mem a hp) hap
      have hsub2 : convexHull ℝ ({p} ∪ cone) ⊆ convexHull ℝ ({a, p} ∪ cone) := by
        apply convexHull_mono
        apply Set.union_subset_union_left cone
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Or.inr rfl
      have haAP : a ∈ convexHull ℝ ({a, p} ∪ cone) := subset_convexHull ℝ _ (Or.inl (Or.inl rfl))
      have hz2 : z ∈ convexHull ℝ ({a, p} ∪ cone) :=
        (convex_convexHull ℝ _).segment_subset haAP (hsub2 hyp) hzy
      rcases hull_pair_split hcseg hcK hz2 with h | h
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, Set.mem_insert a s, h⟩)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, Set.mem_insert_of_mem a hp, h⟩)

/-- **D05 key theorem (target `hull_eq_shadow_of_decoupled`).** On a finite decoupled state the
hull drawing and the shadow drawing are the same set. -/
theorem hull_eq_shadow_of_decoupled (X : Set Point) (hX : X.Finite) (hD : Decoupled X) :
    drawn (convexHull ℝ) X = drawn shadowCl X := by
  apply Set.Subset.antisymm _ (shadow_sub_hull X)
  rw [drawn_shadow_eq]
  exact hull_subset_shadow_of_decoupled X hX hD

theorem gap_hull_eq_shadow_of_decoupled (X : Set Point) (hX : X.Finite) (hD : Decoupled X) :
    gapOf (convexHull ℝ) X = gapOf shadowCl X := by
  unfold gapOf; rw [hull_eq_shadow_of_decoupled X hX hD]

/-- Every drawing rule in the band gives the shadow drawing on a decoupled state. -/
theorem drawn_band_of_decoupled (Dr : ClosureOperator (Set Point)) (X : Set Point) (hX : X.Finite)
    (hD : Decoupled X) (hB : InBand Dr X) : drawn Dr X = drawn shadowCl X :=
  Set.Subset.antisymm (by rw [← hull_eq_shadow_of_decoupled X hX hD]; exact hB.2) hB.1

theorem gap_band_of_decoupled (Dr : ClosureOperator (Set Point)) (X : Set Point) (hX : X.Finite)
    (hD : Decoupled X) (hB : InBand Dr X) : gapOf Dr X = gapOf shadowCl X := by
  unfold gapOf; rw [drawn_band_of_decoupled Dr X hX hD hB]

/-- **Window form.** If both records of a window are finite decoupled states, every drawing rule in
the band gives the same raw change (gap at t′ − gap at t), hence the same L3 under any `n`. -/
theorem change_band_of_decoupled (Dr : ClosureOperator (Set Point)) (X₀ X₁ : Set Point)
    (h₀ : X₀.Finite) (h₁ : X₁.Finite) (hD₀ : Decoupled X₀) (hD₁ : Decoupled X₁)
    (hB₀ : InBand Dr X₀) (hB₁ : InBand Dr X₁) :
    gapOf Dr X₀ - gapOf Dr X₁ = gapOf shadowCl X₀ - gapOf shadowCl X₁ := by
  rw [gap_band_of_decoupled Dr X₀ h₀ hD₀ hB₀, gap_band_of_decoupled Dr X₁ h₁ hD₁ hB₁]

theorem L3_band_of_decoupled (n : Normalization) (Dr : ClosureOperator (Set Point))
    (X₀ X₁ : Set Point) (h₀ : X₀.Finite) (h₁ : X₁.Finite) (hD₀ : Decoupled X₀)
    (hD₁ : Decoupled X₁) (hB₀ : InBand Dr X₀) (hB₁ : InBand Dr X₁) :
    n.toFun (gapOf Dr X₀ - gapOf Dr X₁) = n.toFun (gapOf shadowCl X₀ - gapOf shadowCl X₁) := by
  rw [change_band_of_decoupled Dr X₀ X₁ h₀ h₁ hD₀ hD₁ hB₀ hB₁]

theorem hull_inBand (X : Set Point) : InBand (convexHull ℝ) X := ⟨shadow_sub_hull X, le_rfl⟩
theorem shadow_inBand (X : Set Point) : InBand shadowCl X := ⟨le_rfl, shadow_sub_hull X⟩

/-! ## 3. The interior side: decoupled places carve disjoint regions -/

lemma carved_measurable' (X : Set Point) : MeasurableSet (cone \ exprInterior X) := by
  refine cone_isClosed.measurableSet.diff ?_
  rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet

/-- If the segment `[p,q]` meets the cone, no place of the cone opposes both `p` and `q`. -/
theorem carved_disjoint_of_meets {p q : Point} (h : (segment ℝ p q ∩ cone).Nonempty) :
    Disjoint (cone \ exprInterior {p}) (cone \ exprInterior {q}) := by
  obtain ⟨c, hc, hcK⟩ := h
  rw [Set.disjoint_left]
  intro y hyp hyq
  rw [mem_carved_single] at hyp hyq
  rw [segment_eq_image] at hc
  obtain ⟨t, ⟨ht0, ht1⟩, hct⟩ := hc
  simp only at hct
  have hacc := cone_accepts hyp.1 hcK
  rw [← hct, pair_fromA_comb y p q (1 - t) t (by ring)] at hacc
  have hP := hyp.2
  have hQ := hyq.2
  rcases le_total (pair (fromA y) (fromA p)) (pair (fromA y) (fromA q)) with hPQ | hQP
  · have := mul_le_mul_of_nonneg_left hPQ (by linarith : (0 : ℝ) ≤ 1 - t)
    nlinarith
  · have := mul_le_mul_of_nonneg_left hQP ht0
    nlinarith

/-- **Additivity on decoupled states.** The interior residual is exactly the sum of the one-place
interior residuals. -/
theorem irv_sum_of_decoupled (X : Finset Point) (hD : Decoupled (X : Set Point)) :
    irv (X : Set Point) = ∑ p ∈ X, irv {p} := by
  have e : cone \ exprInterior (X : Set Point) = ⋃ p ∈ X, cone \ exprInterior {p} := by
    rw [carved_eq_iUnion]; rfl
  unfold irv
  rw [e, measure_biUnion_finset, ENNReal.toReal_sum]
  · intro p _; exact carved_finite {p}
  · intro p hp q hq hpq; exact carved_disjoint_of_meets (hD p hp q hq hpq)
  · intro p _; exact carved_measurable' {p}

/-! ## 4. The exterior side: coupled, non-dominated places make the hull exceed the shadow -/

/-- If `[p,q]` misses the cone and `q` is not in `p`'s shadow, the midpoint is not in `p`'s shadow. -/
lemma mid_not_mem_shadowOf {p q : Point} (hpq : p ≠ q) (hmiss : ∀ c ∈ segment ℝ p q, c ∉ cone)
    (hq : q ∉ convexHull ℝ ({p} ∪ cone)) :
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∉ convexHull ℝ ({p} ∪ cone) := by
  intro hm
  have hkP : ∀ k ∈ cone, k ∈ convexHull ℝ ({p} ∪ cone) :=
    fun k hk => subset_convexHull ℝ _ (Or.inr hk)
  have hpP : p ∈ convexHull ℝ ({p} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
  rw [Set.singleton_union, convexHull_insert ⟨apexPt, apex_mem_cone⟩, convex_cone.convexHull_eq,
    convexJoin_singleton_left] at hm
  obtain ⟨k, hk, hmk⟩ := Set.mem_iUnion₂.1 hm
  rw [segment_eq_image] at hmk
  obtain ⟨α, ⟨hα0, hα1⟩, e⟩ := hmk
  simp only at e
  rcases eq_or_lt_of_le hα0 with h0 | hpos
  · subst h0
    apply hpq
    calc p = (1 - (0 : ℝ)) • p + (0 : ℝ) • k := by simp
      _ = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := e
      _ = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := rfl
      _ = q := by
        have h2 : p = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
          rw [← e]; simp
        calc (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
            = (2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) := by
              module
          _ = (2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) - p := by rw [← h2]
          _ = q := by module
  · rcases le_or_gt (1 / 2 : ℝ) α with hbig | hsmall
    · apply hmiss k _ hk
      rw [segment_eq_image]
      refine ⟨1 / (2 * α), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      · simp only
        have h1 : α * (1 / (2 * α)) = 1 / 2 := by field_simp
        have h2 : α * (1 - 1 / (2 * α)) = α - 1 / 2 := by rw [mul_sub, h1]; ring
        apply smul_right_injective Point hpos.ne'
        simp only
        rw [smul_add, smul_smul, smul_smul, h2, h1]
        calc (α - 1 / 2) • p + (1 / 2 : ℝ) • q
            = ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) - (1 - α) • p := by module
          _ = ((1 - α) • p + α • k) - (1 - α) • p := by rw [e]
          _ = α • k := by module
    · apply hq
      apply (convex_convexHull ℝ _).segment_subset hpP (hkP k hk)
      rw [segment_eq_image]
      refine ⟨2 * α, ⟨by positivity, by linarith⟩, ?_⟩
      simp only
      calc (1 - 2 * α) • p + (2 * α) • k = (2 : ℝ) • ((1 - α) • p + α • k) - p := by module
        _ = (2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) - p := by rw [e]
        _ = q := by module

/-- **Exterior coupling.** If `[p,q]` misses the cone and neither place lies in the other's shadow,
the midpoint lies in the hull drawing but not in the shadow drawing. -/
theorem hull_exceeds_shadow_of_coupled {p q : Point} (hpq : p ≠ q)
    (hmiss : ∀ c ∈ segment ℝ p q, c ∉ cone)
    (hq : q ∉ convexHull ℝ ({p} ∪ cone)) (hp : p ∉ convexHull ℝ ({q} ∪ cone)) :
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ drawn (convexHull ℝ) {p, q} ∧
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∉ drawn shadowCl {p, q} := by
  have hmseg : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ segment ℝ p q :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  refine ⟨?_, ?_⟩
  · show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ convexHull ℝ ({p, q} ∪ cone)
    have hp' : p ∈ ({p, q} : Set Point) ∪ cone := Or.inl (Or.inl rfl)
    have hq' : q ∈ ({p, q} : Set Point) ∪ cone := Or.inl (Or.inr rfl)
    exact segment_subset_convexHull hp' hq' hmseg
  · rw [drawn_shadow_eq]
    rintro (hc | hU)
    · exact hmiss _ hmseg hc
    · obtain ⟨x, hx, hxm⟩ := Set.mem_iUnion₂.1 hU
      rcases hx with rfl | hx
      · exact mid_not_mem_shadowOf hpq hmiss hq hxm
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hmiss' : ∀ c ∈ segment ℝ x p, c ∉ cone := fun c hc => hmiss c (segment_symm ℝ x p ▸ hc)
        have e : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • p := add_comm _ _
        rw [e] at hxm
        exact mid_not_mem_shadowOf (Ne.symm hpq) hmiss' hp hxm

/-- A convex region containing the cone, and a closed set missing one of its points: the part of
the region outside the closed set has positive volume (the technique of `vol_shadowOf_diff_pos`). -/
theorem pos_vol_diff {C F : Set Point} (hconv : Convex ℝ C) (hcone : cone ⊆ C) (hF : IsClosed F)
    {m : Point} (hmC : m ∈ C) (hmF : m ∉ F) : 0 < volume (C \ F) := by
  set c : Point := ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) with hc_def
  have hci : c ∈ interior C := interior_mono hcone center_mem_interior
  have hseg := hconv.openSegment_interior_closure_subset_interior hci (subset_closure hmC)
  have hopen : IsOpen Fᶜ := hF.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen m hmF
  set t : ℝ := min (1 / 2) (ε / (2 * (dist c m + 1))) with ht
  have hdp : 0 ≤ dist c m := dist_nonneg
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set z : Point := t • c + (1 - t) • m with hz_def
  have hz_seg : z ∈ openSegment ℝ c m := ⟨t, 1 - t, ht0, by linarith, by ring, rfl⟩
  have hz_near : dist z m < ε := by
    have e : z - m = t • (c - m) := by
      rw [hz_def, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t * dist c m ≤ ε / (2 * (dist c m + 1)) * dist c m := by
          gcongr; exact min_le_right _ _
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hz_out : z ∈ Fᶜ := hball (Metric.mem_ball.mpr hz_near)
  have hU : IsOpen (interior C ∩ Fᶜ) := isOpen_interior.inter hopen
  have hpos : 0 < volume (interior C ∩ Fᶜ) := hU.measure_pos volume ⟨z, hseg hz_seg, hz_out⟩
  exact lt_of_lt_of_le hpos (measure_mono (fun x hx => ⟨interior_subset hx.1, hx.2⟩))

/-- **Strict excess.** Under the same hypotheses, with both places in the slab, the hull gap is
strictly larger than the shadow gap. -/
theorem gap_hull_gt_shadow_of_coupled {p q : Point} (hpS : p ∈ slab) (hqS : q ∈ slab)
    (hpq : p ≠ q) (hmiss : ∀ c ∈ segment ℝ p q, c ∉ cone)
    (hq : q ∉ convexHull ℝ ({p} ∪ cone)) (hp : p ∉ convexHull ℝ ({q} ∪ cone)) :
    gapOf shadowCl {p, q} < gapOf (convexHull ℝ) {p, q} := by
  obtain ⟨hmH, hmS⟩ := hull_exceeds_shadow_of_coupled hpq hmiss hq hp
  have hfin : ({p, q} : Set Point).Finite := Set.toFinite _
  have hsl : ∀ x ∈ ({p, q} : Set Point), 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    rintro x (rfl | rfl)
    · exact hpS
    · exact hqS
  have hclosed : IsClosed (drawn shadowCl {p, q}) := (shadow_isCompact hfin).isClosed
  have hconv : Convex ℝ (drawn (convexHull ℝ) {p, q}) := convex_convexHull ℝ _
  have hcone : cone ⊆ drawn (convexHull ℝ) {p, q} := fun x hx => subset_convexHull ℝ _ (Or.inr hx)
  have hpos := pos_vol_diff hconv hcone hclosed hmH hmS
  have hHfin := hull_volume_ne_top hfin hsl
  have hSfin := shadow_volume_ne_top hfin hsl
  have hsplit : volume (drawn (convexHull ℝ) {p, q}) = volume (drawn shadowCl {p, q}) +
      volume (drawn (convexHull ℝ) {p, q} \ drawn shadowCl {p, q}) := by
    rw [← measure_union Set.disjoint_sdiff_right
      ((hull_isCompact hfin).isClosed.measurableSet.diff hclosed.measurableSet),
      Set.union_sdiff_cancel (shadow_sub_hull _)]
  have hlt : volume (drawn shadowCl {p, q}) < volume (drawn (convexHull ℝ) {p, q}) := by
    rw [hsplit]; exact ENNReal.lt_add_right hSfin hpos.ne'
  unfold gapOf
  have := (ENNReal.toReal_lt_toReal hSfin hHfin).2 hlt
  linarith

/-! ## 5. Sample-locality -/

theorem shadow_sampleLocal : SampleLocal shadowCl := by
  intro X Y
  simp only [drawn_shadow_eq, Set.biUnion_union]
  ext r
  simp only [Set.mem_union]
  tauto

/-- **Part-to-whole bracket under the shadow rule.** For finite places in the slab, the gap of a
union is at least each part's gap and at most their sum. (Adding a part `Y` to a frozen rest `X`
changes the whole's gap by at least 0 and at most the part's own gap.) -/
theorem shadow_gap_bracket (X Y : Set Point) (hX : X.Finite) (hY : Y.Finite)
    (hsX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) (hsY : ∀ p ∈ Y, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    max (gapOf shadowCl X) (gapOf shadowCl Y) ≤ gapOf shadowCl (X ∪ Y) ∧
      gapOf shadowCl (X ∪ Y) ≤ gapOf shadowCl X + gapOf shadowCl Y := by
  have hXY : (X ∪ Y).Finite := hX.union hY
  have hsXY : ∀ p ∈ X ∪ Y, 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p hp => hp.elim (hsX p) (hsY p)
  have fX := shadow_volume_ne_top hX hsX
  have fY := shadow_volume_ne_top hY hsY
  have fXY := shadow_volume_ne_top hXY hsXY
  have hcX : cone ⊆ drawn shadowCl X := fun x hx => shadowCl.le_closure _ (Or.inr hx)
  have hcY : cone ⊆ drawn shadowCl Y := fun x hx => shadowCl.le_closure _ (Or.inr hx)
  have hmY : MeasurableSet (drawn shadowCl Y) := (shadow_isCompact hY).isClosed.measurableSet
  have key : volume (drawn shadowCl (X ∪ Y)) + volume cone ≤
      volume (drawn shadowCl X) + volume (drawn shadowCl Y) := by
    rw [shadow_sampleLocal X Y, ← measure_union_add_inter _ hmY]
    exact add_le_add le_rfl (measure_mono (Set.subset_inter hcX hcY))
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have k2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fX, fY⟩) key
  rw [ENNReal.toReal_add fXY hc, ENNReal.toReal_add fX fY, volume_cone,
    ENNReal.toReal_ofReal (by positivity)] at k2
  have m1 := ENNReal.toReal_mono fXY
    (measure_mono (drawn_mono shadowCl (Set.subset_union_left : X ⊆ X ∪ Y)))
  have m2 := ENNReal.toReal_mono fXY
    (measure_mono (drawn_mono shadowCl (Set.subset_union_right : Y ⊆ X ∪ Y)))
  unfold gapOf
  exact ⟨max_le (by linarith) (by linarith), by linarith⟩

/-! ## 6. A decoupled model (non-vacuity) -/

/-- Two places at the material end, axis distance 2, opposite directions. -/
def mp : Point := ((2 : ℝ) • e0, 0)
def mq : Point := ((-2 : ℝ) • e0, 0)

lemma model_mid : (1 / 2 : ℝ) • mp + (1 / 2 : ℝ) • mq = ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  simp only [mp, mq, Prod.smul_mk, Prod.mk_add_mk, smul_smul, smul_zero, add_zero]
  ext1
  · show ((1 / 2 : ℝ) * 2) • e0 + ((1 / 2 : ℝ) * -2) • e0 = 0
    rw [← add_smul]; norm_num
  · rfl

theorem model_decoupled : Decoupled ({mp, mq} : Set Point) := by
  have hm : (1 / 2 : ℝ) • mp + (1 / 2 : ℝ) • mq ∈ segment ℝ mp mq :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hc : (1 / 2 : ℝ) • mp + (1 / 2 : ℝ) • mq ∈ cone := by
    rw [model_mid]; refine ⟨le_refl _, zero_le_one, ?_⟩; simp
  have hm' : (1 / 2 : ℝ) • mp + (1 / 2 : ℝ) • mq ∈ segment ℝ mq mp := by
    rw [segment_symm]; exact hm
  rintro p (rfl | rfl) q (rfl | rfl) hpq
  · exact absurd rfl hpq
  · exact ⟨_, hm, hc⟩
  · exact ⟨_, hm', hc⟩
  · exact absurd rfl hpq

theorem model_hull_eq_shadow : drawn (convexHull ℝ) ({mp, mq} : Set Point) =
    drawn shadowCl ({mp, mq} : Set Point) :=
  hull_eq_shadow_of_decoupled _ (Set.toFinite _) model_decoupled

/-! ## 7. The interior side, converse: a segment missing the cone forces overlapping carvings -/

/-- The cone continued below the material end (no base cut). Used only inside proofs. -/
def coneInf : Set Point := {p | p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

lemma isClosed_coneInf : IsClosed coneInf :=
  (isClosed_le continuous_snd continuous_const).inter
    (isClosed_le (continuous_norm.comp continuous_fst) (continuous_const.sub continuous_snd))

lemma convex_coneInf : Convex ℝ coneInf := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hpx⟩ := hp
  obtain ⟨hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * (1 - p.2) := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * (1 - q.2) := mul_le_mul_of_nonneg_left hqx hb
  refine ⟨?_, ?_⟩
  · show (a • p + b • q).2 ≤ 1
    rw [e2]; nlinarith
  · show ‖(a • p + b • q).1‖ ≤ 1 - (a • p + b • q).2
    rw [e1, e2]; nlinarith

/-- Riesz form of a continuous linear functional on the space of places. -/
lemma strongDual_decomp (f : StrongDual ℝ Point) (z : Point) :
    f z = inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm
      (f.comp (ContinuousLinearMap.inl ℝ Plane ℝ))) z.1 + z.2 * f ((0 : Plane), (1 : ℝ)) := by
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  have e : z = (z.1, (0 : ℝ)) + z.2 • ((0 : Plane), (1 : ℝ)) := by
    ext1 <;> simp
  have h := congrArg f e
  rw [h, map_add, map_smul, smul_eq_mul]

/-- **Separation (Gordan form).** If the segment `[p,q]` misses the cone, some place of the cone
opposes both `p` and `q`. -/
theorem carved_meet_of_miss {p q : Point} (hpS : p ∈ slab) (hqS : q ∈ slab)
    (hmiss : ∀ c ∈ segment ℝ p q, c ∉ cone) :
    ∃ Y ∈ cone, pair (fromA Y) (fromA p) < 0 ∧ pair (fromA Y) (fromA q) < 0 := by
  have hcomp : IsCompact (segment ℝ p q) := by
    rw [← convexHull_pair (𝕜 := ℝ) p q]
    exact (Set.toFinite ({p, q} : Set Point)).isCompact_convexHull ℝ
  have hdisj : Disjoint (segment ℝ p q) coneInf := by
    rw [Set.disjoint_left]
    intro z hz hzK
    have hzS : z ∈ slab := convex_slab.segment_subset hpS hqS hz
    exact hmiss z hz ⟨hzS.1, hzK.1, hzK.2⟩
  obtain ⟨f, u, v, hfs, huv, hft⟩ := geometric_hahn_banach_compact_closed (convex_segment p q)
    hcomp convex_coneInf isClosed_coneInf hdisj
  obtain ⟨w, σ, hdec⟩ : ∃ (w : Plane) (σ : ℝ), ∀ z : Point, f z = inner ℝ w z.1 + z.2 * σ :=
    ⟨_, _, strongDual_decomp f⟩
  have hσv : v < σ := by
    have h := hft ((0 : Plane), (1 : ℝ)) ⟨le_rfl, by simp⟩
    rw [hdec] at h
    simpa using h
  have hG : ∀ k ∈ coneInf, 0 ≤ inner ℝ w k.1 + k.2 * σ - σ := by
    intro k hk
    by_contra hneg
    push Not at hneg
    obtain ⟨lam, hlam⟩ : ∃ lam, (σ - v) / (-(inner ℝ w k.1 + k.2 * σ - σ)) = lam := ⟨_, rfl⟩
    have hng : -(inner ℝ w k.1 + k.2 * σ - σ) ≠ 0 := (neg_pos.2 hneg).ne'
    have hlam0 : 0 ≤ lam := by rw [← hlam]; exact div_nonneg (by linarith) (by linarith)
    have hlg : lam * (inner ℝ w k.1 + k.2 * σ - σ) = -(σ - v) := by
      rw [← hlam, div_mul_eq_mul_div, div_eq_iff hng]; ring
    obtain ⟨hk1, hk2⟩ := hk
    have hkl : ((lam • k.1, 1 - lam * (1 - k.2)) : Point) ∈ coneInf := by
      refine ⟨?_, ?_⟩
      · show 1 - lam * (1 - k.2) ≤ 1
        nlinarith
      · show ‖lam • k.1‖ ≤ 1 - (1 - lam * (1 - k.2))
        rw [norm_smul, Real.norm_of_nonneg hlam0]
        nlinarith [norm_nonneg k.1]
    have h := hft _ hkl
    rw [hdec] at h
    simp only [real_inner_smul_right] at h
    have e : lam * inner ℝ w k.1 + (1 - lam * (1 - k.2)) * σ =
        σ + lam * (inner ℝ w k.1 + k.2 * σ - σ) := by ring
    rw [e, hlg] at h
    linarith
  have hk0 := hG ((0 : Plane), (0 : ℝ)) ⟨by norm_num, by simp⟩
  rw [inner_zero_right] at hk0
  have hk1 := hG (-w, 1 - ‖w‖)
    ⟨show 1 - ‖w‖ ≤ 1 by linarith [norm_nonneg w], show ‖-w‖ ≤ 1 - (1 - ‖w‖) by rw [norm_neg]; linarith⟩
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at hk1
  have hwσ : ‖w‖ ≤ -σ := by
    by_contra h
    push Not at h
    have h1 : 0 < ‖w‖ := by linarith
    nlinarith [mul_pos h1 (show 0 < ‖w‖ + σ by linarith)]
  have hp' : inner ℝ w p.1 + p.2 * σ - σ < 0 := by
    have h := hfs p (left_mem_segment ℝ p q); rw [hdec] at h; linarith
  have hq' : inner ℝ w q.1 + q.2 * σ - σ < 0 := by
    have h := hfs q (right_mem_segment ℝ p q); rw [hdec] at h; linarith
  obtain ⟨m, hm⟩ : ∃ m, max 1 (-σ) = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hmσ : -σ ≤ m := hm ▸ le_max_right _ _
  refine ⟨((1 / m) • w, 1 + σ / m), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show 0 ≤ 1 + σ / m
    have h1 : -σ / m ≤ 1 := by rw [div_le_one hm0]; exact hmσ
    have e : σ / m = -(-σ / m) := by ring
    linarith
  · show 1 + σ / m ≤ 1
    have : σ / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le
    linarith
  · show ‖(1 / m) • w‖ ≤ 1 - (1 + σ / m)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / m) * ‖w‖ ≤ (1 / m) * (-σ) := mul_le_mul_of_nonneg_left hwσ (by positivity)
    have e : 1 - (1 + σ / m) = (1 / m) * (-σ) := by ring
    rw [e]; exact h1
  · show inner ℝ ((1 / m) • w) p.1 + (1 - (1 + σ / m)) * (1 - p.2) < 0
    rw [real_inner_smul_left]
    have e : 1 / m * inner ℝ w p.1 + (1 - (1 + σ / m)) * (1 - p.2) =
        (1 / m) * (inner ℝ w p.1 + p.2 * σ - σ) := by ring
    rw [e]; exact mul_neg_of_pos_of_neg (by positivity) hp'
  · show inner ℝ ((1 / m) • w) q.1 + (1 - (1 + σ / m)) * (1 - q.2) < 0
    rw [real_inner_smul_left]
    have e : 1 / m * inner ℝ w q.1 + (1 - (1 + σ / m)) * (1 - q.2) =
        (1 / m) * (inner ℝ w q.1 + q.2 * σ - σ) := by ring
    rw [e]; exact mul_neg_of_pos_of_neg (by positivity) hq'

/-- The overlap of the two carvings then has positive volume. -/
theorem carved_meet_vol_pos {p q : Point} (hpS : p ∈ slab) (hqS : q ∈ slab)
    (hmiss : ∀ c ∈ segment ℝ p q, c ∉ cone) :
    0 < volume ((cone \ exprInterior {p}) ∩ (cone \ exprInterior {q})) := by
  obtain ⟨Y, hY, hYp, hYq⟩ := carved_meet_of_miss hpS hqS hmiss
  have hF : IsClosed ({z : Point | 0 ≤ pair (fromA z) (fromA p)} ∪
      {z : Point | 0 ≤ pair (fromA z) (fromA q)}) :=
    (isClosed_halfspace p).union (isClosed_halfspace q)
  have hYF : Y ∉ ({z : Point | 0 ≤ pair (fromA z) (fromA p)} ∪
      {z : Point | 0 ≤ pair (fromA z) (fromA q)}) := by
    rintro (h | h)
    · exact absurd h (not_le.2 hYp)
    · exact absurd h (not_le.2 hYq)
  have hpos := pos_vol_diff convex_cone le_rfl hF hY hYF
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  rintro z ⟨hz, hzF⟩
  refine ⟨mem_carved_single.2 ⟨hz, ?_⟩, mem_carved_single.2 ⟨hz, ?_⟩⟩
  · by_contra h; exact hzF (Or.inl (not_lt.1 h))
  · by_contra h; exact hzF (Or.inr (not_lt.1 h))

/-- **The coupling law in segment form (D01's target, proved).** For two places in the slab, the
carvings overlap in positive volume iff the segment joining them misses the cone. -/
theorem coupled_iff_miss {p q : Point} (hpS : p ∈ slab) (hqS : q ∈ slab) :
    0 < volume ((cone \ exprInterior {p}) ∩ (cone \ exprInterior {q})) ↔
      ∀ c ∈ segment ℝ p q, c ∉ cone := by
  constructor
  · intro hvol c hc hcK
    have hdis := carved_disjoint_of_meets ⟨c, hc, hcK⟩
    rw [Set.disjoint_iff_inter_eq_empty] at hdis
    rw [hdis, measure_empty] at hvol
    exact lt_irrefl _ hvol
  · exact carved_meet_vol_pos hpS hqS

/-! ## 8. The inside-outside correspondence -/

lemma decoupled_pair {p q c : Point} (hc : c ∈ segment ℝ p q) (hcK : c ∈ cone) :
    Decoupled ({p, q} : Set Point) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact ⟨c, hc, hcK⟩
    | exact ⟨c, by rw [segment_symm]; exact hc, hcK⟩

/-- **D05 main correspondence.** Two distinct places in the slab, neither inside the other's
shadow: the interior sees them interact (their carvings overlap in positive volume) exactly when the
hull drawing strictly exceeds the shadow drawing. -/
theorem inside_outside_correspondence {p q : Point} (hpS : p ∈ slab) (hqS : q ∈ slab)
    (hpq : p ≠ q) (hq : q ∉ convexHull ℝ ({p} ∪ cone)) (hp : p ∉ convexHull ℝ ({q} ∪ cone)) :
    0 < volume ((cone \ exprInterior {p}) ∩ (cone \ exprInterior {q})) ↔
      gapOf shadowCl {p, q} < gapOf (convexHull ℝ) {p, q} := by
  rw [coupled_iff_miss hpS hqS]
  constructor
  · intro hmiss
    exact gap_hull_gt_shadow_of_coupled hpS hqS hpq hmiss hq hp
  · intro hgap c hc hcK
    have := gap_hull_eq_shadow_of_decoupled _ (Set.toFinite _) (decoupled_pair hc hcK)
    linarith

/-- Shadow domination masks: if `q` lies in `p`'s shadow, `q` carves nothing that `p` does not. -/
theorem masked_of_shadow {p q : Point} (hq : q ∈ convexHull ℝ ({p} ∪ cone)) :
    cone \ exprInterior {q} ⊆ cone \ exprInterior {p} := by
  rw [Set.singleton_union, convexHull_insert ⟨apexPt, apex_mem_cone⟩, convex_cone.convexHull_eq,
    convexJoin_singleton_left] at hq
  obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.1 hq
  rw [segment_eq_image] at hqk
  obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := hqk
  simp only at e
  intro y hy
  rw [mem_carved_single] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have h := hy.2
  rw [← e, pair_fromA_comb y p k (1 - t) t (by ring)] at h
  have hacc := cone_accepts hy.1 hk
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hcon, mul_nonneg ht0 hacc]

/-! ## 9. A coupled model: the hull is not sample-local -/

def e1 : Plane := EuclideanSpace.single 1 1
def cp : Point := ((2 : ℝ) • e0, 1 / 2)
def cq : Point := ((2 : ℝ) • e1, 1 / 2)

lemma i00 : inner ℝ e0 e0 = (1 : ℝ) := by simp [e0]
lemma i01 : inner ℝ e0 e1 = (0 : ℝ) := by simp [e0, e1, EuclideanSpace.inner_single_left]
lemma i10 : inner ℝ e1 e0 = (0 : ℝ) := by simp [e0, e1, EuclideanSpace.inner_single_left]
lemma i11 : inner ℝ e1 e1 = (1 : ℝ) := by simp [e1]
lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

lemma convex_hs (v : Plane) (c : ℝ) : Convex ℝ {z : Point | inner ℝ v z.1 ≤ c} := by
  intro x hx y hy a b ha hb hab
  show inner ℝ v (a • x + b • y).1 ≤ c
  have hx' : inner ℝ v x.1 ≤ c := hx
  have hy' : inner ℝ v y.1 ≤ c := hy
  simp only [Prod.fst_add, Prod.smul_fst, inner_add_right, real_inner_smul_right]
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

lemma cone_hs {v : Plane} (hv : ‖v‖ = 1) {z : Point} (hz : z ∈ cone) : inner ℝ v z.1 ≤ 1 := by
  have h1 := real_inner_le_norm v z.1
  rw [hv, one_mul] at h1
  linarith [hz.2.2, hz.1]

lemma cq_not_shadow_cp : cq ∉ convexHull ℝ ({cp} ∪ cone) := by
  intro h
  have hsub : convexHull ℝ ({cp} ∪ cone) ⊆ {z : Point | inner ℝ e1 z.1 ≤ 1} := by
    apply convexHull_min _ (convex_hs e1 1)
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff] at hz; subst hz
      show inner ℝ e1 ((2 : ℝ) • e0) ≤ 1
      rw [real_inner_smul_right, i10]; norm_num
    · exact cone_hs norm_e1 hz
  have := hsub h
  change inner ℝ e1 ((2 : ℝ) • e1) ≤ 1 at this
  rw [real_inner_smul_right, i11] at this
  norm_num at this

lemma cp_not_shadow_cq : cp ∉ convexHull ℝ ({cq} ∪ cone) := by
  intro h
  have hsub : convexHull ℝ ({cq} ∪ cone) ⊆ {z : Point | inner ℝ e0 z.1 ≤ 1} := by
    apply convexHull_min _ (convex_hs e0 1)
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff] at hz; subst hz
      show inner ℝ e0 ((2 : ℝ) • e1) ≤ 1
      rw [real_inner_smul_right, i01]; norm_num
    · exact cone_hs norm_e0 hz
  have := hsub h
  change inner ℝ e0 ((2 : ℝ) • e0) ≤ 1 at this
  rw [real_inner_smul_right, i00] at this
  norm_num at this

lemma cpq_miss : ∀ c ∈ segment ℝ cp cq, c ∉ cone := by
  intro c hc hcK
  rw [segment_eq_image] at hc
  obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := hc
  simp only at e
  subst e
  obtain ⟨_, _, hn⟩ := hcK
  have h0 := real_inner_le_norm e0 ((1 - t) • cp + t • cq).1
  have h1 := real_inner_le_norm e1 ((1 - t) • cp + t • cq).1
  rw [norm_e0, one_mul] at h0
  rw [norm_e1, one_mul] at h1
  simp only [cp, cq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    inner_add_right, real_inner_smul_right, i00, i01, i10, i11] at h0 h1 hn
  nlinarith

lemma cp_ne_cq : cp ≠ cq := by
  intro h
  have := congrArg (fun z : Point => inner ℝ e0 z.1) h
  simp only [cp, cq, real_inner_smul_right, i00, i01] at this
  norm_num at this

lemma cp_slab : cp ∈ slab := ⟨by norm_num [cp], by norm_num [cp]⟩
lemma cq_slab : cq ∈ slab := ⟨by norm_num [cq], by norm_num [cq]⟩

/-- **Model (non-vacuous coupled case).** Two places a quarter-turn apart at height 1/2, axis
distance 2: their carvings overlap in positive volume and the hull gap strictly exceeds the shadow
gap. -/
theorem model_coupled :
    0 < volume ((cone \ exprInterior {cp}) ∩ (cone \ exprInterior {cq})) ∧
      gapOf shadowCl {cp, cq} < gapOf (convexHull ℝ) {cp, cq} :=
  ⟨(coupled_iff_miss cp_slab cq_slab).2 cpq_miss,
    gap_hull_gt_shadow_of_coupled cp_slab cq_slab cp_ne_cq cpq_miss cq_not_shadow_cp
      cp_not_shadow_cq⟩

/-- **The hull rule is not sample-local** (the shadow rule is, `shadow_sampleLocal`). -/
theorem hull_not_sampleLocal : ¬ SampleLocal (convexHull ℝ) := by
  intro hL
  have h1 : drawn (convexHull ℝ) {cp} = drawn shadowCl {cp} :=
    hull_eq_shadow_of_decoupled _ (Set.toFinite _) (fun x hx y hy hxy => absurd (hx.trans hy.symm) hxy)
  have h2 : drawn (convexHull ℝ) {cq} = drawn shadowCl {cq} :=
    hull_eq_shadow_of_decoupled _ (Set.toFinite _) (fun x hx y hy hxy => absurd (hx.trans hy.symm) hxy)
  have hU : ({cp, cq} : Set Point) = {cp} ∪ {cq} := Set.insert_eq cp {cq}
  have hEq : drawn (convexHull ℝ) {cp, cq} = drawn shadowCl {cp, cq} := by
    rw [hU, hL, shadow_sampleLocal, h1, h2]
  have := (hull_exceeds_shadow_of_coupled cp_ne_cq cpq_miss cq_not_shadow_cp cp_not_shadow_cq)
  rw [hEq] at this
  exact this.2 this.1

/-! ## ATTACK (W4, D05). Everything above is a verbatim copy of G5.lean (renamed namespace) so that
its lemmas can be reused without an .olean. Below: a three-place counterexample to the n-place
reading "on a record with a coupled pair, neither place in the other's shadow, hull and shadow
always differ". Two places `ap`, `aq` are coupled and mutually non-dominated, their carvings
overlap in positive volume, yet a third place `ar` dominates both, so hull = shadow on the record. -/

def ar : Point := ((10 : ℝ) • e0, 0)
def ap : Point := ((5 : ℝ) • e0 + (3 / 10 : ℝ) • e1, 0)
def aq : Point := ((5 : ℝ) • e0 - (3 / 10 : ℝ) • e1, 0)
def akp : Point := ((3 / 5 : ℝ) • e1, 0)
def akq : Point := ((-3 / 5 : ℝ) • e1, 0)

lemma akp_cone : akp ∈ cone := by
  refine ⟨le_refl _, zero_le_one, ?_⟩
  show ‖(3 / 5 : ℝ) • e1‖ ≤ 1 - 0
  rw [norm_smul, norm_e1]; norm_num

lemma akq_cone : akq ∈ cone := by
  refine ⟨le_refl _, zero_le_one, ?_⟩
  show ‖(-3 / 5 : ℝ) • e1‖ ≤ 1 - 0
  rw [norm_smul, norm_e1]; norm_num

lemma ap_mid : ap = (1 / 2 : ℝ) • ar + (1 / 2 : ℝ) • akp := by
  simp only [ap, ar, akp, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_smul]
  congr 1; module

lemma aq_mid : aq = (1 / 2 : ℝ) • ar + (1 / 2 : ℝ) • akq := by
  simp only [aq, ar, akq, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_smul]
  congr 1; module

lemma ap_sh_ar : ap ∈ convexHull ℝ ({ar} ∪ cone) := by
  have hr : ar ∈ convexHull ℝ ({ar} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
  have hk : akp ∈ convexHull ℝ ({ar} ∪ cone) := subset_convexHull ℝ _ (Or.inr akp_cone)
  apply (convex_convexHull ℝ _).segment_subset hr hk
  rw [ap_mid]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

lemma aq_sh_ar : aq ∈ convexHull ℝ ({ar} ∪ cone) := by
  have hr : ar ∈ convexHull ℝ ({ar} ∪ cone) := subset_convexHull ℝ _ (Or.inl rfl)
  have hk : akq ∈ convexHull ℝ ({ar} ∪ cone) := subset_convexHull ℝ _ (Or.inr akq_cone)
  apply (convex_convexHull ℝ _).segment_subset hr hk
  rw [aq_mid]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- On the three-place record, hull drawing = shadow drawing. -/
theorem attack_hull_eq_shadow :
    drawn (convexHull ℝ) ({ap, aq, ar} : Set Point) = drawn shadowCl ({ap, aq, ar} : Set Point) := by
  apply Set.Subset.antisymm _ (shadow_sub_hull _)
  have hsub : convexHull ℝ (({ap, aq, ar} : Set Point) ∪ cone) ⊆ convexHull ℝ ({ar} ∪ cone) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro z ((rfl | rfl | rfl) | hz)
    · exact ap_sh_ar
    · exact aq_sh_ar
    · exact subset_convexHull ℝ _ (Or.inl rfl)
    · exact subset_convexHull ℝ _ (Or.inr hz)
  intro z hz
  rw [drawn_shadow_eq]
  exact Or.inr (Set.mem_iUnion₂.2 ⟨ar, Or.inr (Or.inr rfl), hsub hz⟩)

lemma inner_bound (a b : ℝ) (z : Point) (hz : z ∈ cone) :
    inner ℝ (a • e0 + b • e1) z.1 ≤ |a| + |b| := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h0 := abs_real_inner_le_norm e0 z.1
  have h1 := abs_real_inner_le_norm e1 z.1
  rw [norm_e0, one_mul] at h0
  rw [norm_e1, one_mul] at h1
  have hn : ‖z.1‖ ≤ 1 := by linarith [hz.2.2, hz.1]
  have k0 : a * inner ℝ e0 z.1 ≤ |a| * 1 := by
    calc a * inner ℝ e0 z.1 ≤ |a * inner ℝ e0 z.1| := le_abs_self _
      _ = |a| * |inner ℝ e0 z.1| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (h0.trans hn) (abs_nonneg _)
  have k1 : b * inner ℝ e1 z.1 ≤ |b| * 1 := by
    calc b * inner ℝ e1 z.1 ≤ |b * inner ℝ e1 z.1| := le_abs_self _
      _ = |b| * |inner ℝ e1 z.1| := abs_mul _ _
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (h1.trans hn) (abs_nonneg _)
  linarith

lemma aq_not_sh_ap : aq ∉ convexHull ℝ ({ap} ∪ cone) := by
  intro h
  have hsub : convexHull ℝ ({ap} ∪ cone) ⊆
      {z : Point | inner ℝ ((3 : ℝ) • e0 + (-4 : ℝ) • e1) z.1 ≤ 69 / 5} := by
    apply convexHull_min _ (convex_hs _ _)
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff] at hz; subst hz
      show inner ℝ ((3 : ℝ) • e0 + (-4 : ℝ) • e1) ((5 : ℝ) • e0 + (3 / 10 : ℝ) • e1) ≤ 69 / 5
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        i00, i01, i10, i11]
      norm_num
    · have := inner_bound 3 (-4) z hz
      show inner ℝ ((3 : ℝ) • e0 + (-4 : ℝ) • e1) z.1 ≤ 69 / 5
      norm_num at this ⊢; linarith
  have := hsub h
  change inner ℝ ((3 : ℝ) • e0 + (-4 : ℝ) • e1) ((5 : ℝ) • e0 - (3 / 10 : ℝ) • e1) ≤ 69 / 5 at this
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    i00, i01, i10, i11] at this
  norm_num at this

lemma ap_not_sh_aq : ap ∉ convexHull ℝ ({aq} ∪ cone) := by
  intro h
  have hsub : convexHull ℝ ({aq} ∪ cone) ⊆
      {z : Point | inner ℝ ((3 : ℝ) • e0 + (4 : ℝ) • e1) z.1 ≤ 69 / 5} := by
    apply convexHull_min _ (convex_hs _ _)
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff] at hz; subst hz
      show inner ℝ ((3 : ℝ) • e0 + (4 : ℝ) • e1) ((5 : ℝ) • e0 - (3 / 10 : ℝ) • e1) ≤ 69 / 5
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        i00, i01, i10, i11]
      norm_num
    · have := inner_bound 3 4 z hz
      show inner ℝ ((3 : ℝ) • e0 + (4 : ℝ) • e1) z.1 ≤ 69 / 5
      norm_num at this ⊢; linarith
  have := hsub h
  change inner ℝ ((3 : ℝ) • e0 + (4 : ℝ) • e1) ((5 : ℝ) • e0 + (3 / 10 : ℝ) • e1) ≤ 69 / 5 at this
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    i00, i01, i10, i11] at this
  norm_num at this

lemma apq_miss : ∀ c ∈ segment ℝ ap aq, c ∉ cone := by
  intro c hc hcK
  rw [segment_eq_image] at hc
  obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := hc
  simp only at e
  subst e
  obtain ⟨_, _, hn⟩ := hcK
  have h0 := real_inner_le_norm e0 ((1 - t) • ap + t • aq).1
  rw [norm_e0, one_mul] at h0
  simp only [ap, aq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    inner_add_right, inner_sub_right, inner_smul_right, real_inner_smul_right, i00, i01,
    mul_zero, add_zero] at h0 hn
  nlinarith

lemma ap_ne_aq : ap ≠ aq := by
  intro h
  have := congrArg (fun z : Point => inner ℝ e1 z.1) h
  simp only [ap, aq, inner_add_right, inner_sub_right, real_inner_smul_right, i10, i11] at this
  norm_num at this

lemma ap_slab : ap ∈ slab := ⟨le_refl _, zero_le_one⟩
lemma aq_slab : aq ∈ slab := ⟨le_refl _, zero_le_one⟩

/-- **Counterexample (n = 3).** A coupled pair, neither in the other's shadow, whose carvings
overlap in positive volume, on a record where the hull and shadow drawings coincide. -/
theorem attack_three_place :
    ap ≠ aq ∧ (∀ c ∈ segment ℝ ap aq, c ∉ cone) ∧
      aq ∉ convexHull ℝ ({ap} ∪ cone) ∧ ap ∉ convexHull ℝ ({aq} ∪ cone) ∧
      0 < volume ((cone \ exprInterior {ap}) ∩ (cone \ exprInterior {aq})) ∧
      drawn (convexHull ℝ) ({ap, aq, ar} : Set Point) = drawn shadowCl ({ap, aq, ar} : Set Point) :=
  ⟨ap_ne_aq, apq_miss, aq_not_sh_ap, ap_not_sh_aq,
    (coupled_iff_miss ap_slab aq_slab).2 apq_miss, attack_hull_eq_shadow⟩

#print axioms attack_three_place

end

end Obelisk.Deep2.D05Attack
