import Obelisk.Research

/-!
# L07 (deep pass, wave 1, order lens): the reach order of the 45° cone

PROPOSED research only. NOT Obelisk theory. Everything defined here is ADDED: no ruling supplies
the reach relation or the reach rule. The approved definitions used (`cone`, `apexPt`, `Point`,
`StateSpace`, `volume_slices`) are imported unchanged.

* `Reach q p`: `q` lies in the 45° downward cone whose apex is `p` (a copy of the reference cone's
  shape, apex at `p`). It is a partial order on places.
* `mem_cone_iff_reach`: the reference cone is exactly A's reach above the material end.
* `reachRule E`: candidate drawing rule: every place above the material end within reach of A or of
  a place in `E`. For a finite state it meets A5, A6, A7 and A8 (`reachStateSpace`).
* `reachRule_insert_shadowed`: a place already within reach of A or of another place changes nothing.
* `gap_le_of_dominated`: reach-domination between two states orders their gaps (sign of L3 from
  pairwise comparisons alone).
* `reaches_cone_iff`: a place's reach meets the cone iff its distance from the axis is at most
  `1 + height` (departure at most twice the height).
-/

namespace Obelisk.Deep.L07

open MeasureTheory Real Obelisk

noncomputable section

/-- ADDED. `Reach q p`: `q` is lower than `p` by at least their horizontal distance; i.e. `q` lies
in the 45° downward cone with apex `p`. -/
def Reach (q p : Point) : Prop := ‖q.1 - p.1‖ ≤ p.2 - q.2

theorem reach_refl (p : Point) : Reach p p := by simp [Reach]

theorem reach_trans {r q p : Point} (h₁ : Reach r q) (h₂ : Reach q p) : Reach r p := by
  unfold Reach at *
  calc ‖r.1 - p.1‖ ≤ ‖r.1 - q.1‖ + ‖q.1 - p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (q.2 - r.2) + (p.2 - q.2) := add_le_add h₁ h₂
    _ = p.2 - r.2 := by ring

theorem reach_antisymm {q p : Point} (h₁ : Reach q p) (h₂ : Reach p q) : q = p := by
  unfold Reach at *
  have a := norm_nonneg (q.1 - p.1)
  have b := norm_nonneg (p.1 - q.1)
  have hh : q.2 = p.2 := by linarith
  have hx : ‖q.1 - p.1‖ = 0 := le_antisymm (by linarith) a
  rw [norm_eq_zero, sub_eq_zero] at hx
  exact Prod.ext hx hh

/-- Two distinct places at the same height are never within reach of each other: every horizontal
level is an antichain of the reach order. -/
theorem level_antichain {q p : Point} (hh : q.2 = p.2) (h : Reach q p) : q = p := by
  unfold Reach at h
  rw [hh, sub_self] at h
  have hx : ‖q.1 - p.1‖ = 0 := le_antisymm h (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at hx
  exact Prod.ext hx hh

/-- The reference cone is exactly A's reach above the material end. -/
theorem mem_cone_iff_reach (p : Point) : p ∈ cone ↔ 0 ≤ p.2 ∧ Reach p apexPt := by
  have e : ‖p.1 - apexPt.1‖ = ‖p.1‖ := by simp [apexPt]
  change (0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2) ↔ (0 ≤ p.2 ∧ ‖p.1 - apexPt.1‖ ≤ apexPt.2 - p.2)
  rw [e, show apexPt.2 = (1 : ℝ) from rfl]
  constructor
  · rintro ⟨h0, -, h⟩; exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, by linarith [norm_nonneg p.1], h⟩

/-- Everything above the material end within reach of a point of the cone is in the cone. In
particular a place on the reference surface reaches only into the cone. -/
theorem reach_mem_cone {q p : Point} (hp : p ∈ cone) (hq : 0 ≤ q.2) (h : Reach q p) :
    q ∈ cone :=
  (mem_cone_iff_reach q).2 ⟨hq, reach_trans h ((mem_cone_iff_reach p).1 hp).2⟩

/-- A place's reach meets the cone iff its distance from the axis is at most `1 + height`, i.e.
its departure is at most twice its height. -/
theorem reaches_cone_iff (p : Point) (h0 : 0 ≤ p.2) :
    (∃ q ∈ cone, Reach q p) ↔ ‖p.1‖ ≤ 1 + p.2 := by
  constructor
  · rintro ⟨q, ⟨hq0, -, hq⟩, hr⟩
    unfold Reach at hr
    have := norm_sub_norm_le p.1 q.1
    rw [norm_sub_rev] at hr
    linarith
  · intro hp
    by_cases h1 : ‖p.1‖ ≤ 1
    · refine ⟨(p.1, 0), ?_, ?_⟩
      · show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ ‖p.1‖ ≤ 1 - 0
        refine ⟨le_refl _, zero_le_one, by linarith⟩
      · show ‖p.1 - p.1‖ ≤ p.2 - 0
        simp [h0]
    · have h1 : 1 < ‖p.1‖ := not_le.mp h1
      have hn : 0 < ‖p.1‖ := by linarith
      have hinv : ‖p.1‖⁻¹ * ‖p.1‖ = 1 := inv_mul_cancel₀ hn.ne'
      have hb : 0 < ‖p.1‖⁻¹ := inv_pos.mpr hn
      refine ⟨(‖p.1‖⁻¹ • p.1, 0), ?_, ?_⟩
      · show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ ‖‖p.1‖⁻¹ • p.1‖ ≤ 1 - 0
        rw [norm_smul, norm_inv, norm_norm, hinv]
        norm_num
      · show ‖‖p.1‖⁻¹ • p.1 - p.1‖ ≤ p.2 - 0
        have e : ‖p.1‖⁻¹ • p.1 - p.1 = (‖p.1‖⁻¹ - 1) • p.1 := by rw [sub_smul, one_smul]
        have hle : ‖p.1‖⁻¹ - 1 ≤ 0 := by nlinarith
        have key : -(‖p.1‖⁻¹ - 1) * ‖p.1‖ = ‖p.1‖ - 1 := by
          rw [neg_sub, sub_mul, one_mul, hinv]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos hle, key]
        linarith

/-! ## The reach rule: a candidate drawing rule (ADDED) -/

/-- ADDED candidate drawing rule: every place above the material end within reach of A or of a
place in `E`. -/
def reachRule (E : Set Point) : Set Point := {q | 0 ≤ q.2 ∧ ∃ p ∈ insert apexPt E, Reach q p}

/-- A5 follows: the cone is A's own reach. -/
theorem cone_subset_reachRule (E : Set Point) : cone ⊆ reachRule E := by
  intro q hq
  obtain ⟨h0, h⟩ := (mem_cone_iff_reach q).1 hq
  exact ⟨h0, apexPt, Set.mem_insert _ _, h⟩

/-- A6 follows: every place of the state is in its own reach. -/
theorem subset_reachRule (E : Set Point) (hE : ∀ p ∈ E, 0 ≤ p.2) : E ⊆ reachRule E :=
  fun p hp => ⟨hE p hp, p, Set.mem_insert_of_mem _ hp, reach_refl p⟩

/-- A7 follows: nothing lies below the material end or above A's level. -/
theorem reachRule_slab (E : Set Point) (hE : ∀ p ∈ E, p.2 ≤ 1) :
    ∀ q ∈ reachRule E, 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  rintro q ⟨h0, p, hp, h⟩
  refine ⟨h0, ?_⟩
  have hp1 : p.2 ≤ 1 := by
    rcases hp with rfl | hp
    · show (1 : ℝ) ≤ 1; exact le_refl _
    · exact hE p hp
  have := norm_nonneg (q.1 - p.1)
  unfold Reach at h; linarith

/-- Reach-domination: if every place of `E₁` is within reach of A or of a place of `E₂`, the reach
rule's region for `E₁` lies inside the one for `E₂`. -/
theorem reachRule_mono_of_dominated {E₁ E₂ : Set Point}
    (h : ∀ p ∈ E₁, ∃ p' ∈ insert apexPt E₂, Reach p p') : reachRule E₁ ⊆ reachRule E₂ := by
  rintro q ⟨h0, p, hp, hq⟩
  rcases hp with rfl | hp
  · exact ⟨h0, _, Set.mem_insert _ _, hq⟩
  · obtain ⟨p', hp', hpp'⟩ := h p hp
    exact ⟨h0, p', hp', reach_trans hq hpp'⟩

/-- Shadowing: adding a place already within reach of A or of a place of `E` changes nothing. -/
theorem reachRule_insert_shadowed {E : Set Point} {p : Point}
    (h : ∃ p' ∈ insert apexPt E, Reach p p') : reachRule (insert p E) = reachRule E := by
  apply Set.Subset.antisymm
  · apply reachRule_mono_of_dominated
    intro x hx
    rcases hx with rfl | hx
    · exact h
    · exact ⟨x, Set.mem_insert_of_mem _ hx, reach_refl x⟩
  · apply reachRule_mono_of_dominated
    intro x hx
    exact ⟨x, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx), reach_refl x⟩

theorem isClosed_reachRule {E : Set Point} (hE : E.Finite) : IsClosed (reachRule E) := by
  have : reachRule E = {q : Point | 0 ≤ q.2} ∩ ⋃ p ∈ insert apexPt E, {q | Reach q p} := by
    ext q
    simp only [reachRule, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  rw [this]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply Set.Finite.isClosed_biUnion (hE.insert apexPt)
  intro p _
  exact isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const))
    (continuous_const.sub continuous_snd)

theorem reachRule_bounded {E : Set Point} (R : ℝ) (hE : ∀ p ∈ E, ‖p.1‖ ≤ R ∧ p.2 ≤ 1) :
    ∀ q ∈ reachRule E, ‖q.1‖ ≤ max R 0 + 1 := by
  rintro q ⟨h0, p, hp, h⟩
  unfold Reach at h
  have hp' : ‖p.1‖ ≤ max R 0 ∧ p.2 ≤ 1 := by
    rcases hp with rfl | hp
    · refine ⟨?_, ?_⟩
      · show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ max R 0
        rw [norm_zero]; exact le_max_right _ _
      · show (1 : ℝ) ≤ 1; exact le_refl _
    · exact ⟨(hE p hp).1.trans (le_max_left _ _), (hE p hp).2⟩
  have := norm_sub_norm_le q.1 p.1
  linarith [hp'.1, hp'.2]

/-- A8 follows for bounded states. -/
theorem reachRule_finite_volume {E : Set Point} (R : ℝ) (hE : ∀ p ∈ E, ‖p.1‖ ≤ R ∧ p.2 ≤ 1) :
    volume (reachRule E) ≠ ⊤ := by
  have hsub : reachRule E ⊆
      {q : Point | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖q.1‖ ≤ (fun _ : ℝ => max R 0 + 1) q.2} := by
    intro q hq
    have hs := reachRule_slab E (fun p hp => (hE p hp).2) q hq
    exact ⟨hs.1, hs.2, reachRule_bounded R hE q hq⟩
  have hv := volume_slices (fun _ : ℝ => max R 0 + 1) continuous_const
    (fun _ _ => by have := le_max_right R 0; linarith)
  exact ne_top_of_le_ne_top (by rw [hv]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)

/-- For every finite state whose places lie between the material end and A's level, the reach
rule gives an admissible state space: A5, A6 (`subset_reachRule`), A7 and A8 all hold. -/
def reachStateSpace (E : Set Point) (hfin : E.Finite) (hE : ∀ p ∈ E, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    StateSpace where
  carrier := reachRule E
  measurable := (isClosed_reachRule hfin).measurableSet
  cone_subset := cone_subset_reachRule E
  slab := reachRule_slab E (fun p hp => (hE p hp).2)
  finite := by
    obtain ⟨R, hR⟩ := (hfin.image (fun p : Point => ‖p.1‖)).bddAbove
    exact reachRule_finite_volume R (fun p hp => ⟨hR (Set.mem_image_of_mem _ hp), (hE p hp).2⟩)

/-- Ordinal sign certificate: if every place of state `E₁` is within reach of A or of a place of
state `E₂`, then the gap of `E₁` is at most the gap of `E₂`. With `E₂` the state at `t′` and `E₁`
the state at `t`, the raw change is `≥ 0`, so L3 `≥ 0` for every admissible normalization. -/
theorem gap_le_of_dominated {E₁ E₂ : Set Point} (h₁ : E₁.Finite) (h₂ : E₂.Finite)
    (hE₁ : ∀ p ∈ E₁, 0 ≤ p.2 ∧ p.2 ≤ 1) (hE₂ : ∀ p ∈ E₂, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hdom : ∀ p ∈ E₁, ∃ p' ∈ insert apexPt E₂, Reach p p') :
    (reachStateSpace E₁ h₁ hE₁).residualVolume ≤ (reachStateSpace E₂ h₂ hE₂).residualVolume := by
  have hm : (volume (reachRule E₁)).toReal ≤ (volume (reachRule E₂)).toReal :=
    ENNReal.toReal_mono (reachStateSpace E₂ h₂ hE₂).finite
      (measure_mono (reachRule_mono_of_dominated hdom))
  show (volume (reachRule E₁)).toReal - π / 3 ≤ (volume (reachRule E₂)).toReal - π / 3
  linarith

/-- A state whose places all lie in the cone (on the surface, A13) has exactly the cone as its
reach-rule state space: zero gap. -/
theorem reachRule_of_all_in_cone {E : Set Point} (hE : ∀ p ∈ E, p ∈ cone) :
    reachRule E = cone := by
  apply Set.Subset.antisymm
  · rintro q ⟨h0, p, hp, h⟩
    rcases hp with rfl | hp
    · exact (mem_cone_iff_reach q).2 ⟨h0, h⟩
    · exact reach_mem_cone (hE p hp) h0 h
  · exact cone_subset_reachRule E

/-! ## What an expression reaches inside A's cone (L07-order-b) -/

/-- Half-departure ceiling: the highest point of A's cone within reach of `p` is at height at most
`h − d/2`, where `d = ‖x‖ − (1 − h)` is `p`'s departure. -/
theorem reach_ceiling {q p : Point} (hq : q ∈ cone) (h : Reach q p) :
    q.2 ≤ p.2 - (‖p.1‖ - (1 - p.2)) / 2 := by
  obtain ⟨-, -, hq1⟩ := hq
  unfold Reach at h
  have := norm_sub_norm_le p.1 q.1
  rw [norm_sub_rev] at h
  linarith

/-- A's neighbourhood is never reached: for any finite set of places on or beyond the surface and
not at the apex (A13), a top part of the cone, above some height `c < 1`, lies within reach of none
of them. -/
theorem apex_neighbourhood_unreached (E : Set Point) (hfin : E.Finite)
    (hout : ∀ p ∈ E, 1 - p.2 ≤ ‖p.1‖ ∧ p.2 ≤ 1 ∧ ¬ (p.2 = 1 ∧ ‖p.1‖ = 0)) :
    ∃ c < 1, ∀ q ∈ cone, c < q.2 → ∀ p ∈ E, ¬ Reach q p := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_lt_one, fun q _ _ p hp => by simp at hp⟩
  · obtain ⟨p₀, hp₀, hmax⟩ :=
      Set.exists_max_image E (fun p : Point => (1 + p.2 - ‖p.1‖) / 2) hfin hne
    refine ⟨(1 + p₀.2 - ‖p₀.1‖) / 2, ?_, ?_⟩
    · obtain ⟨-, h1, hne0⟩ := hout p₀ hp₀
      have hn := norm_nonneg p₀.1
      by_contra hc
      have hc' := not_lt.mp hc
      exact hne0 ⟨le_antisymm h1 (by linarith), le_antisymm (by linarith) hn⟩
    · intro q hq hc p hp hr
      have h1 := reach_ceiling hq hr
      have h2 : (1 + p.2 - ‖p.1‖) / 2 ≤ (1 + p₀.2 - ‖p₀.1‖) / 2 := hmax p hp
      linarith

#print axioms reach_ceiling
#print axioms apex_neighbourhood_unreached

#print axioms reach_trans
#print axioms mem_cone_iff_reach
#print axioms reaches_cone_iff
#print axioms reachRule_insert_shadowed
#print axioms reachStateSpace
#print axioms gap_le_of_dominated
#print axioms reachRule_of_all_in_cone
#print axioms level_antichain

end

end Obelisk.Deep.L07
