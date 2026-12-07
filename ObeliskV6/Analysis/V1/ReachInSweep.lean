import ObeliskV6.Analysis.V1.WeekFacts

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ReachInSweep.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The straight-down cone lies inside the slid cone (tracker #80, TC-025)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Its subject is two of the archived
drawings: the straight-down cone (`Reach`, `reachCl`, kept as a witness inside the proofs) and the
slid cone (the Minkowski sweep, `sweep`). W-040 ([the owner's words; kept in the source repository]) and W-031, which the text below cites
for the drawings in play and the tent as working default, are among the drawing rulings whose
sentences TC-032 moved to `theory/history/CURRENT-POSITION-superseded.md`. L3, V, the State Law and
the residual volume are not touched by TC-032 (W-087). The results in this file stand as mathematics
and as history, not as theory; this note changes no statement, definition or proof.

**Note 2026-11-11 (agent-written, seal, tracker #132).** TC-036 (W-091, the angle test from A out of
the theory) does not touch this module: nothing here uses the pairing measured from A or the dual
interior; `Reach`, `reachCl`, `drawn`, `unionRule` and `sweep` do not rest on it. This note changes
no statement, definition or proof.

tracker #80. Will's ruling W-040 (2026-10-27, [the owner's words; kept in the source repository]) keeps four drawings in play: the tent
(`shadowOf`), the own-distance drawing (`Sec`), the slid cone (the Minkowski sweep, `sweep`) and
the blade (the fin, not encoded in Lean). The straight-down cone (`Reach`, `reachFun`, `reachCl`,
`Interior.lean`, tagged ADDED (L07)) is not a candidate; it stays as a witness inside the proofs
(`reach_not_domResp`). This module proves the fact that W-040's account rests on: the straight-down
cone of a place is the last position of that place's slid cone, so wherever the straight-down
drawing draws, the slid-cone drawing draws too.

Contents:

1. `reach_mem_sweep`, `reach_eq_sweep_last`: for a place `p` in the slab, a point at or above the
   floor within reach of `p` is in `sweep p` at the end of the slide (`t = 1`), and the set of such
   points is exactly the `t = 1` slice of the sweep.
2. `reach_mem_cone`: a point at or above the floor within reach of a cone point is in the cone.
3. `drawn_reach_subset_sweep`, `volume_drawn_reach_le_sweep`: for any set of places in the slab,
   finite or not, the reach drawing `drawn reachCl X` is contained in the sweep drawing
   `unionRule sweep X`, so its volume is no larger.
4. `Cells.drawn_reach_subset_sweep_at`, `Cells.volume_drawn_reach_le_sweep_at`: the same for the cells
   present at any moment (no finiteness hypothesis is needed).
5. `sweep_not_subset_drawn_reach`: the containment is strict for the cell `(2·e₀, 1/2)`; the point
   `(e₀, 3/4)`, halfway along its slide, is in the sweep drawing and not in the reach drawing.

**Status.** Candidate-rule and witness facts with proof status only. No drawing rule is selected
(W-031: [the owner's words; kept in the source repository]).
No new encoding is added; every name used here is defined in `Interior.lean`, `CellRules.lean` or
`WeekFacts.lean`. Imports `Obelisk.WeekFacts` only; edits no other Lean file.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## 1. The straight-down cone is the last position of the slid cone -/

/-- A point at or above the floor within reach of a place `p` in the slab lies in `p`'s slid cone,
at the end of the slide (`t = 1`). -/
theorem reach_mem_sweep {p q : Point} (hp : p ∈ slab) (hq : 0 ≤ q.2) (h : Reach q p) :
    q ∈ sweep p := by
  have hqp : q.2 ≤ p.2 := by
    have := norm_nonneg (q.1 - p.1)
    unfold Reach at h
    linarith
  refine ⟨⟨hq, le_trans hqp hp.2⟩, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
  simp only [one_smul, one_mul]
  unfold Reach at h
  linarith

/-- For `p` at or below A's level, the points at or above the floor within reach of `p` are exactly
the slice of `p`'s slid cone at the end of the slide (`t = 1`). -/
theorem reach_eq_sweep_last {p : Point} (hp1 : p.2 ≤ 1) :
    {q : Point | 0 ≤ q.2 ∧ Reach q p} =
      {q : Point | q ∈ slab ∧ ‖q.1 - (1 : ℝ) • p.1‖ ≤ 1 - 1 * (1 - p.2) - q.2} := by
  ext q
  simp only [Set.mem_ofPred_eq, one_smul, one_mul]
  constructor
  · rintro ⟨hq, h⟩
    have hqp : q.2 ≤ p.2 := by
      have := norm_nonneg (q.1 - p.1)
      unfold Reach at h
      linarith
    refine ⟨⟨hq, le_trans hqp hp1⟩, ?_⟩
    unfold Reach at h
    linarith
  · rintro ⟨hq, h⟩
    refine ⟨hq.1, ?_⟩
    unfold Reach
    linarith

/-! ## 2. Reach images of cone points stay in the cone -/

/-- A point at or above the floor within reach of a cone point lies in the cone. -/
theorem reach_mem_cone {p q : Point} (hp : p ∈ cone) (hq : 0 ≤ q.2) (h : Reach q p) :
    q ∈ cone := by
  obtain ⟨_, hp1, hpn⟩ := hp
  unfold Reach at h
  have hqp : q.2 ≤ p.2 := by
    have := norm_nonneg (q.1 - p.1)
    linarith
  refine ⟨hq, le_trans hqp hp1, ?_⟩
  have htri : ‖q.1‖ ≤ ‖q.1 - p.1‖ + ‖p.1‖ := by
    have := norm_add_le (q.1 - p.1) p.1
    rwa [sub_add_cancel] at this
  linarith

/-! ## 3. The reach drawing is contained in the sweep drawing -/

/-- For any set of places in the slab, the reach drawing is contained in the sweep drawing. -/
theorem drawn_reach_subset_sweep {X : Set Point} (hX : X ⊆ slab) :
    drawn reachCl X ⊆ unionRule sweep X := by
  intro q hq
  change q ∈ reachFun (X ∪ cone) at hq
  rcases hq with (hqX | hqc) | ⟨hq0, p, hp, hqp⟩
  · exact mem_unionRule.2 (Or.inr ⟨q, hqX, mem_sweep_self (hX hqX)⟩)
  · exact mem_unionRule.2 (Or.inl hqc)
  · rcases hp with hpX | hpc
    · exact mem_unionRule.2 (Or.inr ⟨p, hpX, reach_mem_sweep (hX hpX) hq0 hqp⟩)
    · exact mem_unionRule.2 (Or.inl (reach_mem_cone hpc hq0 hqp))

/-- The reach drawing's volume is at most the sweep drawing's. -/
theorem volume_drawn_reach_le_sweep {X : Set Point} (hX : X ⊆ slab) :
    volume (drawn reachCl X) ≤ volume (unionRule sweep X) :=
  measure_mono (drawn_reach_subset_sweep hX)

/-! ## 4. On cells -/

namespace Cells

variable {Label M : Type*} (C : Cells Label M)

/-- For the cells present at any moment, the reach drawing is contained in the sweep drawing. -/
theorem drawn_reach_subset_sweep_at (s : M) :
    drawn reachCl (C.placesAt s) ⊆ unionRule sweep (C.placesAt s) :=
  Interior.drawn_reach_subset_sweep (C.placesAt_subset_slab s)

/-- For the cells present at any moment, the reach drawing's volume is at most the sweep
drawing's. -/
theorem volume_drawn_reach_le_sweep_at (s : M) :
    volume (drawn reachCl (C.placesAt s)) ≤ volume (unionRule sweep (C.placesAt s)) :=
  Interior.volume_drawn_reach_le_sweep (C.placesAt_subset_slab s)

end Cells

/-! ## 5. The containment is strict for one cell -/

/-- The sweep drawing of the single cell `(2·e₀, 1/2)` holds a point, `(e₀, 3/4)`, halfway along
its slide, that the reach drawing of the same cell does not hold. -/
theorem sweep_not_subset_drawn_reach :
    ¬ unionRule sweep {((2 : ℝ) • dirVec 0, (1 / 2 : ℝ))} ⊆
      drawn reachCl {((2 : ℝ) • dirVec 0, (1 / 2 : ℝ))} := by
  have hu : ‖dirVec 0‖ = 1 := norm_dirVec 0
  intro hsub
  have hmem : ((dirVec 0, (3 / 4 : ℝ)) : Point) ∈
      unionRule sweep {((2 : ℝ) • dirVec 0, (1 / 2 : ℝ))} := by
    refine mem_unionRule.2 (Or.inr ⟨_, Set.mem_singleton _, ?_⟩)
    refine ⟨⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have : (dirVec 0 : EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • (2 : ℝ) • dirVec 0 = 0 := by
      rw [smul_smul]; norm_num
    simp only [this, norm_zero]
    norm_num
  have h := hsub hmem
  change ((dirVec 0, (3 / 4 : ℝ)) : Point) ∈
    reachFun ({((2 : ℝ) • dirVec 0, (1 / 2 : ℝ))} ∪ cone) at h
  rcases h with (h | h) | ⟨-, p, hp, hqp⟩
  · have := congrArg Prod.snd (Set.mem_singleton_iff.1 h)
    norm_num at this
  · obtain ⟨-, -, hn⟩ := h
    simp only [hu] at hn
    norm_num at hn
  · rcases hp with hp | hp
    · rw [Set.mem_singleton_iff.1 hp] at hqp
      unfold Reach at hqp
      have := norm_nonneg ((dirVec 0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • dirVec 0)
      simp only at hqp
      linarith
    · have hc := reach_mem_cone hp (by norm_num) hqp
      obtain ⟨-, -, hn⟩ := hc
      simp only [hu] at hn
      norm_num at hn

end

end ObeliskV1.Interior
