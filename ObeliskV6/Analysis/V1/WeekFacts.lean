import ObeliskV6.Analysis.V1.CellRules

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WeekFacts.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# This week's candidate-rule facts (research packets #17, #18, #19, as corrected by review)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Every candidate-rule fact here is
about the archived drawings: the tent (`shadowOf`), the sector (`Sec`) and the Minkowski sweep
(`sweep`), their star-convexity, union rules and drawn operators, the sweep's straight-down
heredity, and §7's never-raises equivalence for union rules. `lpair`, `reflectA`, `reflectPt` and
the star-convexity of the cone itself are not drawings. L3, V, the State Law and the residual volume
are not touched by TC-032 (W-087). The results in this file stand as mathematics and as history, not
as theory; this note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the sector facts (`apex_mem_Sec`, `starConvex_Sec`,
`starConvex_unionRule_Sec`, `starConvex_drawn_sectorCl`, `Sec_isGreatest`, `ball_not_subset_Sec`,
`shadowOf_not_subset_Sec`, `shadowOf_subset_Sec_iff`, `not_convex_cone_union_Sec`) and §5's
comparison of the two pairings (`lpair_eq_pair_reflectA`, `fromA_reflectPt`, `exprInteriorL`,
`exprInteriorL_eq_preimage`, `carvedL_eq_image`, `irvL`, `irvL_eq_irv`, `iotaL_eq_iotaE`). *Do not
rest on it:* `vcone`, the sweep and its facts (`sweep`, `sweep_eq`, `convex_sweep`,
`starConvex_sweep`, `sweep_hereditary`, `sweep_straightDown`), star-convexity of the cone, the tent
and their union rules, `lpair` itself (its definition does not use the pairing), `reflectA`,
`reflectPt` and their facts, and §6's `NeverRaises`, `ContainsTargets`, `NeighbourSeparates`,
`straightDown_iff_vertical`, `sweep_neverRaises_down`.

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`distA`) are kept as quantities only: no meaning and no
constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Short statements, beside the candidate drawing rules of `CellRules.lean`, for facts the research
packets of 2026-10-22/23 proved in prose:
`records/runs/20261022-shadow-vs-minkowski/PACKET.md` (#17),
`records/runs/20261023-members-or-rules/PACKET.md` (#18) and
`records/runs/20261023-measurement-from-a/PACKET.md` (#19), with the wording narrowed by
`records/runs/20261023-research-packet-review/review.md`. The plan item is §3 of
`records/runs/20261023-carry-forward-plan/PLAN.md`.

**Status.** Every statement here is a *candidate-rule fact*: a fact about one or more of the
candidate drawings (tent = `shadowOf`, sector = `Sec`, Minkowski sweep = `sweep`), not a
selection among them. The drawing rule is **not selected** (tent is a testing default only). The
ADDED names `sweep`, `vcone`, `lpair`, `reflectA`, `reflectPt`, `exprInteriorL`, `irvL` are
encoding choices with proof status only; a passing build adopts none of them. The dynamics of
packet #20 is deliberately not formalized here.

Contents:

1. (#19 T1) Star-shaped about A: `starConvex_shadowOf`, `starConvex_Sec`, `starConvex_sweep`, and
   for the union with the cone `starConvex_unionRule` and its three instances, and the drawn operators
   `starConvex_drawn_shadowCl`, `starConvex_drawn_sectorCl`. The reach
   formulation is given at the set level (`mem_ray_of_starConvex`: along each ray from A a
   star-shaped region is an initial segment; recovery from the reach is not stated); the
   polar-coordinate volume formula is not stated (no polar machinery in the development).
2. (#17 F1, F4 ⇐) The sweep's straight-down heredity: `mem_sweep_below`, `sweep_hereditary`,
   `unionRule_insert_subset`, `straightDown_of_vertical`, `sweep_straightDown`,
   `volume_sweep_straightDown`. Only the ⇐ half of F4 is stated in this item; the converse,
   proved in prose by #31 T3, is item 7.
3. (#18 T2(c)) `Sec_isGreatest`: the sector is the largest region within the slab, within the
   cell's fan of directions and within the cell's own distance from A; `ball_not_subset_Sec`
   shows the fan condition cannot be dropped (review F1 on #18).
4. (#18 T3, near half) `shadowOf_not_subset_Sec`, `shadowOf_subset_Sec_iff`,
   `not_convex_cone_union_Sec`.
5. (#19 T3) `lpair_eq_pair_reflectA`, `exprInteriorL_eq_preimage`, `carvedL_eq_image`,
   `irvL_eq_irv`, `iotaL_eq_iotaE`.
6. (#17 F2) Recorded in a comment only in this module: the one-cell closed form for an elevated
   cell is not in Lean (`CellRules.lean` §5 lists it as not proved). The derivative step on the
   formula is proved in `NeverRaisesInstances.lean` §8 (`tentForm_deriv`, tracker #42).
7. (#31 T3, tracker #33) The volume form of a "never" property equals its set form, for any union
   rule hereditary relative to the cone, with the separation step of T3's argument (which T3
   derives from its facts 1–3 for each drawing) taken as an explicit hypothesis,
   `NeighbourSeparates`; Lean checks the volume comparison that follows from it:
   `containsTargets_of_neverRaises` (⇒), `neverRaises_of_containsTargets` (⇐),
   `neverRaises_iff_containsTargets`; for straight-down targets `straightDown_iff_vertical` (the
   converse of #17 F4, abstract); `sweep_neverRaises_down`. `NeighbourSeparates` is not proved in
   this module; `NeverRaisesInstances.lean` (tracker #42) proves it for the tent, the sector and
   the sweep for every move whose targets stay in the slab, and instantiates these statements.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1
open scoped Pointwise

noncomputable section

/-! ## 0. The Minkowski sweep -/

/-- ADDED: the vector cone at A, the directions within 45° of straight down (as displacement
vectors of `Point`: horizontal part no longer than the drop). -/
def vcone : Set Point := {v | ‖v.1‖ ≤ -v.2}

/-- ADDED (candidate drawing, the envelope evidence §4.4; #17, #18 notation `W_M`): the
**Minkowski sweep** of a place: the segment from A to `p`, plus the vector cone at A, cut to the
slab, `([A, p] + C) ∩ slab` (`sweep_eq`). Written with the point `towardA t p` of the segment. -/
def sweep (p : Point) : Set Point :=
  {q | q ∈ slab ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖q.1 - t • p.1‖ ≤ 1 - t * (1 - p.2) - q.2}

lemma towardA_eq_lineMap (t : ℝ) (p : Point) :
    towardA t p = AffineMap.lineMap apexPt p t := by
  rw [towardA_eq_homothety, AffineMap.homothety_eq_lineMap]

/-- The sweep is `([A, p] + C) ∩ slab`, as the packets define it. -/
theorem sweep_eq (p : Point) : sweep p = (segment ℝ apexPt p + vcone) ∩ slab := by
  ext q
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨hq, t, ht, hn⟩
    refine ⟨Set.mem_add.2 ⟨towardA t p, ⟨t, ht, (towardA_eq_lineMap t p).symm⟩,
      q - towardA t p, ?_, by abel⟩, hq⟩
    show ‖(q - towardA t p).1‖ ≤ -(q - towardA t p).2
    change ‖q.1 - t • p.1‖ ≤ -(q.2 - (1 - t * (1 - p.2)))
    linarith
  · rintro ⟨hq, hs⟩
    obtain ⟨a, ⟨t, ht, rfl⟩, c, hc, rfl⟩ := Set.mem_add.1 hq
    refine ⟨hs, t, ht, ?_⟩
    rw [← towardA_eq_lineMap]
    change ‖(t • p.1 + c.1) - t • p.1‖ ≤ 1 - t * (1 - p.2) - ((1 - t * (1 - p.2)) + c.2)
    have : ‖c.1‖ ≤ -c.2 := hc
    rw [add_sub_cancel_left]
    linarith

theorem convex_vcone : Convex ℝ vcone := by
  intro x hx y hy a b ha hb _
  change ‖x.1‖ ≤ -x.2 at hx
  change ‖y.1‖ ≤ -y.2 at hy
  show ‖a • x.1 + b • y.1‖ ≤ -(a * x.2 + b * y.2)
  calc ‖a • x.1 + b • y.1‖ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
    _ = a * ‖x.1‖ + b * ‖y.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (-x.2) + b * (-y.2) := by gcongr
    _ = -(a * x.2 + b * y.2) := by ring

theorem convex_sweep (p : Point) : Convex ℝ (sweep p) := by
  rw [sweep_eq]
  exact ((convex_segment _ _).add convex_vcone).inter convex_slab

lemma apex_mem_slab : apexPt ∈ slab := by
  refine ⟨?_, ?_⟩ <;> simp [apexPt]

theorem apex_mem_sweep (p : Point) : apexPt ∈ sweep p := by
  refine ⟨apex_mem_slab, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
  simp [apexPt]

theorem mem_sweep_self {p : Point} (hp : p ∈ slab) : p ∈ sweep p := by
  refine ⟨hp, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
  simp

/-! ## 1. Star-shaped about A (#19 T1) -/

lemma distA_apex : distA apexPt = 0 := by simp [distA, apexPt]

theorem apex_mem_shadowOf (p : Point) : apexPt ∈ shadowOf p :=
  subset_convexHull ℝ _ (Or.inr apex_mem_cone)

theorem apex_mem_Sec (p : Point) : apexPt ∈ Sec p :=
  ⟨apex_mem_slab, cone_subset_Cdir {p} apex_mem_cone, by
    rw [distA_apex]; exact Real.sqrt_nonneg _⟩

theorem starConvex_cone : StarConvex ℝ apexPt cone := convex_cone.starConvex apex_mem_cone

/-- Candidate-rule fact (#19 T1, tent): every point of a cell's tent sees A along a straight
segment inside the tent. -/
theorem starConvex_shadowOf (p : Point) : StarConvex ℝ apexPt (shadowOf p) :=
  (convex_convexHull ℝ _).starConvex (apex_mem_shadowOf p)

/-- Candidate-rule fact (#19 T1, sector): the sector is star-shaped about A. -/
theorem starConvex_Sec (p : Point) : StarConvex ℝ apexPt (Sec p) :=
  (convex_Sec p).starConvex (apex_mem_Sec p)

/-- Candidate-rule fact (#19 T1, sweep): the Minkowski sweep is star-shaped about A. -/
theorem starConvex_sweep (p : Point) : StarConvex ℝ apexPt (sweep p) :=
  (convex_sweep p).starConvex (apex_mem_sweep p)

/-- Candidate-rule fact (#19 T1): a union rule whose per-cell regions are star-shaped about A
draws a region star-shaped about A (the cone is). -/
theorem starConvex_unionRule {W : Point → Set Point} {X : Set Point}
    (h : ∀ p ∈ X, StarConvex ℝ apexPt (W p)) : StarConvex ℝ apexPt (unionRule W X) :=
  starConvex_cone.union (starConvex_iUnion fun p => starConvex_iUnion fun hp => h p hp)

/-- Candidate-rule fact (#19 T1): the tent's drawn region, for any configuration, is star-shaped
about A. -/
theorem starConvex_unionRule_shadowOf (X : Set Point) :
    StarConvex ℝ apexPt (unionRule shadowOf X) :=
  starConvex_unionRule fun p _ => starConvex_shadowOf p

/-- Candidate-rule fact (#19 T1): the sector's drawn region for cells in the slab is star-shaped
about A (`drawn_sector_eq` identifies it with `cone ∪ ⋃ Sec p`). -/
theorem starConvex_unionRule_Sec (X : Set Point) :
    StarConvex ℝ apexPt (unionRule Sec X) :=
  starConvex_unionRule fun p _ => starConvex_Sec p

/-- Candidate-rule fact (#19 T1): the sweep's drawn region is star-shaped about A. -/
theorem starConvex_unionRule_sweep (X : Set Point) :
    StarConvex ℝ apexPt (unionRule sweep X) :=
  starConvex_unionRule fun p _ => starConvex_sweep p

/-- Candidate-rule fact (#19 T1): the tent rule's drawn region (the operator `shadowCl`) is
star-shaped about A, for any configuration. -/
theorem starConvex_drawn_shadowCl (X : Set Point) : StarConvex ℝ apexPt (drawn shadowCl X) := by
  rw [drawn_shadow_eq_unionRule]
  exact starConvex_unionRule_shadowOf X

/-- Candidate-rule fact (#19 T1): the sector rule's drawn region (the operator `sectorCl`) is
star-shaped about A, for cells in the slab. -/
theorem starConvex_drawn_sectorCl {X : Set Point} (hX : X ⊆ slab) :
    StarConvex ℝ apexPt (drawn sectorCl X) := by
  rw [drawn_sector_eq hX]
  exact starConvex_unionRule_Sec X

/-- Candidate-rule fact (#19 T1, the reach formulation at the set level): along each ray from A,
a region star-shaped about A is an initial segment. (Not stated in Lean: that S is recovered from
its reach, which needs S closed along the ray, and that a union's reach is the largest reach.) -/
theorem mem_ray_of_starConvex {S : Set Point} (hS : StarConvex ℝ apexPt S) {u : Point}
    {ρ ρ' : ℝ} (hρ : apexPt + ρ • u ∈ S) (h0 : 0 ≤ ρ') (h1 : ρ' ≤ ρ) :
    apexPt + ρ' • u ∈ S := by
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using hS.mem (Set.nonempty_of_mem hρ)
  have hρ0 : 0 < ρ := h.trans_le h1
  have hm := hS hρ (sub_nonneg.2 (div_le_one_of_le₀ h1 hρ0.le))
    (div_nonneg h0 hρ0.le) (by ring : (1 - ρ' / ρ) + ρ' / ρ = 1)
  convert hm using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hρ0.ne', ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul]

/-! ## 2. The sweep's straight-down heredity (#17 F1, F4 ⇐) -/

/-- Candidate-rule fact (#17 F1): the point straight below a cell, still in the slab, lies in the
cell's sweep. -/
theorem mem_sweep_below {p : Point} (hp : p ∈ slab) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ p.2) :
    ((p.1, h) : Point) ∈ sweep p := by
  refine ⟨⟨h0, hh.trans hp.2⟩, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
  show ‖p.1 - (1 : ℝ) • p.1‖ ≤ 1 - 1 * (1 - p.2) - h
  rw [one_smul, sub_self, norm_zero]
  linarith

/-- Candidate-rule fact (#17 F1, the envelope evidence §4.4): **the sweep is hereditary**. -/
theorem sweep_hereditary {p q : Point} (hq : q ∈ sweep p) : sweep q ⊆ sweep p := by
  obtain ⟨-, t, ⟨ht0, ht1⟩, hqt⟩ := hq
  rintro x ⟨hx, s, ⟨hs0, hs1⟩, hxs⟩
  refine ⟨hx, s * t, ⟨mul_nonneg hs0 ht0, (mul_le_mul hs1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)⟩, ?_⟩
  have e : x.1 - (s * t) • p.1 = (x.1 - s • q.1) + s • (q.1 - t • p.1) := by
    rw [smul_sub, smul_smul]; abel
  calc ‖x.1 - (s * t) • p.1‖ ≤ ‖x.1 - s • q.1‖ + ‖s • (q.1 - t • p.1)‖ := by
        rw [e]; exact norm_add_le _ _
    _ = ‖x.1 - s • q.1‖ + s * ‖q.1 - t • p.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs0]
    _ ≤ (1 - s * (1 - q.2) - x.2) + s * (1 - t * (1 - p.2) - q.2) := by
        gcongr
    _ = 1 - s * t * (1 - p.2) - x.2 := by ring

/-- The sweep of a place in the cone stays in the cone. -/
theorem sweep_cone {q : Point} (hq : q ∈ cone) : sweep q ⊆ cone := by
  rintro x ⟨hx, t, ⟨ht0, ht1⟩, hxt⟩
  refine ⟨hx.1, hx.2, ?_⟩
  have h1 : ‖x.1‖ ≤ ‖x.1 - t • q.1‖ + t * ‖q.1‖ := by
    calc ‖x.1‖ = ‖(x.1 - t • q.1) + t • q.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖x.1 - t • q.1‖ + ‖t • q.1‖ := norm_add_le _ _
      _ = ‖x.1 - t • q.1‖ + t * ‖q.1‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
  have h2 : t * ‖q.1‖ ≤ t * (1 - q.2) := mul_le_mul_of_nonneg_left hq.2.2 ht0
  linarith

/-- For a union rule whose regions are hereditary relative to the cone, putting a cell `p'` that
lies in `cone ∪ W p` in place of `p` never enlarges the drawn region, whatever the other cells. -/
theorem unionRule_insert_subset {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone) {p p' : Point}
    (h : p' ∈ cone ∪ W p) (Y : Set Point) :
    unionRule W (insert p' Y) ⊆ unionRule W (insert p Y) := by
  intro x hx
  rcases mem_unionRule.1 hx with hx | ⟨o, ho, hxo⟩
  · exact mem_unionRule.2 (Or.inl hx)
  rcases ho with rfl | ho
  · rcases h with h | h
    · exact mem_unionRule.2 (Or.inl (hc _ h hxo))
    · rcases hW p o h hxo with hx' | hx'
      · exact mem_unionRule.2 (Or.inl hx')
      · exact mem_unionRule.2 (Or.inr ⟨p, Set.mem_insert p Y, hx'⟩)
  · exact mem_unionRule.2 (Or.inr ⟨o, Set.mem_insert_of_mem p ho, hxo⟩)

/-- Candidate-rule fact (#17 F4, the ⇐ half only, as corrected by review F1/F2 on #17): for a
union rule whose regions are hereditary relative to the cone, **if** the vertical segment below
each cell (down to the floor) lies in the cell's region together with the cone, **then** lowering
a cell straight down never enlarges the drawn region, whatever the other cells. The converse,
proved in prose by #31 T3, is stated in §7 under an explicit separation hypothesis
(`straightDown_iff_vertical`). -/
theorem straightDown_of_vertical {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    (hvert : ∀ p ∈ slab, ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ W p)
    {p : Point} (hp : p ∈ slab) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ p.2) (Y : Set Point) :
    unionRule W (insert ((p.1, h) : Point) Y) ⊆ unionRule W (insert p Y) :=
  unionRule_insert_subset hW hc (hvert p hp h h0 hh) Y

/-- Candidate-rule fact (#17 F1): **under the sweep, lowering a cell straight down (staying in the
slab) never enlarges the drawn region**, for any other cells `Y`. Read backwards: raising a cell
straight up never shrinks it. -/
theorem sweep_straightDown {p : Point} (hp : p ∈ slab) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ p.2)
    (Y : Set Point) :
    unionRule sweep (insert ((p.1, h) : Point) Y) ⊆ unionRule sweep (insert p Y) :=
  straightDown_of_vertical (fun _ _ hq => (sweep_hereditary hq).trans Set.subset_union_right)
    (fun _ hq => sweep_cone hq) (fun _ hp' _ h0' hh' => Or.inr (mem_sweep_below hp' h0' hh'))
    hp h0 hh Y

/-- Candidate-rule fact (#17 F1): under the sweep the drawn volume (hence the gap, the drawn
volume less the cone's) cannot rise when a cell is lowered straight down. -/
theorem volume_sweep_straightDown {p : Point} (hp : p ∈ slab) {h : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ p.2) (Y : Set Point) :
    volume (unionRule sweep (insert ((p.1, h) : Point) Y)) ≤
      volume (unionRule sweep (insert p Y)) :=
  measure_mono (sweep_straightDown hp h0 hh Y)

/-! ## 3. The sector is the largest region within the fan and the cell's distance (#18 T2(c)) -/

/-- Candidate-rule fact (#18 T2(c), with review F1 on #18): **the sector is the largest region
that lies in the slab, within the cell's fan of directions from A, and no farther from A than the
cell.** Both conditions are used: `ball_not_subset_Sec` shows the distance condition alone does
not give the sector. -/
theorem Sec_isGreatest (p : Point) :
    IsGreatest {W : Set Point | W ⊆ slab ∧ W ⊆ Cdir {p} ∧ ∀ q ∈ W, distA q ≤ distA p} (Sec p) :=
  ⟨⟨fun _ hq => hq.1, fun _ hq => hq.2.1, fun _ hq => hq.2.2⟩,
    fun _ hW _ hq => ⟨hW.1 hq, hW.2.1 hq, hW.2.2 _ hq⟩⟩

/-- The fan condition is needed (review F1 on #18): for the cell `(2, 0, 0)`, the slab points no
farther from A than the cell include `(−2, 0, 0)`, which is not in its sector. -/
theorem ball_not_subset_Sec :
    ∃ p ∈ slab, ¬ {q : Point | q ∈ slab ∧ distA q ≤ distA p} ⊆ Sec p := by
  refine ⟨((2 : ℝ) • e0, 0), ⟨le_refl 0, zero_le_one⟩, fun hsub => ?_⟩
  have hq : ((-(2 : ℝ)) • e0, (0 : ℝ)) ∈ {q : Point | q ∈ slab ∧ distA q ≤ distA ((2 : ℝ) • e0, 0)} := by
    refine ⟨⟨le_refl 0, zero_le_one⟩, le_of_eq ?_⟩
    simp [distA, norm_smul]
  have hC := (hsub hq).2.1 ((e0, 0) : Point) (by
    rintro x (hx | hx)
    · change 0 ≤ inner ℝ e0 x.1 + (1 - 0) * (1 - x.2)
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm e0 x.1)
      rw [norm_e0, one_mul] at h1
      linarith [hx.2.2]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change 0 ≤ inner ℝ e0 ((2 : ℝ) • e0) + (1 - 0) * (1 - 0)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]
      norm_num)
  change 0 ≤ inner ℝ e0 ((-(2 : ℝ)) • e0) + (1 - 0) * (1 - 0) at hC
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0] at hC
  norm_num at hC

/-! ## 4. Cells nearer A than the rim (#18 T3, the near half) -/

lemma rim_mem_cone : ((e0, 0) : Point) ∈ cone := by
  refine ⟨le_refl 0, zero_le_one, ?_⟩
  show ‖e0‖ ≤ 1 - 0
  rw [norm_e0]; norm_num

/-- Candidate-rule fact (#18 T3): a cell nearer A than `√2` (the rim's distance) does not have its
tent inside its sector: the rim lies in the tent and beyond the cell's distance. -/
theorem shadowOf_not_subset_Sec {p : Point} (hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 < 2) :
    ¬ shadowOf p ⊆ Sec p := by
  intro h
  have hb := (h (subset_convexHull ℝ _ (Or.inr rim_mem_cone))).2.2
  rw [distA_le_distA_iff] at hb
  change ‖e0‖ ^ 2 + (1 - 0) ^ 2 ≤ _ at hb
  rw [norm_e0] at hb
  linarith

/-- Candidate-rule fact (#18 T3, both halves for the tent): for a cell in the slab, the tent lies
in the sector exactly when the cell is at least `√2` from A. The far half is the existing
`shadowOf_subset_Sec`. -/
theorem shadowOf_subset_Sec_iff {p : Point} (hp : p ∈ slab) :
    shadowOf p ⊆ Sec p ↔ 2 ≤ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 :=
  ⟨fun h => not_lt.1 fun hlt => shadowOf_not_subset_Sec hlt h, shadowOf_subset_Sec hp⟩

/-- Candidate-rule fact (#18 T3): **for a cell (in the slab, outside the cone) nearer A than
`√2`, the cone together with the cell's sector is not convex**: points on the segment from the
cell to the rim point at its azimuth, near the rim, lie in neither. -/
theorem not_convex_cone_union_Sec {p : Point} (hp : p ∈ slab) (hpc : p ∉ cone)
    (hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 < 2) : ¬ Convex ℝ (cone ∪ Sec p) := by
  intro hconv
  set r := ‖p.1‖ with hr
  set h := p.2 with hh
  set D := ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 with hD
  have hout : 1 - h < r := by
    by_contra hle
    exact hpc ⟨hp.1, hp.2, not_lt.1 hle⟩
  have h0 : 0 ≤ h := hp.1
  have h1 : h ≤ 1 := hp.2
  have hr0 : 0 < r := by linarith
  set u : Plane := r⁻¹ • p.1 with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0.ne']
  have hb : ((u, 0) : Point) ∈ cone := ⟨le_refl 0, zero_le_one, by rw [hun]; norm_num⟩
  set ε : ℝ := (2 - D) / (4 * (2 + h + r)) with hε
  have hden : 0 < 4 * (2 + h + r) := by linarith
  have hε0 : 0 < ε := div_pos (by linarith) hden
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one hden]
    have : 0 ≤ D := by positivity
    linarith
  have hεD : 2 * ε * (2 + h + r) = (2 - D) / 2 := by
    rw [hε]; field_simp; ring
  have hx := hconv (Or.inl hb) (Or.inr (mem_Sec_self hp)) (sub_nonneg.2 hε1) hε0.le
    (sub_add_cancel 1 ε)
  set x : Point := (1 - ε) • ((u, 0) : Point) + ε • p with hxdef
  have ex1 : x.1 = ((1 - ε) * r⁻¹ + ε) • p.1 := by
    rw [hxdef]
    show (1 - ε) • u + ε • p.1 = _
    rw [hu, smul_smul, ← add_smul]
  have ex2 : x.2 = ε * h := by
    rw [hxdef]
    show (1 - ε) * 0 + ε * p.2 = _
    ring
  have hcoef : 0 ≤ (1 - ε) * r⁻¹ + ε :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hε1) (inv_nonneg.2 hr0.le)) hε0.le
  have hnx : ‖x.1‖ = (1 - ε) + ε * r := by
    rw [ex1, norm_smul, Real.norm_of_nonneg hcoef, ← hr, add_mul, mul_assoc,
      inv_mul_cancel₀ hr0.ne', mul_one]
  rcases hx with hx | hx
  · have := hx.2.2
    rw [hnx, ex2] at this
    nlinarith
  · have := distA_le_distA_iff.1 hx.2.2
    rw [hnx, ex2] at this
    have s1 : 1 + 2 * (ε * (r - 1)) ≤ ((1 - ε) + ε * r) ^ 2 := by
      nlinarith [sq_nonneg (ε * (r - 1))]
    have s2 : 1 - 2 * (ε * h) ≤ (1 - ε * h) ^ 2 := by nlinarith [sq_nonneg (ε * h)]
    have s3 : -(2 * ε * (2 + h + r)) ≤ 2 * (ε * (r - 1)) - 2 * (ε * h) := by
      nlinarith
    have : D < 1 + D / 2 + D / 2 := by linarith
    nlinarith

/-! ## 5. The two pairings differ by a reflection through the axis (#19 T3) -/

/-- ADDED (candidate reading, #19 T2/T3): the Lorentzian pairing of the 2+1 spacetime whose
future light cone is Obelisk's cone, `η(c, p) = t_c t_p − x_c · x_p` (depth `t`, horizontal
`x`). Not adopted; the adopted interior result uses `pair`.
The interior result and `pair` are no longer theory either (W-091, 2026-11-10). -/
def lpair (y q : Plane × ℝ) : ℝ := y.2 * q.2 - inner ℝ y.1 q.1

/-- ADDED: reflection through the axis on the flipped space (azimuthal antipode). -/
def reflectA (y : Plane × ℝ) : Plane × ℝ := (-y.1, y.2)

/-- ADDED: reflection of a place through the axis. -/
def reflectPt (p : Point) : Point := (-p.1, p.2)

/-- Candidate-rule fact (#19 T3): **the Lorentzian pairing is the adopted pairing with one
argument reflected through the axis.**
"Adopted" is as of before 2026-11-10; the pairing is no longer theory (W-091). -/
theorem lpair_eq_pair_reflectA (y q : Plane × ℝ) : lpair y q = pair (reflectA y) q := by
  unfold lpair pair reflectA
  rw [inner_neg_left]
  ring

lemma fromA_reflectPt (p : Point) : fromA (reflectPt p) = reflectA (fromA p) := rfl

lemma reflectPt_reflectPt (p : Point) : reflectPt (reflectPt p) = p := by
  simp [reflectPt]

lemma reflectPt_mem_cone_iff {p : Point} : reflectPt p ∈ cone ↔ p ∈ cone := by
  simp [reflectPt, cone, norm_neg]

/-- ADDED: the accounted interior under the Lorentzian pairing (the same definition as
`exprInterior` with `lpair` for `pair`).
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def exprInteriorL (P : Set Point) : Set Point :=
  {q | q ∈ cone ∧ ∀ p ∈ P, 0 ≤ lpair (fromA q) (fromA p)}

/-- Candidate-rule fact (#19 T3): the Lorentzian interior is the reflection of the adopted one.
"Adopted" is as of before 2026-11-10; no longer theory (W-091). -/
theorem exprInteriorL_eq_preimage (P : Set Point) :
    exprInteriorL P = reflectPt ⁻¹' exprInterior P := by
  ext q
  simp only [exprInteriorL, exprInterior, Set.mem_preimage, Set.mem_ofPred_eq,
    reflectPt_mem_cone_iff, lpair_eq_pair_reflectA, fromA_reflectPt]

/-- Candidate-rule fact (#19 T3): **for every configuration, the part of the cone carved under the
Lorentzian pairing is the mirror image, through the axis, of the part carved under the adopted
pairing.** "Adopted" is as of before 2026-11-10; no longer theory (W-091). -/
theorem carvedL_eq_image (P : Set Point) :
    cone \ exprInteriorL P = reflectPt '' (cone \ exprInterior P) := by
  rw [Set.image_eq_preimage_of_inverse reflectPt_reflectPt reflectPt_reflectPt,
    exprInteriorL_eq_preimage, Set.preimage_sdiff]
  congr 1
  ext q
  exact reflectPt_mem_cone_iff.symm

/-- ADDED: the interior residual volume under the Lorentzian pairing. -/
def irvL (P : Set Point) : ℝ := (volume (cone \ exprInteriorL P)).toReal

/-- `reflectPt` as a linear map. -/
def reflectLin : Point →ₗ[ℝ] Point := LinearMap.prodMap (-LinearMap.id) LinearMap.id

lemma reflectLin_apply (p : Point) : reflectLin p = reflectPt p := rfl

lemma det_reflectLin : LinearMap.det reflectLin = 1 := by
  rw [reflectLin, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ LinearMap.id,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

lemma volume_preimage_reflectPt (S : Set Point) : volume (reflectPt ⁻¹' S) = volume S := by
  have h := Measure.addHaar_preimage_linearMap (volume : Measure Point)
    (f := reflectLin) (by rw [det_reflectLin]; norm_num) S
  rw [det_reflectLin] at h
  have e : (reflectLin : Point → Point) = reflectPt := funext reflectLin_apply
  rw [e] at h
  simpa using h

/-- Candidate-rule fact (#19 T3, corollary): **the residual interior volume is the same under
both pairings for every configuration** (the accounted share: `iotaL_eq_iotaE`).
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irvL_eq_irv (P : Set Point) : irvL P = irv P := by
  unfold irvL irv
  rw [exprInteriorL_eq_preimage]
  have : cone \ reflectPt ⁻¹' exprInterior P = reflectPt ⁻¹' (cone \ exprInterior P) := by
    rw [Set.preimage_sdiff]
    congr 1
    ext q
    exact reflectPt_mem_cone_iff.symm
  rw [this, volume_preimage_reflectPt]

/-- Candidate-rule fact (#19 T3, corollary): **the accounted share ι is the same under both
pairings for every configuration** (`iotaE` with the Lorentzian residual).
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem iotaL_eq_iotaE (P : Set Point) : irvL P / (π / 3) = iotaE P := by
  rw [irvL_eq_irv]; rfl

/-! ## 6. The tent's one-cell derivative in depth (#17 F2): a comment in this module

-- proved in prose (#17 F2), not stated in this module: for one elevated cell at horizontal distance `r` and depth
-- `t < r` below A, the tent's gap is `t · E(r / t) / 3` with `E(R) = √(R² − 1) − arccos(1/R)`, and
-- `d/dt [t · E(r/t)] = −arccos(t/r) < 0`, so lowering one cell straight down lowers its tent gap.
-- The packet proves the derivative from the closed form; the closed form for an elevated cell is
-- not in Lean (`CellRules.lean` §5: only the base-plane cell, `shadow_gap_basePt`, and the bracket
-- `hull_gap_towardA_bracket` are proved), so no theorem is stated here. The derivative step on the
-- formula `t · E(r/t) / 3` is proved in `NeverRaisesInstances.lean` §8 (`hasDerivAt_mul_Eform`,
-- `tentForm_deriv`, tracker #42); the closed form itself remains unproved.
-/

/-! ## 7. The converse of #17 F4, with #31 T3's separation step as one explicit hypothesis

#31 T3 (`records/runs/20261026-lean-proofs/PACKET.md`) proves in prose, for the tent, the sector and
the sweep, that the volume form of a "never" property (moving one cell to a target never raises the
drawn volume, in any configuration) is equivalent to its set form (each cell's region together with
the cone holds the cell's targets). Its (⇒) argument derives, from three facts about the drawing
(a neighbour beyond the cell covers it, continuity, volume next to a cell), a separation step: an
admissible neighbour that covers the cell and leaves a piece of positive volume of the target's
region uncovered. This section takes that separation step as an explicit hypothesis,
`NeighbourSeparates`, for any union rule; Lean checks only the volume comparison that follows from
it (the cell and its neighbour against the target and the neighbour) and the resulting
equivalence. Specialised to straight-down targets it is the converse of #17 F4. Not proved in
this section: that a given drawing satisfies `NeighbourSeparates`. `NeverRaisesInstances.lean`
(tracker #42) proves it for the tent, the sector and the sweep (`shadowOf_neighbourSeparates`,
`Sec_neighbourSeparates`, `sweep_neighbourSeparates`, every move whose targets stay in the slab)
and instantiates the equivalence. For the sweep on straight-down targets the converse adds
nothing: its set form holds outright (`mem_sweep_below`), so both sides of the equivalence hold
(`sweep_neverRaises_down`).
`NeverRaises` compares drawn volumes; it agrees with comparing gaps (`gapOf`, a `toReal` of the
volume less π/3) only while the volumes are finite, so an instance for an unbounded region would
need finiteness as well. -/

/-- ADDED (encoding of #31 T3's volume form; proof status only): moving an admissible cell `p` to
any of its targets `M p`, all other cells `Y` fixed, admissible, finitely many, at places other than
`p` and the target, never enlarges the drawn volume. -/
def NeverRaises (W : Point → Set Point) (Adm : Point → Prop) (M : Point → Set Point) : Prop :=
  ∀ p, Adm p → ∀ q ∈ M p, ∀ Y : Set Point, Y.Finite → (∀ o ∈ Y, Adm o) → p ∉ Y → q ∉ Y →
    volume (unionRule W (insert q Y)) ≤ volume (unionRule W (insert p Y))

/-- ADDED (encoding of #31 T3's set form): each admissible cell's region, with the cone, holds the
cell's targets. -/
def ContainsTargets (W : Point → Set Point) (Adm : Point → Prop) (M : Point → Set Point) : Prop :=
  ∀ p, Adm p → M p ⊆ cone ∪ W p

/-- ADDED (#31 T3's separation step, taken as a hypothesis; proof status only): for an admissible
cell `p` and a target `q` outside `p`'s region and the cone, there is an admissible neighbour
`o ≠ p` whose region, with the cone, covers `p`'s region, is measurable with finite volume, and
leaves a piece of positive volume of `q`'s region uncovered. T3 derives this from its facts 1–3
for each drawing; for the tent, the sector and the sweep it is proved in
`NeverRaisesInstances.lean` (tracker #42). -/
def NeighbourSeparates (W : Point → Set Point) (Adm : Point → Prop) (M : Point → Set Point) :
    Prop :=
  ∀ p, Adm p → ∀ q ∈ M p, q ∉ cone ∪ W p → ∃ o, Adm o ∧ o ≠ p ∧ W p ⊆ cone ∪ W o ∧
    MeasurableSet (cone ∪ W o) ∧ volume (cone ∪ W o) ≠ ⊤ ∧ 0 < volume (W q \ (cone ∪ W o))

/-- Research consequence (#31 T3, the ⇒ half, abstract): **if a neighbour can always separate, a
drawing under which a kind of move never raises the drawn volume holds every target of that move
in the cell's region or the cone.** The configuration used is the cell and one neighbour. -/
theorem containsTargets_of_neverRaises {W : Point → Set Point} {Adm : Point → Prop}
    {M : Point → Set Point} (hsep : NeighbourSeparates W Adm M) (h : NeverRaises W Adm M) :
    ContainsTargets W Adm M := by
  intro p hp q hq
  by_contra hqc
  obtain ⟨o, ho, hop, hcov, hmeas, hfin, hpos⟩ := hsep p hp q hq hqc
  have hqo : q ≠ o := by
    rintro rfl
    rw [Set.sdiff_eq_empty.2 Set.subset_union_right, measure_empty] at hpos
    exact lt_irrefl _ hpos
  have hle := h p hp q hq {o} (Set.finite_singleton o) (by simpa using ho)
    (by simpa using Ne.symm hop) (by simpa using hqo)
  have e1 : unionRule W (insert p {o}) = cone ∪ W o := by
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    constructor
    · rintro (hx | hx | hx)
      · exact Or.inl hx
      · exact hcov hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
  have e2 : unionRule W (insert q {o}) = (cone ∪ W o) ∪ (W q \ (cone ∪ W o)) := by
    rw [Set.union_sdiff_self]
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    tauto
  rw [e1, e2, measure_union' Set.disjoint_sdiff_right hmeas] at hle
  exact (ENNReal.lt_add_right hfin hpos.ne').not_ge hle

/-- Research consequence (#31 T3, the ⇐ half, abstract): for a union rule hereditary relative to
the cone, the set form gives the volume form (by `unionRule_insert_subset`). -/
theorem neverRaises_of_containsTargets {W : Point → Set Point} {Adm : Point → Prop}
    {M : Point → Set Point} (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p)
    (hc : ∀ q ∈ cone, W q ⊆ cone) (h : ContainsTargets W Adm M) : NeverRaises W Adm M :=
  fun p hp _ hq Y _ _ _ _ => measure_mono (unionRule_insert_subset hW hc (h p hp hq) Y)

/-- Research consequence (#31 T3, abstract): **for a union rule hereditary relative to the cone
whose neighbours separate, "this kind of move never raises the drawn volume" is the same statement
as "each cell's region, with the cone, holds that move's targets".** -/
theorem neverRaises_iff_containsTargets {W : Point → Set Point} {Adm : Point → Prop}
    {M : Point → Set Point} (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p)
    (hc : ∀ q ∈ cone, W q ⊆ cone) (hsep : NeighbourSeparates W Adm M) :
    NeverRaises W Adm M ↔ ContainsTargets W Adm M :=
  ⟨containsTargets_of_neverRaises hsep, neverRaises_of_containsTargets hW hc⟩

/-- ADDED: the straight-down targets of a cell, the points of the vertical segment below it, down
to the floor, outside the cone (#17 F4, #31 T3). -/
def downTargets (p : Point) : Set Point :=
  {x | x ∉ cone ∧ ∃ h : ℝ, 0 ≤ h ∧ h ≤ p.2 ∧ x = ((p.1, h) : Point)}

/-- Research consequence (#31 T3 consequence (a), the converse of #17 F4, abstract): **for a
union rule hereditary relative to the cone whose neighbours separate on straight-down targets,
"lowering a cell straight down never raises the drawn volume, in any configuration" holds exactly
when the vertical segment below each cell lies in its region or the cone.** -/
theorem straightDown_iff_vertical {W : Point → Set Point} {Adm : Point → Prop}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    (hsep : NeighbourSeparates W Adm downTargets) :
    NeverRaises W Adm downTargets ↔
      ∀ p, Adm p → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ W p := by
  rw [neverRaises_iff_containsTargets hW hc hsep]
  constructor
  · intro H p hp h h0 hh
    by_cases hx : ((p.1, h) : Point) ∈ cone
    · exact Or.inl hx
    · exact H p hp ⟨hx, h, h0, hh, rfl⟩
  · rintro H p hp x ⟨-, h, h0, hh, rfl⟩
    exact H p hp h h0 hh

/-- Candidate-rule fact (#17 F1 in the form of §7): the sweep satisfies the volume form for
straight-down moves of cells in the slab. Both sides of `straightDown_iff_vertical` hold for the
sweep, so its converse is trivially true there. -/
theorem sweep_neverRaises_down : NeverRaises sweep (· ∈ slab) downTargets :=
  neverRaises_of_containsTargets (fun _ _ hq => (sweep_hereditary hq).trans Set.subset_union_right)
    (fun _ hq => sweep_cone hq)
    (fun _ hp _ ⟨_, _, h0, hh, hx⟩ => hx ▸ Or.inr (mem_sweep_below hp h0 hh))

end

end ObeliskV1.Interior
