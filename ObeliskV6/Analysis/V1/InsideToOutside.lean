import ObeliskV6.Analysis.V1.CylinderModel

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/InsideToOutside.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# How the inside of the cone reaches an outside cell: the dual of the facts

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. §4 (`slideBy_admits`,
`slide_run_admits`) and §7 (`orientStep`, `orientStep_*`, `stale_rests_current_moves`) move cells;
the dual of the facts (`factDual`, `outerDual`, `Admits`) is a set and moves nothing. So these
results describe cells that move, a basis W-090 withdrew. They stand as mathematics under that
assumption, not as theory; whether any of them can be re-read as a change in what fixed places carry
is not decided here (see `FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound (`Expressionspace.exprRegion`, `CylinderModel.ModelCells`) is an assumption of the results
that use it, not a rule of the model. The results stand as mathematics under that assumption. For a
point on or outside the cone, both arms of an agent's encoding of his statement of the right-angle
law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding; his statement is a statement,
not a ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`) reach the cone exactly when
the point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not about the
cylinder bound: whether a cast from expressionspace onto the cone may land on "nothing" stays
unruled. Will, typed in another session and relayed verbatim (a ledger row, not an approval): [the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* its main results, 63 of 77 declarations: the duals of the facts
(`factDual`, `outerDual`, `factDualW`, `Admits`, `AdmittedHeld`, `AdmittedCur`) and everything
stated with them (`mem_factDual_iff`, `not_mem_factDual_singleton_iff`, `factDual_*`, `outerDual_*`,
`apex_mem_factDual`, `axis_fact_admits`, `offAxis_fact_excludes`, `stale_*`, `admits_*`,
`slideBy_admits`, `slide_run_admits`, `slide_eventually_admitted`, `mvToward_inWall_admits`,
`surfaceFact_never_admits`, `edges_never_meet_iff`, `excluded_off_surface`,
`exclusion_without_contact`, `mem_factDual_iff_subset_exprInterior`, `accord_iff`,
`cells_accord_iff`, `subset_factDual_exprInterior`, `subset_exprInterior_factDual`,
`mem_interiorResidual_iff`, `orientStep`, `orientStep_*`, `stale_rests_current_moves`), and the
pairing lemmas `pair_apex`, `pair_qOpp_basePlace`, `pair_toPoint`, `pair_oppSurface`. *Do not rest
on it:* 14 declarations: `inner_dirVec_dirVec`, `inner_dirVec_zero_pi`, `inner_dirVec_self`, `qOpp`,
`qOpp_mem_cone`, `qOpp_strict`, `factsAcc`, `factsAcc_mono`, `factsAcc_subset_cone`,
`factsWithdrawn`, `slideBy_axisDist_le`, `exists_tilt_bound`, `oppSurface`, `oppSurface_mem_cone`.

The paragraph [the owner's words; kept in the source repository] below records what was approved text when the module
was written; the pairing, "opposes", the accounted interior and the self-duality it names are no
longer theory.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Session 62d1a55c, 2026-11-10, no tracker issue (the brief says so). Brief:
`records/runs/20261110-inside-to-outside/brief.md`. Results:
`records/runs/20261110-inside-to-outside/RESULTS.md`. Outside the build root (`Obelisk.lean` does
not import it): build it with `lake build ObeliskV1.InsideToOutside`; axioms in
`check/InsideToOutsideAxioms.lean`.

## What is Will's (verbatim, as quoted in the brief; none of it is a ruling on this module)

From the 2026-11-08/09 Gemini thread:

* T5: [the owner's words; kept in the source repository]
* T6: [the owner's words; kept in the source repository]
* T7: new facts [the owner's words; kept in the source repository]

W-089 (TC-034): [the owner's words; kept in the source repository]

Approved text used, unchanged (approved when written; no longer theory since 2026-11-10, W-091,
TC-036): §2a's pairing measured from A,
`⟨⟨q,p⟩⟩ = ⟨x_q,x_p⟩ + (1 − h_q)(1 − h_p)` (`Interior.pair`, `Interior.fromA`), "opposes" as a
negative pairing (`Interior.Opp`, the ruled right-angle threshold), the interior accounted from the
cells (`Interior.exprInterior`) and the self-duality of the 45° cone (`Interior.cone_accepts`,
`Interior.dualIn_cone`). The cylinder ruling (W-088): cells sit inside the cylinder
(`Expressionspace.exprRegion`, `CylinderModel.ModelCells`).

## What is the agent's

The lead tested here (the session's idea, not adopted): run §2a's duality the other way. Facts sit
at places inside the cone; the outside a set of facts `F` gives is its dual `factDual F`, the places
that pair non-negatively with every fact. **Every definition below is an ADDED candidate encoding
and adopts nothing.** The word for a cell in the dual is "admitted" (`Admits`), not [the owner's words; kept in the source repository]:
the approved text already uses [the owner's words; kept in the source repository] for departure (§2), and ι is never called
compatibility; using the word here would collide with both.

No tent, drawing or drawn volume appears (W-085 to W-087). L3, V, the State Law and H1 are not
mentioned and not redefined. Activation (L2) is not mentioned. Fact contents are a parameter that
the dual never reads: facts are encoded by place only, so any result that versions with the same
places agree holds by that choice, not as a finding (§2 shows what a weight could and could not do).

**Readings flagged.** Reading T6's "edges" as a fact's half-space boundary (§5) is the agent's;
in context T6 may be about the outer space and the cone's surface not touching at all. Reading
T5's [the owner's words; kept in the source repository] is the agent's too. T7 is his
question, not a statement; his next turn (T8) answers [the owner's words; kept in the source repository].

## Results (plain words; section numbers are the file's)

1. **The dual** (§1). `factDual ∅` is everything; more facts, smaller dual (`factDual_anti`); the
   dual is the intersection of one closed half-space per fact, each bounded by a plane through A
   (`factDual_eq_iInter`, `pair_apex`, `convex_factDual`); a place outside one fact's half-space is
   exactly a place that opposes it (`not_mem_factDual_singleton_iff`). For facts in the cone, the
   whole cone, surface included, is admitted (`cone_subset_factDual`); if the facts fill the cone,
   the only admitted places where cells may sit are on the surface (`outerDual_cone`). A fact acts
   only through its direction from A (`factDual_singleton_ray`, `factDual_singleton_towardA`). A fact
   on the axis excludes no place of the slab (`axis_fact_admits`); a fact off the axis excludes some
   place inside the cylinder (`offAxis_fact_excludes`).
2. **Contents** (§2). A positive weight on each fact changes nothing (`factDualW_eq_of_pos`); a zero
   weight drops the fact (`factDualW_eq_support`). So contents can matter only by emptying or
   filling a place, or by a sign the theory has not given.
3. **Versions** (§3). Over `StaleFactspace`: if the fact places never change, admission by the
   held version and by the current one agree (`admittedHeld_iff_of_const`; true by the place-only
   encoding); if facts only accumulate, admission by the current version implies admission by the
   held one (`admittedHeld_of_admittedCur`, which is `factDual_anti`). Witnesses inside the
   cylinder, both through the one fact `qOpp` and with the empty set as the old version: a stale
   cell admitted by its old version and excluded by the current one, while the up-to-date cell is
   admitted (`stale_admitted_current_excludes`); the converse needs a fact to be withdrawn
   (`stale_excluded_current_admits`).
4. **Motion** (§4). Moving straight in toward the axis at fixed height and direction never takes a
   cell out of any dual (`admits_of_inward`; the tilt-dominance form is `factDual_tiltDom`, §2a's
   ordering read from the facts' side), so the slide keeps admission, step by step
   (`slideBy_admits`) and along runs (`slide_run_admits`). Moving along the ray from A changes no
   admission (`admits_mvToward_iff`). Facts within a tilt `κ < 1` admit every place within tilt
   `1/κ` (`admits_of_tilt`); a finite set of facts strictly inside the cone has such a `κ`
   (`exists_tilt_bound`); so a sliding cell becomes admitted after finitely many steps and stays
   (`slide_eventually_admitted`). This is the slide's doing, not the facts': the slide ignores the
   facts. A fact on the surface excludes the sliding cell on the opposite side at every moment
   while rates stay in `[0, 1)` (`surfaceFact_never_admits`); at rate 1 the cell lands on the
   surface and is admitted.
5. **Edges** (§5, under the agent's reading of T6's "edges" as a fact's half-space boundary). A
   fact's boundary meets the cone below A's height iff the fact is on the surface
   (`edges_never_meet_iff`). Exclusion without contact (`exclusion_without_contact`): along a slide
   run a cell never enters the cone and, for facts strictly inside, is admitted from some moment
   on; both halves come from the slide, which ignores the facts. Influence of the facts on the
   dynamics ([the owner's words; kept in the source repository]) is **not** shown here; only `orientStep` (§7, the agent's law,
   one step) lets facts change any motion.
6. **One pairing, two sides** (§6). For facts in the cone: a configuration lies in the dual of the
   facts iff the facts lie in §2a's interior accounted from the configuration
   (`accord_iff`, `cells_accord_iff`); pointwise, a cell is admitted by a fact iff the fact lies in
   the interior accounted from that cell (`mem_factDual_iff_subset_exprInterior`). The interior
   residual is exactly where a fact would exclude a present cell (`mem_interiorResidual_iff`).
7. **A law that reads the dual** (§7, the agent's candidate). `orientStep`: a cell already admitted
   by the facts it holds stays; otherwise it slides. It keeps the cylinder (`orientStep_inWall`) and
   every dual (`orientStep_admits`), and makes a stale cell rest where an up-to-date cell at the
   same place moves (`stale_rests_current_moves`).
-/

namespace ObeliskV1.InsideToOutside

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.SlideLaw
  ObeliskV1.Factspace ObeliskV1.CylinderModel Set Filter Topology

noncomputable section

/-! ## 1. The dual of a set of facts -/

/-- ADDED candidate encoding, adopts nothing. The dual of the fact places `F`: the places that pair
non-negatively, measured from A, with every fact (no fact opposes them). Facts are given by their
places only; contents are not read. -/
def factDual (F : Set Point) : Set Point := {p | ∀ q ∈ F, 0 ≤ pair (fromA q) (fromA p)}

/-- ADDED candidate encoding, adopts nothing. The dual within where cells may sit
(`exprRegion`: below A's height, on or outside the cone, inside the cylinder; W-088). -/
def outerDual (F : Set Point) : Set Point := exprRegion ∩ factDual F

/-- ADDED candidate encoding, adopts nothing. The facts `F` admit the place `P`: its point lies in
their dual. Named "admits", not "compatible" (the approved text uses compatibility for departure). -/
def Admits (F : Set Point) (P : Place) : Prop := toPoint P ∈ factDual F

theorem mem_factDual_iff (F : Set Point) (p : Point) :
    p ∈ factDual F ↔ ∀ q ∈ F, 0 ≤ pair (fromA q) (fromA p) := Iff.rfl

/-- No facts, no constraint. -/
theorem factDual_empty : factDual ∅ = univ := by
  ext p; simp [factDual]

theorem outerDual_empty : outerDual ∅ = exprRegion := by
  rw [outerDual, factDual_empty, inter_univ]

/-- **Order constrains**: more facts, smaller dual. -/
theorem factDual_anti {F G : Set Point} (h : F ⊆ G) : factDual G ⊆ factDual F :=
  fun _ hp q hq => hp q (h hq)

theorem outerDual_anti {F G : Set Point} (h : F ⊆ G) : outerDual G ⊆ outerDual F :=
  inter_subset_inter_right _ (factDual_anti h)

theorem factDual_union (F G : Set Point) : factDual (F ∪ G) = factDual F ∩ factDual G := by
  ext p
  simp only [factDual, mem_ofPred_eq, mem_union, mem_inter_iff]
  constructor
  · intro h; exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  · rintro ⟨h1, h2⟩ q (hq | hq)
    · exact h1 q hq
    · exact h2 q hq

/-- The dual is the intersection of one half-space per fact. -/
theorem factDual_eq_iInter (F : Set Point) : factDual F = ⋂ q ∈ F, factDual {q} := by
  ext p
  simp only [factDual, mem_ofPred_eq, mem_iInter, mem_singleton_iff, forall_eq]

/-- One fact's half-space, written out. -/
theorem mem_factDual_singleton (q p : Point) :
    p ∈ factDual {q} ↔ 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) := by
  simp [factDual, pair, fromA]

/-- Outside one fact's half-space is exactly opposing it (§2a's `Opp`, the ruled right-angle
threshold). -/
theorem not_mem_factDual_singleton_iff (q p : Point) : p ∉ factDual {q} ↔ Opp p q := by
  simp [factDual, Opp]

/-- Every fact's half-space boundary passes through A: A pairs zero with every place. -/
theorem pair_apex (q : Point) : pair (fromA q) (fromA apexPt) = 0 := by
  simp [pair, fromA, apexPt]

theorem apex_mem_factDual (F : Set Point) : apexPt ∈ factDual F :=
  fun q _ => (pair_apex q).ge

/-- The dual is convex. -/
theorem convex_factDual (F : Set Point) : Convex ℝ (factDual F) := by
  rw [factDual_eq_iInter]
  refine convex_iInter fun q => convex_iInter fun _hq => ?_
  have : factDual {q} = {p : Point | 0 ≤ pair (fromA q) (fromA p)} := by
    ext p; simp [factDual]
  rw [this]; exact halfspace_convex q

/-- **Self-duality, read outward.** For facts in the cone, every place of the cone, surface
included, is admitted. -/
theorem cone_subset_factDual {F : Set Point} (hF : F ⊆ cone) : cone ⊆ factDual F :=
  fun _ hp _ hq => cone_accepts (hF hq) hp

/-- On the slab, the dual is §2a's `dualIn` (the pairing is symmetric). -/
theorem factDual_inter_slab (F : Set Point) : factDual F ∩ slab = dualIn F := by
  ext p
  simp only [factDual, slab, dualIn, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, h0, h1⟩
    exact ⟨h0, h1, fun q hq => by rw [Interior.pair_comm]; exact h q hq⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨fun q hq => by rw [Interior.pair_comm]; exact h q hq, h0, h1⟩

/-- **Full order admits only the surface.** If the facts fill the cone, the places where cells may
sit that are admitted are exactly the surface places below A. -/
theorem outerDual_cone : outerDual cone = exprRegion ∩ cone := by
  apply le_antisymm
  · rintro p ⟨hR, hD⟩
    refine ⟨hR, ?_⟩
    have hs : p ∈ factDual cone ∩ slab := ⟨hD, hR.1, hR.2.1.le⟩
    rw [factDual_inter_slab, dualIn_cone] at hs
    exact hs
  · rintro p ⟨hR, hc⟩
    exact ⟨hR, cone_subset_factDual le_rfl hc⟩

/-- **A fact acts only through its direction from A.** -/
theorem factDual_singleton_ray {q q' : Point} {c : ℝ} (hc : 0 < c) (h : fromA q' = c • fromA q) :
    factDual {q'} = factDual {q} := by
  ext p
  simp only [factDual, mem_ofPred_eq, mem_singleton_iff, forall_eq]
  rw [h, pair_smul_left]
  constructor
  · intro hp
    exact nonneg_of_mul_nonneg_right hp hc
  · intro hp; exact mul_nonneg hc.le hp

/-- Moving a fact toward A along its ray (`towardA t`, `t > 0`) does not change its half-space. -/
theorem factDual_singleton_towardA (q : Point) {t : ℝ} (ht : 0 < t) :
    factDual {towardA t q} = factDual {q} :=
  factDual_singleton_ray ht (fromA_towardA t q)

/-- Sets of facts with the same rays from A have the same dual (one direction). -/
theorem factDual_subset_of_rays {F G : Set Point}
    (h : ∀ q ∈ F, ∃ q' ∈ G, ∃ c : ℝ, 0 < c ∧ fromA q = c • fromA q') :
    factDual G ⊆ factDual F := by
  intro p hp q hq
  obtain ⟨q', hq', c, hc, he⟩ := h q hq
  rw [he, pair_smul_left]
  exact mul_nonneg hc.le (hp q' hq')

/-- A fact on the axis (at or below A) excludes no place of the slab. -/
theorem axis_fact_admits {q : Point} (h0 : q.1 = 0) (h1 : q.2 ≤ 1) : slab ⊆ factDual {q} := by
  intro p hp
  rw [mem_factDual_singleton, h0, inner_zero_left, zero_add]
  exact mul_nonneg (by linarith) (by linarith [hp.2])

/-- A fact of the cone off the axis excludes some place inside the cylinder where a cell may sit:
on the opposite side, near A's height. -/
theorem offAxis_fact_excludes {q : Point} (hq : q ∈ cone) (h0 : q.1 ≠ 0) :
    ∃ p ∈ exprRegion, p ∉ factDual {q} := by
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
  have ht : 0 < 1 - q.2 := lt_of_lt_of_le hn hqx
  set t := 1 - q.2 with htdef
  set s := ‖q.1‖ / (2 * t) with hsdef
  have hs0 : 0 < s := div_pos hn (by linarith)
  have hs1 : s ≤ 1 / 2 := by
    rw [hsdef, div_le_iff₀ (by linarith)]; linarith
  refine ⟨(-(1 / ‖q.1‖) • q.1, 1 - s), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show 0 ≤ 1 - s; linarith
  · show 1 - s < 1; linarith
  · show 1 - (1 - s) ≤ ‖-(1 / ‖q.1‖) • q.1‖
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
      inv_mul_cancel₀ hn.ne']
    linarith
  · show ‖-(1 / ‖q.1‖) • q.1‖ ≤ 1
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
      inv_mul_cancel₀ hn.ne']
  · rw [mem_factDual_singleton]
    simp only
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have e1 : -(1 / ‖q.1‖) * ‖q.1‖ ^ 2 = -‖q.1‖ := by field_simp
    have e2 : (1 - q.2) * (1 - (1 - s)) = ‖q.1‖ / 2 := by
      rw [← htdef, hsdef]; field_simp; ring
    rw [e1, e2]
    linarith

/-! ## 2. Contents: only presence and sign could matter -/

/-- ADDED candidate encoding, adopts nothing. The dual when each fact carries a real weight `w q`
(a stand-in for whatever its content contributes): a place is admitted when every weighted pairing
is non-negative. No weight is given by the theory; this exists to show what a weight could do. -/
def factDualW (w : Point → ℝ) (F : Set Point) : Set Point :=
  {p | ∀ q ∈ F, 0 ≤ w q * pair (fromA q) (fromA p)}

/-- Positive weights change nothing: content that only scales a fact is invisible to the dual. -/
theorem factDualW_eq_of_pos {w : Point → ℝ} {F : Set Point} (hw : ∀ q ∈ F, 0 < w q) :
    factDualW w F = factDual F := by
  ext p
  constructor
  · intro h q hq; exact nonneg_of_mul_nonneg_right (h q hq) (hw q hq)
  · intro h q hq; exact mul_nonneg (hw q hq).le (h q hq)

/-- With non-negative weights, the dual is the dual of the facts with positive weight: a zero
weight empties the place. -/
theorem factDualW_eq_support {w : Point → ℝ} {F : Set Point} (hw : ∀ q ∈ F, 0 ≤ w q) :
    factDualW w F = factDual {q | q ∈ F ∧ 0 < w q} := by
  ext p
  constructor
  · rintro h q ⟨hq, hpos⟩; exact nonneg_of_mul_nonneg_right (h q hq) hpos
  · intro h q hq
    rcases (hw q hq).lt_or_eq with hpos | hzero
    · exact mul_nonneg hpos.le (h q ⟨hq, hpos⟩)
    · rw [← hzero, zero_mul]

/-- A negative weight reverses a fact: a negatively weighted fact on the axis below A excludes every
place below A's height, the whole cone included. A sign is therefore a large theory
step, not a detail. -/
theorem negative_axis_fact_excludes {w : Point → ℝ} {q p : Point} (hw : w q < 0) (h0 : q.1 = 0)
    (hq1 : q.2 < 1) (hp1 : p.2 < 1) : p ∉ factDualW w {q} := by
  intro h
  have := h q (mem_singleton q)
  simp only [pair, fromA, h0, inner_zero_left, zero_add] at this
  have hpos : 0 < (1 - q.2) * (1 - p.2) := mul_pos (by linarith) (by linarith)
  linarith [mul_neg_of_neg_of_pos hw hpos]

/-! ## 3. Versions: tying the dual to `StaleFactspace` -/

section Versions

variable {Label V : Type*} {C : Cells Label ℕ}

/-- ADDED candidate encoding, adopts nothing. Cell `l` at moment `n` is admitted by the version it
holds: its place lies in the dual of that version's fact places (`facts`, a parameter: what places
a version's facts occupy is not said by the theory). -/
def AdmittedHeld (S : StaleFactspace C V) (facts : V → Set Point) (l : Label) (n : ℕ) : Prop :=
  Admits (facts (S.version (S.held l n))) (C.place l n)

/-- ADDED candidate encoding, adopts nothing. Cell `l` at moment `n` is admitted by the current
version. -/
def AdmittedCur (S : StaleFactspace C V) (facts : V → Set Point) (l : Label) (n : ℕ) : Prop :=
  Admits (facts (S.version (S.cur n))) (C.place l n)

/-- **Fixed fact places** (only contents change): every version has the same dual, so admission
by a stale version and by the current one never differ. True by the encoding: `factDual` reads
places only, never contents. Not a finding about T7, which is his question; his answer in T8 is
[the owner's words; kept in the source repository]. -/
theorem admittedHeld_iff_of_const (S : StaleFactspace C V) (facts : V → Set Point)
    (h : ∀ k k', facts (S.version k) = facts (S.version k')) (l : Label) (n : ℕ) :
    AdmittedHeld S facts l n ↔ AdmittedCur S facts l n := by
  unfold AdmittedHeld AdmittedCur
  rw [h (S.held l n) (S.cur n)]

/-- **Facts only accumulate**: then admission by the current version implies admission by any
older one. A stale cell is admitted at least as widely as an up-to-date one, never less. This is
`factDual_anti` applied to `held ≤ cur`. -/
theorem admittedHeld_of_admittedCur (S : StaleFactspace C V) (facts : V → Set Point)
    (hmono : Monotone fun k => facts (S.version k)) {l : Label} {n : ℕ}
    (h : AdmittedCur S facts l n) : AdmittedHeld S facts l n :=
  factDual_anti (hmono (S.held_le_cur l n)) h

end Versions

/-- The inner product of two unit horizontal vectors. -/
lemma inner_dirVec_dirVec (θ φ : Real.Angle) :
    inner ℝ (dirVec θ) (dirVec φ) = Real.Angle.cos θ * Real.Angle.cos φ +
      Real.Angle.sin θ * Real.Angle.sin φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dirVec]
  ring

lemma inner_dirVec_zero_pi : inner ℝ (dirVec 0) (dirVec ((Real.pi : ℝ) : Real.Angle)) = -1 := by
  rw [inner_dirVec_dirVec]
  simp [Real.Angle.cos_coe, Real.Angle.sin_coe]

lemma inner_dirVec_self (θ : Real.Angle) : inner ℝ (dirVec θ) (dirVec θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dirVec]; norm_num

/-- ADDED candidate encoding, adopts nothing. A fact strictly inside the cone at half height, two
fifths of a unit from the axis in direction π (the cone's radius there is one half). -/
def qOpp : Point := ((2 / 5 : ℝ) • dirVec ((Real.pi : ℝ) : Real.Angle), 1 / 2)

theorem qOpp_mem_cone : qOpp ∈ cone := by
  refine ⟨by norm_num [qOpp], by norm_num [qOpp], ?_⟩
  show ‖(2 / 5 : ℝ) • dirVec ((Real.pi : ℝ) : Real.Angle)‖ ≤ 1 - 1 / 2
  rw [norm_smul, norm_dirVec]; norm_num

/-- `qOpp` is strictly inside the cone (off the surface). -/
theorem qOpp_strict : ‖qOpp.1‖ < 1 - qOpp.2 := by
  show ‖(2 / 5 : ℝ) • dirVec ((Real.pi : ℝ) : Real.Angle)‖ < 1 - 1 / 2
  rw [norm_smul, norm_dirVec]; norm_num

/-- The pairing of `qOpp` with a place at half height, axis distance 3/4, direction `θ`. -/
lemma pair_qOpp_basePlace (θ : Real.Angle) :
    pair (fromA qOpp) (fromA (toPoint (basePlace θ))) =
      (3 / 10 : ℝ) * inner ℝ (dirVec ((Real.pi : ℝ) : Real.Angle)) (dirVec θ) + 1 / 4 := by
  simp only [pair, fromA, qOpp, toPoint, basePlace, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `qOpp` excludes the cell at direction 0 (opposite side). -/
theorem qOpp_excludes_dir0 : ¬ Admits {qOpp} (basePlace 0) := by
  intro h
  have := h qOpp (mem_singleton _)
  rw [pair_qOpp_basePlace, real_inner_comm, inner_dirVec_zero_pi] at this
  linarith

/-- `qOpp` admits the cell at direction π (same side). -/
theorem qOpp_admits_dirPi : Admits {qOpp} (basePlace ((Real.pi : ℝ) : Real.Angle)) := by
  intro q hq
  rw [mem_singleton_iff] at hq
  subst hq
  rw [pair_qOpp_basePlace, inner_dirVec_self]
  norm_num

/-- ADDED candidate encoding, adopts nothing. Versions indexed by `ℕ`: version 0 has no facts,
every later version has the one fact `qOpp` (facts only accumulate). -/
def factsAcc : ℕ → Set Point := fun k => if k = 0 then ∅ else {qOpp}

theorem factsAcc_mono : Monotone factsAcc := by
  intro a b hab
  unfold factsAcc
  split_ifs with ha hb hb
  · exact le_rfl
  · exact empty_subset _
  · omega
  · exact le_rfl

theorem factsAcc_subset_cone (k : ℕ) : factsAcc k ⊆ cone := by
  unfold factsAcc
  split_ifs
  · exact empty_subset _
  · exact singleton_subset_iff.mpr qOpp_mem_cone

/-- ADDED candidate encoding, adopts nothing. Versions indexed by `ℕ`: version 0 has the fact
`qOpp`, every later version has none (the fact is withdrawn). -/
def factsWithdrawn : ℕ → Set Point := fun k => if k = 0 then {qOpp} else ∅

/-- **A stale cell admitted by its old version and excluded by the current one**, inside the
cylinder (`twoCellsModel`). Over `StaleFactspace.twoCellsSF` (factspace moves one version per moment;
cell `true` is persuaded and up to date, cell `false` is never persuaded and holds version 0) with
accumulating facts `factsAcc`: at moment 1 the stale cell is admitted by the version it holds and
excluded by the current one, while the up-to-date cell is admitted by the current one. The fact is
strictly inside the cone. Thin by construction: the old version is the empty set, so its half is
`factDual_empty`. -/
theorem stale_admitted_current_excludes :
    AdmittedHeld (twoCellsSF id) factsAcc false 1 ∧
      ¬ AdmittedCur (twoCellsSF id) factsAcc false 1 ∧
      AdmittedCur (twoCellsSF id) factsAcc true 1 ∧
      (twoCellsSF id).held false 1 < (twoCellsSF id).cur 1 ∧
      (∀ l n, InWall (twoCellsModel.place l n)) ∧
      Monotone factsAcc ∧ (∀ k, factsAcc k ⊆ cone) ∧ ‖qOpp.1‖ < 1 - qOpp.2 := by
  refine ⟨?_, ?_, ?_, ?_, fun l n => twoCellsModel.inWall l n, factsAcc_mono,
    factsAcc_subset_cone, qOpp_strict⟩
  · show toPoint (twoCells.place false 1) ∈ factDual (factsAcc (id (if false = true then 1 else 0)))
    simp [factsAcc, factDual_empty]
  · show ¬ toPoint (twoCells.place false 1) ∈ factDual (factsAcc (id 1))
    have e : twoCells.place false 1 = basePlace 0 := rfl
    rw [e]
    simpa [factsAcc, Admits] using qOpp_excludes_dir0
  · show toPoint (twoCells.place true 1) ∈ factDual (factsAcc (id 1))
    have e : twoCells.place true 1 = basePlace ((Real.pi : ℝ) : Real.Angle) := rfl
    rw [e]
    simpa [factsAcc, Admits] using qOpp_admits_dirPi
  · show (if false = true then 1 else 0) < id 1
    simp

/-- **The converse needs a fact withdrawn.** With `factsWithdrawn` (the fact of version 0 is gone
from version 1 on), the stale cell is excluded by the version it holds and admitted by the current
one. By `admittedHeld_of_admittedCur` this cannot happen while facts only accumulate. -/
theorem stale_excluded_current_admits :
    ¬ AdmittedHeld (twoCellsSF id) factsWithdrawn false 1 ∧
      AdmittedCur (twoCellsSF id) factsWithdrawn false 1 := by
  refine ⟨?_, ?_⟩
  · show ¬ toPoint (twoCells.place false 1) ∈
        factDual (factsWithdrawn (id (if false = true then 1 else 0)))
    have e : twoCells.place false 1 = basePlace 0 := rfl
    rw [e]
    simpa [factsWithdrawn, Admits] using qOpp_excludes_dir0
  · show toPoint (twoCells.place false 1) ∈ factDual (factsWithdrawn (id 1))
    simp [factsWithdrawn, factDual_empty]

/-! ## 4. Motion: which moves keep a cell in the dual -/

/-- The pairing of a fact with a place, in the place's own coordinates. -/
lemma pair_toPoint (q : Point) (P : Place) :
    pair (fromA q) (fromA (toPoint P)) =
      P.axisDist * inner ℝ q.1 (dirVec P.direction) + (1 - q.2) * (1 - P.height) := by
  simp only [pair, fromA, toPoint, real_inner_smul_right]

/-- **Moving straight in keeps admission.** At the same height and direction, a place no farther
from the axis is admitted by every set of facts (no higher than A) that admits the farther one. -/
theorem admits_of_inward {F : Set Point} (hF : ∀ q ∈ F, q.2 ≤ 1) {P P' : Place}
    (hh : P'.height = P.height) (hd : P'.direction = P.direction)
    (ha : P'.axisDist ≤ P.axisDist) (hP : Admits F P) : Admits F P' := by
  intro q hq
  have h := hP q hq
  rw [pair_toPoint] at h ⊢
  rw [hh, hd]
  have hB : 0 ≤ (1 - q.2) * (1 - P.height) :=
    mul_nonneg (by linarith [hF q hq]) (by linarith [P.height_mem.2])
  have ha0 := P'.dist_nonneg
  by_cases hA : 0 ≤ inner ℝ q.1 (dirVec P.direction)
  · nlinarith [mul_nonneg ha0 hA]
  · push Not at hA
    nlinarith [mul_le_mul_of_nonpos_right ha hA.le]

theorem slideBy_axisDist_le (r : ℝ) {P : Place} (hP : P.Outside) :
    (slideBy r P).axisDist ≤ P.axisDist := by
  unfold slideBy
  split_ifs with hr
  · show (1 - P.height) + (1 - r) * P.departure ≤ P.axisDist
    have hd := P.departure_nonneg hP
    rw [axisDist_split P]
    nlinarith [mul_nonneg hr.1 hd]
  · exact le_rfl

/-- **The slide keeps admission**, at every rate, for every set of facts no higher than A. -/
theorem slideBy_admits {F : Set Point} (hF : ∀ q ∈ F, q.2 ≤ 1) (r : ℝ) {P : Place}
    (hP : P.Outside) (h : Admits F P) : Admits F (slideBy r P) :=
  admits_of_inward hF (slideBy_height r P) (slideBy_direction r P) (slideBy_axisDist_le r hP) h

/-- Along any slide run, a present cell admitted at the start is admitted at every moment. -/
theorem slide_run_admits {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) {F : Set Point} (hF : ∀ q ∈ F, q.2 ≤ 1) {l : Label}
    (hl : l ∈ C.present 0) (h0 : Admits F (C.place l 0)) : ∀ n, Admits F (C.place l n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h.place_succ (h.mem_present hl n)]
    exact slideBy_admits hF _ (C.outside l n) ih

/-- **Along the ray from A, admission never changes** (`t > 0`). -/
theorem admits_mvToward_iff {F : Set Point} (P : Place) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht0 : 0 < t) : Admits F (mvToward P t ht) ↔ Admits F P := by
  unfold Admits
  rw [toPoint_mvToward]
  constructor
  · intro h q hq
    have := h q hq
    rw [fromA_towardA, pair_smul_right] at this
    exact nonneg_of_mul_nonneg_right this ht0
  · intro h q hq
    rw [fromA_towardA, pair_smul_right]
    exact mul_nonneg ht0.le (h q hq)

/-- **§2a's tilt dominance, read from the facts' side.** At the same azimuth, a place of smaller
tilt from A is admitted by every set of facts (no higher than A) that admits the larger tilt. This
is `Cells.pair_tiltDom`, the cell-side ordering of the approved text, applied fact by fact.
§2a's pairing and its tilt dominance are no longer theory (W-091, 2026-11-10). -/
theorem factDual_tiltDom {F : Set Point} (hF : ∀ q ∈ F, q.2 ≤ 1) {p p' : Point} (hp : p.2 ≤ 1)
    (h : TiltDom p p') (h' : p' ∈ factDual F) : p ∈ factDual F :=
  fun q hq => pair_tiltDom (hF q hq) hp h (h' q hq)

/-- Moving along the ray from A (`t > 0`) also keeps a cell inside the cylinder (cited). -/
theorem mvToward_inWall_admits {F : Set Point} {P : Place} (hP : InWall P) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < t) :
    InWall (mvToward P t ht) ∧ (Admits F (mvToward P t ht) ↔ Admits F P) :=
  ⟨(mvToward_inWall_iff hP).2 ht0, admits_mvToward_iff P ht ht0⟩

/-- **Narrow facts admit a wide region.** Facts of the cone within tilt `κ` from A admit every
place within tilt `1/κ` (the dual of a narrower cone is a wider one). For a single fact the
excluded part is cut off by a plane through A; the wider cone is what that plane looks like only
in the vertical section through the fact's direction. -/
theorem admits_of_tilt {F : Set Point} {κ : ℝ}
    (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ ≤ κ * (1 - q.2)) {p : Point}
    (hp : κ * ‖p.1‖ ≤ 1 - p.2) : p ∈ factDual F := by
  intro q hq
  obtain ⟨⟨_, hq1, _⟩, hk⟩ := hF q hq
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have ht : 0 ≤ 1 - q.2 := by linarith
  have h1 := abs_real_inner_le_norm q.1 p.1
  have h2 := neg_abs_le (inner ℝ q.1 p.1)
  have h3 : ‖q.1‖ * ‖p.1‖ ≤ κ * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have h4 : (1 - q.2) * (κ * ‖p.1‖) ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hp ht
  nlinarith

/-- A finite set of facts strictly inside the cone has a common tilt bound `κ < 1`. -/
theorem exists_tilt_bound {F : Set Point} (hfin : F.Finite)
    (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ < 1 - q.2) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ ≤ κ * (1 - q.2) := by
  classical
  rcases (hfin.toFinset).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, zero_lt_one, fun q hq => ?_⟩
    have : q ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hq
    rw [he] at this
    exact absurd this (Finset.notMem_empty q)
  · obtain ⟨q₀, hq₀, hmax⟩ :=
      Finset.exists_max_image hfin.toFinset (fun q : Point => ‖q.1‖ / (1 - q.2)) hne
    have hq₀F : q₀ ∈ F := (Set.Finite.mem_toFinset hfin).1 hq₀
    obtain ⟨_, hs₀⟩ := hF q₀ hq₀F
    have ht₀ : 0 < 1 - q₀.2 := lt_of_le_of_lt (norm_nonneg _) hs₀
    refine ⟨‖q₀.1‖ / (1 - q₀.2), div_nonneg (norm_nonneg _) ht₀.le,
      (div_lt_one ht₀).2 hs₀, fun q hq => ⟨(hF q hq).1, ?_⟩⟩
    have hqt : 0 < 1 - q.2 := lt_of_le_of_lt (norm_nonneg _) (hF q hq).2
    have hle := hmax q ((Set.Finite.mem_toFinset hfin).2 hq)
    rw [div_le_iff₀ hqt] at hle
    exact hle

/-- **Facts within a tilt `κ < 1` eventually admit a sliding cell, for good.** Along a slide run
whose rates lie in `[ε, 1]` (`ε > 0`), a present cell is admitted, from some moment on, by every
set of facts of the cone within a tilt `κ < 1` from A (the apex itself is allowed as a fact; it
pairs to zero with everything). Combined with `slide_run_admits`, once admitted it stays. The facts
do nothing to the cell: it is the slide that brings it in. -/
theorem slide_eventually_admitted {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (hεr : ∀ i, ε ≤ rate l i)
    {F : Set Point} {κ : ℝ} (hκ1 : κ < 1)
    (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ ≤ κ * (1 - q.2)) :
    ∃ N, ∀ n, N ≤ n → Admits F (C.place l n) := by
  have hs : 0 < 1 - (C.place l 0).height := by linarith [C.height_lt_one l 0]
  have hpos : 0 < (1 - κ) * (1 - (C.place l 0).height) := mul_pos (by linarith) hs
  have hev := (h.departure_tendsto_zero hl hr hε hεr).eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => admits_of_tilt hF ?_⟩
  have hd := hN n hn
  have hd0 := C.departure_nonneg l n
  have hh := h.height_eq hl n
  rw [toPoint_axisDist]
  show κ * (C.place l n).axisDist ≤ 1 - (C.place l n).height
  rw [axisDist_split (C.place l n), hh]
  nlinarith [mul_le_mul_of_nonneg_right hκ1.le hd0]

/-- ADDED candidate encoding, adopts nothing. The surface place at height `z` on the side opposite
direction `θ`. -/
def oppSurface (θ : Real.Angle) (z : ℝ) : Point := ((-(1 - z)) • dirVec θ, z)

theorem oppSurface_mem_cone (θ : Real.Angle) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    oppSurface θ z ∈ cone := by
  refine ⟨h0, h1, ?_⟩
  show ‖(-(1 - z)) • dirVec θ‖ ≤ 1 - z
  rw [norm_smul, norm_dirVec, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), mul_one]

/-- The pairing of the opposite surface fact with a place in direction `θ` is minus its depth
below A times the place's departure. -/
lemma pair_oppSurface (z : ℝ) (P : Place) :
    pair (fromA (oppSurface P.direction z)) (fromA (toPoint P)) = -(1 - z) * P.departure := by
  rw [pair_toPoint]
  simp only [oppSurface, real_inner_smul_left, inner_dirVec_self]
  unfold Place.departure coneRadius
  ring

/-- **A fact on the surface never admits the sliding cell opposite it.** Along a slide run with
rates in `[0, 1)`, a present cell that starts off the surface is excluded, at every moment, by the
surface fact at any height below A on the side opposite its (fixed) direction. -/
theorem surfaceFact_never_admits {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Ico (0 : ℝ) 1) (hd : 0 < (C.place l 0).departure) {z : ℝ}
    (hz : z < 1) (n : ℕ) : ¬ Admits {oppSurface (C.place l 0).direction z} (C.place l n) := by
  intro hA
  have := hA _ (mem_singleton _)
  rw [← h.direction_eq hl n, pair_oppSurface] at this
  have hdn := h.departure_pos hl hr hd n
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - z) hdn]

/-! ## 5. Edges: where a fact's boundary meets the cone -/

/-- **The edges never meet iff the fact is strictly inside** ("edges" read, by the agent, as a
fact's half-space boundary against the cone). For a fact of the cone, its pairing
with every place of the cone below A's height is strictly positive exactly when the fact is
strictly inside the cone (off the surface). A fact on the surface pairs to zero with the surface
line opposite it; A itself as a fact pairs to zero with everything. -/
theorem edges_never_meet_iff {q : Point} (hq : q ∈ cone) :
    (∀ p ∈ cone, p.2 < 1 → 0 < pair (fromA q) (fromA p)) ↔ ‖q.1‖ < 1 - q.2 := by
  obtain ⟨hq0, hq1, hqx⟩ := hq
  constructor
  · intro H
    by_contra hn
    push Not at hn
    have he : ‖q.1‖ = 1 - q.2 := le_antisymm hqx hn
    rcases hq1.lt_or_eq with hlt | heq
    · have hp : ((-q.1, q.2) : Point) ∈ cone := ⟨hq0, hq1, by simp only [norm_neg]; exact hqx⟩
      have := H _ hp hlt
      simp only [pair, fromA, inner_neg_right, real_inner_self_eq_norm_sq, he] at this
      linarith
    · have hp : ((0, 0) : Point) ∈ cone := ⟨le_rfl, zero_le_one, by simp⟩
      have := H _ hp (by norm_num)
      simp only [pair, fromA, inner_zero_right, heq] at this
      linarith
  · intro hs p hp hp1
    obtain ⟨_, _, hpx⟩ := hp
    change 0 < inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
    have h1 := abs_real_inner_le_norm q.1 p.1
    have h2 := neg_abs_le (inner ℝ q.1 p.1)
    have h3 : ‖q.1‖ * ‖p.1‖ ≤ ‖q.1‖ * (1 - p.2) := mul_le_mul_of_nonneg_left hpx (norm_nonneg _)
    have h4 : 0 < (1 - q.2 - ‖q.1‖) * (1 - p.2) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- A cell excluded by facts of the cone is strictly off the surface. -/
theorem excluded_off_surface {F : Set Point} (hF : F ⊆ cone) {P : Place} (hP : P.Outside)
    (h : ¬ Admits F P) : 0 < P.departure := by
  rcases (P.departure_nonneg hP).lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (cone_subset_factDual hF ((toPoint_mem_cone_iff P hP).2 heq.symm)) h

/-- **Exclusion without contact.** Along a slide run with rates in `[ε, 1)`, a present cell that
starts off the surface never enters the cone, yet, for any finite set of facts strictly inside the
cone, it is admitted from some moment on and stays admitted. Off-axis facts exclude cells inside
the cylinder (`offAxis_fact_excludes`), so the admission is not vacuous. Both halves are properties
of the slide, which ignores the facts: this shows exclusion acting across the gap without contact,
not any influence of the facts on the dynamics. -/
theorem exclusion_without_contact {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i, ε ≤ rate l i ∧ rate l i < 1) (hd : 0 < (C.place l 0).departure)
    {F : Set Point} (hfin : F.Finite) (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ < 1 - q.2) :
    (∀ n, toPoint (C.place l n) ∉ cone) ∧ ∃ N, ∀ n, N ≤ n → Admits F (C.place l n) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have hpos := h.departure_pos hl (fun i => ⟨hε.le.trans (hr i).1, (hr i).2⟩) hd n
    rw [toPoint_mem_cone_iff _ (C.outside l n)] at hn
    linarith
  · obtain ⟨κ, -, hκ1, hκ⟩ := exists_tilt_bound hfin hF
    exact slide_eventually_admitted h hl (fun i => ⟨hε.le.trans (hr i).1, (hr i).2.le⟩) hε
      (fun i => (hr i).1) hκ1 hκ

/-! ## 6. One pairing, two sides: the dual of the facts and §2a's interior -/

/-- **Pointwise symmetry.** A place is in one fact's half-space iff the fact is in the place's. -/
theorem factDual_singleton_symm (p q : Point) : p ∈ factDual {q} ↔ q ∈ factDual {p} := by
  simp only [factDual, mem_singleton_iff, forall_eq, mem_ofPred_eq]
  rw [Interior.pair_comm]

/-- **A cell is admitted by facts of the cone iff every fact lies in the interior accounted from
that cell** (§2a's `exprInterior` of the one place). -/
theorem mem_factDual_iff_subset_exprInterior {F : Set Point} (hF : F ⊆ cone) (p : Point) :
    p ∈ factDual F ↔ F ⊆ exprInterior {p} := by
  constructor
  · intro h q hq
    refine ⟨hF hq, fun x hx => ?_⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact h q hq
  · intro h q hq
    exact (h hq).2 p (mem_singleton p)

/-- **The two sides of one pairing.** For facts of the cone and any configuration `P`: every place
of `P` is admitted by the facts iff every fact lies in the interior accounted from `P`. -/
theorem accord_iff {F : Set Point} (hF : F ⊆ cone) (P : Set Point) :
    P ⊆ factDual F ↔ F ⊆ exprInterior P := by
  constructor
  · intro h q hq
    exact ⟨hF hq, fun p hp => h hp q hq⟩
  · intro h p hp q hq
    exact (h hq).2 p hp

/-- The same, for a configuration of cells at a moment. -/
theorem cells_accord_iff {Label M : Type*} (C : Cells Label M) (s : M) {F : Set Point}
    (hF : F ⊆ cone) : C.placesAt s ⊆ factDual F ↔ F ⊆ exprInterior (C.placesAt s) :=
  accord_iff hF _

/-- The interior accounted from a configuration is the largest set of facts of the cone that
admits it. -/
theorem subset_factDual_exprInterior (P : Set Point) : P ⊆ factDual (exprInterior P) :=
  fun _ hp _ hq => hq.2 _ hp

theorem subset_exprInterior_factDual {F : Set Point} (hF : F ⊆ cone) :
    F ⊆ exprInterior (factDual F) :=
  fun q hq => ⟨hF hq, fun _ hp => hp q hq⟩

/-- **The interior residual is where a fact would exclude a present cell.** A place of the cone is
in §2a's interior residual of `P` iff a fact placed there would exclude some place of `P`. -/
theorem mem_interiorResidual_iff (P : Set Point) (q : Point) :
    q ∈ cone \ exprInterior P ↔ q ∈ cone ∧ ∃ p ∈ P, p ∉ factDual {q} := by
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hn ⟨hq, fun p hp => (hcon p hp) q (mem_singleton q)⟩
  · rintro ⟨hq, p, hp, hn⟩
    refine ⟨hq, fun hI => hn ?_⟩
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact hI.2 p hp

/-! ## 7. A law that reads the dual (the agent's candidate) -/

/-- ADDED candidate encoding, adopts nothing. **Orient step**: a cell already admitted by the facts
`F` (those of the version it holds) stays where it is; otherwise it slides at rate `r`. -/
def orientStep (F : Set Point) (r : ℝ) (P : Place) : Place := by
  classical
  exact if Admits F P then P else slideBy r P

theorem orientStep_of_admits {F : Set Point} {r : ℝ} {P : Place} (h : Admits F P) :
    orientStep F r P = P := by
  unfold orientStep; simp [h]

theorem orientStep_of_not {F : Set Point} {r : ℝ} {P : Place} (h : ¬ Admits F P) :
    orientStep F r P = slideBy r P := by
  unfold orientStep; simp [h]

/-- The orient step keeps a cell inside the cylinder. -/
theorem orientStep_inWall (F : Set Point) (r : ℝ) {P : Place} (hP : InWall P) :
    InWall (orientStep F r P) := by
  by_cases h : Admits F P
  · rw [orientStep_of_admits h]; exact hP
  · rw [orientStep_of_not h]; exact slideBy_inWall r hP

/-- The orient step never takes a cell out of any dual (of facts no higher than A), whichever
version it reads. -/
theorem orientStep_admits (F : Set Point) {G : Set Point} (hG : ∀ q ∈ G, q.2 ≤ 1) (r : ℝ)
    {P : Place} (hP : P.Outside) (h : Admits G P) : Admits G (orientStep F r P) := by
  by_cases hF : Admits F P
  · rw [orientStep_of_admits hF]; exact h
  · rw [orientStep_of_not hF]; exact slideBy_admits hG r hP h

/-- **Staleness changes motion under the orient step.** The cell at half height, direction 0, axis
distance 3/4 (inside the cylinder) rests if it holds the empty version and moves if it holds the
version with the fact `qOpp`, at every rate in `(0, 1]`. -/
theorem stale_rests_current_moves {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    InWall (basePlace 0) ∧ orientStep ∅ r (basePlace 0) = basePlace 0 ∧
      orientStep {qOpp} r (basePlace 0) ≠ basePlace 0 := by
  refine ⟨basePlace_inWall 0, orientStep_of_admits (by simp [Admits, factDual_empty]), ?_⟩
  rw [orientStep_of_not qOpp_excludes_dir0]
  intro he
  have hd := congrArg Place.departure he
  rw [slideBy_departure ⟨hr.1.le, hr.2⟩, basePlace_departure] at hd
  linarith [hr.1]

end

end ObeliskV1.InsideToOutside
