import ObeliskV6.Analysis.V1.Expressionspace
import ObeliskV6.Analysis.V1.DepartureMeasures
import ObeliskV6.Analysis.V1.GatedSlide
import ObeliskV6.Analysis.V1.VersionReadings2

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CylinderModel.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cylinder as an invariant of the model

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. The laws checked here (those of
`SlideLaw`, `GatedSlide`, `VersionCandidates` and `VersionReadings2`) move a cell's place between
moments, and the invariance results below are about those moving `ModelCells`;
`FixedCells.slide_fixed_iff` shows that the only fixed histories the slide admits never move. So
these results describe cells that move, a basis W-090 withdrew. They stand as mathematics under that
assumption, not as theory; whether any of them can be re-read as a change in what fixed places carry
is not decided here (see `FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound carried by `ModelCells` (= `Expressionspace.WallCells`, its field `inside_wall`) is an
assumption of the results that use it, not a rule of the model. The results stand as mathematics
under that assumption. For a point on or outside the cone, both arms of an agent's encoding of his
statement of the right-angle law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding;
his statement is a statement, not a ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`)
reach the cone exactly when the point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A
separate matter, not about the cylinder bound: whether a cast from expressionspace onto the cone may
land on "nothing" stays unruled. Will, typed in another session and relayed verbatim (a ledger row,
not an approval): [the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

Session 62d1a55c, 2026-11-10, no tracker issue (Will's rules for this work do not use the
tracker). Run folder `records/runs/20261110-cylinder-invariant/`. Outside the build root: build it
with `lake build ObeliskV1.CylinderModel`; axioms in `check/CylinderModelAxioms.lean`.

## What is Will's: a ruling

Ledger row `dec-20261110-cylinder-is-invariant`, verbatim:

> [the owner's words; kept in the source repository]

The cylinder is `Obelisk.cylinder` (Geometry.lean): the straight cylinder of radius 1 rising from
the cone's bottom edge up to A's height. Expressionspace, where cells sit, is inside it. **That
cells sit inside the cylinder is his ruling.**

**Not decided by the ruling, and kept open here.** (i) Whether the cone's surface belongs to
expressionspace (`Expressionspace.InWall`: on or outside the cone) or to the project
(`Expressionspace.InWallStrict`: strictly off it). This module uses `InWall`, the wider reading,
because it is the one that contains the other; nothing here decides the question. The cylinder
bound itself (axis distance at most 1) is kept or broken by each law the same way under either
reading; whether a law keeps cells strictly off the surface is a separate question not treated
here (a slide at rate 1, for instance, lands on the surface). (ii) Whether anything other than cells (drawn
regions, the gap) is confined to the cylinder.

**Work Will has killed.** Scope change relayed by the head, Will verbatim: [the owner's words; kept in the source repository] What is killed
and archived is the tent and the envelope measurement basis: the drawing rules (tent, sector,
sweep) and the drawn-volume results built on them. The drawn-volume results of the modules
imported here (`SlideLaw` §3–4, `GatedSlide`'s volume and gap restatements, `VersionCandidates`
§6, the `*_can_raise` and `*_volume_le` results of `VersionReadings2`, `Expressionspace` §3, §5
onward, `MoveKinds`' drawing columns) belong to that killed work. They remain in their files
untouched; nothing here builds on them, and this module proves nothing about drawings or drawn
volumes.

**Not killed: L3, V, the State Law and H1 are unchanged.** Will's correction, verbatim: [the owner's words; kept in the source repository] This module proves nothing about L3, V, the State
Law or H1; that is a matter of scope, not a change to them.

## What is the agent's

Every definition below is an **ADDED encoding, adopts nothing**, except that the domain
`ModelCells` encodes the ruling above (its one added field, the cylinder bound, is his; the use
of `InWall` for the surface question is the agent's choice and decides nothing). The laws checked
here are the agent's candidate laws of the earlier modules (`SlideLaw`, `GatedSlide`,
`VersionCandidates`, `VersionReadings2`); none is adopted. Every theorem is a research consequence
with proof status only.

## Results (plain words)

1. **Domain.** `ModelCells` (= `Expressionspace.WallCells`): cells whose distance from the axis
   is at most 1 at every moment. Every cell's point lies in `cylinder` (`toPoint_mem_cylinder`),
   and the configuration at every moment lies in it (`placesAt_subset_cylinder`).
2. **Laws.** One-step facts: the slide, the aim step toward an in-cylinder target, the clipped
   slide, and the straight-in surface point all keep a cell inside. Runs: every law keeps every
   present cell inside at every moment from an inside start: the slide (`slide_inWall`), the gated
   slide (`gated_inWall`), the target law with targets inside (`target_inWall`), the aim law
   (`aim_inWall`), the cone rule (`coneRule_inWall`, no hypothesis), strength (`strength_inWall`),
   nothing (`nothing_inWall`), agents when every present cell has exactly one mover
   (`agents_inWall`), the labelled prevailing-agent rule (`prevail_inWall`), dormant
   (`dormant_inWall`), constraint (`constraint_inWall`, no hypothesis), ranking top when the chosen
   move keeps a cell inside (`rankTop_inWall`). These conclude for present cells only; only the
   constructed runs (`runModel`, `tRunModel`, absent labels parked at `restCell`) are shown to be
   `ModelCells`. Runs exist as model cells wherever the old module
   had existence (`exists_slide_model_run`, `exists_gated_model_run`, `exists_target_model_run`,
   `exists_rankTop_model_run`).
   **Leaving the cylinder.** Three laws can take a cell out, each with a run from an inside start:
   the aim law with a target outside (`aim_can_leave`), reading (A) on a cell with two movers,
   where the law is silent (`agents_can_leave`), and reading (E) with the move map `hMv`, whose
   outward move leaves from every cell (`rankTop_hMv_leaves`, `rankTop_hMv_can_leave`).
3. **Witness positions.** Inside: `SlideLaw.restCell`, `StaleFactspace.basePlace` (and
   `twoCells`, as `twoCellsModel`), `wQ`, `cfLow`, `cfPat`, every place of `cfRun`, `cP`, every
   place of `cRun`. Outside: `GatedSlide.witnessPlace`, re-proved inside as
   `unpersuadable_not_invariant_inWall`; `VersionReadings2.outPlace` of every cell.
4. **Departure in the model.** Departure at most height (`departure_le_height`); the room measure
   in `[0, 1]` and the cone measure in `[0, h/(1-h)]` (`relDepRoom_mem`, `relDepCone_mem`); under
   the slide, a model cell off the surface keeps a departure in `(0, h]` at every moment and, with
   rates bounded below, its departure tends to 0 (`slide_departure_in_model`).
-/

namespace ObeliskV1.CylinderModel

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.SlideLaw
  ObeliskV1.Factspace ObeliskV1.VersionCandidates ObeliskV1.VersionReadings2 Set Filter Topology

noncomputable section

/-! ## 1. The model's cell domain -/

/-- **The model's cells** (the ruling `dec-20261110-cylinder-is-invariant`): cells (`Cells`, on
or outside the cone, below A) every one of which is within distance 1 of the axis, inside
`cylinder`, at every moment. It is `Expressionspace.WallCells`. The surface question is not
decided by it (see the header).
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The cylinder bound of `ModelCells` is an assumption of the results that use it, not
a rule of the model; see the module header.) -/
abbrev ModelCells (Label M : Type*) := WallCells Label M

namespace ModelCells

variable {Label M : Type*} (C : ModelCells Label M)

/-- Every cell of the model is inside the wall (a cell within distance 1 of the axis). -/
theorem inWall (l : Label) (s : M) : InWall (C.place l s) := WallCells.inWall C l s

/-- **Every cell's point lies in the cylinder**, at every moment (present or not). -/
theorem toPoint_mem_cylinder (l : Label) (s : M) : toPoint (C.place l s) ∈ cylinder :=
  exprRegion_subset_cylinder ((toPoint_mem_exprRegion_iff _).2 (C.inWall l s))

/-- The configuration at every moment lies in the cylinder. -/
theorem placesAt_subset_cylinder (s : M) : C.toCells.placesAt s ⊆ cylinder :=
  (WallCells.placesAt_subset C s).trans exprRegion_subset_cylinder

end ModelCells

/-- A cell inside the wall has its point in the cylinder. -/
theorem InWall.toPoint_mem_cylinder {P : Place} (hP : InWall P) : toPoint P ∈ cylinder :=
  exprRegion_subset_cylinder ((toPoint_mem_exprRegion_iff _).2 hP)

/-! ## 2. One step: which steps keep a cell inside -/

/-- The slide at any rate (in range or not) keeps a cell inside. -/
theorem slideBy_inWall (r : ℝ) {P : Place} (hP : InWall P) : InWall (slideBy r P) := by
  unfold slideBy
  split_ifs with hr
  · exact mvSlide_inWall hP
  · exact hP

/-- The aim step toward a target inside keeps a cell inside, at any rate. -/
theorem aimBy_inWall (r : ℝ) {T P : Place} (hP : InWall P) (hT : InWall T) :
    InWall (aimBy r T P) := by
  refine ⟨aimBy_isCell r hP.1 hT.1, ?_⟩
  by_cases hr : r ∈ Icc (0 : ℝ) 1
  · rw [aimBy_axisDist hr]
    nlinarith [mul_le_mul_of_nonneg_left hP.2 (sub_nonneg.2 hr.2),
      mul_le_mul_of_nonneg_left hT.2 hr.1]
  · simp only [aimBy, hr, dite_false]; exact hP.2

/-- The surface point at a cell's own height and direction is inside. -/
theorem surfPlace_inWall {P : Place} (hP : IsCell P) : InWall (surfPlace P) :=
  ⟨surfPlace_isCell hP, by show 1 - P.height ≤ 1; linarith [P.height_mem.1]⟩

/-- `SlideLaw.restCell` (height 0, axis distance 1, on the cone's bottom edge) is inside. -/
theorem restCell_inWall : InWall restCell := ⟨restCell_isCell, le_rfl⟩

/-- The clipped slide of reading (C) keeps a cell inside (it is a slide). -/
theorem clipBy_inWall (r φ : ℝ) {P : Place} (hP : InWall P) : InWall (clipBy r φ P) :=
  slideBy_inWall _ hP

/-- Reading (E)'s outward move `outPlace` takes every cell outside the cylinder. -/
theorem outPlace_not_inWall {P : Place} (hP : IsCell P) : ¬ InWall (outPlace P) := by
  intro h
  have h2 : P.axisDist + 1 ≤ 1 := h.2
  linarith [hP.axisDist_pos]

/-! ## 3. Runs: the generic propagation -/

/-- If presence never changes and each present cell's step keeps it inside, a start with every
present cell inside stays inside at every moment. -/
theorem inWall_of_step {Label : Type*} {C : Cells Label ℕ}
    (hpres : ∀ n, C.present (n + 1) = C.present n)
    (hstep : ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) → InWall (C.place l (n + 1)))
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro l hl
    have hl' : l ∈ C.present n := by rw [← hpres n]; exact hl
    exact hstep n l hl' (ih l hl')

/-! ## 4. Each law keeps the cylinder (or a counterexample) -/

section Laws

variable {Label V : Type*} {C : Cells Label ℕ}

/-- **The slide law keeps the cylinder.** -/
theorem slide_inWall {rate : Label → ℕ → ℝ} (h : FollowsSlide C rate)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  inWall_of_step (fun n => (h n).1)
    (fun _ _ hl hw => by rw [h.place_succ hl]; exact slideBy_inWall _ hw) h0

/-- **The gated slide keeps the cylinder** (it is a slide at the gated rate). -/
theorem gated_inWall {G : GatedSlide.GateInputs Label} {π : Label → ℕ → ℝ}
    (h : GatedSlide.FollowsGated G C π) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  slide_inWall h.toSlide h0

/-- **A target law keeps the cylinder when its targets for inside cells are inside.** -/
theorem target_inWall {tgt : TargetRule Label} {rate : Label → ℕ → ℝ} {S : StaleFactspace C V}
    (hT : ∀ k l P, InWall P → InWall (tgt k l P)) (h : FollowsTarget tgt rate C S)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  inWall_of_step (fun n => (h n).1)
    (fun n l hl hw => by rw [(h n).2 l hl]; exact aimBy_inWall _ hw (hT _ _ _ hw)) h0

/-- **Candidate (1), the aim law, keeps the cylinder when every aim is inside.** -/
theorem aim_inWall {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ} {S : StaleFactspace C V}
    (hA : ∀ k l, InWall (aim k l)) (h : FollowsAim aim rate C S)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  target_inWall (fun k l _ _ => hA k l) h h0

/-- **The cone rule keeps the cylinder**, with no hypothesis on targets. -/
theorem coneRule_inWall {rate : Label → ℕ → ℝ} {S : StaleFactspace C V}
    (h : FollowsTarget coneRule rate C S) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  target_inWall (fun _ _ _ hP => surfPlace_inWall hP.1) h h0

/-- **Candidate (2), strength, keeps the cylinder** (a slide). -/
theorem strength_inWall {f : ℕ → ℝ} {S : StaleFactspace C V} (h : FollowsStrength f C S)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  slide_inWall h h0

/-- **Candidate (3), nothing, keeps the cylinder** (a slide). -/
theorem nothing_inWall {rate : Label → ℕ → ℝ} {S : StaleFactspace C V}
    (h : FollowsNothing rate C S) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  slide_inWall h h0

/-- **Reading (A) keeps the cylinder when every present cell has exactly one mover** and every
target an agent gives is inside. (A cell with two movers is not constrained by the law; see
`agents_can_leave`.) The one-mover hypothesis is stated at moment 0; the proof carries it to
every moment through `FollowsAgents.present_eq` (presence never changes) and the fixed `moves`
map. -/
theorem agents_inWall {Agent : Type*} {moves : Agent → Set Label}
    {src : Agent → ℕ → Label → Place} {rate : Label → ℕ → ℝ}
    (hsrc : ∀ a n l, InWall (src a n l)) (hsole : ∀ l ∈ C.present 0, ∃ a, SolelyMovedBy moves a l)
    (h : FollowsAgents moves src rate C) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  inWall_of_step (fun n => (h n).1)
    (fun n l hl hw => by
      obtain ⟨a, ha⟩ := hsole l (by rw [← h.present_eq n]; exact hl)
      rw [h.place_succ hl ha]
      exact aimBy_inWall _ hw (hsrc a n l)) h0

/-- (A1)'s targets are inside when every pattern is inside. -/
theorem agentSrc_inWall {Agent : Type*} {cur : ℕ → ℕ} {pat : ℕ → Agent → Label → Place}
    (A : AgentVersions cur Agent) (hpat : ∀ k a l, InWall (pat k a l)) (a : Agent) (n : ℕ)
    (l : Label) : InWall (agentSrc pat A a n l) := hpat _ _ _

/-- (A2)'s targets are inside when every pattern is inside. -/
theorem cellSrc_inWall {Agent : Type*} {pat : ℕ → Agent → Label → Place} (S : StaleFactspace C V)
    (hpat : ∀ k a l, InWall (pat k a l)) (a : Agent) (n : ℕ) (l : Label) :
    InWall (cellSrc pat S a n l) := hpat _ _ _

/-- **The labelled prevailing-agent rule keeps the cylinder** when every target is inside. -/
theorem prevail_inWall {Agent : Type*} {prevail : Label → ℕ → Agent}
    {src : Agent → ℕ → Label → Place} {rate : Label → ℕ → ℝ}
    (hsrc : ∀ a n l, InWall (src a n l)) (h : FollowsPrevail prevail src rate C)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  inWall_of_step (fun n => (h n).1)
    (fun n l hl hw => by rw [(h n).2 l hl]; exact aimBy_inWall _ hw (hsrc _ _ _)) h0

/-- **Reading (B), dormant target, keeps the cylinder when every aim is inside.** -/
theorem dormant_inWall {dist : Label → ℕ → Prop} {aim : ℕ → Label → Place}
    {rate : Label → ℕ → ℝ} {S : StaleFactspace C V} (hA : ∀ k l, InWall (aim k l))
    (h : FollowsDormant dist aim rate C S) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  inWall_of_step (fun n => (h n).1)
    (fun n l hl hw => by
      by_cases he : Engaged dist l n
      · rw [((h n).2 l hl).1 he]; exact aimBy_inWall _ hw (hA _ _)
      · rw [((h n).2 l hl).2 he]; exact slideBy_inWall _ hw) h0

/-- **Reading (C), constraint, keeps the cylinder**, with no hypothesis (a slide). -/
theorem constraint_inWall {floor : ℕ → ℝ → Real.Angle → ℝ} {rate : Label → ℕ → ℝ}
    {S : StaleFactspace C V} (h : FollowsConstraint floor rate C S)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  slide_inWall h h0

/-- **Reading (E), ranking top, keeps the cylinder exactly when the chosen move does**: here, if
the move map takes every inside cell to an inside place. (`rankTop_hMv_leaves`: with an outward
move it does not.) -/
theorem rankTop_inWall {mv : TargetRule Label} {S : StaleFactspace C V}
    (hmv : ∀ k l P, InWall P → InWall (mv k l P)) (h : FollowsRankTop mv C S)
    (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  target_inWall hmv h h0

/-- **Reading (E) with `hMv` leaves the cylinder**: a present cell holding version 0 at moment `n`
is outside at `n + 1`, wherever it was. Stated for version 0 only (the version `hMv` maps to the
outward move); a cell holding a later version moves to the surface and stays inside. -/
theorem rankTop_hMv_leaves {S : StaleFactspace C V} (h : FollowsRankTop hMv C S) {l : Label}
    {n : ℕ} (hl : l ∈ C.present n) (h0 : S.held l n = 0) : ¬ InWall (C.place l (n + 1)) := by
  rw [rankTop_place_succ h hl, show hMv (S.held l n) l (C.place l n) = outPlace (C.place l n) by
    simp [hMv, h0]]
  exact outPlace_not_inWall (SlideLaw.place_isCell C l n)

end Laws

/-! ### Counterexample runs (agent's numbers) -/

/-- `StaleFactspace.basePlace d` (height 1/2, axis distance 3/4) is inside. -/
theorem basePlace_inWall (d : Real.Angle) : InWall (basePlace d) :=
  ⟨⟨basePlace_outside d, by show (1 / 2 : ℝ) < 1; norm_num⟩, by
    show (3 / 4 : ℝ) ≤ 1; norm_num⟩

theorem basePlace_departure (d : Real.Angle) : (basePlace d).departure = 1 / 4 := by
  show (3 / 4 : ℝ) - coneRadius (1 / 2) = 1 / 4; norm_num [coneRadius]

/-- ADDED (construction only): a one-label cell history standing at `restCell`, used only to
carry a version record into `exists_target_run`. -/
def restRun : Cells Unit ℕ :=
  runCells (fun _ _ => 0) Set.univ (fun _ => restCell) (fun _ _ => restCell_isCell)

/-- **The aim law can leave the cylinder** when an aim is outside: a run from an inside start
(`basePlace 0`) toward `MoveKinds.downPl` (axis distance 2) at rate 1 is outside at moment 1.
`downPl` is used only as a place outside the wall; nothing about the drawn-volume result it was
built for is used. -/
theorem aim_can_leave :
    ∃ (C : Cells Unit ℕ) (S : StaleFactspace C ℕ),
      FollowsAim (fun _ _ => downPl) (fun _ _ => 1) C S ∧ C.present 0 = Set.univ ∧
      InWall (C.place () 0) ∧ ¬ InWall (C.place () 1) := by
  obtain ⟨C, S, -, -, -, hf, hp, hpl⟩ :=
    exists_target_run (tgt := aimRule (fun (_ : ℕ) (_ : Unit) => downPl))
      (fun _ _ _ _ => downPl_isCell) (fun _ _ => 1)
      (frozenAt0 restRun (id : ℕ → ℕ) id monotone_id (fun _ _ => False)) Set.univ
      (fun _ => basePlace 0) (fun _ _ => (basePlace_inWall 0).1)
  have hmem : () ∈ C.present 0 := by rw [hp]; trivial
  refine ⟨C, S, hf, hp, by rw [hpl () trivial]; exact basePlace_inWall 0, ?_⟩
  have e : C.place () 1 = downPl := by
    rw [(hf 0).2 () hmem]; exact aimBy_one _ _
  rw [e]; exact downPl_not_inWall

/-- ADDED (witness): one cell at `basePlace 0` at moment 0 and at `MoveKinds.downPl` (axis
distance 2) at every later moment. -/
def leaveCells : Cells Unit ℕ where
  place _ n := if n = 0 then basePlace 0 else downPl
  present _ := Set.univ
  outside _ n := by
    split_ifs
    · exact basePlace_outside 0
    · exact downPl_isCell.1
  height_lt_one _ n := by
    split_ifs
    · exact (basePlace_inWall 0).1.2
    · exact downPl_isCell.2

/-- **Reading (A) can leave the cylinder on a cell with two movers**: the law constrains only
cells with exactly one mover, so a run in which both agents move the one cell may take it out.
(The silence of the definition, as in `conflict_underdetermined`: the law's clause never fires
on this cell, so any path at all satisfies it; not a finding about the theory.) -/
theorem agents_can_leave (src : Bool → ℕ → Unit → Place) (rate : Unit → ℕ → ℝ) :
    FollowsAgents cfMoves src rate leaveCells ∧ InWall (leaveCells.place () 0) ∧
      ¬ InWall (leaveCells.place () 1) :=
  ⟨fun _ => ⟨rfl, fun l _ a ha => absurd ha (cf_not_solely a l)⟩, basePlace_inWall 0,
    downPl_not_inWall⟩

/-- **Reading (E) with `hMv` leaves the cylinder, on a run**: from the inside start `basePlace 0`,
holding version 0, the cell is outside at moment 1 (version 0 only, as `rankTop_hMv_leaves`). -/
theorem rankTop_hMv_can_leave :
    ∃ (C : Cells Unit ℕ) (S : StaleFactspace C ℕ), FollowsRankTop hMv C S ∧
      C.present 0 = Set.univ ∧ InWall (C.place () 0) ∧ ¬ InWall (C.place () 1) := by
  obtain ⟨C, S, hh, hf, hp, hpl⟩ :=
    exists_rankTop_run (frozenAt0 restRun (id : ℕ → ℕ) (fun _ => 0) monotone_const
      (fun _ _ => False)) Set.univ (fun _ => basePlace 0) (fun _ _ => (basePlace_inWall 0).1)
  have hmem : () ∈ C.present 0 := by rw [hp]; trivial
  refine ⟨C, S, hf, hp, by rw [hpl () trivial]; exact basePlace_inWall 0,
    rankTop_hMv_leaves hf hmem ?_⟩
  rw [hh]; rfl

/-! ## 5. Runs exist as model cells -/

section Existence

variable {Label V : Type*}

theorem runPlace_inWall (rate : Label → ℕ → ℝ) (P0 : Label → Place) {l : Label}
    (hP : InWall (P0 l)) (n : ℕ) : InWall (runPlace rate P0 l n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact slideBy_inWall _ ih

/-- ADDED (construction): the slide run of `SlideLaw.runCells` as model cells (labels not present
sit at `restCell`, which is inside). -/
def runModel (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, InWall (P0 l)) : ModelCells Label ℕ where
  toCells := runCells rate S P0 (fun l hl => (hP0 l hl).1)
  inside_wall l n := by
    by_cases hl : l ∈ S
    · rw [runCells_place rate S P0 _ hl]; exact (runPlace_inWall rate P0 (hP0 l hl) n).2
    · have e : (runCells rate S P0 (fun l hl => (hP0 l hl).1)).place l n = restCell := by
        simp [runCells, hl]
      rw [e]; exact restCell_inWall.2

/-- **Slide runs exist as model cells**, from any start whose present places are inside. -/
theorem exists_slide_model_run (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, InWall (P0 l)) :
    ∃ C : ModelCells Label ℕ, FollowsSlide C.toCells rate ∧ C.present 0 = S ∧
      ∀ l ∈ S, C.place l 0 = P0 l :=
  ⟨runModel rate S P0 hP0, runCells_follows rate S P0 (fun l hl => (hP0 l hl).1), rfl,
    fun _ hl => runCells_place rate S P0 (fun l hl => (hP0 l hl).1) hl 0⟩

/-- **Gated runs exist as model cells.** -/
theorem exists_gated_model_run (G : GatedSlide.GateInputs Label) (S : Set Label)
    (P0 : Label → Place) (hP0 : ∀ l ∈ S, InWall (P0 l)) (π0 : Label → ℝ) :
    ∃ (C : ModelCells Label ℕ) (π : Label → ℕ → ℝ), GatedSlide.FollowsGated G C.toCells π ∧
      C.present 0 = S ∧ (∀ l ∈ S, C.place l 0 = P0 l) ∧ ∀ l, π l 0 = π0 l := by
  refine ⟨runModel (GatedSlide.gateRate G (GatedSlide.piRun G π0)) S P0 hP0,
    GatedSlide.piRun G π0, fun n => ?_, rfl,
    fun l hl => runCells_place _ S P0 (fun l hl => (hP0 l hl).1) hl 0, fun l => rfl⟩
  exact ⟨rfl, fun l => rfl, fun l hl => (runCells_follows _ S P0 (fun l hl => (hP0 l hl).1) n).2 l hl⟩

theorem tRunPlace_inWall {tgt : TargetRule Label} (hw : ∀ k l P, InWall P → InWall (tgt k l P))
    (rate : Label → ℕ → ℝ) (held : Label → ℕ → ℕ) (P0 : Label → Place) {l : Label}
    (hP : InWall (P0 l)) (n : ℕ) : InWall (tRunPlace tgt rate held P0 l n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact aimBy_inWall _ ih (hw _ _ _ ih)

/-- ADDED (construction): the target-law run of `VersionCandidates.tRunCells` as model cells. -/
def tRunModel {tgt : TargetRule Label} (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P))
    (hw : ∀ k l P, InWall P → InWall (tgt k l P)) (rate : Label → ℕ → ℝ)
    (held : Label → ℕ → ℕ) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, InWall (P0 l)) : ModelCells Label ℕ where
  toCells := tRunCells htgt rate held Sset P0 (fun l hl => (hP0 l hl).1)
  inside_wall l n := by
    by_cases hl : l ∈ Sset
    · rw [tRunCells_place htgt rate held Sset P0 _ hl]
      exact (tRunPlace_inWall hw rate held P0 (hP0 l hl) n).2
    · have e : (tRunCells htgt rate held Sset P0 (fun l hl => (hP0 l hl).1)).place l n =
          restCell := by simp [tRunCells, hl]
      rw [e]; exact restCell_inWall.2

/-- **Target-law runs exist as model cells**, for every target rule that keeps inside cells
inside, every rate and every version record. -/
theorem exists_target_model_run {tgt : TargetRule Label}
    (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P)) (hw : ∀ k l P, InWall P → InWall (tgt k l P))
    (rate : Label → ℕ → ℝ) {C₀ : Cells Label ℕ} (S₀ : StaleFactspace C₀ V) (Sset : Set Label)
    (P0 : Label → Place) (hP0 : ∀ l ∈ Sset, InWall (P0 l)) :
    ∃ C : ModelCells Label ℕ, ∃ S : StaleFactspace C.toCells V, S.held = S₀.held ∧
      S.persuaded = S₀.persuaded ∧ S.cur = S₀.cur ∧ FollowsTarget tgt rate C.toCells S ∧
      C.present 0 = Sset ∧ ∀ l ∈ Sset, C.place l 0 = P0 l :=
  ⟨tRunModel htgt hw rate S₀.held Sset P0 hP0, S₀.transport _, rfl, rfl, rfl,
    tRunCells_follows htgt rate S₀ Sset P0 (fun l hl => (hP0 l hl).1), rfl,
    fun _ hl => tRunCells_place htgt rate S₀.held Sset P0 (fun l hl => (hP0 l hl).1) hl 0⟩

/-- **Ranking-top runs exist as model cells** for every move map that keeps inside cells inside. -/
theorem exists_rankTop_model_run {mv : TargetRule Label}
    (hmc : ∀ k l P, IsCell P → IsCell (mv k l P)) (hw : ∀ k l P, InWall P → InWall (mv k l P))
    {C₀ : Cells Label ℕ} (S₀ : StaleFactspace C₀ V) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, InWall (P0 l)) :
    ∃ C : ModelCells Label ℕ, ∃ S : StaleFactspace C.toCells V, S.held = S₀.held ∧
      FollowsRankTop mv C.toCells S ∧ C.present 0 = Sset ∧ ∀ l ∈ Sset, C.place l 0 = P0 l := by
  obtain ⟨C, S, hh, -, -, hf, hp, hpl⟩ :=
    exists_target_model_run hmc hw (fun _ _ => 1) S₀ Sset P0 hP0
  exact ⟨C, S, hh, hf, hp, hpl⟩

theorem stepRunPlace_inWall {step : Label → ℕ → Place → Place}
    (hs : ∀ l n P, InWall P → InWall (step l n P)) {P0 : Label → Place}
    (h0 : ∀ l, InWall (P0 l)) (l : Label) (n : ℕ) : InWall (stepRunPlace step P0 l n) := by
  induction n with
  | zero => exact h0 l
  | succ n ih => exact hs l n _ ih

end Existence

/-! ## 6. Witness positions in the new modules -/

/-- `GatedSlide.witnessPlace` (height 0, axis distance 2) is **outside** the cylinder. -/
theorem witnessPlace_not_inWall : ¬ InWall GatedSlide.witnessPlace := by
  rintro ⟨-, h⟩; change (2 : ℝ) ≤ 1 at h; norm_num at h

/-- **"Unpersuadable" is not invariant, inside the model.** `GatedSlide.unpersuadable_not_invariant`
re-proved with model cells and the inside start `basePlace 0` (height 1/2, departure 1/4). -/
theorem unpersuadable_not_invariant_inWall :
    ∃ (C : ModelCells Unit ℕ) (π : Unit → ℕ → ℝ),
      GatedSlide.FollowsGated GatedSlide.witnessInputs C.toCells π ∧
      () ∈ C.present 0 ∧ π () 0 = 0 ∧ 0 < π () 1 ∧
      (C.place () 1).departure < (C.place () 0).departure ∧ C.place () 1 ≠ C.place () 0 := by
  obtain ⟨C, π, h, hS, hP, hπ⟩ := exists_gated_model_run GatedSlide.witnessInputs Set.univ
    (fun _ => basePlace 0) (fun _ _ => basePlace_inWall 0) (fun _ => 0)
  have hmem : () ∈ C.present 0 := by rw [hS]; trivial
  have h0 : π () 0 = 0 := hπ ()
  have h1 : 0 < π () 1 := by
    rw [h.pi_succ () 0, h0]
    exact GatedSlide.piNext_zero_pos_of_rest GatedSlide.witnessInputs_admissible
      (by norm_num [GatedSlide.witnessInputs]) (by norm_num [GatedSlide.witnessInputs])
  have hd : 0 < (C.place () 0).departure := by
    rw [hP () trivial, basePlace_departure]; norm_num
  have hlt := h.moves_after_unpersuadable GatedSlide.witnessInputs_admissible hmem h0 h1
    (by norm_num [GatedSlide.witnessInputs]) hd
  exact ⟨C, π, h, hmem, h0, h1, hlt, fun e => by rw [e] at hlt; exact lt_irrefl _ hlt⟩

/-- `StaleFactspace.twoCells` (two cells at `basePlace 0` and `basePlace π`) as model cells. -/
def twoCellsModel : ModelCells Bool ℕ where
  toCells := twoCells
  inside_wall l _ := by cases l <;> exact (basePlace_inWall _).2

theorem twoCellsModel_toCells : twoCellsModel.toCells = twoCells := rfl

/-- `VersionCandidates.wQ` (height 1/2, axis distance 3/5) is inside. -/
theorem wQ_inWall : InWall wQ := ⟨wQ_isCell, by show (3 / 5 : ℝ) ≤ 1; norm_num⟩

/-- `VersionReadings2.cfLow` (on the surface at height 1/4) is inside. -/
theorem cfLow_inWall : InWall cfLow := ⟨cfLow_isCell, by show (3 / 4 : ℝ) ≤ 1; norm_num⟩

theorem cfPat_inWall (k : ℕ) (a : Bool) (l : Unit) : InWall (cfPat k a l) := by
  unfold cfPat
  split_ifs
  · exact cfLow_inWall
  · exact surfPlace_inWall wQ_isCell

/-- Every place of `VersionReadings2.cfRun b` (the two-mover witness of
`conflict_underdetermined`) is inside, at every moment. -/
theorem cfRun_inWall (b : Bool) (n : ℕ) : InWall ((cfRun b).place () n) :=
  stepRunPlace_inWall (step := fun _ n P => aimBy (1 / 2) (agentSrc cfPat cfAV b n ()) P)
    (fun _ _ _ hP => aimBy_inWall _ hP (cfPat_inWall _ _ _)) (fun _ => wQ_inWall) () n

/-- `VersionReadings2.cP` (height 1/2, axis distance 1: on the cylinder's wall) is inside. -/
theorem cP_inWall : InWall cP := ⟨cP_isCell, le_rfl⟩

/-- Every place of `VersionReadings2.cRun a b` (the witnesses of `constraint_stale_stalls` and
`constraint_current_stalls`) is inside, at every moment. -/
theorem cRun_inWall (a b : ℝ) (l : Bool) (n : ℕ) : InWall ((cRun a b).place l n) :=
  stepRunPlace_inWall
    (step := fun l n P => clipBy (1 / 2) (wFloor a b (wSF.held l n) P.height P.direction) P)
    (fun _ _ _ hP => clipBy_inWall _ _ hP) (fun _ => cP_inWall) l n

/-! ## 7. Departure in the model -/

namespace ModelCells

variable {Label M : Type*} (C : ModelCells Label M)

/-- **Departure is at most height** for every model cell at every moment. -/
theorem departure_le_height (l : Label) (s : M) :
    (C.place l s).departure ≤ (C.place l s).height :=
  (C.inWall l s).departure_le_height

/-- **The room measure** `d/h` of every model cell is in `[0, 1]`. -/
theorem relDepRoom_mem (l : Label) (s : M) :
    DepartureMeasures.relDepRoom (C.place l s) ∈ Icc (0 : ℝ) 1 :=
  DepartureMeasures.relDepRoom_mem (C.inWall l s)

/-- **The cone measure** `d/(1-h)` of every model cell is in `[0, h/(1-h)]`. -/
theorem relDepCone_mem (l : Label) (s : M) :
    DepartureMeasures.relDepCone (C.place l s) ∈
      Icc (0 : ℝ) ((C.place l s).height / (1 - (C.place l s).height)) :=
  ⟨div_nonneg (C.inWall l s).1.dep_nonneg (C.inWall l s).1.depth_pos.le,
    DepartureMeasures.relDepCone_le (C.inWall l s)⟩

end ModelCells

/-- **Under the slide, in the model, departure is never reached and is approached.** A present
model cell starting off the surface, with every rate in `[ε, 1)` for some `ε > 0`, has departure in
`(0, h]` at every moment (`h` its height, which the slide never changes) and departure tending to
0. That it starts off the surface forces `0 < h` (departure at most height). -/
theorem slide_departure_in_model {Label : Type*} {C : ModelCells Label ℕ}
    {rate : Label → ℕ → ℝ} (h : FollowsSlide C.toCells rate) {l : Label}
    (hl : l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε) (hr : ∀ i, ε ≤ rate l i ∧ rate l i < 1)
    (hd : 0 < (C.place l 0).departure) :
    0 < (C.place l 0).height ∧
      (∀ n, 0 < (C.place l n).departure ∧ (C.place l n).departure ≤ (C.place l 0).height) ∧
      Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) := by
  obtain ⟨hpos, hlim⟩ := h.departure_never_reached_but_approached hl hε hr hd
  refine ⟨lt_of_lt_of_le hd (C.departure_le_height l 0), fun n => ⟨hpos n, ?_⟩, hlim⟩
  rw [← h.height_eq hl n]
  exact C.departure_le_height l n

end

end ObeliskV1.CylinderModel
