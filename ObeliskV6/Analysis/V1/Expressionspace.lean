import ObeliskV6.Analysis.V1.MoveKinds

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Expressionspace.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Expressionspace bounded by the straight cylinder (work item 1)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. `WallCells` extends `Cells`, whose
places may change between moments, and §2 onward asks which moves of `MoveKinds` (slide in, toward
A, straight down, turn) keep a moving cell inside the wall. So these results describe cells that
move, a basis W-090 withdrew. They stand as mathematics under that assumption, not as theory;
whether any of them can be re-read as a change in what fixed places carry is not decided here (see
`FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound carried by `InWall`, `exprRegion` and `WallCells` (its field `inside_wall`) is an assumption
of the results that use it, not a rule of the model. The results stand as mathematics under that
assumption. For a point on or outside the cone, both arms of an agent's encoding of his statement of
the right-angle law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding; his statement
is a statement, not a ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`) reach the cone
exactly when the point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not
about the cylinder bound: whether a cast from expressionspace onto the cone may land on "nothing"
stays unruled. Will, typed in another session and relayed verbatim (a ledger row, not an approval):
[the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the in-wall sector results only (`mvSlide_inWall_neverRaises` and
`mvToward_inWall_neverRaises`, whose sector conjuncts rest on it and whose tent and sweep conjuncts
do not, `mvDown_Sec_canRaise_inWall`, `mvTurn_Sec_canRaise_inWall`,
`Sec_canRaise_of_tilt_lt_inWall`, `mvRise_canRaise_inWall`, `Sec_onWall_cover_eq`,
`Sec_onWall_cover_eq_place`). *Do not rest on it:* the other 57: `InWall`, `InWallStrict`,
`exprRegion`, the wall facts and the tent and sweep results.

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing. These drawn-volume results were already archived as history (see the archive paragraph
below).

Measures along lines from A used here (`tanTilt`, `relDep`) are kept as quantities only: no meaning
and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

work item 1 / 5, session 62d1a55c, 2026-11-10 (no tracker issue; run folder
`records/runs/20261110-expressionspace/`). In the build root since 2026-11-13 (imported by `Obelisk.lean` as a
module the trunk uses, tracker #211; outside it before).

## What is Will's

* **His ruling** (ledger `dec-20261110-cylinder-is-invariant`, 2026-11-10), verbatim: [the owner's words; kept in the source repository] It supersedes the unruled status of his earlier idea (`dec-20261110-cylinder-idea-
  unruled`: [the owner's words; kept in the source repository]), read with `dec-20261110-expressionspace-factspace-wording`: [the owner's words; kept in the source repository]. The cylinder is `Obelisk.cylinder` (radius 1, from the cone's bottom edge up to
  A's height); that cells sit inside it is his ruling. `InWall`, `exprRegion` and `WallCells`
  encode it; `Obelisk/CylinderModel.lean` makes it the model's domain. **Carrier note:** the
  ruling is in the ledger only; it is not yet in `theory/APPROVALS.jsonl` or
  `theory/CURRENT-POSITION.md`, which still carry the older status of the cylinder (S45 as a
  normalization candidate, [the owner's words; kept in the source repository] among drawings).
  [Stale, note of 2026-11-11 (agent-written; TC-037, tracker #135): W-088 was entered in
  `theory/APPROVALS.jsonl` and `CURRENT-POSITION.md` line 69 on 2026-11-10 (TC-033); on 2026-11-11
  W-092 ([the owner's words; kept in the source repository]) replaced it there (TC-037).]
* Approved text used here: a cell is located at a point outside the cone (W-018); cells may sit on the surface
  and the cell domain is height < 1 (S49, W-020).
* **The surface question stays open** (not decided by the ruling). The surface-excluded reading is
  the agent's inference from Will's words [the owner's words; kept in the source repository], which come from his statements to a Gemini agent, filed in
  `dec-20261108-09-gemini-thread-his-statements` as NOT RULINGS. Both readings are carried:
  `InWall` / `exprRegion` (surface allowed) and `InWallStrict` / `exprRegionStrict` (strictly off
  the surface).
* **Archived: the tent and the envelope measurement basis** (`dec-20261110-kill-tent-and-envelope-
  measure`, `dec-20261110-archive-tent-and-envelope`), verbatim: [the owner's words; kept in the source repository]. Every drawn-volume
  result here (tent, sector, sweep; never-raises and can-raise; §3 and §5 onward) belongs to that
  archived basis: **kept as history, not part of the model.** His correction
  (`dec-20261110-l3-unchanged-only-tent-and-envelope-basis`), verbatim: [the owner's words; kept in the source repository] So L3, V, the State Law and H1 are unchanged; nothing here
  touches them.

## What is the agent's

Everything else. `InWall`, `exprRegion` and `WallCells` are ADDED encodings of his cylinder
ruling (the Lean form is the agent's); `InWallStrict`, `exprRegionStrict` and `mkPl` are ADDED
candidate encodings that adopt nothing. Every theorem is a research consequence with proof status
only. The drawn-volume results (§3, §5 onward) were stated for all three built drawings (tent
`shadowOf`, sector `Sec`, sweep `sweep`) before the archive ruling and are now history. The
2026-11-09 level motion is not used.

## What is proved (plain words; Lean names in the RESULTS table)

1. Inside the wall a cell's departure is at most its height, with equality exactly on the wall;
   at height 0 an in-wall cell sits on the cone's bottom edge; relative departure is at most
   `h/(1-h)`.
2. Slide in (any `k`), toward A (`t > 0`) and turn keep a cell inside the wall; straight down keeps
   it inside exactly when it stays a cell; a rise with departure held keeps it inside exactly when
   `h' < 1`.
3. The old [the owner's words; kept in the source repository] witnesses for straight down (`downPl`, `downNbPl`, `downPl'`) lie outside the
   wall.
Items 4 to 6 and [the owner's words; kept in the source repository] below are drawn-volume results of the **archived** envelope basis,
kept as history, not part of the model.

4. **Straight down, inside the wall.** Tent: never raises, with any company (a region inclusion,
   quantified over an arbitrary set `Y : Set Point` of other points, not required finite, in the
   wall, or cells; the lowered cell lies in the old cell's tent, because the point straight below
   it on the floor is in the cone's base disc); and, for a lone cell off the surface, a positive
   drop that keeps it a cell strictly lowers the tent's drawn volume. Sector: can still strictly raise beside
   an in-wall neighbour, when the cell is strictly inside the wall (`axisDist < 1`) and the drop is
   positive but less than the departure. Sweep: never raises (existing `mvDown_sweep_neverRaises`).
5. **Turn, inside the wall.** The existing distinct-cell witnesses stay inside: turning can strictly
   raise beside a distinct in-wall cell, for all three drawings. The moved cell differs from `Q`
   before the turn (in the witness statements) and after it (`mvTurn_slideHalf_ne`).
6. **Rise, inside the wall.** Can strictly raise beside an in-wall neighbour for all three drawings
   when the cell is strictly inside the wall (neighbour pushed outward at the same height); for
   tent and sweep also when the cell sits on the wall (neighbour straight above it).

## Not settled

Sector, straight down or rise, for a cell **on** the wall (`axisDist = 1`, above the floor): the
separation route used here needs a distinct in-wall neighbour whose sector holds the cell, and
`Sec_onWall_cover_eq` proves none exists; whether such a move can raise the sector's drawn volume
by another route is not settled. Lone straight down under the sector, and lone rise under tent and
sector, stay as open as in `MoveKinds`.
-/

namespace ObeliskV1.Expressionspace

open MeasureTheory Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds

noncomputable section

/-! ## 0. The domain -/

/-- ADDED encoding of Will's ruling `dec-20261110-cylinder-is-invariant` ([the owner's words; kept in the source repository]; Lean form the agent's): a
cell inside the wall, i.e. a cell (on or outside the cone, below A) whose distance from the axis is
at most 1, the radius of the straight cylinder rising from the cone's bottom edge. The surface is
allowed (S49); whether it belongs to expressionspace is open.
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The bound `axisDist ≤ 1` is an assumption of the results that use it, not a rule of
the model; see the module header.) -/
def InWall (P : Place) : Prop := IsCell P ∧ P.axisDist ≤ 1

/-- ADDED candidate encoding, adopts nothing: a cell inside the wall and strictly off the cone's
surface (the agent's surface-excluded reading, from "the inside of the cone and indeed the surface
to be the 'project'", NOT RULINGS; the surface question is open). -/
def InWallStrict (P : Place) : Prop := InWall P ∧ 0 < P.departure

/-- ADDED encoding of Will's cylinder ruling (`dec-20261110-cylinder-is-invariant`; Lean form the
agent's): the region of points of expressionspace with the cylinder as its edge: heights in
`[0, 1)`, on or outside the cone, within distance 1 of the axis (surface included; open).
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The bound `‖p.1‖ ≤ 1` is an assumption of the results that use it, not a rule of
the model; see the module header.) -/
def exprRegion : Set Point := {p | 0 ≤ p.2 ∧ p.2 < 1 ∧ 1 - p.2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1}

/-- ADDED encoding of Will's cylinder ruling (`dec-20261110-cylinder-is-invariant`; Lean form the
agent's): cells (`Cells`) every one of which is inside the wall at every moment.
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The field `inside_wall` is an assumption of the results that use it, not a rule of
the model; see the module header.) -/
structure WallCells (Label M : Type*) extends Cells Label M where
  inside_wall : ∀ l s, (place l s).axisDist ≤ 1

/-- ADDED candidate encoding, adopts nothing: the place at height `z`, direction `θ` and axis
distance `a` (a constructor used for neighbours and witnesses). -/
def mkPl (z : ℝ) (θ : Real.Angle) (a : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) : Place :=
  ⟨z, θ, a, hz, ha⟩

lemma InWall.isCell {P : Place} (hP : InWall P) : IsCell P := hP.1
lemma InWall.axisDist_le {P : Place} (hP : InWall P) : P.axisDist ≤ 1 := hP.2

/-- A place's point lies in the region exactly when the place is inside the wall. -/
theorem toPoint_mem_exprRegion_iff (P : Place) : toPoint P ∈ exprRegion ↔ InWall P := by
  show (0 ≤ (toPoint P).2 ∧ (toPoint P).2 < 1 ∧ 1 - (toPoint P).2 ≤ ‖(toPoint P).1‖ ∧
    ‖(toPoint P).1‖ ≤ 1) ↔ _
  rw [toPoint_snd, norm_toPoint_fst]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨⟨⟨h2, fun h => absurd h.1 (ne_of_lt h1)⟩, h1⟩, h3⟩
  · rintro ⟨⟨⟨h2, -⟩, h1⟩, h3⟩
    exact ⟨P.height_mem.1, h1, h2, h3⟩

/-- ADDED candidate encoding, adopts nothing: the strict counterpart of `exprRegion`, the region
less the cone (the surface-excluded reading, an agent inference; see the header). -/
def exprRegionStrict : Set Point := exprRegion \ cone

/-- A place's point lies in the strict region exactly when the place is an in-wall cell strictly
off the surface. -/
theorem toPoint_mem_exprRegionStrict_iff (P : Place) :
    toPoint P ∈ exprRegionStrict ↔ InWallStrict P := by
  show toPoint P ∈ exprRegion ∧ toPoint P ∉ cone ↔ _
  rw [toPoint_mem_exprRegion_iff]
  constructor
  · rintro ⟨hP, hK⟩; exact ⟨hP, hP.1.not_mem_cone_iff.1 hK⟩
  · rintro ⟨hP, hd⟩; exact ⟨hP, hP.1.not_mem_cone_iff.2 hd⟩

/-- The region lies in the room cylinder. -/
theorem exprRegion_subset_cylinder : exprRegion ⊆ cylinder :=
  fun _ ⟨h0, h1, _, h3⟩ => ⟨h0, h1.le, h3⟩

/-- Off the cone, the region is exactly the room (cylinder less cone) below A's height. -/
theorem exprRegion_diff_cone : exprRegion \ cone = (cylinder \ cone) ∩ {p | p.2 < 1} := by
  ext p
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, hK⟩
    exact ⟨⟨⟨h0, h1.le, h3⟩, hK⟩, h1⟩
  · rintro ⟨⟨⟨h0, -, h3⟩, hK⟩, h1⟩
    refine ⟨⟨h0, h1, ?_, h3⟩, hK⟩
    by_contra hlt
    exact hK ⟨h0, h1.le, (not_le.1 hlt).le⟩

/-- On the cone, the region is the cone's surface below A. -/
theorem exprRegion_inter_cone :
    exprRegion ∩ cone = {p : Point | 0 ≤ p.2 ∧ p.2 < 1 ∧ ‖p.1‖ = 1 - p.2} := by
  ext p
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, -, -, h4⟩
    exact ⟨h0, h1, le_antisymm h4 h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1, h2.ge, by rw [h2]; linarith⟩, h0, h1.le, h2.le⟩

/-- The volume of the room the cylinder allows, cylinder less cone, is `2π/3` (`volume_room`,
Geometry.lean; cited, not re-proved). -/
theorem volume_room_cited : volume (cylinder \ cone) = ENNReal.ofReal (2 * π / 3) := volume_room

namespace WallCells

variable {Label M : Type*} (C : WallCells Label M)

/-- Every cell of a `WallCells` is inside the wall. -/
theorem inWall (l : Label) (s : M) : InWall (C.place l s) :=
  ⟨⟨C.outside l s, C.height_lt_one l s⟩, C.inside_wall l s⟩

/-- The configuration at every moment lies in the region. -/
theorem placesAt_subset (s : M) : C.toCells.placesAt s ⊆ exprRegion := by
  rintro _ ⟨l, -, rfl⟩
  exact (toPoint_mem_exprRegion_iff _).2 (C.inWall l s)

end WallCells

/-! ## 1. Departure inside the wall -/

/-- **Departure is at most height** inside the wall. -/
theorem InWall.departure_le_height {P : Place} (hP : InWall P) : P.departure ≤ P.height := by
  have := axisDist_split P; linarith [hP.2]

/-- Departure equals height exactly on the wall (for any place; no hypothesis needed). -/
theorem departure_eq_height_iff (P : Place) :
    P.departure = P.height ↔ P.axisDist = 1 := by
  have := axisDist_split P
  constructor <;> intro h <;> linarith

/-- At height 0 an in-wall cell has departure 0. -/
theorem InWall.departure_eq_zero_of_height_zero {P : Place} (hP : InWall P) (h0 : P.height = 0) :
    P.departure = 0 :=
  le_antisymm (h0 ▸ hP.departure_le_height) hP.1.dep_nonneg

/-- At height 0 an in-wall cell sits on the cone's bottom edge (axis distance 1). -/
theorem InWall.axisDist_eq_one_of_height_zero {P : Place} (hP : InWall P) (h0 : P.height = 0) :
    P.axisDist = 1 := by
  have := axisDist_split P
  have := hP.departure_eq_zero_of_height_zero h0
  linarith

/-- An in-wall cell at height 0 is on the cone (its point is the bottom edge, in the cone). -/
theorem InWall.toPoint_mem_cone_of_height_zero {P : Place} (hP : InWall P) (h0 : P.height = 0) :
    toPoint P ∈ cone :=
  (toPoint_mem_cone_iff P hP.1.1).2 (hP.departure_eq_zero_of_height_zero h0)

/-- Relative departure inside the wall is at most `h/(1-h)`. -/
theorem InWall.relDep_le {P : Place} (hP : InWall P) :
    relDep P ≤ P.height / (1 - P.height) :=
  div_le_div_of_nonneg_right hP.departure_le_height hP.1.depth_pos.le

/-! ## 2. Which moves keep a cell inside the wall -/

section Closure
variable {P : Place}

/-- Slide in (any `k ∈ [0,1]`) keeps a cell inside the wall. -/
theorem mvSlide_inWall {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1} (hP : InWall P) :
    InWall (mvSlide P k hk) := by
  refine ⟨mvSlide_isCell hP.1, ?_⟩
  show (1 - P.height) + k * P.departure ≤ 1
  have := axisDist_split P
  nlinarith [mul_le_mul_of_nonneg_right hk.2 hP.1.dep_nonneg, hP.2]

/-- Slide in with `k > 0` keeps a cell strictly off the surface inside the wall. -/
theorem mvSlide_inWallStrict {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1} (hP : InWallStrict P)
    (hk0 : 0 < k) : InWallStrict (mvSlide P k hk) :=
  ⟨mvSlide_inWall hP.1, by rw [mvSlide_departure]; exact mul_pos hk0 hP.2⟩

/-- Toward A keeps a cell inside the wall exactly when `t > 0`. -/
theorem mvToward_inWall_iff {t : ℝ} {ht : t ∈ Set.Icc (0 : ℝ) 1} (hP : InWall P) :
    InWall (mvToward P t ht) ↔ 0 < t := by
  constructor
  · exact fun h => (mvToward_isCell_iff hP.1).1 h.1
  · intro h0
    refine ⟨(mvToward_isCell_iff hP.1).2 h0, ?_⟩
    show t * P.axisDist ≤ 1
    exact (mul_le_of_le_one_left P.dist_nonneg ht.2).trans hP.2

/-- Toward A with `t > 0` keeps a cell strictly off the surface inside the wall. -/
theorem mvToward_inWallStrict {t : ℝ} {ht : t ∈ Set.Icc (0 : ℝ) 1} (hP : InWallStrict P)
    (h0 : 0 < t) : InWallStrict (mvToward P t ht) :=
  ⟨(mvToward_inWall_iff hP.1).2 h0, by rw [mvToward_departure]; exact mul_pos h0 hP.2⟩

/-- A turn keeps a cell inside the wall (exactly). -/
theorem mvTurn_inWall_iff {α : Real.Angle} : InWall (mvTurn P α) ↔ InWall P := Iff.rfl

theorem mvTurn_inWallStrict_iff {α : Real.Angle} : InWallStrict (mvTurn P α) ↔ InWallStrict P :=
  Iff.rfl

/-- Straight down keeps an in-wall cell inside the wall exactly when it stays a cell. -/
theorem mvDown_inWall_iff {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height} (hP : InWall P) :
    InWall (mvDown P h' h0 hh) ↔ IsCell (mvDown P h' h0 hh) :=
  ⟨fun h => h.1, fun h => ⟨h, hP.2⟩⟩

/-- The same, in terms of the drop: inside exactly when the drop is at most the departure. -/
theorem mvDown_inWall_iff' {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height} (hP : InWall P) :
    InWall (mvDown P h' h0 hh) ↔ P.height - h' ≤ P.departure := by
  rw [mvDown_inWall_iff hP, mvDown_isCell_iff' hP.1]

/-- A rise with departure held keeps an in-wall cell inside exactly when `h' < 1`. -/
theorem mvRise_inWall_iff {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure}
    (hP : InWall P) : InWall (mvRise P h' hh h1 hd) ↔ h' < 1 := by
  constructor
  · exact fun h => h.1.2
  · intro hlt
    refine ⟨mvRise_isCell_iff.2 hlt, ?_⟩
    show (1 - h') + P.departure ≤ 1
    linarith [hP.departure_le_height]

/-- A rise with departure held does not move a cell outward: its axis distance falls (weakly;
strictly when `h < h'`). -/
theorem mvRise_axisDist_le {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure} :
    (mvRise P h' hh h1 hd).axisDist ≤ P.axisDist := by
  show (1 - h') + P.departure ≤ P.axisDist
  linarith [axisDist_split P]

theorem mvRise_axisDist_lt {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure}
    (hup : P.height < h') : (mvRise P h' hh h1 hd).axisDist < P.axisDist := by
  show (1 - h') + P.departure < P.axisDist
  linarith [axisDist_split P]

theorem mvRise_inWallStrict {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure}
    (hP : InWallStrict P) (hlt : h' < 1) : InWallStrict (mvRise P h' hh h1 hd) :=
  ⟨(mvRise_inWall_iff hP.1).2 hlt, by rw [mvRise_departure]; exact hP.2⟩

end Closure

/-! ## 3. The moves that never raise, inside the wall (existing results, bundled)

**Archived envelope basis.** This section and §5 onward are drawn-volume results (tent, sector,
sweep) of the tent and envelope measurement basis Will archived ([the owner's words; kept in the source repository]). Kept as history, not part of the model. L3, V, the State Law and H1 are
unchanged ([the owner's words; kept in the source repository]). -/

/-- Slide in, inside the wall: stays inside and never raises the drawn region of any company,
for tent, sector and sweep (`mvSlide_*_neverRaises`, MoveKinds; restated, not re-proved). -/
theorem mvSlide_inWall_neverRaises {P : Place} {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1}
    (hP : InWall P) (Y : Set Point) :
    InWall (mvSlide P k hk) ∧
    unionRule shadowOf (insert (toPoint (mvSlide P k hk)) Y) ⊆
      unionRule shadowOf (insert (toPoint P) Y) ∧
    unionRule Sec (insert (toPoint (mvSlide P k hk)) Y) ⊆ unionRule Sec (insert (toPoint P) Y) ∧
    unionRule sweep (insert (toPoint (mvSlide P k hk)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  ⟨mvSlide_inWall hP, mvSlide_shadowOf_neverRaises Y, mvSlide_Sec_neverRaises hP.1 Y,
    mvSlide_sweep_neverRaises Y⟩

/-- Toward A, inside the wall (`t > 0`): stays inside and never raises, for tent, sector and
sweep (`mvToward_*_neverRaises`, MoveKinds; restated, not re-proved). -/
theorem mvToward_inWall_neverRaises {P : Place} {t : ℝ} {ht : t ∈ Set.Icc (0 : ℝ) 1}
    (hP : InWall P) (h0 : 0 < t) (Y : Set Point) :
    InWall (mvToward P t ht) ∧
    unionRule shadowOf (insert (toPoint (mvToward P t ht)) Y) ⊆
      unionRule shadowOf (insert (toPoint P) Y) ∧
    unionRule Sec (insert (toPoint (mvToward P t ht)) Y) ⊆
      unionRule Sec (insert (toPoint P) Y) ∧
    unionRule sweep (insert (toPoint (mvToward P t ht)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  ⟨(mvToward_inWall_iff hP).2 h0, mvToward_shadowOf_neverRaises Y, mvToward_Sec_neverRaises Y,
    mvToward_sweep_neverRaises Y⟩

/-! ## 4. The old straight-down witnesses lie outside the wall -/

theorem downPl_not_inWall : ¬ InWall downPl := by
  rintro ⟨-, h⟩; change (2 : ℝ) ≤ 1 at h; norm_num at h

theorem downNbPl_not_inWall : ¬ InWall downNbPl := by
  rintro ⟨-, h⟩; change (21 / 10 : ℝ) ≤ 1 at h; norm_num at h

theorem downPl'_not_inWall : ¬ InWall downPl' := by
  rintro ⟨-, h⟩; change (2 : ℝ) ≤ 1 at h; norm_num at h

/-! ## 5. Straight down, inside the wall

Archived envelope basis (see §3): kept as history, not part of the model. -/

/-- **Covering fact.** For a point within distance 1 of the axis, every point straight below it
(down to the floor) lies in its tent: it is on the segment from the point to the point of the
cone's base disc straight below. -/
theorem mem_shadowOf_below {p : Point} (hp : p ∈ slab) (hr : ‖p.1‖ ≤ 1) {h' : ℝ} (h0 : 0 ≤ h')
    (hh : h' ≤ p.2) : ((p.1, h') : Point) ∈ shadowOf p := by
  have hB : ((p.1, (0 : ℝ)) : Point) ∈ cone := ⟨le_rfl, zero_le_one, by simp only; linarith⟩
  rcases hp.1.lt_or_eq with hpos | hz
  · set l := h' / p.2 with hl
    have hl0 : 0 ≤ l := div_nonneg h0 hp.1
    have hl1 : l ≤ 1 := (div_le_one hpos).2 hh
    have hmem := convex_convexHull ℝ ({p} ∪ cone)
      (subset_convexHull ℝ _ (Or.inr hB : ((p.1, (0 : ℝ)) : Point) ∈ {p} ∪ cone))
      (subset_convexHull ℝ _ (Or.inl rfl : p ∈ ({p} ∪ cone : Set Point)))
      (sub_nonneg.2 hl1) hl0 (by ring)
    show ((p.1, h') : Point) ∈ convexHull ℝ ({p} ∪ cone)
    convert hmem using 1
    apply Prod.ext
    · show p.1 = (1 - l) • p.1 + l • p.1
      rw [← add_smul]; simp
    · show h' = (1 - l) * 0 + l * p.2
      rw [hl]; field_simp; ring
  · have : h' = p.2 := le_antisymm hh (hz ▸ h0)
    have e : ((p.1, h') : Point) = p := by rw [this]
    rw [e]; exact mem_shadowOf_self p

/-- Straight down, the lowered cell lies in the old cell's tent, inside the wall. -/
theorem mvDown_mem_shadowOf {P : Place} {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height}
    (hP : InWall P) : toPoint (mvDown P h' h0 hh) ∈ shadowOf (toPoint P) := by
  rw [toPoint_mvDown]
  exact mem_shadowOf_below (toPoint_mem_slab P) (by rw [norm_toPoint_fst]; exact hP.2) h0 hh

/-- **Straight down inside the wall, tent: never raises, with any company** (region inclusion, for an
arbitrary set `Y : Set Point` of other points, and for any drop, even one leaving the cell
domain). (Outside the wall it
can raise: `mvDown_shadowOf_canRaise`, whose cells sit at axis distance 2 and 2.1.) -/
theorem mvDown_shadowOf_neverRaises_inWall {P : Place} {h' : ℝ} {h0 : 0 ≤ h'}
    {hh : h' ≤ P.height} (hP : InWall P) (Y : Set Point) :
    unionRule shadowOf (insert (toPoint (mvDown P h' h0 hh)) Y) ⊆
      unionRule shadowOf (insert (toPoint P) Y) :=
  shadowOf_replace_covered (Or.inr (mvDown_mem_shadowOf hP)) Y

/-- **Straight down inside the wall, tent, lone cell: strictly lowers** (positive drop that keeps
it a cell, cell off the surface). This settles, inside the wall, a case `MoveKinds` leaves open. -/
theorem mvDown_shadowOf_lone_lt_inWall {P : Place} {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height}
    (hP : InWall P) (hQ : IsCell (mvDown P h' h0 hh)) (hlt : h' < P.height)
    (hd : 0 < P.departure) :
    volume (unionRule shadowOf {toPoint (mvDown P h' h0 hh)}) <
      volume (unionRule shadowOf {toPoint P}) :=
  shadowOf_lone_lt (toPoint_mem_slab P) (hP.1.not_mem_cone_iff.2 hd) (Or.inr (mvDown_mem_shadowOf hP))
    (not_mem_shadowOf_of_dep_lt hQ rfl (mvDown_departure_lt hlt))

/-- Straight down, sweep: never raises (existing `mvDown_sweep_neverRaises`, any place). -/
theorem mvDown_sweep_neverRaises_inWall {P : Place} {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height}
    (Y : Set Point) :
    unionRule sweep (insert (toPoint (mvDown P h' h0 hh)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  mvDown_sweep_neverRaises Y

/-! ### Neighbours pushed outward at the same height -/

lemma toPoint_mkPl_push {P : Place} (hr : 0 < P.axisDist) {a : ℝ} (ha : 0 ≤ a) :
    toPoint (mkPl P.height P.direction a P.height_mem ha) =
      push (a / P.axisDist - 1) (toPoint P) := by
  apply Prod.ext
  · show a • dirVec P.direction = (1 + (a / P.axisDist - 1)) • (P.axisDist • dirVec P.direction)
    rw [smul_smul]; congr 1; field_simp; ring
  · rfl

lemma mkPl_isCell_of_gt {P : Place} (hP : IsCell P) {a : ℝ} (ha : 0 ≤ a) (hlt : P.axisDist < a) :
    IsCell (mkPl P.height P.direction a P.height_mem ha) :=
  ⟨⟨show coneRadius P.height ≤ a by unfold coneRadius; linarith [hP.depth_le_axisDist],
    fun h => absurd h.1 (ne_of_lt hP.2)⟩, hP.2⟩

lemma ne_of_axisDist_ne {P Q : Place} (h : P.axisDist ≠ Q.axisDist) : toPoint P ≠ toPoint Q := by
  intro he
  have := congrArg (fun x : Point => ‖x.1‖) he
  simp only [norm_toPoint_fst] at this
  exact h this

lemma ne_of_height_ne {P Q : Place} (h : P.height ≠ Q.height) : toPoint P ≠ toPoint Q :=
  fun he => h (congrArg Prod.snd he)

/-- **Straight down inside the wall, sector, with company: can raise, beside an in-wall
neighbour.** For an in-wall cell strictly inside the wall (`axisDist < 1`), lowered by a positive
drop less than its departure (so it stays in the wall and off the surface), there is an in-wall neighbour at its
height and direction, distinct from the old and the new cell, beside which the drop strictly
raises the sector's drawn volume. The neighbour is the cell pushed slightly outward, so that its
sector holds the old cell but not the lowered one, which is farther from A. -/
theorem mvDown_Sec_canRaise_inWall {P : Place} {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height}
    (hP : InWall P) (hr1 : P.axisDist < 1) (hlt : h' < P.height)
    (hdrop : P.height - h' < P.departure) :
    InWallStrict (mvDown P h' h0 hh) ∧
    ∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint (mvDown P h' h0 hh) ∧
      volume (unionRule Sec (insert (toPoint P) {toPoint O})) <
        volume (unionRule Sec (insert (toPoint (mvDown P h' h0 hh)) {toPoint O})) := by
  have hr := hP.1.axisDist_pos
  have hdp := hP.1.depth_pos
  set r := P.axisDist with hrdef
  set δ := (1 - h') ^ 2 - (1 - P.height) ^ 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; nlinarith
  set e := min ((1 - r) / 2) (δ / 4) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e ≤ (1 - r) / 2 := min_le_left _ _
  have he2 : e ≤ δ / 4 := min_le_right _ _
  set a := r + e with ha
  have ha0 : 0 ≤ a := by linarith
  set O := mkPl P.height P.direction a P.height_mem ha0 with hO
  have hOa : O.axisDist = a := rfl
  have hOcell : IsCell O := mkPl_isCell_of_gt hP.1 ha0 (by linarith)
  have hOwall : InWall O := ⟨hOcell, by rw [hOa]; linarith⟩
  have hQcell : IsCell (mvDown P h' h0 hh) := (mvDown_isCell_iff' hP.1).2 hdrop.le
  have hQd : 0 < (mvDown P h' h0 hh).departure := by rw [mvDown_departure]; linarith
  have hQK : toPoint (mvDown P h' h0 hh) ∉ cone := hQcell.not_mem_cone_iff.2 hQd
  -- the old cell is in the neighbour's sector
  have hpO : toPoint P ∈ Sec (toPoint O) := by
    rw [hO, toPoint_mkPl_push hr ha0]
    exact mem_Sec_push (by rw [sub_nonneg, le_div_iff₀ hr]; linarith) (toPoint_mem_slab P)
  -- the lowered cell is farther from A than the neighbour
  have hdist : dsq (toPoint O) < dsq (toPoint (mvDown P h' h0 hh)) := by
    rw [dsq_toPoint, dsq_toPoint]
    show a ^ 2 + (1 - P.height) ^ 2 < r ^ 2 + (1 - h') ^ 2
    have : a ^ 2 - r ^ 2 ≤ 2 * e := by
      have hsum : a + r ≤ 2 := by linarith
      nlinarith
    linarith
  refine ⟨⟨(mvDown_inWall_iff hP).2 hQcell, hQd⟩, O, hOwall, rfl, rfl,
    ne_of_axisDist_ne (by rw [hOa]; linarith), ne_of_height_ne (by show P.height ≠ h'; linarith), ?_⟩
  refine volume_lt_of_separated (Sec_hW _ _ hpO) (isClosed_cone_union_Sec _).measurableSet
    (Sec_oneCell_ne_top _) ?_
  have hV : IsOpen ({x | dsq (toPoint O) < dsq x} ∩ coneᶜ) :=
    (isOpen_lt continuous_const continuous_dsq).inter cone_isClosed.isOpen_compl
  refine lt_of_lt_of_le (volume_pos_near (convex_Sec _) hQK
    (mem_Sec_self (toPoint_mem_slab _)) (Sec_cone_near _) hV ⟨hdist, hQK⟩) (measure_mono ?_)
  rintro x ⟨hx, hxd, hxK⟩
  refine ⟨hx, ?_⟩
  rintro (h | h)
  · exact hxK h
  · exact not_le.2 hxd (distA_le_distA_iff.1 h.2.2)

/-! ## 6. Turn, inside the wall

Archived envelope basis (see §3): kept as history, not part of the model. -/

/-- **Turn inside the wall, tent: can raise beside a distinct in-wall cell.** For an in-wall cell
`Q` off the surface, the cell `slideHalf Q` and its half turn are in-wall cells off the surface,
and turning it away from `Q` strictly raises the drawn volume (`mvTurn_shadowOf_canRaise_distinct`). -/
theorem mvTurn_shadowOf_canRaise_inWall {Q : Place} (hQ : InWallStrict Q) :
    InWallStrict (slideHalf Q) ∧ InWallStrict (mvTurn (slideHalf Q) (π : ℝ)) ∧
    toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule shadowOf {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule shadowOf {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  have hs : InWallStrict (slideHalf Q) := mvSlide_inWallStrict hQ (by norm_num)
  ⟨hs, mvTurn_inWallStrict_iff.2 hs, (mvTurn_shadowOf_canRaise_distinct hQ.1.1 hQ.2).2.1,
    (mvTurn_shadowOf_canRaise_distinct hQ.1.1 hQ.2).2.2⟩

/-- Turn inside the wall, sector: can raise beside a distinct in-wall cell. -/
theorem mvTurn_Sec_canRaise_inWall {Q : Place} (hQ : InWallStrict Q) :
    InWallStrict (slideHalf Q) ∧ InWallStrict (mvTurn (slideHalf Q) (π : ℝ)) ∧
    toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule Sec {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule Sec {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  have hs : InWallStrict (slideHalf Q) := mvSlide_inWallStrict hQ (by norm_num)
  ⟨hs, mvTurn_inWallStrict_iff.2 hs, (mvTurn_Sec_canRaise_distinct hQ.1.1 hQ.2).2.1,
    (mvTurn_Sec_canRaise_distinct hQ.1.1 hQ.2).2.2⟩

/-- Turn inside the wall, sweep: can raise beside a distinct in-wall cell. -/
theorem mvTurn_sweep_canRaise_inWall {Q : Place} (hQ : InWallStrict Q) :
    InWallStrict (slideHalf Q) ∧ InWallStrict (mvTurn (slideHalf Q) (π : ℝ)) ∧
    toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule sweep {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule sweep {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  have hs : InWallStrict (slideHalf Q) := mvSlide_inWallStrict hQ (by norm_num)
  ⟨hs, mvTurn_inWallStrict_iff.2 hs, (mvTurn_sweep_canRaise_distinct hQ.1.1 hQ.2).2.1,
    (mvTurn_sweep_canRaise_distinct hQ.1.1 hQ.2).2.2⟩

/-- In the turn witnesses, the turned cell also differs from `Q` (its axis distance is
`(1 - h) + d/2`, `Q`'s is `(1 - h) + d`). -/
theorem mvTurn_slideHalf_ne {Q : Place} (hd : 0 < Q.departure) :
    toPoint (mvTurn (slideHalf Q) (π : ℝ)) ≠ toPoint Q :=
  ne_of_axisDist_ne (by
    show (1 - Q.height) + 1 / 2 * Q.departure ≠ Q.axisDist
    intro h; rw [axisDist_split Q] at h; linarith)

/-! ## 7. Tilt-raising moves inside the wall

Archived envelope basis (see §3): kept as history, not part of the model. -/

/-- **Separation step** (the tail of `canRaise_of_tilt_lt`, with the neighbour given): for a drawing
respecting the tangent half-spaces, if a point `p` lies in the region of a cell `O`, and a cell `Q`
off the surface has the same direction as `O` and strictly larger tilt, then `Q` is distinct from
`O` and replacing `p` by `Q` beside `O` strictly raises the drawn volume. -/
theorem canRaise_of_cover_tilt {W : Point → Set Point} (hT : TanClosed W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hcl : ∀ o, IsClosed (cone ∪ W o))
    (hfin : ∀ o ∈ slab, volume (cone ∪ W o) ≠ ⊤)
    (hconv : ∀ x, Convex ℝ (W x)) (hself : ∀ x ∈ slab, x ∈ W x)
    (hcone : ∀ x, ∀ y ∈ cone, dsq y ≤ dsq x → y ∈ W x)
    {p : Point} {O Q : Place} (hO : IsCell O) (hQ : IsCell Q) (hdir : O.direction = Q.direction)
    (htilt : Cells.tanTilt O < Cells.tanTilt Q) (hQd : 0 < Q.departure)
    (hpO : p ∈ W (toPoint O)) :
    toPoint O ≠ toPoint Q ∧
    volume (unionRule W (insert p {toPoint O})) <
      volume (unionRule W (insert (toPoint Q) {toPoint O})) := by
  obtain ⟨hn, hOin, hsepQ⟩ := tanHalf_tilt hO hQ hdir
  have hQout := hsepQ htilt
  have hregion : cone ∪ W (toPoint O) ⊆ tanHalf (((1 - O.height) / O.axisDist) •
      dirVec O.direction) :=
    Set.union_subset (cone_subset_tanHalf hn) (hT _ _ hn hOin)
  have hQK : toPoint Q ∉ cone := hQ.not_mem_cone_iff.2 hQd
  refine ⟨fun he => hQout (he ▸ hOin), ?_⟩
  refine volume_lt_of_separated (hWh _ _ hpO) (hcl _).measurableSet
    (hfin _ (toPoint_mem_slab O)) ?_
  have hV := volume_pos_near (hconv (toPoint Q)) hQK (hself _ (toPoint_mem_slab Q))
    (hcone (toPoint Q)) (isClosed_tanHalf _).isOpen_compl hQout
  exact lt_of_lt_of_le hV (measure_mono fun x hx => ⟨hx.1, fun h => hx.2 (hregion h)⟩)

/-- **In-wall version of `canRaise_of_tilt_lt`, neighbour pushed outward.** For a drawing as in
`canRaise_of_tilt_lt`, an in-wall cell `P` strictly inside the wall (`axisDist < 1`), and a cell `Q`
at the same direction with strictly larger tilt, off the surface: there is a neighbour `O`, an
in-wall cell at `P`'s height and direction, distinct from `P` and `Q`, beside which replacing `P`
by `Q` strictly raises the drawn volume. Its axis distance lies strictly between `P`'s and
`min 1 ((1 - h) · tanTilt Q)`. -/
theorem canRaise_of_tilt_lt_inWall {W : Point → Set Point} (hT : TanClosed W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hcl : ∀ o, IsClosed (cone ∪ W o))
    (hfin : ∀ o ∈ slab, volume (cone ∪ W o) ≠ ⊤)
    (hpush : ∀ ε : ℝ, 0 ≤ ε → ∀ p ∈ slab, p ∈ W (push ε p))
    (hconv : ∀ x, Convex ℝ (W x)) (hself : ∀ x ∈ slab, x ∈ W x)
    (hcone : ∀ x, ∀ y ∈ cone, dsq y ≤ dsq x → y ∈ W x)
    {P Q : Place} (hP : InWall P) (hr1 : P.axisDist < 1) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule W (insert (toPoint P) {toPoint O})) <
        volume (unionRule W (insert (toPoint Q) {toPoint O})) := by
  have hr := hP.1.axisDist_pos
  have hdP := hP.1.depth_pos
  set m := min 1 ((1 - P.height) * Cells.tanTilt Q) with hm
  have hlt : P.axisDist < (1 - P.height) * Cells.tanTilt Q := by
    have : Cells.tanTilt P * (1 - P.height) = P.axisDist := by
      unfold Cells.tanTilt; field_simp
    nlinarith
  have hrm : P.axisDist < m := lt_min hr1 hlt
  set a := (P.axisDist + m) / 2 with ha
  have ha0 : 0 ≤ a := by linarith
  have ham : a < m := by linarith
  have hra : P.axisDist < a := by linarith
  set O := mkPl P.height P.direction a P.height_mem ha0 with hO
  have hOa : O.axisDist = a := rfl
  have hOcell : IsCell O := mkPl_isCell_of_gt hP.1 ha0 hra
  have hOwall : InWall O := ⟨hOcell, by rw [hOa]; linarith [min_le_left 1 ((1 - P.height) *
    Cells.tanTilt Q)]⟩
  have hOtilt : Cells.tanTilt O < Cells.tanTilt Q := by
    show a / (1 - P.height) < _
    rw [div_lt_iff₀ hdP]
    linarith [min_le_right 1 ((1 - P.height) * Cells.tanTilt Q)]
  have hpO : toPoint P ∈ W (toPoint O) := by
    rw [hO, toPoint_mkPl_push hr ha0]
    exact hpush _ (by rw [sub_nonneg, le_div_iff₀ hr]; linarith) _ (toPoint_mem_slab P)
  obtain ⟨hne, hvol⟩ := canRaise_of_cover_tilt hT hWh hcl hfin hconv hself hcone hOcell hQ hdir
    hOtilt hQd hpO
  exact ⟨O, hOwall, rfl, rfl, ne_of_axisDist_ne (by rw [hOa]; linarith), hne, hvol⟩

/-- **Neighbour straight above** (tent and sweep, any in-wall cell, including on the wall): for a
drawing holding every point straight below a point in its region (`hbelow`), an in-wall cell `P`,
and a cell `Q` at the same direction with strictly larger tilt, off the surface: there is an
in-wall neighbour `O` straight above `P` (same axis distance and direction, greater height),
distinct from `P` and `Q`, beside which replacing `P` by `Q` strictly raises the drawn volume. -/
theorem canRaise_of_tilt_lt_above {W : Point → Set Point} (hT : TanClosed W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hcl : ∀ o, IsClosed (cone ∪ W o))
    (hfin : ∀ o ∈ slab, volume (cone ∪ W o) ≠ ⊤)
    (hbelow : ∀ p ∈ slab, ‖p.1‖ ≤ 1 → ∀ h' : ℝ, 0 ≤ h' → h' ≤ p.2 → ((p.1, h') : Point) ∈ W p)
    (hconv : ∀ x, Convex ℝ (W x)) (hself : ∀ x ∈ slab, x ∈ W x)
    (hcone : ∀ x, ∀ y ∈ cone, dsq y ≤ dsq x → y ∈ W x)
    {P Q : Place} (hP : InWall P) (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ P.height < O.height ∧ O.axisDist = P.axisDist ∧
      O.direction = P.direction ∧ toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule W (insert (toPoint P) {toPoint O})) <
        volume (unionRule W (insert (toPoint Q) {toPoint O})) := by
  have hr := hP.1.axisDist_pos
  have hdP := hP.1.depth_pos
  set T := Cells.tanTilt Q with hTdef
  have hTP : P.axisDist / (1 - P.height) < T := htilt
  have hTpos : 0 < T := lt_of_le_of_lt (div_nonneg hr.le hdP.le) hTP
  have hrT : P.axisDist / T < 1 - P.height := by
    rw [div_lt_iff₀ hTpos]; rw [div_lt_iff₀ hdP] at hTP; linarith
  have hrT0 : 0 < P.axisDist / T := div_pos hr hTpos
  set z := (P.height + (1 - P.axisDist / T)) / 2 with hz
  have hz1 : P.height < z := by linarith
  have hz2 : z < 1 - P.axisDist / T := by linarith
  have hzmem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [P.height_mem.1], by linarith⟩
  set O := mkPl z P.direction P.axisDist hzmem P.dist_nonneg with hO
  have hOh : O.height = z := rfl
  have hdO : 0 < 1 - z := by linarith
  have hOcell : IsCell O :=
    ⟨⟨show coneRadius z ≤ P.axisDist by unfold coneRadius; linarith [hP.1.depth_le_axisDist],
      fun h => absurd h.1 (by show z ≠ 1; linarith)⟩, show z < 1 by linarith⟩
  have hOwall : InWall O := ⟨hOcell, hP.2⟩
  have hOtilt : Cells.tanTilt O < T := by
    show P.axisDist / (1 - z) < T
    rw [div_lt_iff₀ hdO]
    have : P.axisDist = P.axisDist / T * T := by field_simp
    nlinarith
  have hpO : toPoint P ∈ W (toPoint O) := by
    have e : toPoint P = (((toPoint O).1, P.height) : Point) := rfl
    rw [e]
    exact hbelow _ (toPoint_mem_slab O) (by rw [norm_toPoint_fst]; exact hP.2) _
      P.height_mem.1 hz1.le
  obtain ⟨hne, hvol⟩ := canRaise_of_cover_tilt hT hWh hcl hfin hconv hself hcone hOcell hQ hdir
    hOtilt hQd hpO
  exact ⟨O, hOwall, hz1, rfl, rfl, ne_of_height_ne (by rw [hOh]; linarith), hne, hvol⟩

/-! ### The three drawings -/

theorem shadowOf_canRaise_of_tilt_lt_inWall {P Q : Place} (hP : InWall P) (hr1 : P.axisDist < 1)
    (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule shadowOf (insert (toPoint P) {toPoint O})) <
        volume (unionRule shadowOf (insert (toPoint Q) {toPoint O})) :=
  canRaise_of_tilt_lt_inWall shadowOf_tanClosed shadowOf_hW isClosed_cone_union_shadowOf
    (fun _ ho => shadowOf_oneCell_ne_top ho) (fun _ hε _ hp => mem_shadowOf_push hε hp)
    (fun _ => convex_convexHull ℝ _) (fun x _ => mem_shadowOf_self x)
    (fun x _ hy _ => cone_subset_shadowOf x hy) hP hr1 hQ hdir htilt hQd

theorem Sec_canRaise_of_tilt_lt_inWall {P Q : Place} (hP : InWall P) (hr1 : P.axisDist < 1)
    (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule Sec (insert (toPoint P) {toPoint O})) <
        volume (unionRule Sec (insert (toPoint Q) {toPoint O})) :=
  canRaise_of_tilt_lt_inWall Sec_tanClosed Sec_hW isClosed_cone_union_Sec
    (fun o _ => Sec_oneCell_ne_top o) (fun _ hε _ hp => mem_Sec_push hε hp)
    (fun x => convex_Sec x) (fun _ hx => mem_Sec_self hx) Sec_cone_near hP hr1 hQ hdir htilt hQd

theorem sweep_canRaise_of_tilt_lt_inWall {P Q : Place} (hP : InWall P) (hr1 : P.axisDist < 1)
    (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule sweep (insert (toPoint P) {toPoint O})) <
        volume (unionRule sweep (insert (toPoint Q) {toPoint O})) :=
  canRaise_of_tilt_lt_inWall sweep_tanClosed sweep_hW isClosed_cone_union_sweep
    (fun _ ho => sweep_oneCell_ne_top ho) (fun _ hε _ hp => mem_sweep_push hε hp)
    (fun x => convex_sweep x) (fun _ hx => mem_sweep_self hx)
    (fun x _ hy _ => cone_subset_sweep x hy) hP hr1 hQ hdir htilt hQd

theorem shadowOf_canRaise_of_tilt_lt_above {P Q : Place} (hP : InWall P) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ P.height < O.height ∧ O.axisDist = P.axisDist ∧
      O.direction = P.direction ∧ toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule shadowOf (insert (toPoint P) {toPoint O})) <
        volume (unionRule shadowOf (insert (toPoint Q) {toPoint O})) :=
  canRaise_of_tilt_lt_above shadowOf_tanClosed shadowOf_hW isClosed_cone_union_shadowOf
    (fun _ ho => shadowOf_oneCell_ne_top ho)
    (fun _ hp hr _ h0 hh => mem_shadowOf_below hp hr h0 hh)
    (fun _ => convex_convexHull ℝ _) (fun x _ => mem_shadowOf_self x)
    (fun x _ hy _ => cone_subset_shadowOf x hy) hP hQ hdir htilt hQd

theorem sweep_canRaise_of_tilt_lt_above {P Q : Place} (hP : InWall P) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    ∃ O : Place, InWall O ∧ P.height < O.height ∧ O.axisDist = P.axisDist ∧
      O.direction = P.direction ∧ toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint Q ∧
      volume (unionRule sweep (insert (toPoint P) {toPoint O})) <
        volume (unionRule sweep (insert (toPoint Q) {toPoint O})) :=
  canRaise_of_tilt_lt_above sweep_tanClosed sweep_hW isClosed_cone_union_sweep
    (fun _ ho => sweep_oneCell_ne_top ho)
    (fun _ hp _ _ h0 hh => mem_sweep_below hp h0 hh)
    (fun x => convex_sweep x) (fun _ hx => mem_sweep_self hx)
    (fun x _ hy _ => cone_subset_sweep x hy) hP hQ hdir htilt hQd

/-! ### The rise, inside the wall -/

section Rise
variable {P : Place} {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure}

/-- **Rise inside the wall: can raise beside an in-wall neighbour, all three drawings**, for a cell
strictly inside the wall (`axisDist < 1`), `h < h' < 1`, departure positive. The raised cell is
itself inside the wall (`mvRise_inWall_iff`). -/
theorem mvRise_canRaise_inWall (hP : InWall P) (hr1 : P.axisDist < 1) (hlt : h' < 1)
    (hup : P.height < h') (hdp : 0 < P.departure) :
    InWall (mvRise P h' hh h1 hd) ∧
    (∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint (mvRise P h' hh h1 hd) ∧
      volume (unionRule shadowOf (insert (toPoint P) {toPoint O})) <
        volume (unionRule shadowOf (insert (toPoint (mvRise P h' hh h1 hd)) {toPoint O}))) ∧
    (∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint (mvRise P h' hh h1 hd) ∧
      volume (unionRule Sec (insert (toPoint P) {toPoint O})) <
        volume (unionRule Sec (insert (toPoint (mvRise P h' hh h1 hd)) {toPoint O}))) ∧
    (∃ O : Place, InWall O ∧ O.height = P.height ∧ O.direction = P.direction ∧
      toPoint O ≠ toPoint P ∧ toPoint O ≠ toPoint (mvRise P h' hh h1 hd) ∧
      volume (unionRule sweep (insert (toPoint P) {toPoint O})) <
        volume (unionRule sweep (insert (toPoint (mvRise P h' hh h1 hd)) {toPoint O}))) := by
  have hQ := (mvRise_isCell_iff (hh := hh) (h1 := h1) (hd := hd)).2 hlt
  have ht := mvRise_tanTilt_lt (hh := hh) (h1 := h1) (hd := hd) hP.1 hlt hup hdp
  have hQd : 0 < (mvRise P h' hh h1 hd).departure := by rw [mvRise_departure]; exact hdp
  exact ⟨(mvRise_inWall_iff hP).2 hlt,
    shadowOf_canRaise_of_tilt_lt_inWall hP hr1 hQ rfl ht hQd,
    Sec_canRaise_of_tilt_lt_inWall hP hr1 hQ rfl ht hQd,
    sweep_canRaise_of_tilt_lt_inWall hP hr1 hQ rfl ht hQd⟩

/-- **Rise inside the wall, tent and sweep, any in-wall cell (also on the wall)**: can raise
beside an in-wall neighbour straight above the cell. -/
theorem mvRise_canRaise_above (hP : InWall P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) :
    (∃ O : Place, InWall O ∧ P.height < O.height ∧ O.axisDist = P.axisDist ∧
      O.direction = P.direction ∧ toPoint O ≠ toPoint P ∧
      toPoint O ≠ toPoint (mvRise P h' hh h1 hd) ∧
      volume (unionRule shadowOf (insert (toPoint P) {toPoint O})) <
        volume (unionRule shadowOf (insert (toPoint (mvRise P h' hh h1 hd)) {toPoint O}))) ∧
    (∃ O : Place, InWall O ∧ P.height < O.height ∧ O.axisDist = P.axisDist ∧
      O.direction = P.direction ∧ toPoint O ≠ toPoint P ∧
      toPoint O ≠ toPoint (mvRise P h' hh h1 hd) ∧
      volume (unionRule sweep (insert (toPoint P) {toPoint O})) <
        volume (unionRule sweep (insert (toPoint (mvRise P h' hh h1 hd)) {toPoint O}))) := by
  have hQ := (mvRise_isCell_iff (hh := hh) (h1 := h1) (hd := hd)).2 hlt
  have ht := mvRise_tanTilt_lt (hh := hh) (h1 := h1) (hd := hd) hP.1 hlt hup hdp
  have hQd : 0 < (mvRise P h' hh h1 hd).departure := by rw [mvRise_departure]; exact hdp
  exact ⟨shadowOf_canRaise_of_tilt_lt_above hP hQ rfl ht hQd,
    sweep_canRaise_of_tilt_lt_above hP hQ rfl ht hQd⟩

end Rise

/-! ## 8. Why the sector case on the wall is not settled here

Archived envelope basis (see §3): kept as history, not part of the model. -/

/-- **The separation route is closed for the sector on the wall.** If a point sits on the wall
(`‖p.1‖ = 1`) strictly between the floor and A's height, and a point `o` of the slab within the
wall holds it in its sector, then `o` is that same point. So for a cell on the wall, no in-wall
neighbour distinct from it has a sector holding it, and the one-neighbour covering argument used
for straight down and for the rise cannot be run for the sector. (It says nothing about whether
such a move can raise the sector's drawn volume by another route; that stays open.) -/
theorem Sec_onWall_cover_eq {p o : Point} (hp1 : ‖p.1‖ = 1) (hp0 : 0 < p.2) (hp2 : p.2 < 1)
    (ho : o ∈ slab) (ho1 : ‖o.1‖ ≤ 1) (hmem : p ∈ Sec o) : o = p := by
  have hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 ≤ ‖o.1‖ ^ 2 + (1 - o.2) ^ 2 :=
    distA_le_distA_iff.1 hmem.2.2
  rw [hp1] at hd
  have hon : 0 ≤ ‖o.1‖ := norm_nonneg _
  -- the tangent test along the cell's own direction
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c * inner ℝ p.1 o.1 + o.2 ≤ 1 → c ≤ 1 - p.2 := by
    intro c hc0 hc1 hco
    have hn : ‖c • p.1‖ ≤ 1 := by rw [norm_smul, hp1, Real.norm_of_nonneg hc0]; linarith
    have hoin : o ∈ tanHalf (c • p.1) := by
      show inner ℝ (c • p.1) o.1 + o.2 ≤ 1
      rw [real_inner_smul_left]; exact hco
    have h := Sec_tanClosed o (c • p.1) hn hoin hmem
    change inner ℝ (c • p.1) p.1 + p.2 ≤ 1 at h
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hp1] at h
    linarith
  have hw : inner ℝ p.1 o.1 ≤ 1 := by
    have := real_inner_le_norm p.1 o.1
    rw [hp1] at this; linarith
  have ho2 : o.2 = p.2 := by
    have hle : o.2 ≤ p.2 := by
      by_contra hgt
      push Not at hgt
      have h1 : 0 ≤ 1 - o.2 := by linarith [ho.2]
      have h2 : 1 - o.2 < 1 - p.2 := by linarith
      have : (1 - o.2) ^ 2 < (1 - p.2) ^ 2 := by nlinarith
      nlinarith
    by_contra hne
    have hlt : o.2 < p.2 := lt_of_le_of_ne hle hne
    have hc0 : 0 ≤ 1 - (p.2 + o.2) / 2 := by linarith [ho.1]
    have := key (1 - (p.2 + o.2) / 2) hc0 (by linarith [ho.1])
      (by nlinarith [mul_le_mul_of_nonneg_left hw hc0])
    linarith
  have hon1 : ‖o.1‖ = 1 := by
    rw [ho2] at hd
    nlinarith
  have hw1 : inner ℝ p.1 o.1 = 1 := by
    by_contra hne
    have hwlt : inner ℝ p.1 o.1 < 1 := lt_of_le_of_ne hw hne
    rcases le_or_gt (inner ℝ p.1 o.1) 0 with hw0 | hw0
    · have := key 1 zero_le_one le_rfl (by rw [ho2]; nlinarith)
      linarith
    · set w := inner ℝ p.1 o.1 with hwdef
      set c2 := 2 * (1 - p.2) / (1 + w) with hc2def
      have hc2 : c2 * (1 + w) = 2 * (1 - p.2) := by
        rw [hc2def]; field_simp
      have hc2pos : 0 < c2 := by rw [hc2def]; apply div_pos <;> linarith
      have hc2gt : 1 - p.2 < c2 := by nlinarith
      have hc2w : c2 * w ≤ 1 - p.2 := by nlinarith
      set c := min 1 c2 with hcdef
      have hc0 : 0 ≤ c := le_min zero_le_one hc2pos.le
      have hcle : c ≤ c2 := min_le_right _ _
      have hcw : c * w ≤ 1 - p.2 := le_trans (mul_le_mul_of_nonneg_right hcle hw0.le) hc2w
      have := key c hc0 (min_le_left _ _) (by rw [ho2]; linarith)
      have hcgt : 1 - p.2 < c := lt_min (by linarith) hc2gt
      linarith
  have he : ‖o.1‖ • p.1 = ‖p.1‖ • o.1 :=
    inner_eq_norm_mul_iff_real.1 (by rw [hw1, hp1, hon1]; ring)
  rw [hp1, hon1, one_smul, one_smul] at he
  exact Prod.ext he.symm ho2

/-- The same on places: a cell on the wall, above the floor, lies in the sector of an in-wall cell
only if that cell sits at the same point. -/
theorem Sec_onWall_cover_eq_place {P O : Place} (hP : InWall P) (hwall : P.axisDist = 1)
    (hh : 0 < P.height) (hO : InWall O) (hmem : toPoint P ∈ Sec (toPoint O)) :
    toPoint O = toPoint P :=
  Sec_onWall_cover_eq (by rw [norm_toPoint_fst]; exact hwall) hh hP.1.2 (toPoint_mem_slab O)
    (by rw [norm_toPoint_fst]; exact hO.2) hmem

end

end ObeliskV1.Expressionspace
