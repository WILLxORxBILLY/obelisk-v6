import ObeliskV6.Analysis.V1.StaleFactspace
import ObeliskV6.Analysis.V1.SlideLaw

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/VersionCandidates.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What the held version of factspace could decide for a cell: three candidates compared

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its candidates (`aimStep`,
`FollowsTarget`, `FollowsAim`, `tRunPlace`, `tRunCells`) move a cell's place toward a target between
moments. So these results describe cells that move, a basis W-090 withdrew. They stand as
mathematics under that assumption, not as theory; whether any of them can be re-read as a change in
what fixed places carry is not decided here (see `FixedCells`). This note changes no statement,
definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the drawing-quantified results only (`nothing_volume_le`,
`coneRule_volume_le`, `strength_volume_le`, `drawing_raise`, `straightIn_step_no_raise`, `wP_mem`,
`step_contrast`, `aim_can_raise`); `raise_of_covered_apart` uses it in its proof only. *Do not rest
on it:* the three candidates and their runs (`aimStep`, `aimBy`, `TargetRule`, `FollowsTarget`,
`FollowsNothing`, `FollowsStrength`, `FollowsAim`, the witnesses, ...; 98 declarations).

`SlideLaw.Drawing.region` includes the sector case (`sector => Sec`, and `Sec` is built on
`Interior.Cdir`), so every result quantified over a `Drawing` includes an instance that rests on the
angle test; its tent and sweep instances do not.

Measures along lines from A used here (`halfWidth`, `relDep`) are kept as quantities only: no
meaning and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Factspace-version research, session 62d1a55c, 2026-11-10, no tracker issue (the brief says so).
Run folder `records/runs/20261110-factspace-version-research/`. Outside the build root: build it
with `lake build ObeliskV1.VersionCandidates`; axioms in `check/VersionCandidatesAxioms.lean`.

## What is Will's

His words, turn 8 of the 2026-11-08/09 thread
(`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`, line 604), verbatim:

> [the owner's words; kept in the source repository]

Asked what the version of factspace a cell holds should decide for that cell, he answered
(ledger row `dec-20261110-factspace-version-research-it`), verbatim:

> [the owner's words; kept in the source repository]

Nothing is selected. He calls turn 8 a hypothesis; it is not an approved claim.

## What is the agent's

Everything below the quotations: the three candidate laws, the aim step, the target rules, the
witnesses, and every theorem. Every definition is an ADDED candidate encoding and adopts nothing.
Each candidate is a separate law joined on top of `StaleFactspace` (namespace
`Obelisk.Factspace`) and the slide law (`Obelisk.SlideLaw`), on Obelisk's own `Cells` and
`Place`. Drawn-volume statements are made for all three built drawings through
`SlideLaw.Drawing` (tent `shadowOf`, sector `Sec`, sweep `sweep`), never the tent alone.

**(1) TARGET.** The version a cell holds supplies a target place for it: `aim : ℕ → Label → Place`
(version index and label to a place; a content-based aim `V → Label → Place` is the special case
`aim ∘ version`). The step is `aimBy r T P` (agent's choice, §0): move the fraction `r` of the way
from `P` to the target `T` in each of the three cylindrical coordinates: height and distance from
the axis linearly, direction the shorter way round. So height gap, signed angular gap and
departure gap to `T` are each multiplied by `1 − r` (`aimBy_height_gap`, `aimBy_angle_gap`,
`aimBy_departure_gap`). At `r = 0` it is no move, at `r = 1` it lands on `T` (`aimBy_one`). When
`T` is the surface point at the cell's own height and direction (`surfPlace`), it is exactly the
slide (`aimBy_surfPlace`). It never leaves the cells (`aimBy_isCell`).

**Needs Will before (1) is read as a candidate for the theory.** This encoding attaches the target
to a cell (through its label and the version it holds). The approved text gives targets to agents,
not cells: an agent [the owner's words; kept in the source repository]
(`theory/CURRENT-POSITION.md`, line 35). Candidate (1) as encoded is in tension with that line;
whose setpoint an aim map is (the cell's, or the agent's moving it) is a meaning question for
Will, not settled here.

**(2) STRENGTH.** The version sets the slide's rate: `rate = f (staleness)`.

**(3) NOTHING ABOUT MOTION.** Places follow the slide whatever the versions; versions then matter
only for persuasion, which is not modelled here (persuasion is the bare given predicate of
`StaleFactspace`).

## Results

* **The lenses' structural point, checked.** With the fixed cone and no setpoint beyond the
  surface point at the cell's own height and direction (`coneRule`), candidate (1) is the slide,
  for every version record (`followsTarget_coneRule_iff`): a stale and a current cell at the same
  place, at the same rate, have the same next place (`coneRule_same_next`) and the same whole
  future (`coneRule_same_future`). More generally any version-blind target rule makes the version
  record irrelevant (`followsTarget_versionBlind_iff`). So (1) says something only with a genuine
  aim map, which the cone alone does not supply.
* **(1) with a genuine aim map.** Two cells at the same place holding versions whose targets
  differ in height reach different places at any positive rate (`aim_split`); at rate 1 each
  lands on its own version's target (`aim_lands`), so a stale cell can reach departure 0 at a
  place that is not the current version's target (`stale_lands_elsewhere`). A never-persuaded
  cell with rates bounded below converges, coordinate by coordinate, to its stale target
  (`never_persuaded_converges`). That the stale target differs from the current one is a
  hypothesis of these theorems (`hne`, `hT`), not derived. Toward a surface target, departure
  never rises, for any cell, stale or not (`aimBy_departure_le`); toward a target with positive
  departure it can rise (`aimBy_departure`). **Drawn volume:** candidate (1) does not inherit the
  slide's never-raises. Under each of the three drawings there is a run of (1), two genuine
  distinct cells, all targets on the surface, in which a never-persuaded cell's one step at the
  hand-picked rate 1/2 toward its stale target, beside one companion, strictly raises the drawn
  volume (`aim_can_raise`); the aim map is a hand-built witness (`wAim`). From the same place, at
  the same rate, beside the same companion, the step toward the straight-in target never raises
  (`straightIn_step_no_raise`). So under (1) the held version can make the difference between the
  drawn volume rising or not; this is one hand-built one-step witness, not a general law.
* **(2) STRENGTH.** Height and direction never change (`strength_height_eq`,
  `strength_direction_eq`); two cells from one place share height and direction at every
  moment (`strength_same_track`) and both departures tend to 0 when `f` is bounded below
  (`strength_same_limit`): same end place, only timing differs; a staler cell lags
  (`strength_lag`, `f` antitone), strictly when its rate is strictly smaller
  (`strength_lag_strict_one`). If `f s = 0` for `s ≥ B`, a cell kept stale by at least `B`
  stops dead (`strength_stalls`), and a never-persuaded cell, while factspace keeps moving,
  stalls forever at positive departure (`strength_stalls_forever`). The drawn volume never rises
  (`strength_volume_le`).
* **(3) NOTHING.** The law does not mention the version record (`nothing_indep`); two cells at one
  place at the same rate have identical futures whatever versions they hold
  (`nothing_same_future`); the drawn volume never rises (`nothing_volume_le`). (3) is (2) with a
  constant `f` (`strength_const_iff`) and (1) with `coneRule` (`followsTarget_coneRule_iff`).
* **Runs exist** for every target rule with cell-valued targets, every rate and every version
  record (`exists_target_run`).

## What is not shown

Which candidate is right (that is Will's); anything about persuasion beyond `StaleFactspace`'s
bare predicate; the gated (Levin), constraint (Deacon) and payoff-ranking (Hoffman) readings of
`lenses.md`, which are not encoded; whether candidate (1)'s volume rise survives targets at the
cell's own direction (not settled here); any coupling between cells; which clock a moment is.
-/

namespace ObeliskV1.VersionCandidates

open MeasureTheory Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.SlideLaw
  ObeliskV1.Factspace Set Filter Topology InnerProductGeometry

noncomputable section

/-! ## 0. The aim step -/

/-- ADDED candidate encoding, adopts nothing. One step from `P` toward the target `T` at rate
`r ∈ [0, 1]`: height and distance from the axis move the fraction `r` of the way linearly; the
direction turns by `r` times the signed angle from `P`'s direction to `T`'s (the shorter way round,
`Real.Angle.toReal`). -/
def aimStep (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) : Place where
  height := (1 - r) * P.height + r * T.height
  direction := P.direction + ((r * (T.direction - P.direction).toReal : ℝ) : Real.Angle)
  axisDist := (1 - r) * P.axisDist + r * T.axisDist
  height_mem := by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [hr.2]) P.height_mem.1)
        (mul_nonneg hr.1 T.height_mem.1)
    · nlinarith [mul_le_mul_of_nonneg_left P.height_mem.2 (sub_nonneg.2 hr.2),
        mul_le_mul_of_nonneg_left T.height_mem.2 hr.1]
  dist_nonneg := add_nonneg (mul_nonneg (by linarith [hr.2]) P.dist_nonneg)
    (mul_nonneg hr.1 T.dist_nonneg)

/-- ADDED candidate encoding, adopts nothing. `aimStep` made total: a rate outside `[0, 1]` is
read as no move (as `SlideLaw.slideBy` does). -/
def aimBy (r : ℝ) (T P : Place) : Place :=
  if hr : r ∈ Icc (0 : ℝ) 1 then aimStep r hr T P else P

theorem aimBy_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    aimBy r T P = aimStep r hr T P := by
  simp only [aimBy, hr, dite_true]

theorem aimBy_height {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).height = (1 - r) * P.height + r * T.height := by
  rw [aimBy_of_mem hr]; rfl

theorem aimBy_axisDist {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).axisDist = (1 - r) * P.axisDist + r * T.axisDist := by
  rw [aimBy_of_mem hr]; rfl

theorem aimBy_direction {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).direction =
      P.direction + ((r * (T.direction - P.direction).toReal : ℝ) : Real.Angle) := by
  rw [aimBy_of_mem hr]; rfl

/-- Departure after a step: the same weighted average of the two departures. -/
theorem aimBy_departure {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).departure = (1 - r) * P.departure + r * T.departure := by
  unfold Place.departure coneRadius
  rw [aimBy_axisDist hr, aimBy_height hr]
  ring

/-- The departure gap to the target is multiplied by `1 − r`. -/
theorem aimBy_departure_gap {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).departure - T.departure = (1 - r) * (P.departure - T.departure) := by
  rw [aimBy_departure hr]; ring

/-- Toward a target on the surface, departure never rises, for any cell (stale or not; the
statement does not mention versions). Toward a target with positive departure it can rise
(`aimBy_departure`). -/
theorem aimBy_departure_le (r : ℝ) {T P : Place} (hP : 0 ≤ P.departure) (hT : T.departure = 0) :
    (aimBy r T P).departure ≤ P.departure := by
  by_cases hr : r ∈ Icc (0 : ℝ) 1
  · rw [aimBy_departure hr, hT]
    nlinarith [hr.1, hr.2]
  · simp only [aimBy, hr, dite_false, le_refl]

/-- The height gap to the target is multiplied by `1 − r`. -/
theorem aimBy_height_gap {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (aimBy r T P).height - T.height = (1 - r) * (P.height - T.height) := by
  rw [aimBy_height hr]; ring

/-- The signed angle from the cell's direction to the target's is multiplied by `1 − r`. -/
theorem aimBy_angle_gap {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (T P : Place) :
    (T.direction - (aimBy r T P).direction).toReal =
      (1 - r) * (T.direction - P.direction).toReal := by
  rw [aimBy_direction hr]
  set δ := (T.direction - P.direction).toReal with hδ
  have hc : T.direction - P.direction = ((δ : ℝ) : Real.Angle) := (Real.Angle.coe_toReal _).symm
  have e : T.direction - (P.direction + ((r * δ : ℝ) : Real.Angle)) =
      (((1 - r) * δ : ℝ) : Real.Angle) := by
    calc T.direction - (P.direction + ((r * δ : ℝ) : Real.Angle))
        = (T.direction - P.direction) - ((r * δ : ℝ) : Real.Angle) := by abel
      _ = ((δ : ℝ) : Real.Angle) - ((r * δ : ℝ) : Real.Angle) := by rw [hc]
      _ = (((1 - r) * δ : ℝ) : Real.Angle) := by rw [← Real.Angle.coe_sub]; congr 1; ring
  rw [e, Real.Angle.toReal_coe_eq_self_iff]
  have h1 := Real.Angle.neg_pi_lt_toReal (T.direction - P.direction)
  have h2 := Real.Angle.toReal_le_pi (T.direction - P.direction)
  rw [← hδ] at h1 h2
  have hr0 := hr.1
  have hr1 := hr.2
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · constructor <;> nlinarith [mul_nonneg hr0 hδ0, mul_nonneg (sub_nonneg.2 hr1) hδ0,
      Real.pi_pos]
  · constructor <;> nlinarith [mul_nonneg hr0 (le_of_lt (neg_pos.2 hδ0)),
      mul_nonneg (sub_nonneg.2 hr1) (le_of_lt (neg_pos.2 hδ0)), Real.pi_pos]

/-- A step from a cell toward a cell is a cell, at every rate. -/
theorem aimBy_isCell (r : ℝ) {T P : Place} (hP : IsCell P) (hT : IsCell T) :
    IsCell (aimBy r T P) := by
  unfold aimBy
  split_ifs with hr
  · have hr0 := hr.1
    have hr1 := hr.2
    have hlt : (aimStep r hr T P).height < 1 := by
      show (1 - r) * P.height + r * T.height < 1
      rcases eq_or_lt_of_le hr1 with h | h
      · subst h; have := hT.2; linarith
      · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hP.2),
          mul_nonneg hr0 (sub_nonneg.2 hT.2.le)]
    refine ⟨⟨?_, fun h => absurd h.1 (ne_of_lt hlt)⟩, hlt⟩
    show coneRadius ((1 - r) * P.height + r * T.height) ≤ (1 - r) * P.axisDist + r * T.axisDist
    have h1 := hP.1.1
    have h2 := hT.1.1
    unfold coneRadius at h1 h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr1), mul_le_mul_of_nonneg_left h2 hr0]
  · exact hP

/-- Two places with the same height, direction and distance from the axis are equal. -/
theorem place_ext {P Q : Place} (h1 : P.height = Q.height) (h2 : P.direction = Q.direction)
    (h3 : P.axisDist = Q.axisDist) : P = Q := by
  cases P; cases Q
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- Rate one lands on the target. -/
theorem aimBy_one (T P : Place) : aimBy 1 T P = T := by
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine place_ext ?_ ?_ ?_
  · rw [aimBy_height hr]; ring
  · rw [aimBy_direction hr, one_mul, Real.Angle.coe_toReal]; abel
  · rw [aimBy_axisDist hr]; ring

/-- Rate zero is no move. -/
theorem aimBy_zero (T P : Place) : aimBy 0 T P = P := by
  have hr : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine place_ext ?_ ?_ ?_
  · rw [aimBy_height hr]; ring
  · rw [aimBy_direction hr, zero_mul, Real.Angle.coe_zero, add_zero]
  · rw [aimBy_axisDist hr]; ring

/-- ADDED candidate encoding, adopts nothing. The surface point at a place's own height and
direction, as a place (the point `MoveKinds.surfPt` of the slide). -/
def surfPlace (P : Place) : Place where
  height := P.height
  direction := P.direction
  axisDist := 1 - P.height
  height_mem := P.height_mem
  dist_nonneg := sub_nonneg.2 P.height_mem.2

theorem toPoint_surfPlace (P : Place) : toPoint (surfPlace P) = surfPt P := rfl

theorem surfPlace_departure (P : Place) : (surfPlace P).departure = 0 := by
  unfold Place.departure coneRadius surfPlace; ring

theorem surfPlace_isCell {P : Place} (hP : IsCell P) : IsCell (surfPlace P) :=
  ⟨⟨by show coneRadius P.height ≤ 1 - P.height; rfl,
    fun h => absurd h.1 (ne_of_lt hP.2)⟩, hP.2⟩

/-- **The aim step toward the straight-in surface point is the slide**, at every rate. -/
theorem aimBy_surfPlace (r : ℝ) (P : Place) : aimBy r (surfPlace P) P = slideBy r P := by
  by_cases hr : r ∈ Icc (0 : ℝ) 1
  · refine place_ext ?_ ?_ ?_
    · rw [aimBy_height hr, slideBy_height]; show _ = P.height; simp only [surfPlace]; ring
    · rw [aimBy_direction hr, slideBy_direction]
      simp only [surfPlace, sub_self, Real.Angle.toReal_zero, mul_zero, Real.Angle.coe_zero,
        add_zero]
    · rw [aimBy_axisDist hr, slideBy_of_mem hr]
      show _ = (1 - P.height) + (1 - r) * P.departure
      simp only [surfPlace]
      unfold Place.departure coneRadius
      ring
  · simp only [aimBy, slideBy, hr, dite_false]

/-! ## 1. Target rules and the joined law -/

/-- ADDED candidate encoding, adopts nothing. A target rule: from the index of the version a cell
holds, its label and its present place, to the place it is aimed at. -/
abbrev TargetRule (Label : Type*) := ℕ → Label → Place → Place

variable {Label V : Type*}

/-- ADDED candidate encoding, adopts nothing. **The joined law for a target rule.** At every
moment presence is unchanged and each present cell takes one `aimBy` step, at its rate, toward the
target its rule gives for the version it holds. -/
def FollowsTarget (tgt : TargetRule Label) (rate : Label → ℕ → ℝ) (C : Cells Label ℕ)
    (S : StaleFactspace C V) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧
    ∀ l ∈ C.present n,
      C.place l (n + 1) = aimBy (rate l n) (tgt (S.held l n) l (C.place l n)) (C.place l n)

/-- ADDED candidate encoding, adopts nothing. Candidate (1)'s rule: a genuine aim map, from version
index and label to a place, not reading the cell's present place. -/
def aimRule (aim : ℕ → Label → Place) : TargetRule Label := fun k l _ => aim k l

/-- ADDED candidate encoding, adopts nothing. The only target the fixed cone supplies by itself:
the surface point at the cell's own height and direction, whatever the version. -/
def coneRule : TargetRule Label := fun _ _ P => surfPlace P

/-- ADDED candidate encoding, adopts nothing. A target rule is version-blind when the version
index never changes the target. -/
def VersionBlind (tgt : TargetRule Label) : Prop := ∀ k k' l P, tgt k l P = tgt k' l P

theorem coneRule_versionBlind : VersionBlind (coneRule (Label := Label)) := fun _ _ _ _ => rfl

/-- **Version-blind rules do not see the version record**: the law holds with one version record
exactly when it holds with any other over the same cells. -/
theorem followsTarget_versionBlind_iff {tgt : TargetRule Label} (hb : VersionBlind tgt)
    {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S S' : StaleFactspace C V) :
    FollowsTarget tgt rate C S ↔ FollowsTarget tgt rate C S' := by
  constructor
  · intro h n
    refine ⟨(h n).1, fun l hl => ?_⟩
    rw [(h n).2 l hl, hb (S.held l n) (S'.held l n)]
  · intro h n
    refine ⟨(h n).1, fun l hl => ?_⟩
    rw [(h n).2 l hl, hb (S'.held l n) (S.held l n)]

/-- **The collapse.** With only the fixed cone's own target, candidate (1) is the slide law, for
every version record. -/
theorem followsTarget_coneRule_iff {rate : Label → ℕ → ℝ} {C : Cells Label ℕ}
    (S : StaleFactspace C V) : FollowsTarget coneRule rate C S ↔ FollowsSlide C rate := by
  constructor
  · intro h n
    refine ⟨(h n).1, fun l hl => ?_⟩
    show C.place l (n + 1) = slideBy (rate l n) (C.place l n)
    rw [(h n).2 l hl]
    exact aimBy_surfPlace _ _
  · intro h n
    refine ⟨(h n).1, fun l hl => ?_⟩
    rw [h.place_succ hl]
    exact (aimBy_surfPlace _ _).symm

/-! ## 2. Candidate (3): nothing about motion -/

/-- ADDED candidate encoding, adopts nothing. **Candidate (3).** Places follow the slide at a
given rate; the version record is not read. -/
def FollowsNothing (rate : Label → ℕ → ℝ) (C : Cells Label ℕ) (_S : StaleFactspace C V) : Prop :=
  FollowsSlide C rate

/-- (3) does not mention the version record. -/
theorem nothing_indep {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S S' : StaleFactspace C V) :
    FollowsNothing rate C S ↔ FollowsNothing rate C S' := Iff.rfl

/-- Under the slide, two cells that start at one place and have the same rates have the same
place at every moment. -/
theorem slide_same_future {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (h : FollowsSlide C rate)
    {l l' : Label} (hl : l ∈ C.present 0) (hl' : l' ∈ C.present 0)
    (hr : ∀ n, rate l n = rate l' n) (h0 : C.place l 0 = C.place l' 0) :
    ∀ n, C.place l n = C.place l' n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h.place_succ (h.mem_present hl n), h.place_succ (h.mem_present hl' n), ih, hr]

/-- **(3): identical futures, whatever the versions.** For every version record `S` (so in
particular when `l` is stale and `l'` current), two cells at one place with the same rates have
the same place at every moment. -/
theorem nothing_same_future {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S : StaleFactspace C V)
    (h : FollowsNothing rate C S) {l l' : Label} (hl : l ∈ C.present 0) (hl' : l' ∈ C.present 0)
    (hr : ∀ n, rate l n = rate l' n) (h0 : C.place l 0 = C.place l' 0) :
    ∀ n, C.place l n = C.place l' n :=
  slide_same_future h hl hl' hr h0

/-- **The collapse, one step.** With only the cone's own target, two cells at one place at one
moment with the same rate have the same place one moment later, whatever versions they hold (in
particular when one is stale and the other current). -/
theorem coneRule_same_next {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} {S : StaleFactspace C V}
    (h : FollowsTarget coneRule rate C S) {l l' : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hl' : l' ∈ C.present n) (hp : C.place l n = C.place l' n) (hr : rate l n = rate l' n) :
    C.place l (n + 1) = C.place l' (n + 1) := by
  rw [(h n).2 l hl, (h n).2 l' hl', hp, hr]
  rfl

/-- **The collapse, on two cells.** With only the cone's own target, a stale and a current cell
at one place with the same rates have identical futures. -/
theorem coneRule_same_future {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S : StaleFactspace C V)
    (h : FollowsTarget coneRule rate C S) {l l' : Label} (hl : l ∈ C.present 0)
    (hl' : l' ∈ C.present 0) (hr : ∀ n, rate l n = rate l' n)
    (h0 : C.place l 0 = C.place l' 0) : ∀ n, C.place l n = C.place l' n :=
  slide_same_future ((followsTarget_coneRule_iff S).1 h) hl hl' hr h0

/-- (3): the drawn volume never rises, under each of the three drawings. -/
theorem nothing_volume_le {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S : StaleFactspace C V)
    (h : FollowsNothing rate C S) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  FollowsSlide.volume_le h D hmn

/-- (1) with only the cone's target: the drawn volume never rises, under each drawing. -/
theorem coneRule_volume_le {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} (S : StaleFactspace C V)
    (h : FollowsTarget coneRule rate C S) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  FollowsSlide.volume_le ((followsTarget_coneRule_iff S).1 h) D hmn

/-! ## 3. Candidate (2): the version sets the strength -/

/-- ADDED candidate encoding, adopts nothing. **Candidate (2).** Places follow the slide at rate
`f (staleness)`. -/
def FollowsStrength (f : ℕ → ℝ) (C : Cells Label ℕ) (S : StaleFactspace C V) : Prop :=
  FollowsSlide C (fun l n => f (S.staleness l n))

/-- (3) is (2) with a constant `f`. -/
theorem strength_const_iff (c : ℝ) {C : Cells Label ℕ} (S : StaleFactspace C V) :
    FollowsStrength (fun _ => c) C S ↔ FollowsNothing (fun _ _ => c) C S := Iff.rfl

section Strength

variable {f : ℕ → ℝ} {C : Cells Label ℕ} {S : StaleFactspace C V}

theorem strength_height_eq (h : FollowsStrength f C S) {l : Label} (hl : l ∈ C.present 0)
    (n : ℕ) : (C.place l n).height = (C.place l 0).height :=
  FollowsSlide.height_eq h hl n

theorem strength_direction_eq (h : FollowsStrength f C S) {l : Label} (hl : l ∈ C.present 0)
    (n : ℕ) : (C.place l n).direction = (C.place l 0).direction :=
  FollowsSlide.direction_eq h hl n

/-- **(2): same track.** Two cells from one place share height and direction at every moment,
whatever versions they hold. -/
theorem strength_same_track (h : FollowsStrength f C S) {l l' : Label} (hl : l ∈ C.present 0)
    (hl' : l' ∈ C.present 0) (h0 : C.place l 0 = C.place l' 0) (n : ℕ) :
    (C.place l n).height = (C.place l' n).height ∧
      (C.place l n).direction = (C.place l' n).direction := by
  rw [strength_height_eq h hl, strength_height_eq h hl', strength_direction_eq h hl,
    strength_direction_eq h hl', h0]
  exact ⟨rfl, rfl⟩

/-- **(2): same limit.** If `f` takes values in `[ε, 1]` with `ε > 0`, every present cell's
departure tends to zero, stale or current. -/
theorem strength_same_limit (h : FollowsStrength f C S) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ s, f s ∈ Icc ε 1) {l : Label} (hl : l ∈ C.present 0) :
    Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) :=
  FollowsSlide.departure_tendsto_zero h hl
    (fun _ => ⟨hε.le.trans (hf _).1, (hf _).2⟩) hε (fun _ => (hf _).1)

/-- **(2): a staler cell lags.** If `f` is antitone with values in `[0, 1]`, and cell `l` is at
least as stale as cell `l'` at every moment, and they start with the same departure, then `l`'s
departure is at least `l'`'s at every moment. -/
theorem strength_lag (h : FollowsStrength f C S) (hf : ∀ s, f s ∈ Icc (0 : ℝ) 1)
    (hanti : Antitone f) {l l' : Label} (hl : l ∈ C.present 0) (hl' : l' ∈ C.present 0)
    (hst : ∀ i, S.staleness l' i ≤ S.staleness l i)
    (h0 : (C.place l' 0).departure = (C.place l 0).departure) (n : ℕ) :
    (C.place l' n).departure ≤ (C.place l n).departure := by
  rw [FollowsSlide.departure_eq h hl' (fun _ => hf _) n,
    FollowsSlide.departure_eq h hl (fun _ => hf _) n, h0]
  refine mul_le_mul_of_nonneg_right ?_ (C.departure_nonneg l 0)
  apply Finset.prod_le_prod₀
  · intro i _; linarith [(hf (S.staleness l' i)).2]
  · intro i _; linarith [hanti (hst i)]

/-- **(2): the timing really differs.** If at moment 0 the staler cell `l` gets a strictly
smaller rate than `l'`, and both start at the same positive departure, then at moment 1 `l` is
strictly farther out. -/
theorem strength_lag_strict_one (h : FollowsStrength f C S) (hf : ∀ s, f s ∈ Icc (0 : ℝ) 1)
    {l l' : Label} (hl : l ∈ C.present 0) (hl' : l' ∈ C.present 0)
    (h0 : (C.place l' 0).departure = (C.place l 0).departure) (hd : 0 < (C.place l 0).departure)
    (hlt : f (S.staleness l 0) < f (S.staleness l' 0)) :
    (C.place l' 1).departure < (C.place l 1).departure := by
  rw [FollowsSlide.departure_eq h hl' (fun _ => hf _) 1,
    FollowsSlide.departure_eq h hl (fun _ => hf _) 1, h0]
  simp only [Finset.prod_range_one]
  exact mul_lt_mul_of_pos_right (by linarith) hd

/-- **(2): a cell kept stale enough stops dead.** If `f s = 0` for `s ≥ B`, the cell is not
persuaded at any moment from `m` on, and its staleness at `m` is at least `B`, then its place
never changes from `m` on. -/
theorem strength_stalls (h : FollowsStrength f C S) {B : ℕ} (hB : ∀ s, B ≤ s → f s = 0)
    {l : Label} (hl : l ∈ C.present 0) {m : ℕ} (hq : ∀ k, m ≤ k → ¬ S.persuaded l k)
    (hm : B ≤ S.staleness l m) : ∀ n, m ≤ n → C.place l n = C.place l m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hst : S.staleness l m ≤ S.staleness l n :=
      S.staleness_mono_of_quiet (fun k hk _ => hq k hk) hmn
    rw [FollowsSlide.place_succ h (FollowsSlide.mem_present h hl n)]
    show slideBy (f (S.staleness l n)) (C.place l n) = C.place l m
    rw [hB _ (hm.trans hst), slideBy_zero, ih]

/-- **(2): stalled forever at positive departure.** If `f` takes values in `[0, 1)` and is `0`
from staleness `B` on, a never-persuaded cell that starts off the surface, while factspace keeps
moving (`cur` unbounded), stops at some moment `m` for good, at positive departure; its departure
does not tend to zero. -/
theorem strength_stalls_forever (h : FollowsStrength f C S) (hf : ∀ s, f s ∈ Ico (0 : ℝ) 1)
    {B : ℕ} (hB : ∀ s, B ≤ s → f s = 0) {l : Label} (hl : l ∈ C.present 0)
    (hnp : ∀ n, ¬ S.persuaded l n) (hcur : ∀ B, ∃ n, B ≤ S.cur n)
    (hd : 0 < (C.place l 0).departure) :
    ∃ m, (∀ n, m ≤ n → C.place l n = C.place l m) ∧ 0 < (C.place l m).departure ∧
      ¬ Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := S.staleness_unbounded_of_never_persuaded hnp hcur B
  have hstop := strength_stalls h hB hl (fun k _ => hnp k) hm
  have hpos := FollowsSlide.departure_pos h hl (fun i => hf _) hd m
  refine ⟨m, hstop, hpos, fun ht => ?_⟩
  have hev : (fun n => (C.place l n).departure) =ᶠ[atTop] fun _ => (C.place l m).departure :=
    eventually_atTop.2 ⟨m, fun n hn => by show (C.place l n).departure = _; rw [hstop n hn]⟩
  have hc : Tendsto (fun n => (C.place l n).departure) atTop (𝓝 (C.place l m).departure) :=
    tendsto_const_nhds.congr' hev.symm
  exact hpos.ne' (tendsto_nhds_unique hc ht)

/-- (2): the drawn volume never rises, under each of the three drawings. -/
theorem strength_volume_le (h : FollowsStrength f C S) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  FollowsSlide.volume_le h D hmn

end Strength

/-! ## 4. Candidate (1): the version supplies a target -/

/-- ADDED candidate encoding, adopts nothing. **Candidate (1).** Each present cell takes one
`aimBy` step, at its rate, toward the target `aim k l` of the version `k` it holds. -/
def FollowsAim (aim : ℕ → Label → Place) (rate : Label → ℕ → ℝ) (C : Cells Label ℕ)
    (S : StaleFactspace C V) : Prop :=
  FollowsTarget (aimRule aim) rate C S

section Aim

variable {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ} {C : Cells Label ℕ}
  {S : StaleFactspace C V}

theorem FollowsAim.place_succ (h : FollowsAim aim rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) :
    C.place l (n + 1) = aimBy (rate l n) (aim (S.held l n) l) (C.place l n) :=
  (h n).2 l hl

theorem FollowsAim.present_eq (h : FollowsAim aim rate C S) (n : ℕ) :
    C.present n = C.present 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(h n).1, ih]

theorem FollowsAim.mem_present (h : FollowsAim aim rate C S) {l : Label}
    (hl : l ∈ C.present 0) (n : ℕ) : l ∈ C.present n := by
  rw [h.present_eq n]; exact hl

/-- **(1): different versions, different places.** Two cells at one place, stepping at the same
positive rate, toward targets of different heights (the targets of the versions they hold), are
at different places one moment later. -/
theorem aim_split (h : FollowsAim aim rate C S) {l l' : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hl' : l' ∈ C.present n) (hpl : C.place l n = C.place l' n) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrl : rate l n = r) (hrl' : rate l' n = r)
    (hT : (aim (S.held l n) l).height ≠ (aim (S.held l' n) l').height) :
    C.place l (n + 1) ≠ C.place l' (n + 1) := by
  intro he
  have e := congrArg Place.height he
  rw [h.place_succ hl, h.place_succ hl', hrl, hrl', aimBy_height (Ioc_subset_Icc_self hr),
    aimBy_height (Ioc_subset_Icc_self hr), hpl] at e
  apply hT
  have e2 : r * (aim (S.held l n) l).height = r * (aim (S.held l' n) l').height := by linarith
  exact mul_left_cancel₀ hr.1.ne' e2

/-- **(1): at rate one a cell lands on its own version's target.** -/
theorem aim_lands (h : FollowsAim aim rate C S) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (h1 : rate l n = 1) : C.place l (n + 1) = aim (S.held l n) l := by
  rw [h.place_succ hl, h1, aimBy_one]

/-- **(1): a stale cell can reach the surface elsewhere.** If a cell steps at rate one toward the
target of the version it holds, that target is on the surface, and it differs from the current
version's target, then one moment later the cell is at departure zero (fully compatible) and not
at the current version's target. -/
theorem stale_lands_elsewhere (h : FollowsAim aim rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (h1 : rate l n = 1) (hsurf : (aim (S.held l n) l).departure = 0)
    (hne : aim (S.held l n) l ≠ aim (S.cur n) l) :
    (C.place l (n + 1)).departure = 0 ∧ C.place l (n + 1) ≠ aim (S.cur n) l := by
  rw [aim_lands h hl h1]
  exact ⟨hsurf, hne⟩

end Aim

/-- A sequence multiplied at each step by `1 − r n`, with `r n ∈ [ε, 1]` and `ε > 0`, tends to
zero. -/
theorem tendsto_zero_of_contract {g r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (hr : ∀ i, r i ∈ Icc ε 1)
    (hg : ∀ n, g (n + 1) = (1 - r n) * g n) : Tendsto g atTop (𝓝 0) := by
  have hε1 : ε ≤ 1 := (hr 0).1.trans (hr 0).2
  have hb : ∀ n, ‖g n‖ ≤ (1 - ε) ^ n * |g 0| := by
    intro n
    induction n with
    | zero => simp [Real.norm_eq_abs]
    | succ n ih =>
      rw [hg n, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hr n).2]), pow_succ]
      rw [Real.norm_eq_abs] at ih
      have h1 : 1 - r n ≤ 1 - ε := by linarith [(hr n).1]
      have h2 : 0 ≤ 1 - r n := by linarith [(hr n).2]
      calc (1 - r n) * |g n| ≤ (1 - ε) * ((1 - ε) ^ n * |g 0|) :=
            mul_le_mul h1 ih (abs_nonneg _) (by linarith)
        _ = (1 - ε) ^ n * (1 - ε) * |g 0| := by ring
  have ht : Tendsto (fun n : ℕ => (1 - ε) ^ n * |g 0|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ε)
      (by linarith : 1 - ε < 1)).mul_const |g 0|
    simpa using this
  exact squeeze_zero_norm hb ht

/-- **(1): a never-persuaded cell converges to its stale target.** If the cell is never
persuaded and its rates lie in `[ε, 1]` with `ε > 0`, its departure gap, height gap and signed
angular gap to the target `T` of the version it held at moment 0 all tend to zero. When `T` is on
the surface, the cell approaches departure zero (fully compatible) at `T`'s height and direction,
whatever the current version's target is. -/
theorem never_persuaded_converges {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ}
    {C : Cells Label ℕ} {S : StaleFactspace C V} (h : FollowsAim aim rate C S) {l : Label}
    (hl : l ∈ C.present 0) (hnp : ∀ n, ¬ S.persuaded l n) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ n, rate l n ∈ Icc ε 1) :
    let T := aim (S.held l 0) l
    Tendsto (fun n => (C.place l n).departure - T.departure) atTop (𝓝 0) ∧
      Tendsto (fun n => (C.place l n).height - T.height) atTop (𝓝 0) ∧
      Tendsto (fun n => (T.direction - (C.place l n).direction).toReal) atTop (𝓝 0) := by
  intro T
  have hrI : ∀ n, rate l n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hε.le.trans (hr n).1, (hr n).2⟩
  have hstep : ∀ n, C.place l (n + 1) = aimBy (rate l n) T (C.place l n) := by
    intro n
    rw [h.place_succ (h.mem_present hl n), S.held_eq_start_of_never_persuaded hnp n]
  refine ⟨tendsto_zero_of_contract hε hr fun n => ?_, tendsto_zero_of_contract hε hr fun n => ?_,
    tendsto_zero_of_contract hε hr fun n => ?_⟩
  · rw [hstep n]; exact aimBy_departure_gap (hrI n) T _
  · rw [hstep n]; exact aimBy_height_gap (hrI n) T _
  · rw [hstep n]; exact aimBy_angle_gap (hrI n) T _

/-! ## 5. Runs of a target law exist -/

section Construction

/-- ADDED candidate encoding, adopts nothing. A label's places along a run of a target law, for a
given held-version record `held`. -/
def tRunPlace (tgt : TargetRule Label) (rate : Label → ℕ → ℝ) (held : Label → ℕ → ℕ)
    (P0 : Label → Place) (l : Label) : ℕ → Place
  | 0 => P0 l
  | n + 1 => aimBy (rate l n) (tgt (held l n) l (tRunPlace tgt rate held P0 l n))
      (tRunPlace tgt rate held P0 l n)

theorem tRunPlace_isCell {tgt : TargetRule Label}
    (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P)) (rate : Label → ℕ → ℝ)
    (held : Label → ℕ → ℕ) (P0 : Label → Place) {l : Label} (hP : IsCell (P0 l)) (n : ℕ) :
    IsCell (tRunPlace tgt rate held P0 l n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact aimBy_isCell _ ih (htgt _ _ _ ih)

open Classical in
/-- ADDED candidate encoding, adopts nothing. The run as a cell placement: present labels follow
`tRunPlace`; labels not present sit at `SlideLaw.restCell`. -/
def tRunCells {tgt : TargetRule Label} (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P))
    (rate : Label → ℕ → ℝ) (held : Label → ℕ → ℕ) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, IsCell (P0 l)) : Cells Label ℕ where
  place l n := if l ∈ Sset then tRunPlace tgt rate held P0 l n else restCell
  present _ := Sset
  outside l n := by
    split_ifs with hl
    · exact (tRunPlace_isCell htgt rate held P0 (hP0 l hl) n).1
    · exact restCell_isCell.1
  height_lt_one l n := by
    split_ifs with hl
    · exact (tRunPlace_isCell htgt rate held P0 (hP0 l hl) n).2
    · exact restCell_isCell.2

theorem tRunCells_place {tgt : TargetRule Label} (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P))
    (rate : Label → ℕ → ℝ) (held : Label → ℕ → ℕ) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, IsCell (P0 l)) {l : Label} (hl : l ∈ Sset) (n : ℕ) :
    (tRunCells htgt rate held Sset P0 hP0).place l n = tRunPlace tgt rate held P0 l n := by
  simp [tRunCells, hl]

theorem tRunCells_follows {tgt : TargetRule Label}
    (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P)) (rate : Label → ℕ → ℝ) {C₀ : Cells Label ℕ}
    (S₀ : StaleFactspace C₀ V) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, IsCell (P0 l)) :
    FollowsTarget tgt rate (tRunCells htgt rate S₀.held Sset P0 hP0)
      (S₀.transport (tRunCells htgt rate S₀.held Sset P0 hP0)) := by
  intro n
  refine ⟨rfl, fun l hl => ?_⟩
  rw [tRunCells_place htgt rate S₀.held Sset P0 hP0 hl,
    tRunCells_place htgt rate S₀.held Sset P0 hP0 hl]
  rfl

/-- **Existence.** For every target rule with cell-valued targets, every rate, every held-version
record (given over any cell history) and every start whose present places are cells, there is a
run of the target law with that record and that start. -/
theorem exists_target_run {tgt : TargetRule Label}
    (htgt : ∀ k l P, IsCell P → IsCell (tgt k l P)) (rate : Label → ℕ → ℝ) {C₀ : Cells Label ℕ}
    (S₀ : StaleFactspace C₀ V) (Sset : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ Sset, IsCell (P0 l)) :
    ∃ C : Cells Label ℕ, ∃ S : StaleFactspace C V, S.held = S₀.held ∧
      S.persuaded = S₀.persuaded ∧ S.cur = S₀.cur ∧ FollowsTarget tgt rate C S ∧
      C.present 0 = Sset ∧ ∀ l ∈ Sset, C.place l 0 = P0 l :=
  ⟨tRunCells htgt rate S₀.held Sset P0 hP0, S₀.transport _, rfl, rfl, rfl,
    tRunCells_follows htgt rate S₀ Sset P0 hP0, rfl,
    fun _ hl => tRunCells_place htgt rate S₀.held Sset P0 hP0 hl 0⟩

end Construction

/-! ## 6. Drawn volume under candidate (1): it can rise (one hand-built witness) -/

/-- If `p` is covered by `q` (in the cone or `q`'s region) and `p'` is off the surface with a wedge
apart from `q`'s, then replacing `p` by `p'` beside `q` strictly raises the drawn volume (for a
wedge-bounded union rule hereditary relative to the cone). The argument of
`MoveKinds.mvTurn_away_raises`, with the turned cell replaced by any apart cell. -/
theorem raise_of_covered_apart {W : Point → Set Point} (hW : WedgeBounded W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    {p q p' : Point} (hq : q ∈ slab) (hp' : p' ∈ slab) (hp'K : p' ∉ cone)
    (hcov : p ∈ cone ∪ W q) (hap : WedgesApart q p') (hconv : Convex ℝ (W p'))
    (hself : p' ∈ W p') (hcone : ∀ x ∈ cone, dsq x ≤ dsq p' → x ∈ W p')
    (hfinQ : volume (cone ∪ W q) ≠ ⊤) :
    volume (unionRule W {q, p}) < volume (unionRule W {q, p'}) := by
  have e1 : unionRule W {q, p} = cone ∪ W q := by
    rw [Set.pair_comm, unionRule_insert_of_covered hWh hc (Set.mem_singleton q) hcov,
      unionRule_singleton]
  have hpair := volume_unionRule_pair hW hq hp' hap
  have hlt : volume cone < volume (cone ∪ W p') := by
    have hpos := volume_pos_near hconv hp'K hself hcone cone_isClosed.isOpen_compl hp'K
    calc volume cone < volume cone + volume (W p' \ cone) :=
          ENNReal.lt_add_right volume_cone_ne_top (by rw [Set.sdiff_eq]; exact hpos.ne')
      _ = volume (cone ∪ (W p' \ cone)) :=
          (measure_union' Set.disjoint_sdiff_right cone_isClosed.measurableSet).symm
      _ = volume (cone ∪ W p') := by rw [Set.union_sdiff_self]
  rw [e1]
  by_contra hle
  push Not at hle
  have h2 : volume (cone ∪ W q) + volume (cone ∪ W p') ≤ volume (cone ∪ W q) + volume cone := by
    calc volume (cone ∪ W q) + volume (cone ∪ W p')
        = volume (unionRule W {q, p'}) + volume cone := hpair.symm
      _ ≤ volume (cone ∪ W q) + volume cone := add_le_add_left hle _
  exact absurd ((ENNReal.add_le_add_iff_left hfinQ).1 h2) (not_le.2 hlt)

/-- `raise_of_covered_apart` for each of the three built drawings, on cell places. -/
theorem drawing_raise (D : Drawing) {Q P P' : Place}
    (hcov : toPoint P ∈ cone ∪ D.region (toPoint Q)) (hP'K : toPoint P' ∉ cone)
    (hap : WedgesApart (toPoint Q) (toPoint P')) :
    volume (unionRule D.region {toPoint Q, toPoint P}) <
      volume (unionRule D.region {toPoint Q, toPoint P'}) := by
  cases D
  · exact raise_of_covered_apart shadowOf_wedgeBounded shadowOf_hW shadowOf_cone
      (toPoint_mem_slab Q) (toPoint_mem_slab P') hP'K hcov hap (convex_convexHull ℝ _)
      (mem_shadowOf_self _) (fun _ hx _ => cone_subset_shadowOf _ hx)
      (shadowOf_oneCell_ne_top (toPoint_mem_slab Q))
  · exact raise_of_covered_apart Sec_wedgeBounded Sec_hW Sec_cone
      (toPoint_mem_slab Q) (toPoint_mem_slab P') hP'K hcov hap (convex_Sec _)
      (mem_Sec_self (toPoint_mem_slab _)) (Sec_cone_near _) (Sec_oneCell_ne_top _)
  · exact raise_of_covered_apart sweep_wedgeBounded sweep_hW sweep_cone'
      (toPoint_mem_slab Q) (toPoint_mem_slab P') hP'K hcov hap (convex_sweep _)
      (mem_sweep_self (toPoint_mem_slab _)) (fun _ hx _ => cone_subset_sweep _ hx)
      (sweep_oneCell_ne_top (toPoint_mem_slab Q))

/-- **The straight-in step never raises.** Beside any companion `Q`, the step of a cell `P`
toward the surface point at its own height and direction, at any rate, does not raise the drawn
volume, under each of the three drawings. -/
theorem straightIn_step_no_raise (D : Drawing) (r : ℝ) {P : Place} (hP : IsCell P) (Q : Place) :
    volume (unionRule D.region {toPoint Q, toPoint (aimBy r (surfPlace P) P)}) ≤
      volume (unionRule D.region {toPoint Q, toPoint P}) := by
  apply measure_mono
  apply unionRule_subset_of_covered D.region_hW D.region_cone
  intro y hy
  rcases hy with rfl | hy
  · exact ⟨toPoint Q, Set.mem_insert _ _, Or.inr (D.self_mem (toPoint_mem_slab Q))⟩
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨toPoint P, Set.mem_insert_of_mem _ rfl, Or.inr ?_⟩
    rw [aimBy_surfPlace]
    exact D.slideBy_mem r hP

/-! ### The witness configuration (agent's numbers) -/

/-- ADDED (witness place): the companion, height 1/2, direction 0, distance 3/5 from the axis
(departure 1/10). -/
def wQ : Place := ⟨1 / 2, 0, 3 / 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- ADDED (witness place): the stale version's target, on the surface at height 1/2, on the
opposite side (direction exactly π from the moving cell). At exactly π "the shorter way round" is a
tie, broken by the convention `Real.Angle.toReal π = π` (so the step turns counter-clockwise, to
direction π/2). The wedge-apart conclusion is symmetric: a clockwise turn to −π/2 would give the
same angle π/2 to the companion, so the witness survives either convention. -/
def wT : Place := ⟨1 / 2, ((π : ℝ) : Real.Angle), 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- ADDED (witness place): the moving cell, halfway in from the companion along its generator
(`MoveKinds.slideHalf`): height 1/2, direction 0, distance 11/20. -/
def wP : Place := slideHalf wQ

/-- The moving cell after one step at rate 1/2 toward the stale target. -/
def wP' : Place := aimBy (1 / 2) wT wP

theorem wQ_isCell : IsCell wQ :=
  ⟨⟨by show coneRadius (1 / 2) ≤ 3 / 5; norm_num [coneRadius],
    fun h => by norm_num [wQ] at h⟩, by show (1 / 2 : ℝ) < 1; norm_num⟩

theorem wQ_departure : wQ.departure = 1 / 10 := by
  show (3 / 5 : ℝ) - coneRadius (1 / 2) = 1 / 10; norm_num [coneRadius]

theorem wT_isCell : IsCell wT :=
  ⟨⟨by show coneRadius (1 / 2) ≤ 1 / 2; norm_num [coneRadius],
    fun h => by norm_num [wT] at h⟩, by show (1 / 2 : ℝ) < 1; norm_num⟩

theorem wT_departure : wT.departure = 0 := by
  show (1 / 2 : ℝ) - coneRadius (1 / 2) = 0; norm_num [coneRadius]

theorem wP_isCell : IsCell wP := slideHalf_isCell wQ_isCell

theorem wP_height : wP.height = 1 / 2 := rfl
theorem wP_direction : wP.direction = 0 := rfl
theorem wP_axisDist : wP.axisDist = 11 / 20 := by
  show (1 - (1 / 2 : ℝ)) + 1 / 2 * wQ.departure = 11 / 20
  rw [wQ_departure]; norm_num

theorem wP'_isCell : IsCell wP' := aimBy_isCell _ wP_isCell wT_isCell

theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem wP'_height : wP'.height = 1 / 2 := by
  rw [wP', aimBy_height half_mem, wP_height]; show _ * _ + _ * (1 / 2 : ℝ) = _; norm_num

theorem wP'_axisDist : wP'.axisDist = 21 / 40 := by
  rw [wP', aimBy_axisDist half_mem, wP_axisDist]; show _ * _ + _ * (1 / 2 : ℝ) = _; norm_num

theorem wP'_direction : wP'.direction = ((π / 2 : ℝ) : Real.Angle) := by
  rw [wP', aimBy_direction half_mem, wP_direction]
  show (0 : Real.Angle) + ((1 / 2 * (((π : ℝ) : Real.Angle) - 0).toReal : ℝ) : Real.Angle) = _
  rw [sub_zero, Real.Angle.toReal_pi, zero_add]
  congr 1; ring

theorem wP'_departure : wP'.departure = 1 / 40 := by
  unfold Place.departure coneRadius; rw [wP'_axisDist, wP'_height]; norm_num

theorem wP_mem (D : Drawing) : toPoint wP ∈ D.region (toPoint wQ) := by
  cases D
  · exact mvSlide_mem_shadowOf (hk := half_mem)
  · exact mvSlide_mem_Sec (hk := half_mem) wQ_isCell
  · exact mvSlide_mem_sweep (hk := half_mem)

theorem halfWidth_wQ : halfWidth (toPoint wQ) ≤ π / 4 := by
  rw [halfWidth_eq wQ_isCell, Real.arccos_le_pi_div_four]
  have e : relDep wQ = 1 / 5 := by
    unfold relDep; rw [wQ_departure]; show (1 / 10 : ℝ) / (1 - 1 / 2) = 1 / 5; norm_num
  rw [e]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem halfWidth_wP' : halfWidth (toPoint wP') ≤ π / 4 := by
  rw [halfWidth_eq wP'_isCell, Real.arccos_le_pi_div_four]
  have e : relDep wP' = 1 / 20 := by
    unfold relDep; rw [wP'_departure, wP'_height]; norm_num
  rw [e]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem angle_wQ_wP' : angle (toPoint wQ).1 (toPoint wP').1 = π / 2 := by
  rw [toPoint_fst, toPoint_fst, angle_smul_left_of_pos _ _ wQ_isCell.axisDist_pos,
    angle_smul_right_of_pos _ _ wP'_isCell.axisDist_pos, wP'_direction,
    ← inner_eq_zero_iff_angle_eq_pi_div_two]
  show inner ℝ (dirVec 0) (dirVec ((π / 2 : ℝ) : Real.Angle)) = 0
  simp [dirVec, PiLp.inner_apply, Fin.sum_univ_two, Real.Angle.cos_coe, Real.Angle.sin_coe]

theorem wedgesApart_wQ_wP' : WedgesApart (toPoint wQ) (toPoint wP') := by
  unfold WedgesApart
  rw [angle_wQ_wP']
  linarith [halfWidth_wQ, halfWidth_wP']

/-- **The one-step contrast.** Beside the companion `wQ`, the cell `wP` steps at rate 1/2. Toward
the stale target `wT` (surface, opposite side) the drawn volume strictly rises; toward the
straight-in target `surfPlace wP` it does not rise. Under each of the three drawings. -/
theorem step_contrast (D : Drawing) :
    volume (unionRule D.region {toPoint wQ, toPoint wP}) <
        volume (unionRule D.region {toPoint wQ, toPoint (aimBy (1 / 2) wT wP)}) ∧
      volume (unionRule D.region {toPoint wQ, toPoint (aimBy (1 / 2) (surfPlace wP) wP)}) ≤
        volume (unionRule D.region {toPoint wQ, toPoint wP}) :=
  ⟨drawing_raise D (Or.inr (wP_mem D))
      ((wP'_isCell.not_mem_cone_iff).2 (by rw [wP'_departure]; norm_num)) wedgesApart_wQ_wP',
    straightIn_step_no_raise D _ wP_isCell wQ⟩

/-! ### The witness run -/

/-- ADDED (witness): the version record over `twoCells`. Factspace is at version `n + 1` at
moment `n`; cell `true` (the companion) is persuaded at every moment and current; cell `false`
is never persuaded and holds version 0, so it is stale from moment 0 on. -/
def wSF : StaleFactspace twoCells ℕ where
  version := id
  cur := fun n => n + 1
  cur_mono := fun _ _ h => Nat.add_le_add_right h 1
  held := fun l n => if l then n + 1 else 0
  held_le_cur := fun l n => by cases l <;> simp
  persuaded := fun l _ => l = true
  law := fun l n h => by
    cases l
    · exact absurd rfl h
    · rfl

/-- ADDED (witness): the aim map. Every target is on the surface. The companion's targets are its
own straight-in point; the moving cell's target is `wT` (opposite side) for version 0 and its own
straight-in point for every later version. -/
def wAim (k : ℕ) (l : Bool) : Place :=
  if l then surfPlace wQ else if k = 0 then wT else surfPlace wP

/-- ADDED (witness): the companion never moves (rate 0); the moving cell steps at rate 1/2. -/
def wRate (l : Bool) (_n : ℕ) : ℝ := if l then 0 else 1 / 2

/-- ADDED (witness): the start places. -/
def wStart (l : Bool) : Place := if l then wQ else wP

theorem wAim_isCell (k : ℕ) (l : Bool) : IsCell (wAim k l) := by
  unfold wAim
  split_ifs
  · exact surfPlace_isCell wQ_isCell
  · exact wT_isCell
  · exact surfPlace_isCell wP_isCell

theorem wAim_departure (k : ℕ) (l : Bool) : (wAim k l).departure = 0 := by
  unfold wAim
  split_ifs
  · exact surfPlace_departure _
  · exact wT_departure
  · exact surfPlace_departure _

theorem wStart_isCell : ∀ l ∈ (Set.univ : Set Bool), IsCell (wStart l) := by
  intro l _
  cases l
  · exact wP_isCell
  · exact wQ_isCell

theorem wTgt_isCell : ∀ k l P, IsCell P → IsCell ((aimRule wAim : TargetRule Bool) k l P) :=
  fun k l _ _ => wAim_isCell k l

/-- ADDED (witness): the run of candidate (1). -/
def wRun : Cells Bool ℕ := tRunCells wTgt_isCell wRate wSF.held Set.univ wStart wStart_isCell

/-- ADDED (witness): the version record carried to the run. -/
def wRunSF : StaleFactspace wRun ℕ := wSF.transport wRun

theorem wRun_follows : FollowsAim wAim wRate wRun wRunSF :=
  tRunCells_follows wTgt_isCell wRate wSF Set.univ wStart wStart_isCell

theorem image_univ_bool {α : Type*} (g : Bool → α) : g '' (Set.univ : Set Bool) =
    {g true, g false} := by
  ext x
  simp only [Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩; cases b <;> simp
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩

theorem wRun_place0 (l : Bool) : wRun.place l 0 = wStart l :=
  tRunCells_place wTgt_isCell wRate wSF.held Set.univ wStart wStart_isCell (Set.mem_univ l) 0

theorem wRun_place1_true : wRun.place true 1 = wQ := by
  unfold wRun
  rw [tRunCells_place wTgt_isCell wRate wSF.held Set.univ wStart wStart_isCell
    (Set.mem_univ _) 1]
  show aimBy (wRate true 0) _ (wStart true) = wQ
  rw [show wRate true 0 = 0 from rfl, aimBy_zero]; rfl

theorem wRun_place1_false : wRun.place false 1 = wP' := by
  unfold wRun
  rw [tRunCells_place wTgt_isCell wRate wSF.held Set.univ wStart wStart_isCell
    (Set.mem_univ _) 1]
  rfl

theorem wRun_placesAt0 : wRun.placesAt 0 = {toPoint wQ, toPoint wP} := by
  unfold Cells.placesAt
  rw [show wRun.present 0 = Set.univ from rfl, image_univ_bool]
  simp only [Cells.pt, wRun_place0]
  rfl

theorem wRun_placesAt1 : wRun.placesAt 1 = {toPoint wQ, toPoint wP'} := by
  unfold Cells.placesAt
  rw [show wRun.present 1 = Set.univ from rfl, image_univ_bool]
  simp only [Cells.pt, wRun_place1_true, wRun_place1_false]

/-- **Candidate (1) can raise the drawn volume, under each of the three drawings.** A run of
candidate (1) with two genuine cells at distinct places and every target on the surface, in which
the never-persuaded cell (stale by one version from moment 0) steps toward the target of the
version it holds and the drawn volume strictly rises from moment 0 to moment 1. Had the same cell,
from the same place, at the same rate, held the current version (target: its own straight-in
surface point), the drawn volume would not have risen. -/
theorem aim_can_raise (D : Drawing) :
    FollowsAim wAim wRate wRun wRunSF ∧ wRun.present 0 = Set.univ ∧
      (∀ k l, IsCell (wAim k l) ∧ (wAim k l).departure = 0) ∧
      (∀ n, ¬ wRunSF.persuaded false n) ∧ wRunSF.staleness false 0 = 1 ∧
      wRunSF.held true 0 = wRunSF.cur 0 ∧
      wRun.place false 0 ≠ wRun.place true 0 ∧ wRun.place false 1 ≠ wRun.place true 1 ∧
      volume (unionRule D.region (wRun.placesAt 0)) <
        volume (unionRule D.region (wRun.placesAt 1)) ∧
      volume (unionRule D.region
          {toPoint (wRun.place true 0),
            toPoint (aimBy (wRate false 0) (wAim (wRunSF.cur 0) false) (wRun.place false 0))}) ≤
        volume (unionRule D.region (wRun.placesAt 0)) := by
  have hne0 : wP ≠ wQ := by
    intro h; have := congrArg Place.axisDist h; rw [wP_axisDist] at this
    norm_num [wQ] at this
  have hne1 : wP' ≠ wQ := by
    intro h; have := congrArg Place.axisDist h; rw [wP'_axisDist] at this
    norm_num [wQ] at this
  refine ⟨wRun_follows, rfl, fun k l => ⟨wAim_isCell k l, wAim_departure k l⟩,
    fun n h => Bool.false_ne_true h, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [wRun_place0, wRun_place0]; exact hne0
  · rw [wRun_place1_false, wRun_place1_true]; exact hne1
  · rw [wRun_placesAt0, wRun_placesAt1]; exact (step_contrast D).1
  · rw [wRun_placesAt0, wRun_place0, wRun_place0]
    exact (step_contrast D).2

end

end ObeliskV1.VersionCandidates
