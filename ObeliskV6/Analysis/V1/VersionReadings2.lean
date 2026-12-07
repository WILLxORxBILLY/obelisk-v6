import ObeliskV6.Analysis.V1.VersionCandidates

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/VersionReadings2.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What the held version of factspace could decide: the readings round 1 left out (round 2)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its readings (`stepRunPlace`,
`stepRun`, `FollowsAgents`, `FollowsPrevail`, `SolelyMovedBy`) move a cell's place between moments
by agents' target patterns. So these results describe cells that move, a basis W-090 withdrew. They
stand as mathematics under that assumption, not as theory; whether any of them can be re-read as a
change in what fixed places carry is not decided here (see `FixedCells`). This note changes no
statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the drawing-quantified results only (`agent_can_raise`,
`dormant_volume_le_of_undisturbed`, `dormant_can_raise`, `constraint_volume_le`,
`rankTop_can_raise`). *Do not rest on it:* the readings and their runs (`AgentVersions`,
`FollowsAgents`, `FollowsPrevail`, `FollowsDormant`, `FollowsConstraint`, `FollowsRankTop`, the
witnesses, ...; 90 declarations).

`SlideLaw.Drawing.region` includes the sector case (`sector => Sec`, and `Sec` is built on
`Interior.Cdir`), so every result quantified over a `Drawing` includes an instance that rests on the
angle test; its tent and sweep instances do not.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Factspace-version research, round 2, session 62d1a55c, 2026-11-10, no tracker issue (Will's rules
for this work do not use the tracker). Run folder
`records/runs/20261110-factspace-version-research/` (`lean-round2.md`). Outside the build root:
build it with `lake build ObeliskV1.VersionReadings2`; axioms in `check/VersionReadings2Axioms.lean`.

## What is Will's

His words, turn 8 of the 2026-11-08/09 thread
(`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`, line 604, as quoted in the
stale-factspace brief), verbatim:

> [the owner's words; kept in the source repository]

Asked what the version of factspace a cell holds should decide for it (ledger row
`dec-20261110-factspace-version-research-it`), verbatim:

> [the owner's words; kept in the source repository]

And, when a second question on it was put to him (ledger row
`dec-20261110-research-and-deliberate-not-ask`), verbatim:

> [the owner's words; kept in the source repository]

He calls turn 8 a hypothesis. Nothing is selected, and nothing here selects.

## What is the agent's

Everything below the quotations: the five readings, every added rule, every witness and every
theorem. Every definition is an ADDED candidate encoding and adopts nothing. Each reading is a
separate law on `StaleFactspace` (`Obelisk.Factspace`) and `Cells`, beside round 1's three
candidates (`Obelisk.VersionCandidates`), so they can be weighed side by side. Drawn-volume
statements are made for the three built drawings through `SlideLaw.Drawing` (tent `shadowOf`,
sector `Sec`, sweep `sweep`), never the tent alone.

**(A) AGENT TARGET.** The approved text gives target patterns to agents: an agent [the owner's words; kept in the source repository], and
[the owner's words; kept in the source repository] (`theory/CURRENT-POSITION.md`, §2;
`Core.Agents.target : Agent → M → Pattern`). Here a target pattern is an assignment of places to
labels (`Label → Place`), and a version names one for each agent (`pat : ℕ → Agent → Label →
Place`). Which labels an agent moves is a function argument `moves : Agent → Set Label` of the
laws below, not a field of any structure. It is exactly the agent-to-cells map that `Core.Agents`
deliberately leaves out (`Core.lean`, lines 53-55: [the owner's words; kept in the source repository]). Reading (A) cannot be stated
without it, and `toCoreAgents` stays inside `Core.Agents` only because `moves` is kept outside.
Whether such a map is allowed is open: it is a meaning question for Will (§2 does say an agent
[the owner's words; kept in the source repository], so the relation may be implied; that is not settled here). Two sub-variants: (A1) the agent holds a version (`AgentVersions`, a second version record, for
agents); (A2) the agent's target for a cell is read from the version that cell holds
(`cellSrc`). The law constrains only cells moved by exactly one agent (`SolelyMovedBy`), by the
agent's choice of definition; so a cell moved by two agents is left unconstrained
(`conflict_underdetermined` exhibits this silence of the definition; it is not a finding about
the theory), and the one
combination rule given here (`FollowsPrevail`, a given choice of the prevailing agent) is the
agent's, labelled.

**(B) DORMANT TARGET (Levin lens).** The held version's target is silent: a cell slides straight
in (round 1's candidate 3) until a given disturbance predicate fires; from then on it steps
toward the target of the version it holds. The disturbance is a mode switch only: the push
itself (any displacement) is not modelled.

**(C) CONSTRAINT (Deacon lens).** The version closes off routes: version `k` excludes, along each
generator of the cone (height and direction fixed), the places of departure below a floor
`floor k h d` (`excluded`). The cell slides straight in and stops at the floor; it does not move
deeper while it is in an excluded place already. General excluded sets are not encoded: on a
straight-in slide only the departures on the cell's own generator matter, and a closed-off band
reaching down to the surface is exactly a floor; bands with open space below them are not
covered.

**(D) WHO CAN PERSUADE WHOM (bounded confidence, prior art's strongest add-on).** A cell can be
persuaded only by cells whose held version is within a given index distance `δ` of its own
(`Confidence`). ADDED RULE, labelled: a cell's version changes only by adopting the version its
persuader holds (`Confidence.adopt`). Motion is not part of (D).

**(E) TOP OF A RANKING (Hoffman lens, encoded only because it is cheap).** The version picks the
cell's next place directly (`FollowsRankTop`): the top of a ranking of moves, the ranking itself
not encoded. It is round 1's target law at rate 1 with a target that may depend on the present
place.

## Results

* **(A)** `toCoreAgents`, `toCoreAgentsCell`: both sub-variants fill `Core.Agents.target` with a
  version-named pattern. (A1) `agent_cohort_converges`: every cell moved only by a never-persuaded
  agent converges to its place in the agent's old pattern, whatever version the cell holds (the
  law does not read the cells' version record at all). (A2) `cellSrc_iff_followsAim`: with one
  agent moving every cell, (A2) is round 1's candidate (1) with the aim map now the agent's.
  `conflict_underdetermined`: two agents on different versions, pulling one cell toward
  different places: since `FollowsAgents` is by definition silent on a cell with two movers, two
  runs with the same start, agents and versions differ at moment 1, each the run of a different
  prevailing agent. This shows a silence of the definition, not a finding about the theory.
  `agent_can_raise`: under (A1) the drawn volume can strictly rise, under each drawing; one
  hand-built one-step witness, round 1's run re-read, not a general law.
* **(B)** `dormant_iff_slide`: with no disturbance, (B) is the slide for every version record and
  every aim map; `dormant_same_until`: undisturbed, a stale and a current cell at one place have
  the same places; `dormant_part`: after a disturbance two such cells, whose versions' targets
  differ in height, part; `dormant_converges`: once disturbed, a never-persuaded cell converges to
  its held version's target. Volume: never rises undisturbed
  (`dormant_volume_le_of_undisturbed`); can rise after a disturbance (`dormant_can_raise`: round
  1's one-step witness re-read with the moving cell disturbed from moment 0, so the dormant phase
  is never exercised; the only content specific to (B) is the contrast with the undisturbed
  step).
* **(C)** `FollowsConstraint` is the slide at an effective rate, so height and direction never
  change and the drawn volume never rises under each drawing (`constraint_volume_le`); departure
  never rises (`constraint_departure_le`); a cell does not step into a place closed off by the
  version it holds at moment `n` (`constraint_not_enter`; a cell persuaded at `n`, holding another
  version at `n + 1`, is not covered for that version); it stays at or above a positive floor
  (`constraint_floor_holds`) and, once at the floor, stays put while unpersuaded
  (`constraint_stays`); with every floor at or below 0 it approaches the surface
  (`constraint_open_tendsto`). `constraint_stale_stalls`: a stale cell never goes below departure
  1/4 while a current one beside it approaches the surface; `constraint_current_stalls`: the
  converse. These witnesses prove the lower bound 1/4, not that the floor is reached; which cell
  stalls follows from the floors chosen (`wFloor`), so they show the encoding can represent either
  order, not that the lens predicts either.
* **(D)** `Confidence.held_from`: under the added adoption rule, every version held later was
  held by some cell earlier, so no new version ever enters (`Confidence.all_stale`: once factspace
  moves past every version held at the start, every cell is stale for good).
  `Confidence.gap_persists`, `Confidence.split_never_merges` (under the added adoption rule; the
  proofs use it, and without it a persuaded cell could jump across the gap): two groups whose
  versions are more than `δ` apart (no cell in between) never come to share a version.
  `near_can_merge`: within `δ`, they can.
* **(E)** `rankTop_place_succ`, `rankTop_outward`: under one move map a stale cell's departure
  rises by 1 while a current cell's, from the same place, drops to 0; `rankTop_can_raise`: the
  drawn volume can rise, under each drawing (round 1's one-step witness again, its move map built
  from round 1's aim map; not an independent (E) phenomenon). Every [the owner's words; kept in the source repository] in this file is one
  hand-built one-step witness, not a general law.

## What is not shown

Which reading is right (that is Will's, and he has said he does not have answers yet); what a
persuasion is, who persuades agents, or what brings a new version into the cells under (D);
any combination rule for two agents beyond the labelled given choice; the push of a disturbance
under (B); excluded sets other than floors under (C); a ranking of moves under (E) beyond its top;
any coupling between cells beyond (D)'s eligibility; which clock a moment is.
-/

namespace ObeliskV1.VersionReadings2

open MeasureTheory Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.SlideLaw
  ObeliskV1.Factspace ObeliskV1.VersionCandidates Set Filter Topology

noncomputable section

variable {Label V : Type*}

/-! ## 0. Runs from a step map (construction only) -/

/-- ADDED (construction). A label's places when its next place is `step l n` of its present one. -/
def stepRunPlace (step : Label → ℕ → Place → Place) (P0 : Label → Place) (l : Label) : ℕ → Place
  | 0 => P0 l
  | n + 1 => step l n (stepRunPlace step P0 l n)

theorem stepRunPlace_isCell {step : Label → ℕ → Place → Place}
    (hs : ∀ l n P, IsCell P → IsCell (step l n P)) {P0 : Label → Place}
    (h0 : ∀ l, IsCell (P0 l)) (l : Label) (n : ℕ) : IsCell (stepRunPlace step P0 l n) := by
  induction n with
  | zero => exact h0 l
  | succ n ih => exact hs l n _ ih

/-- ADDED (construction). The cell placement in which every label is present at every moment and
moves by `step`. -/
def stepRun (step : Label → ℕ → Place → Place) (hs : ∀ l n P, IsCell P → IsCell (step l n P))
    (P0 : Label → Place) (h0 : ∀ l, IsCell (P0 l)) : Cells Label ℕ where
  place l n := stepRunPlace step P0 l n
  present _ := Set.univ
  outside l n := (stepRunPlace_isCell hs h0 l n).1
  height_lt_one l n := (stepRunPlace_isCell hs h0 l n).2

/-! ## 1. Reading (A): the version changes the agents' target patterns -/

section AgentReading

variable {Agent : Type*}

/-- ADDED candidate encoding, adopts nothing. Sub-variant (A1): the version index each agent holds,
with the bookkeeping of `StaleFactspace` carried over to agents (agent's choice): an agent never
holds a version that does not exist yet (`cur` is meant to be the version record's `cur`), and its
version changes only at a moment when it is persuaded, a predicate given from outside. The theory
says nothing about agents holding versions or being persuaded. -/
structure AgentVersions (cur : ℕ → ℕ) (Agent : Type*) where
  aheld : Agent → ℕ → ℕ
  aheld_le_cur : ∀ a n, aheld a n ≤ cur n
  apersuaded : Agent → ℕ → Prop
  alaw : ∀ a n, aheld a (n + 1) ≠ aheld a n → apersuaded a n

/-- A never-persuaded agent holds its start version forever. -/
theorem AgentVersions.aheld_eq_start {cur : ℕ → ℕ} (A : AgentVersions cur Agent) {a : Agent}
    (h : ∀ n, ¬ A.apersuaded a n) (n : ℕ) : A.aheld a n = A.aheld a 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    by_contra hne
    exact h n (A.alaw a n hne)

/-- ADDED candidate encoding, adopts nothing. (A1): the target agent `a` gives cell `l` at moment
`n` is `l`'s place in the pattern named by the version the agent holds. The cell's own held version
does not appear. -/
def agentSrc {cur : ℕ → ℕ} (pat : ℕ → Agent → Label → Place) (A : AgentVersions cur Agent) :
    Agent → ℕ → Label → Place :=
  fun a n l => pat (A.aheld a n) a l

/-- ADDED candidate encoding, adopts nothing. (A2): the target agent `a` gives cell `l` at moment
`n` is `l`'s place in the pattern that the version the cell holds names for that agent. -/
def cellSrc {C : Cells Label ℕ} (pat : ℕ → Agent → Label → Place) (S : StaleFactspace C V) :
    Agent → ℕ → Label → Place :=
  fun a n l => pat (S.held l n) a l

/-- ADDED candidate encoding, adopts nothing. (A1) as an instance of `Core.Agents`, with
`Pattern := Label → Place`: the agent's target pattern at `n` is the one its version names.
`nestedIn` and `GoalDirected` are passed through unread. -/
def toCoreAgents {cur : ℕ → ℕ} (pat : ℕ → Agent → Label → Place) (A : AgentVersions cur Agent)
    (nestedIn : Agent → Agent → Prop) (GoalDirected : Agent → Prop) :
    Agents ℕ Agent (Label → Place) where
  target a n := pat (A.aheld a n) a
  nestedIn := nestedIn
  GoalDirected := GoalDirected

theorem toCoreAgents_target {cur : ℕ → ℕ} (pat : ℕ → Agent → Label → Place)
    (A : AgentVersions cur Agent) (nI : Agent → Agent → Prop) (GD : Agent → Prop) (a : Agent)
    (n : ℕ) : (toCoreAgents pat A nI GD).target a n = pat (A.aheld a n) a := rfl

/-- ADDED candidate encoding, adopts nothing. (A2) as an instance of `Core.Agents`: the agent's
target pattern at `n` is a patchwork, each label's place taken from the version that label holds. -/
def toCoreAgentsCell {C : Cells Label ℕ} (pat : ℕ → Agent → Label → Place)
    (S : StaleFactspace C V) (nestedIn : Agent → Agent → Prop) (GoalDirected : Agent → Prop) :
    Agents ℕ Agent (Label → Place) where
  target a n := fun l => pat (S.held l n) a l
  nestedIn := nestedIn
  GoalDirected := GoalDirected

theorem toCoreAgentsCell_target {C : Cells Label ℕ} (pat : ℕ → Agent → Label → Place)
    (S : StaleFactspace C V) (nI : Agent → Agent → Prop) (GD : Agent → Prop) (a : Agent)
    (n : ℕ) : (toCoreAgentsCell pat S nI GD).target a n = fun l => pat (S.held l n) a l := rfl

/-- ADDED candidate encoding, adopts nothing. Cell `l` is moved by agent `a` and by no other. -/
def SolelyMovedBy (moves : Agent → Set Label) (a : Agent) (l : Label) : Prop :=
  l ∈ moves a ∧ ∀ b, l ∈ moves b → b = a

/-- ADDED candidate encoding, adopts nothing. **Reading (A).** Presence is unchanged, and each
present cell moved by exactly one agent takes one `aimBy` step, at its rate, toward the target that
agent gives it (`src` is `agentSrc` for (A1), `cellSrc` for (A2)). A cell moved by no agent, or by
two or more, is not constrained: no combination rule is chosen. The argument `moves` is the
agent-to-cells map that `Core.Agents` deliberately omits (see the header); whether it is allowed is
open. -/
def FollowsAgents (moves : Agent → Set Label) (src : Agent → ℕ → Label → Place)
    (rate : Label → ℕ → ℝ) (C : Cells Label ℕ) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧
    ∀ l ∈ C.present n, ∀ a, SolelyMovedBy moves a l →
      C.place l (n + 1) = aimBy (rate l n) (src a n l) (C.place l n)

/-- ADDED candidate encoding, adopts nothing, LABELLED COMBINATION RULE (agent's): a given choice
`prevail l n` of the agent whose target cell `l` steps toward at moment `n`. -/
def FollowsPrevail (prevail : Label → ℕ → Agent) (src : Agent → ℕ → Label → Place)
    (rate : Label → ℕ → ℝ) (C : Cells Label ℕ) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧
    ∀ l ∈ C.present n, C.place l (n + 1) = aimBy (rate l n) (src (prevail l n) n l) (C.place l n)

variable {moves : Agent → Set Label} {src : Agent → ℕ → Label → Place} {rate : Label → ℕ → ℝ}
  {C : Cells Label ℕ}

/-- The labelled rule is a refinement of (A) when the prevailing agent is always one that moves
the cell. -/
theorem FollowsPrevail.toAgents {prevail : Label → ℕ → Agent}
    (hp : ∀ l n, l ∈ moves (prevail l n)) (h : FollowsPrevail prevail src rate C) :
    FollowsAgents moves src rate C := by
  intro n
  refine ⟨(h n).1, fun l hl a ha => ?_⟩
  rw [(h n).2 l hl, ha.2 _ (hp l n)]

theorem FollowsAgents.present_eq (h : FollowsAgents moves src rate C) (n : ℕ) :
    C.present n = C.present 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(h n).1, ih]

theorem FollowsAgents.mem_present (h : FollowsAgents moves src rate C) {l : Label}
    (hl : l ∈ C.present 0) (n : ℕ) : l ∈ C.present n := by
  rw [h.present_eq n]; exact hl

theorem FollowsAgents.place_succ (h : FollowsAgents moves src rate C) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) {a : Agent} (ha : SolelyMovedBy moves a l) :
    C.place l (n + 1) = aimBy (rate l n) (src a n l) (C.place l n) :=
  (h n).2 l hl a ha

/-- **(A1): a stale agent's cohort.** If agent `a` is never persuaded, every cell it alone moves,
with rates in `[ε, 1]` (`ε > 0`), converges coordinate by coordinate to its place in the pattern
of the version the agent held at moment 0. The law does not read the cells' own version record,
so this holds whatever versions the cells hold: a current cell moved by a stale agent heads for
the stale pattern. -/
theorem agent_cohort_converges {cur : ℕ → ℕ} {pat : ℕ → Agent → Label → Place}
    {A : AgentVersions cur Agent} (h : FollowsAgents moves (agentSrc pat A) rate C) {a : Agent}
    (hnp : ∀ n, ¬ A.apersuaded a n) {l : Label} (hl : l ∈ C.present 0)
    (ha : SolelyMovedBy moves a l) {ε : ℝ} (hε : 0 < ε) (hr : ∀ n, rate l n ∈ Icc ε 1) :
    let T := pat (A.aheld a 0) a l
    Tendsto (fun n => (C.place l n).departure - T.departure) atTop (𝓝 0) ∧
      Tendsto (fun n => (C.place l n).height - T.height) atTop (𝓝 0) ∧
      Tendsto (fun n => (T.direction - (C.place l n).direction).toReal) atTop (𝓝 0) := by
  intro T
  have hrI : ∀ n, rate l n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hε.le.trans (hr n).1, (hr n).2⟩
  have hstep : ∀ n, C.place l (n + 1) = aimBy (rate l n) T (C.place l n) := by
    intro n
    rw [h.place_succ (h.mem_present hl n) ha]
    show aimBy _ (pat (A.aheld a n) a l) _ = _
    rw [A.aheld_eq_start hnp n]
  refine ⟨tendsto_zero_of_contract hε hr fun n => ?_, tendsto_zero_of_contract hε hr fun n => ?_,
    tendsto_zero_of_contract hε hr fun n => ?_⟩
  · rw [hstep n]; exact aimBy_departure_gap (hrI n) T _
  · rw [hstep n]; exact aimBy_height_gap (hrI n) T _
  · rw [hstep n]; exact aimBy_angle_gap (hrI n) T _

/-- **(A2) with one agent is round 1's candidate (1).** If agent `a` alone moves every label,
reading (A2) holds exactly when round 1's aim law holds with the aim map `k l ↦ pat k a l`: the
same motion, with the aim map now belonging to the agent. -/
theorem cellSrc_iff_followsAim {pat : ℕ → Agent → Label → Place} (S : StaleFactspace C V)
    {a : Agent} (hall : ∀ l, SolelyMovedBy moves a l) :
    FollowsAgents moves (cellSrc pat S) rate C ↔ FollowsAim (fun k l => pat k a l) rate C S := by
  constructor
  · intro h n
    exact ⟨(h n).1, fun l hl => (h n).2 l hl a (hall l)⟩
  · intro h n
    refine ⟨(h n).1, fun l hl b hb => ?_⟩
    rw [(hall l).2 b hb.1]
    exact (h n).2 l hl

end AgentReading

/-! ### Two agents on different versions, one cell (witness, agent's numbers) -/

/-- ADDED (witness): both agents move the one cell. -/
def cfMoves : Bool → Set Unit := fun _ => Set.univ

theorem cf_not_solely (a : Bool) (u : Unit) : ¬ SolelyMovedBy cfMoves a u := by
  rintro ⟨-, h⟩
  have := h (!a) (Set.mem_univ _)
  cases a <;> simp at this

/-- ADDED (witness place): on the surface at height 1/4, direction 0. -/
def cfLow : Place := ⟨1 / 4, 0, 3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem cfLow_isCell : IsCell cfLow :=
  ⟨⟨by show coneRadius (1 / 4) ≤ 3 / 4; norm_num [coneRadius],
    fun h => by norm_num [cfLow] at h⟩, by show (1 / 4 : ℝ) < 1; norm_num⟩

/-- ADDED (witness): version 0 names the low surface point for the cell, every later version the
surface point at height 1/2 (`surfPlace wQ`); the pattern is the same for both agents. -/
def cfPat (k : ℕ) (_a : Bool) (_l : Unit) : Place := if k = 0 then cfLow else surfPlace wQ

theorem cfPat_isCell (k : ℕ) (a : Bool) (l : Unit) : IsCell (cfPat k a l) := by
  unfold cfPat
  split_ifs
  · exact cfLow_isCell
  · exact surfPlace_isCell wQ_isCell

/-- ADDED (witness): agent `true` holds version 1 (current), agent `false` version 0, always. -/
def cfAV : AgentVersions (fun _ => 1) Bool where
  aheld a _ := if a then 1 else 0
  aheld_le_cur a _ := by cases a <;> simp
  apersuaded _ _ := False
  alaw _ _ h := h rfl

/-- ADDED (witness): the run in which agent `b` prevails at every moment; start at `wQ`, rate 1/2. -/
def cfRun (b : Bool) : Cells Unit ℕ :=
  stepRun (fun _ n P => aimBy (1 / 2) (agentSrc cfPat cfAV b n ()) P)
    (fun _ _ _ hP => aimBy_isCell _ hP (cfPat_isCell _ _ _)) (fun _ => wQ) (fun _ => wQ_isCell)

/-- Added in v6 (Lean 4.36): the start place of `cfRun`, stated once for a variable agent, so the
kernel does not compare the two runs term by term. -/
theorem cfRun_place_zero (b : Bool) : (cfRun b).place () 0 = wQ := rfl

/-- **(A): the law is silent on a cell with two movers.** `FollowsAgents` constrains, by
definition, only cells moved by exactly one agent, so any run satisfies it on a cell with two
movers; this theorem exhibits that silence of the definition, not a finding about the theory. Both
runs follow reading (A) with the same agents, the same versions, the same rate and the same start;
the two agents' targets for the cell differ; the runs differ at moment 1. Each is the run of the
labelled combination rule with a different prevailing agent (`FollowsPrevail` is a family indexed
by a given choice, not a rule that selects). So what such a cell does is not fixed until a
combination rule is chosen. -/
theorem conflict_underdetermined :
    (∀ b, FollowsAgents cfMoves (agentSrc cfPat cfAV) (fun _ _ => 1 / 2) (cfRun b)) ∧
      (∀ b, FollowsPrevail (fun _ _ => b) (agentSrc cfPat cfAV) (fun _ _ => 1 / 2) (cfRun b)) ∧
      (cfRun true).place () 0 = (cfRun false).place () 0 ∧
      cfAV.aheld true 0 ≠ cfAV.aheld false 0 ∧
      agentSrc cfPat cfAV true 0 () ≠ agentSrc cfPat cfAV false 0 () ∧
      (cfRun true).place () 1 ≠ (cfRun false).place () 1 := by
  have hne : agentSrc cfPat cfAV true 0 () ≠ agentSrc cfPat cfAV false 0 () := by
    intro h
    have e := congrArg Place.height h
    change (surfPlace wQ).height = cfLow.height at e
    norm_num [surfPlace, wQ, cfLow] at e
  refine ⟨fun b n => ⟨rfl, fun l _ a ha => absurd ha (cf_not_solely a l)⟩,
    fun b n => ⟨rfl, fun l _ => by cases l; rfl⟩,
    (cfRun_place_zero true).trans (cfRun_place_zero false).symm, by decide, hne, ?_⟩
  intro h
  have e := congrArg Place.height h
  change (aimBy (1 / 2) (surfPlace wQ) wQ).height = (aimBy (1 / 2) cfLow wQ).height at e
  rw [aimBy_height half_mem, aimBy_height half_mem] at e
  norm_num [surfPlace, wQ, cfLow] at e

/-! ### (A1) can raise the drawn volume (round 1's witness, re-read) -/

/-- ADDED (witness): one agent, never persuaded, holding version 0 throughout. -/
def oneAgentAV : AgentVersions wRunSF.cur Unit where
  aheld _ _ := 0
  aheld_le_cur _ _ := Nat.zero_le _
  apersuaded _ _ := False
  alaw _ _ h := h rfl

theorem wAim_held (l : Bool) (n : ℕ) : wAim (wRunSF.held l n) l = wAim 0 l := by
  cases l <;> rfl

/-- **(A1) can raise the drawn volume, under each of the three drawings.** Round 1's witness run
`wRun` follows reading (A1): one agent moves both cells, holds version 0 (stale: factspace is at
version 1 at moment 0) and is never persuaded; it moves the companion, which itself holds the
current version, toward its place in the stale pattern (at rate 0), and the other cell toward
`wT`, round the far side. The drawn volume strictly rises from moment 0 to moment 1. This is
round 1's one-step hand-built witness re-read, not a general law. -/
theorem agent_can_raise (D : Drawing) :
    FollowsAgents (fun _ : Unit => (Set.univ : Set Bool))
        (agentSrc (fun k (_ : Unit) l => wAim k l) oneAgentAV) wRate wRun ∧
      (∀ n, ¬ oneAgentAV.apersuaded () n) ∧ oneAgentAV.aheld () 0 < wRunSF.cur 0 ∧
      wRunSF.held true 0 = wRunSF.cur 0 ∧
      volume (unionRule D.region (wRun.placesAt 0)) <
        volume (unionRule D.region (wRun.placesAt 1)) := by
  refine ⟨fun n => ⟨rfl, fun l hl a _ => ?_⟩, fun _ h => h, by decide, rfl, ?_⟩
  · rw [wRun_follows.place_succ hl, wAim_held]
    rfl
  · rw [wRun_placesAt0, wRun_placesAt1]; exact (step_contrast D).1

/-! ## 2. Reading (B): a dormant target, engaged by a disturbance (Levin lens) -/

/-- ADDED candidate encoding, adopts nothing. Cell `l` has been disturbed at or before moment `n`
(`dist` is given from outside; the disturbance switches the mode and is remembered). -/
def Engaged (dist : Label → ℕ → Prop) (l : Label) (n : ℕ) : Prop := ∃ k ≤ n, dist l k

/-- ADDED candidate encoding, adopts nothing. **Reading (B).** Presence is unchanged; a present
cell not yet disturbed slides straight in at its rate (round 1's candidate 3); a present cell
disturbed at or before `n` steps at its rate toward the target `aim k l` of the version `k` it
holds. -/
def FollowsDormant (dist : Label → ℕ → Prop) (aim : ℕ → Label → Place) (rate : Label → ℕ → ℝ)
    (C : Cells Label ℕ) (S : StaleFactspace C V) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧ ∀ l ∈ C.present n,
    (Engaged dist l n → C.place l (n + 1) = aimBy (rate l n) (aim (S.held l n) l) (C.place l n)) ∧
    (¬ Engaged dist l n → C.place l (n + 1) = slideBy (rate l n) (C.place l n))

section Dormant

variable {dist : Label → ℕ → Prop} {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ}
  {C : Cells Label ℕ} {S : StaleFactspace C V}

theorem FollowsDormant.present_eq (h : FollowsDormant dist aim rate C S) (n : ℕ) :
    C.present n = C.present 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(h n).1, ih]

theorem FollowsDormant.mem_present (h : FollowsDormant dist aim rate C S) {l : Label}
    (hl : l ∈ C.present 0) (n : ℕ) : l ∈ C.present n := by
  rw [h.present_eq n]; exact hl

/-- **(B) undisturbed is the slide**, for every version record and every aim map. -/
theorem dormant_iff_slide (hnd : ∀ l n, ¬ dist l n) (S : StaleFactspace C V) :
    FollowsDormant dist aim rate C S ↔ FollowsSlide C rate := by
  have hne : ∀ l n, ¬ Engaged dist l n := fun l n ⟨k, _, hk⟩ => hnd l k hk
  constructor
  · intro h n
    exact ⟨(h n).1, fun l hl => ((h n).2 l hl).2 (hne l n)⟩
  · intro h n
    exact ⟨(h n).1, fun l hl => ⟨fun he => absurd he (hne l n), fun _ => h.place_succ hl⟩⟩

/-- **(B): undisturbed, stale and current are indistinguishable.** Two cells at one place at
moment 0, with the same rates, neither disturbed before moment `N`, have the same place at every
moment up to `N`, whatever versions they hold. -/
theorem dormant_same_until (h : FollowsDormant dist aim rate C S) {l l' : Label}
    (hl : l ∈ C.present 0) (hl' : l' ∈ C.present 0) (hr : ∀ n, rate l n = rate l' n)
    (h0 : C.place l 0 = C.place l' 0) {N : ℕ} (hq : ∀ k < N, ¬ dist l k ∧ ¬ dist l' k) :
    ∀ n ≤ N, C.place l n = C.place l' n := by
  intro n
  induction n with
  | zero => exact fun _ => h0
  | succ n ih =>
    intro hn
    have hnl : ¬ Engaged dist l n := fun ⟨k, hk, hd⟩ => (hq k (by omega)).1 hd
    have hnl' : ¬ Engaged dist l' n := fun ⟨k, hk, hd⟩ => (hq k (by omega)).2 hd
    rw [((h n).2 l (h.mem_present hl n)).2 hnl, ((h n).2 l' (h.mem_present hl' n)).2 hnl',
      ih (by omega), hr]

/-- **(B): after a disturbance they part.** Two cells at one place at moment `n`, both disturbed at
or before `n`, stepping at the same positive rate, whose held versions' targets differ in height,
are at different places at `n + 1`. -/
theorem dormant_part (h : FollowsDormant dist aim rate C S) {l l' : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hl' : l' ∈ C.present n) (he : Engaged dist l n)
    (he' : Engaged dist l' n) (hp : C.place l n = C.place l' n) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrl : rate l n = r) (hrl' : rate l' n = r)
    (hT : (aim (S.held l n) l).height ≠ (aim (S.held l' n) l').height) :
    C.place l (n + 1) ≠ C.place l' (n + 1) := by
  intro heq
  have e := congrArg Place.height heq
  rw [((h n).2 l hl).1 he, ((h n).2 l' hl').1 he', hrl, hrl',
    aimBy_height (Ioc_subset_Icc_self hr), aimBy_height (Ioc_subset_Icc_self hr), hp] at e
  apply hT
  have e2 : r * (aim (S.held l n) l).height = r * (aim (S.held l' n) l').height := by linarith
  exact mul_left_cancel₀ hr.1.ne' e2

/-- **(B): once disturbed, a never-persuaded cell returns toward its held version's target.**
Disturbed at moment `m`, never persuaded, rates in `[ε, 1]` (`ε > 0`): its departure gap, height
gap and signed angular gap to the target of the version it held at moment 0 all tend to 0. -/
theorem dormant_converges (h : FollowsDormant dist aim rate C S) {l : Label}
    (hl : l ∈ C.present 0) {m : ℕ} (hm : dist l m) (hnp : ∀ n, ¬ S.persuaded l n) {ε : ℝ}
    (hε : 0 < ε) (hr : ∀ n, rate l n ∈ Icc ε 1) :
    let T := aim (S.held l 0) l
    Tendsto (fun n => (C.place l n).departure - T.departure) atTop (𝓝 0) ∧
      Tendsto (fun n => (C.place l n).height - T.height) atTop (𝓝 0) ∧
      Tendsto (fun n => (T.direction - (C.place l n).direction).toReal) atTop (𝓝 0) := by
  intro T
  have hrI : ∀ n, rate l n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hε.le.trans (hr n).1, (hr n).2⟩
  have hstep : ∀ n, C.place l (n + 1 + m) = aimBy (rate l (n + m)) T (C.place l (n + m)) := by
    intro n
    rw [show n + 1 + m = n + m + 1 by omega,
      ((h (n + m)).2 l (h.mem_present hl (n + m))).1 ⟨m, by omega, hm⟩,
      S.held_eq_start_of_never_persuaded hnp]
  have hr' : ∀ n, rate l (n + m) ∈ Icc ε 1 := fun n => hr _
  refine ⟨(tendsto_add_atTop_iff_nat m).1 (tendsto_zero_of_contract hε hr' fun n => ?_),
    (tendsto_add_atTop_iff_nat m).1 (tendsto_zero_of_contract hε hr' fun n => ?_),
    (tendsto_add_atTop_iff_nat m).1 (tendsto_zero_of_contract hε hr' fun n => ?_)⟩
  · show (C.place l (n + 1 + m)).departure - T.departure =
      (1 - rate l (n + m)) * ((C.place l (n + m)).departure - T.departure)
    rw [hstep n]; exact aimBy_departure_gap (hrI _) T _
  · show (C.place l (n + 1 + m)).height - T.height =
      (1 - rate l (n + m)) * ((C.place l (n + m)).height - T.height)
    rw [hstep n]; exact aimBy_height_gap (hrI _) T _
  · show (T.direction - (C.place l (n + 1 + m)).direction).toReal =
      (1 - rate l (n + m)) * (T.direction - (C.place l (n + m)).direction).toReal
    rw [hstep n]; exact aimBy_angle_gap (hrI _) T _

/-- (B) with no disturbance: the drawn volume never rises, under each of the three drawings. -/
theorem dormant_volume_le_of_undisturbed (hnd : ∀ l n, ¬ dist l n)
    (h : FollowsDormant dist aim rate C S) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  FollowsSlide.volume_le ((dormant_iff_slide hnd S).1 h) D hmn

end Dormant

/-- ADDED (witness): the moving cell (`false`) is disturbed at every moment, the companion never. -/
def wDist (l : Bool) (_n : ℕ) : Prop := l = false

theorem wRun_true_place (n : ℕ) : wRun.place true n = wQ := by
  induction n with
  | zero => exact wRun_place0 true
  | succ n ih =>
    rw [wRun_follows.place_succ (Set.mem_univ true), ih, show wRate true n = 0 from rfl,
      aimBy_zero]

theorem wRun_followsDormant : FollowsDormant wDist wAim wRate wRun wRunSF := by
  intro n
  refine ⟨rfl, fun l hl => ⟨fun _ => wRun_follows.place_succ hl, fun hne => ?_⟩⟩
  cases l
  · exact absurd ⟨0, Nat.zero_le n, rfl⟩ hne
  · rw [wRun_true_place, wRun_true_place, show wRate true n = 0 from rfl, slideBy_zero]

/-- **(B) can raise the drawn volume after a disturbance, under each of the three drawings.**
Round 1's one-step witness run, re-read: it follows reading (B) with the moving cell disturbed
from moment 0 (and the companion never), so the dormant phase is never exercised and the rise is
round 1's aim step. Once disturbed, the never-persuaded stale cell steps toward its old target
round the far side and the drawn volume strictly rises. The content specific to (B) is the last
conjunct: undisturbed, the same cell from the same place at the same rate would have slid straight
in, and the drawn volume would not have risen. Not a general law. -/
theorem dormant_can_raise (D : Drawing) :
    FollowsDormant wDist wAim wRate wRun wRunSF ∧ (∀ n, ¬ wRunSF.persuaded false n) ∧
      wRunSF.staleness false 0 = 1 ∧ (∀ n, ¬ wDist true n) ∧
      volume (unionRule D.region (wRun.placesAt 0)) <
        volume (unionRule D.region (wRun.placesAt 1)) ∧
      volume (unionRule D.region {toPoint wQ, toPoint (slideBy (1 / 2) wP)}) ≤
        volume (unionRule D.region (wRun.placesAt 0)) := by
  refine ⟨wRun_followsDormant, fun n h => Bool.false_ne_true h, rfl,
    fun n h => Bool.noConfusion h, ?_, ?_⟩
  · rw [wRun_placesAt0, wRun_placesAt1]; exact (step_contrast D).1
  · rw [wRun_placesAt0, ← aimBy_surfPlace]
    exact straightIn_step_no_raise D _ wP_isCell wQ

/-! ## 3. Reading (C): the version closes off routes (Deacon lens) -/

/-- ADDED candidate encoding, adopts nothing. The departure after a straight-in step at rate `r`
from departure `d` that may not go below the floor `φ`, and does not go deeper if it is below the
floor already. -/
def clipDep (r φ d : ℝ) : ℝ := max ((1 - r) * d) (min d φ)

/-- ADDED candidate encoding, adopts nothing. The rate of a plain slide with the same effect. -/
def clipRate (r φ d : ℝ) : ℝ := if d = 0 then 0 else 1 - clipDep r φ d / d

/-- ADDED candidate encoding, adopts nothing. The constrained step: the slide at the effective
rate, so it is a slide (height and direction kept). -/
def clipBy (r φ : ℝ) (P : Place) : Place := slideBy (clipRate r φ P.departure) P

section Clip

variable {r φ d : ℝ}

theorem clipDep_nonneg (hr : r ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) : 0 ≤ clipDep r φ d :=
  le_max_of_le_left (mul_nonneg (by linarith [hr.2]) hd)

theorem clipDep_le (hr : r ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) : clipDep r φ d ≤ d :=
  max_le (by nlinarith [hr.1]) (min_le_left _ _)

theorem clipRate_mem (hr : r ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) : clipRate r φ d ∈ Icc (0 : ℝ) 1 := by
  unfold clipRate
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
    have h1 := clipDep_nonneg (φ := φ) hr hd
    have h2 := clipDep_le (φ := φ) hr hd
    have h3 : 0 ≤ clipDep r φ d / d := div_nonneg h1 hd
    have h4 : clipDep r φ d / d ≤ 1 := (div_le_one hpos).2 h2
    constructor <;> linarith

theorem clipBy_departure (hr : r ∈ Icc (0 : ℝ) 1) {P : Place} (hd : 0 ≤ P.departure) :
    (clipBy r φ P).departure = clipDep r φ P.departure := by
  unfold clipBy
  rw [slideBy_departure (clipRate_mem hr hd)]
  unfold clipRate
  split_ifs with h0
  · rw [h0]; unfold clipDep; simp only [mul_zero]
    rw [max_eq_left (min_le_left _ _)]
  · rw [sub_sub_cancel, div_mul_cancel₀ _ h0]

/-- At the floor (a floor not below 0), the constrained step does not move the cell. -/
theorem clipBy_at_floor (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) {P : Place} (hP : P.departure = φ)
    (hφ : 0 ≤ φ) : clipBy r φ P = P := by
  have h : clipRate r φ P.departure = 0 := by
    unfold clipRate
    split_ifs with h0
    · rfl
    · rw [hP] at h0 ⊢
      unfold clipDep
      rw [min_self, max_eq_right (by nlinarith [mul_nonneg hr.1 hφ]), div_self h0, sub_self]
  unfold clipBy; rw [h, slideBy_zero]

end Clip

/-- ADDED candidate encoding, adopts nothing. The places version `k` closes off: those whose
departure is below the floor `floor k` at their own height and direction. -/
def excluded (floor : ℕ → ℝ → Real.Angle → ℝ) (k : ℕ) : Set Place :=
  {Q | Q.departure < floor k Q.height Q.direction}

/-- ADDED candidate encoding, adopts nothing. **Reading (C).** Places follow the slide, each step
clipped at the floor of the version the cell holds, at its present height and direction. As
written it is the slide law at an effective rate. -/
def FollowsConstraint (floor : ℕ → ℝ → Real.Angle → ℝ) (rate : Label → ℕ → ℝ)
    (C : Cells Label ℕ) (S : StaleFactspace C V) : Prop :=
  FollowsSlide C fun l n => clipRate (rate l n)
    (floor (S.held l n) (C.place l n).height (C.place l n).direction) (C.place l n).departure

section Constraint

variable {floor : ℕ → ℝ → Real.Angle → ℝ} {rate : Label → ℕ → ℝ} {C : Cells Label ℕ}
  {S : StaleFactspace C V}

theorem constraint_place_succ (h : FollowsConstraint floor rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) :
    C.place l (n + 1) = clipBy (rate l n)
      (floor (S.held l n) (C.place l n).height (C.place l n).direction) (C.place l n) :=
  FollowsSlide.place_succ h hl

theorem constraint_departure_succ (h : FollowsConstraint floor rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hr : rate l n ∈ Icc (0 : ℝ) 1) :
    (C.place l (n + 1)).departure = clipDep (rate l n)
      (floor (S.held l n) (C.place l n).height (C.place l n).direction)
      (C.place l n).departure := by
  rw [constraint_place_succ h hl, clipBy_departure hr (C.departure_nonneg l n)]

/-- **(C): departure never rises**, at any rate in `[0, 1]`. -/
theorem constraint_departure_le (h : FollowsConstraint floor rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hr : rate l n ∈ Icc (0 : ℝ) 1) :
    (C.place l (n + 1)).departure ≤ (C.place l n).departure := by
  rw [constraint_departure_succ h hl hr]
  exact clipDep_le hr (C.departure_nonneg l n)

/-- **(C): a cell does not step into a place closed off by the version it holds at moment `n`.**
The excluded set is that of the version held at `n`; if the cell is persuaded at `n` and holds
another version at `n + 1`, nothing is said about that version's excluded set. -/
theorem constraint_not_enter (h : FollowsConstraint floor rate C S) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hr : rate l n ∈ Icc (0 : ℝ) 1)
    (hout : C.place l n ∉ excluded floor (S.held l n)) :
    C.place l (n + 1) ∉ excluded floor (S.held l n) := by
  have hH : (C.place l (n + 1)).height = (C.place l n).height := by
    rw [constraint_place_succ h hl]; exact slideBy_height _ _
  have hD : (C.place l (n + 1)).direction = (C.place l n).direction := by
    rw [constraint_place_succ h hl]; exact slideBy_direction _ _
  simp only [excluded, Set.mem_ofPred_eq, not_lt] at hout ⊢
  rw [hH, hD, constraint_departure_succ h hl hr]
  exact le_max_of_le_right (le_min hout le_rfl)

/-- **(C): a floor holds.** If every version the cell holds puts the floor at its (fixed) height and
direction at least `φ`, and it starts at departure at least `φ`, its departure stays at least `φ`. -/
theorem constraint_floor_holds (h : FollowsConstraint floor rate C S) {l : Label}
    (hl : l ∈ C.present 0) (hr : ∀ n, rate l n ∈ Icc (0 : ℝ) 1) {φ : ℝ}
    (hφ : ∀ n, φ ≤ floor (S.held l n) (C.place l 0).height (C.place l 0).direction)
    (h0 : φ ≤ (C.place l 0).departure) : ∀ n, φ ≤ (C.place l n).departure := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hln := FollowsSlide.mem_present h hl n
    rw [constraint_departure_succ h hln (hr n), FollowsSlide.height_eq h hl n,
      FollowsSlide.direction_eq h hl n]
    exact le_max_of_le_right (le_min ih (hφ n))

/-- **(C): with the route open, the cell approaches the surface.** If every version the cell holds
puts the floor at its height and direction at or below 0, and its rates lie in `[ε, 1]`
(`ε > 0`), its departure tends to 0. -/
theorem constraint_open_tendsto (h : FollowsConstraint floor rate C S) {l : Label}
    (hl : l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε) (hr : ∀ n, rate l n ∈ Icc ε 1)
    (hφ : ∀ n, floor (S.held l n) (C.place l 0).height (C.place l 0).direction ≤ 0) :
    Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) := by
  have hrI : ∀ n, rate l n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hε.le.trans (hr n).1, (hr n).2⟩
  apply tendsto_zero_of_contract hε hr
  intro n
  have hln := FollowsSlide.mem_present h hl n
  rw [constraint_departure_succ h hln (hrI n), FollowsSlide.height_eq h hl n,
    FollowsSlide.direction_eq h hl n]
  unfold clipDep
  apply max_eq_left
  exact (min_le_right _ _).trans ((hφ n).trans
    (mul_nonneg (by linarith [(hr n).2]) (C.departure_nonneg l n)))

/-- **(C): at the floor, an unpersuaded cell stays put.** If the cell is not persuaded at any
moment from `m` on, and at `m` it sits exactly at its version's floor (not below 0), it never moves
again: the plateau of the lens's staircase. -/
theorem constraint_stays (h : FollowsConstraint floor rate C S) {l : Label}
    (hl : l ∈ C.present 0) (hr : ∀ n, rate l n ∈ Icc (0 : ℝ) 1) {m : ℕ}
    (hq : ∀ k, m ≤ k → ¬ S.persuaded l k)
    (hat : (C.place l m).departure =
      floor (S.held l m) (C.place l 0).height (C.place l 0).direction)
    (hφ : 0 ≤ floor (S.held l m) (C.place l 0).height (C.place l 0).direction) :
    ∀ n, m ≤ n → C.place l n = C.place l m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hln := FollowsSlide.mem_present h hl n
    rw [constraint_place_succ h hln, S.held_eq_of_quiet (fun k hk _ => hq k hk) n hmn le_rfl,
      FollowsSlide.height_eq h hl n, FollowsSlide.direction_eq h hl n, ih]
    exact clipBy_at_floor _ (hr n) hat hφ

/-- (C): the drawn volume never rises, under each of the three drawings (it is a slide). -/
theorem constraint_volume_le (h : FollowsConstraint floor rate C S) (D : Drawing) {m n : ℕ}
    (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  FollowsSlide.volume_le h D hmn

end Constraint

/-! ### Witnesses for (C) (agent's numbers) -/

/-- ADDED (witness place): height 1/2, direction 0, distance 1 from the axis (departure 1/2). -/
def cP : Place := ⟨1 / 2, 0, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem cP_isCell : IsCell cP :=
  ⟨⟨by show coneRadius (1 / 2) ≤ 1; norm_num [coneRadius],
    fun h => by norm_num [cP] at h⟩, by show (1 / 2 : ℝ) < 1; norm_num⟩

theorem cP_departure : cP.departure = 1 / 2 := by
  show (1 : ℝ) - coneRadius (1 / 2) = 1 / 2; norm_num [coneRadius]

/-- ADDED (witness): version 0 puts the floor at `a`, every later version at `b`, everywhere. -/
def wFloor (a b : ℝ) : ℕ → ℝ → Real.Angle → ℝ := fun k _ _ => if k = 0 then a else b

/-- ADDED (witness): both cells start at `cP` and step at rate 1/2 under reading (C), with the
versions of round 1's record `wSF` (cell `false` holds version 0 forever, never persuaded; cell
`true` holds the current version). -/
def cRun (a b : ℝ) : Cells Bool ℕ :=
  stepRun (fun l n P => clipBy (1 / 2) (wFloor a b (wSF.held l n) P.height P.direction) P)
    (fun _ _ _ hP => slideBy_isCell _ hP) (fun _ => cP) (fun _ => cP_isCell)

/-- ADDED (witness): round 1's version record carried to `cRun a b`. -/
def cSF (a b : ℝ) : StaleFactspace (cRun a b) ℕ := wSF.transport (cRun a b)

theorem cRun_follows (a b : ℝ) :
    FollowsConstraint (wFloor a b) (fun _ _ => 1 / 2) (cRun a b) (cSF a b) :=
  fun _ => ⟨rfl, fun _ _ => rfl⟩

theorem cRun_floor (a b : ℝ) (l : Bool) (n : ℕ) (h : ℝ) (d : Real.Angle) :
    wFloor a b ((cSF a b).held l n) h d = if l then b else a := by
  cases l <;> simp [wFloor, cSF, wSF, StaleFactspace.transport]

theorem cRun_common (a b : ℝ) :
    (cRun a b).place false 0 = (cRun a b).place true 0 ∧
      (∀ n, ¬ (cSF a b).persuaded false n) ∧ (∀ n, (cSF a b).staleness false n = n + 1) ∧
      (∀ n, (cSF a b).held true n = (cSF a b).cur n) :=
  ⟨rfl, fun _ h => Bool.false_ne_true h, fun n => by show n + 1 - 0 = n + 1; rfl,
    fun _ => rfl⟩

/-- **(C): a stale cell stalls where a current one does not.** Two cells at one place, same rate
1/2; the old version closes off everything below departure 1/4, the current version nothing. The
never-persuaded stale cell never goes below departure 1/4 (a lower bound: that it reaches 1/4 and
stops there is `constraint_stays`, not invoked here); the current cell's departure tends to 0.
Which cell stalls follows from the floors chosen in `wFloor`: this shows the encoding can
represent this order, not that the lens predicts it. -/
theorem constraint_stale_stalls :
    FollowsConstraint (wFloor (1 / 4) 0) (fun _ _ => 1 / 2) (cRun (1 / 4) 0) (cSF (1 / 4) 0) ∧
      (cRun (1 / 4) 0).place false 0 = (cRun (1 / 4) 0).place true 0 ∧
      (∀ n, ¬ (cSF (1 / 4) 0).persuaded false n) ∧
      (∀ n, (cSF (1 / 4) 0).staleness false n = n + 1) ∧
      (∀ n, (cSF (1 / 4) 0).held true n = (cSF (1 / 4) 0).cur n) ∧
      (∀ n, 1 / 4 ≤ ((cRun (1 / 4) 0).place false n).departure) ∧
      Tendsto (fun n => ((cRun (1 / 4) 0).place true n).departure) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := cRun_common (1 / 4) 0
  refine ⟨cRun_follows _ _, h1, h2, h3, h4, ?_, ?_⟩
  · refine constraint_floor_holds (cRun_follows _ _) (Set.mem_univ false)
      (fun _ => half_mem) (fun n => ?_) ?_
    · rw [cRun_floor]; simp
    · show (1 / 4 : ℝ) ≤ cP.departure; rw [cP_departure]; norm_num
  · refine constraint_open_tendsto (cRun_follows _ _) (Set.mem_univ true) (ε := 1 / 2)
      (by norm_num) (fun _ => ⟨le_rfl, by norm_num⟩) (fun n => ?_)
    rw [cRun_floor]; simp

/-- **(C): and conversely, a current cell stalls where a stale one does not.** The same two cells,
with the floors swapped: the old version leaves the route open, the current one closes off
everything below departure 1/4. The stale cell's departure tends to 0; the current cell never
goes below departure 1/4 (a lower bound, as above). With `constraint_stale_stalls` this shows the
encoding can represent either order; which one holds is put in by the floors. -/
theorem constraint_current_stalls :
    FollowsConstraint (wFloor 0 (1 / 4)) (fun _ _ => 1 / 2) (cRun 0 (1 / 4)) (cSF 0 (1 / 4)) ∧
      (cRun 0 (1 / 4)).place false 0 = (cRun 0 (1 / 4)).place true 0 ∧
      (∀ n, ¬ (cSF 0 (1 / 4)).persuaded false n) ∧
      (∀ n, (cSF 0 (1 / 4)).staleness false n = n + 1) ∧
      (∀ n, (cSF 0 (1 / 4)).held true n = (cSF 0 (1 / 4)).cur n) ∧
      Tendsto (fun n => ((cRun 0 (1 / 4)).place false n).departure) atTop (𝓝 0) ∧
      (∀ n, 1 / 4 ≤ ((cRun 0 (1 / 4)).place true n).departure) := by
  obtain ⟨h1, h2, h3, h4⟩ := cRun_common 0 (1 / 4)
  refine ⟨cRun_follows _ _, h1, h2, h3, h4, ?_, ?_⟩
  · refine constraint_open_tendsto (cRun_follows _ _) (Set.mem_univ false) (ε := 1 / 2)
      (by norm_num) (fun _ => ⟨le_rfl, by norm_num⟩) (fun n => ?_)
    rw [cRun_floor]; simp
  · refine constraint_floor_holds (cRun_follows _ _) (Set.mem_univ true)
      (fun _ => half_mem) (fun n => ?_) ?_
    · rw [cRun_floor]; simp
    · show (1 / 4 : ℝ) ≤ cP.departure; rw [cP_departure]; norm_num

/-! ## 4. Reading (D): who can persuade whom (bounded confidence) -/

/-- ADDED candidate encoding, adopts nothing. Version indices `a` and `b` are within `δ` of each
other (index distance; the agent's choice of distance). -/
def Near (δ a b : ℕ) : Prop := a ≤ b + δ ∧ b ≤ a + δ

/-- ADDED candidate encoding, adopts nothing. **Reading (D)** on a version record `S`.
`persuades p l n` (given from outside): cell `p` persuades cell `l` at moment `n`; it is a
persuasion in `S`'s sense (`sound`); a cell can be persuaded only by a cell whose held version is
within `δ` of its own (`near`). ADDED RULE, labelled (`adopt`): a cell's version changes only by
adopting the version one of its persuaders holds. -/
structure Confidence {C : Cells Label ℕ} (S : StaleFactspace C V) (δ : ℕ) where
  persuades : Label → Label → ℕ → Prop
  sound : ∀ p l n, persuades p l n → S.persuaded l n
  near : ∀ p l n, persuades p l n → Near δ (S.held p n) (S.held l n)
  adopt : ∀ l n, S.held l (n + 1) ≠ S.held l n →
    ∃ p, persuades p l n ∧ S.held l (n + 1) = S.held p n

namespace Confidence

variable {C : Cells Label ℕ} {S : StaleFactspace C V} {δ : ℕ} (P : Confidence S δ)
include P

/-- **(D) with the adoption rule: no new version enters.** Every version held at a later moment
was held by some cell at the earlier one. -/
theorem held_from (m : ℕ) : ∀ n, m ≤ n → ∀ l, ∃ l0, S.held l n = S.held l0 m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact fun l => ⟨l, rfl⟩
  | succ n hmn ih =>
    intro l
    by_cases hc : S.held l (n + 1) = S.held l n
    · rw [hc]; exact ih l
    · obtain ⟨p, -, hp⟩ := P.adopt l n hc
      rw [hp]; exact ih p

/-- **(D) with the adoption rule: once factspace is past every start version, every cell is
stale for good.** If every cell holds at most version `k` at moment 0 and the current version at
`n` is beyond `k`, every cell is stale at `n`. -/
theorem all_stale {k : ℕ} (hk : ∀ l, S.held l 0 ≤ k) {n : ℕ} (hn : k < S.cur n) (l : Label) :
    0 < S.staleness l n := by
  obtain ⟨l0, e⟩ := P.held_from 0 n (Nat.zero_le n) l
  have := hk l0
  unfold StaleFactspace.staleness
  omega

/-- **(D), under the added adoption rule: a gap wider than `δ` persists.** The proof uses
`Confidence.adopt`; without it a persuaded cell could jump to any version up to the current one
and the gap could close. If at moment `m` no cell holds a version strictly
between `a` and `b`, and `b − a > δ`, then from `m` on every cell below the gap stays below it and
every cell above stays above. -/
theorem gap_persists {m a b : ℕ} (hab : a + δ < b)
    (hgap : ∀ l, S.held l m ≤ a ∨ b ≤ S.held l m) :
    ∀ n, m ≤ n → ∀ l, (S.held l m ≤ a → S.held l n ≤ a) ∧ (b ≤ S.held l m → b ≤ S.held l n) := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ => ⟨id, id⟩
  | succ n hmn ih =>
    have side : ∀ l, S.held l n ≤ a ∨ b ≤ S.held l n := by
      intro l
      rcases hgap l with h | h
      · exact Or.inl ((ih l).1 h)
      · exact Or.inr ((ih l).2 h)
    intro l
    by_cases hc : S.held l (n + 1) = S.held l n
    · rw [hc]; exact ih l
    · obtain ⟨p, hpers, hp⟩ := P.adopt l n hc
      have hnear := P.near p l n hpers
      unfold Near at hnear
      rw [hp]
      constructor
      · intro hlm
        have hl := (ih l).1 hlm
        rcases side p with h | h
        · exact h
        · omega
      · intro hlm
        have hl := (ih l).2 hlm
        rcases side p with h | h
        · omega
        · exact h

/-- **(D), under the added adoption rule: the split persists.** Across such a gap, a cell below and a cell above never come to
share a version through persuasion alone: from `m` on the lower one's version stays strictly below
the upper one's. -/
theorem split_never_merges {m a b : ℕ} (hab : a + δ < b)
    (hgap : ∀ l, S.held l m ≤ a ∨ b ≤ S.held l m) {l l' : Label} (hl : S.held l m ≤ a)
    (hl' : b ≤ S.held l' m) : ∀ n, m ≤ n → S.held l n < S.held l' n := by
  intro n hmn
  have h1 := (P.gap_persists hab hgap n hmn l).1 hl
  have h2 := (P.gap_persists hab hgap n hmn l').2 hl'
  omega

end Confidence

/-- ADDED (witness): cell `true` holds version 1 throughout; cell `false` holds version 0 at
moment 0 and version 1 afterwards. -/
def mHeld : Bool → ℕ → ℕ
  | true, _ => 1
  | false, 0 => 0
  | false, _ + 1 => 1

/-- ADDED (witness): a version record over `twoCells` (two genuine cells at opposite directions):
factspace stays at version 1; cell `false` is persuaded at moment 0 only. -/
def mSF : StaleFactspace twoCells ℕ where
  version := id
  cur := fun _ => 1
  cur_mono := fun _ _ _ => le_rfl
  held := mHeld
  held_le_cur := fun l n => by cases l <;> cases n <;> simp [mHeld]
  persuaded := fun l n => l = false ∧ n = 0
  law := fun l n h => by
    cases l with
    | true => exact absurd rfl h
    | false =>
      cases n with
      | zero => exact ⟨rfl, rfl⟩
      | succ k => exact absurd rfl h

/-- ADDED (witness): cell `true` persuades cell `false` at moment 0; `δ = 1`. -/
def mConf : Confidence mSF 1 where
  persuades p l n := p = true ∧ l = false ∧ n = 0
  sound _ _ _ h := ⟨h.2.1, h.2.2⟩
  near p l n h := by
    obtain ⟨rfl, rfl, rfl⟩ := h
    show (1 : ℕ) ≤ 0 + 1 ∧ (0 : ℕ) ≤ 1 + 1
    exact ⟨by norm_num, by norm_num⟩
  adopt l n h := by
    cases l with
    | true => exact absurd rfl h
    | false =>
      cases n with
      | zero => exact ⟨true, ⟨rfl, rfl, rfl⟩, rfl⟩
      | succ k => exact absurd rfl h

/-- **(D): within `δ`, versions can merge.** Two genuine cells at different places hold versions
0 and 1 (within `δ = 1`); one persuades the other at moment 0; at moment 1 they share a version. -/
theorem near_can_merge :
    mSF.held false 0 ≠ mSF.held true 0 ∧ Near 1 (mSF.held false 0) (mSF.held true 0) ∧
      mConf.persuades true false 0 ∧ mSF.held false 1 = mSF.held true 1 ∧
      twoCells.place false 1 ≠ twoCells.place true 1 := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, rfl, twoCells_place_ne 1⟩
  · show (0 : ℕ) ≠ 1; norm_num
  · show (0 : ℕ) ≤ 1 + 1 ∧ (1 : ℕ) ≤ 0 + 1
    exact ⟨by norm_num, by norm_num⟩

/-! ## 5. Reading (E): the version picks the top of a ranking of moves (Hoffman lens, cheap) -/

/-- ADDED candidate encoding, adopts nothing. **Reading (E).** Each present cell moves to the
place the version it holds ranks top from where it is, `mv k l P`. The ranking itself is not
encoded, only its top. As written it is round 1's target law at rate 1. -/
def FollowsRankTop (mv : TargetRule Label) (C : Cells Label ℕ) (S : StaleFactspace C V) : Prop :=
  FollowsTarget mv (fun _ _ => 1) C S

theorem rankTop_place_succ {mv : TargetRule Label} {C : Cells Label ℕ} {S : StaleFactspace C V}
    (h : FollowsRankTop mv C S) {l : Label} {n : ℕ} (hl : l ∈ C.present n) :
    C.place l (n + 1) = mv (S.held l n) l (C.place l n) := by
  rw [(h n).2 l hl]
  exact aimBy_one _ _

/-- ADDED (witness place): one unit farther from the axis, same height and direction. -/
def outPlace (P : Place) : Place :=
  ⟨P.height, P.direction, P.axisDist + 1, P.height_mem, by linarith [P.dist_nonneg]⟩

theorem outPlace_isCell {P : Place} (hP : IsCell P) : IsCell (outPlace P) :=
  ⟨⟨by show coneRadius P.height ≤ P.axisDist + 1; linarith [hP.1.1],
    fun h => by have h2 : P.axisDist + 1 = 0 := h.2; linarith [P.dist_nonneg]⟩, hP.2⟩

theorem outPlace_departure (P : Place) : (outPlace P).departure = P.departure + 1 := by
  unfold Place.departure; show P.axisDist + 1 - coneRadius P.height = _; ring

/-- ADDED (witness): version 0 ranks the outward move top; every later version the landing on the
straight-in surface point. -/
def hMv : TargetRule Label := fun k _ P => if k = 0 then outPlace P else surfPlace P

theorem hMv_isCell : ∀ k (l : Label) P, IsCell P → IsCell (hMv k l P) := by
  intro k l P hP
  unfold hMv
  split_ifs
  · exact outPlace_isCell hP
  · exact surfPlace_isCell hP

/-- **(E): a stale cell can move outward while a current one moves in.** Under `hMv`, a cell
holding version 0 and a cell holding a later version (for instance at one place, though the
statement does not need it): one moment on, the first's departure has risen by 1 and the second's
is 0. -/
theorem rankTop_outward {C : Cells Label ℕ} {S : StaleFactspace C V} (h : FollowsRankTop hMv C S)
    {l l' : Label} {n : ℕ} (hl : l ∈ C.present n) (hl' : l' ∈ C.present n)
    (h0 : S.held l n = 0) (h1 : S.held l' n ≠ 0) :
    (C.place l (n + 1)).departure = (C.place l n).departure + 1 ∧
      (C.place l' (n + 1)).departure = 0 := by
  rw [rankTop_place_succ h hl, rankTop_place_succ h hl']
  constructor
  · rw [show hMv (S.held l n) l (C.place l n) = outPlace (C.place l n) by simp [hMv, h0]]
    exact outPlace_departure _
  · rw [show hMv (S.held l' n) l' (C.place l' n) = surfPlace (C.place l' n) by simp [hMv, h1]]
    exact surfPlace_departure _

/-- Runs of (E) under `hMv` exist for every version record and every start of cells. -/
theorem exists_rankTop_run {C₀ : Cells Label ℕ} (S₀ : StaleFactspace C₀ V) (Sset : Set Label)
    (P0 : Label → Place) (hP0 : ∀ l ∈ Sset, IsCell (P0 l)) :
    ∃ C : Cells Label ℕ, ∃ S : StaleFactspace C V, S.held = S₀.held ∧ FollowsRankTop hMv C S ∧
      C.present 0 = Sset ∧ ∀ l ∈ Sset, C.place l 0 = P0 l := by
  obtain ⟨C, S, hh, -, -, hf, hp, hpl⟩ := exists_target_run hMv_isCell (fun _ _ => 1) S₀ Sset P0 hP0
  exact ⟨C, S, hh, hf, hp, hpl⟩

theorem wRun_rankTop :
    FollowsRankTop (fun k l P => aimBy (wRate l 0) (wAim k l) P) wRun wRunSF := by
  intro n
  refine ⟨rfl, fun l hl => ?_⟩
  show _ = aimBy 1 _ _
  rw [aimBy_one, wRun_follows.place_succ hl]
  rfl

/-- **(E) can raise the drawn volume, under each of the three drawings**: round 1's witness run is
a run of (E) for the move map "one aim step at the cell's own rate toward the target of the held
version". This is round 1's one-step witness again, its move map built from round 1's aim map; it
is not an independent (E) phenomenon (that is `rankTop_outward`, on departure). Not a general
law. -/
theorem rankTop_can_raise (D : Drawing) :
    FollowsRankTop (fun k l P => aimBy (wRate l 0) (wAim k l) P) wRun wRunSF ∧
      volume (unionRule D.region (wRun.placesAt 0)) <
        volume (unionRule D.region (wRun.placesAt 1)) := by
  refine ⟨wRun_rankTop, ?_⟩
  rw [wRun_placesAt0, wRun_placesAt1]; exact (step_contrast D).1

end

end ObeliskV1.VersionReadings2
