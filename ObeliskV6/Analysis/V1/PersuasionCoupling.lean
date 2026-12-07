import ObeliskV6.Analysis.V1.CylinderModel

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/PersuasionCoupling.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Persuasion between cells, gated both ways (candidate, adopts nothing)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its joint results with the gated
slide (`joint_closed_cell_frozen`, `joint_places_independent`, `exists_joint_model_run`,
`PiFollows`) run on cells that move under `GatedSlide`; persuasion as encoded moves no place. So
these results describe cells that move, a basis W-090 withdrew. They stand as mathematics under that
assumption, not as theory; whether any of them can be re-read as a change in what fixed places carry
is not decided here (see `FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-11 (agent-written; Alpha Trion, a subagent of the Claude Code session 62d1a55c;
TC-037, W-092; tracker #133).** The cylinder in this file (`cylinder`, and cells [the owner's words; kept in the source repository] through `CylinderModel.ModelCells`, `standModel` and `twoCellsModel`) is the cylinder of
W-088, which Will replaced on 2026-11-11: [the owner's words; kept in the source repository] (W-092;
`theory/changes/TC-037-no-cylinder.md`). W-088 is superseded and the cylinder is no longer part of
the model. Where text below says every cell of the model is inside the cylinder, it records the
status of 2026-11-10 and is kept as history. The cylinder bound (`ModelCells.inside_wall`) is an
assumption of the results that use it, not a rule of the model. The results stand as mathematics
under that assumption. This note changes no statement, definition, field, name, import or proof.

Module 1 of `records/runs/20261110-thread-into-lean/brief.md`. Session 62d1a55c, 2026-11-10, no
tracker issue (the brief says so). Outside the build root: build it with
`lake build ObeliskV1.PersuasionCoupling`; axioms in `check/PersuasionCouplingAxioms.lean`; results
in `records/runs/20261110-thread-into-lean/persuasion-RESULTS.md`.

## What is Will's

His words, Gemini thread of 2026-11-08/09 (`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`,
lines 604 and 661; ledger row `dec-20261108-09-gemini-thread-his-statements`), verbatim:

T8: [the owner's words; kept in the source repository]

T9: [the owner's words; kept in the source repository]

He calls these a hypothesis and a belief. Neither is an approved claim, and nothing here makes
either one.

## What is the agent's

Everything below the quotations. Every definition is an **ADDED candidate encoding, adopts
nothing**; every theorem is a research consequence with proof status only.

* **The gate** (`PersuasionGate`): any `g` that is nonnegative on `[0,1]²`, zero when either side
  is zero, and symmetric. `CandidateLawFacts.productGate` (`a * b`) and `minGate`
  (`max 0 (min a b)`) are instances. `OpensGate`: positive when both sides are positive. Results
  are proved for the general gate and instantiated for the product. **The two-sided gate is
  stronger than his words**: it makes a closed cell unable to persuade at all, where T9 says a
  persuasive cell must be persuadable [the owner's words; kept in the source repository]. The
  weaker reading is not encoded. Nor are [the owner's words; kept in the source repository] (results cover any cell that persuades
  at all, not degree) or "perceived" in [the owner's words; kept in the source repository]:
  `Reaches.reverse` is only the gate open both ways, close to a restatement of gate symmetry.
* **Persuasion events** (`strength`, `Reaches`): an event from cell `j` to a different cell `i`
  at moment `n` has strength `w j i n * g (π j n) (π i n)`: a reach `w` (given from outside, the
  agent's: how much `j` addresses `i` at `n`; it may depend on activity in any way) times the gate
  of the two persuadabilities. `j` reaches `i` when that strength is positive.
* **The law** (`PersuasionLaw`, over a `StaleFactspace`): the bare `persuaded` predicate of
  `StaleFactspace` is refined to [the owner's words; kept in the source repository]
  (`persuaded_iff`), and a persuaded cell takes the version `take n l` (`step`). `take` is a
  **parameter**: nothing fixes [the owner's words; kept in the source repository]. Two named
  choices are given as properties, not as the law: `AdoptsPersuader` (the version taken is held
  by some cell that reaches it) and `AdoptsCurrent` (the version taken is the current one). The
  persuadability used at moment `n` is `π l n` (the agent's timing choice; `GatedSlide`'s rate
  uses the updated `π l (n+1)`, a difference recorded, not resolved).
* **Activity is not activation.** Excitation in this file is `GateInputs.E` of `GatedSlide`, or
  anything the reach `w` is built from. It is not L2 activation (W-082, W-083: how strongly actors
  recognize A as existential and consequential, given from outside), and it is not
  persuadability.
* **Persuadability's evolution** (`PiFollows`): `π l (n+1) = GateInputs.piNext l n (π l n)`,
  the `CandidateLawFacts.piStep` close-then-open step reused from `GatedSlide`. That step was
  written by the Gemini agent and forwarded by him (GatedSlide's header); it is not his.
* **Witnesses** (`Tri`, `standModel`, `brSF`, `roSF`, `exSF`, `cbSF`): the agent's numbers, all
  on cells inside the cylinder (`CylinderModel.ModelCells`).

No tent, drawing, drawn region or drawn volume appears here (W-085 to W-087). L3, V, the State
Law and H1 are not touched.

## Results (sections in file order; the brief's item in brackets)

1. Gate: `PersuasionGate.zero_right`, `productGate_persuasionGate`, `productGate_opens`,
   `minGate_persuasionGate`, `minGate_opens`; `Reaches.left_ne`, `Reaches.right_ne`,
   `Reaches.pos`, `Reaches.w_pos`, `reaches_of_open`.
2. [1] `not_persuaded_of_closed`, `held_succ_of_closed`, `held_eq_of_closed_on`,
   `unpersuadable_never_persuaded`, `unpersuadable_held_const`,
   `unpersuadable_staleness_unbounded`, `unpersuadable_never_persuades`;
   **`persuasive_must_be_persuadable`**, `change_needs_two_persuadable`,
   `adopted_from_persuadable` (under `AdoptsPersuader`).
3. [2] `loop_needs_both`, `robust_loop_both_persuadable`; two-way potential:
   `Reaches.reverse` (with an opening gate, a persuasion `j → i` and any positive reach back
   make `i → j` a persuasion too), `gate_same_both_ways`, `strength_cross` (symmetry: the gate
   factor is the same both ways; only the reaches differ).
4. [3] `excited_without_updating`: inside the cylinder, a cell whose activity and incoming reach
   grow without bound, addressed by a fully persuadable cell, keeps its version forever, and its
   staleness grows without bound, because its persuadability is zero. Not a `piStep` model: π is
   given from outside, and "excited" there is the free activity `exAct`, not `GateInputs.E`; by
   `excited_forever_closed_forces` no `PiFollows` model with `α > 0` realizes it.
5. [4] `piNext_zero_eq_zero_iff`, `closed_forever_iff` (under the reused step, a closed cell
   stays closed forever exactly when its resting term `lam·π₀` and every `α·E` are zero),
   `excited_forever_closed_forces` (so a cell excited at some moment and closed forever forces
   `α = 0`: under the reused step, T9's [the owner's words; kept in the source repository] can be
   lasting only if excitation does not open the gate, or no one reaches the cell),
   `reopen_of_rest`, `reopen_of_excitation`, `change_implies_open`, `held_eq_while_closed`,
   `closed_never_persuades_piStep`; witness `reopen_then_update` (closed at 0, reopened at 1,
   persuaded at 1, version changes only between 1 and 2).
6. [5] `held_succ_cases`, `held_succ_of_adopt`, `no_new_version` and
   `all_stale_of_adopt` (under `AdoptsPersuader`, no new version ever enters: the defect of
   reading (D) of `VersionReadings2` recurs), `stay_in_group`, `uniform_group_persists`,
   `split_persists`, `inflowFree_of_partition`, `inflowFree_of_closed_frontier` (split
   persistence without a counter-cell, by no crossing or a closed frontier); `adopt_unique`,
   `bridge_two_step`, witness `bridge_carries_version` (one persuadable bridge carries a version
   across, under `AdoptsPersuader`); `current_breaks_group` (under `AdoptsCurrent` a group with
   no inflow can still change to a version none of its members held: split persistence needs the
   adopt-persuader choice).
7. [6] `places_in_cylinder`, `PersuasionLaw.transport`, `exists_over`,
   `version_rule_matters` (same cells, same persuadabilities and reaches, different versions);
   joined with the gated slide: `joint_closed_cell_frozen`, `joint_places_independent`,
   `exists_joint_model_run`. Persuasion as encoded moves no place: places are fixed by the slide
   (or any law on `Cells`) whatever the version records do. It would move cells only if joined
   with a version-dependent motion; which readings of `DELIBERATION.md` do that is listed in the
   RESULTS file, not encoded.

## What is not shown

Where a new version comes from (under `AdoptsPersuader` none can come from cells alone); what the
reach `w` is; which `take` rule is right; any link from a cell's version to its motion; which
clock a moment is.
-/

namespace ObeliskV1.PersuasionCoupling

open ObeliskV1 ObeliskV1.Interior ObeliskV1.Factspace ObeliskV1.CandidateLawFacts Set

noncomputable section

/-! ## 1. The gate and persuasion events -/

/-- ADDED candidate encoding, adopts nothing. An admissible persuasion gate: nonnegative on
`[0,1]²`, zero when the first side (hence, by symmetry, either side) is zero, and symmetric. -/
structure PersuasionGate (g : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → 0 ≤ g a b
  zero_left : ∀ b, g 0 b = 0
  symm : ∀ a b, g a b = g b a

theorem PersuasionGate.zero_right {g : ℝ → ℝ → ℝ} (hg : PersuasionGate g) (a : ℝ) :
    g a 0 = 0 := by
  rw [hg.symm]; exact hg.zero_left a

/-- ADDED candidate encoding, adopts nothing. The gate opens when both sides are persuadable. -/
structure OpensGate (g : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ a b, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 0 < g a b

theorem productGate_persuasionGate : PersuasionGate productGate where
  nonneg _ _ ha hb := (productGate_mem_Icc ha hb).1
  zero_left := productGate_zero_left
  symm := productGate_comm

theorem productGate_opens : OpensGate productGate where
  pos a b ha _ hb _ := by show 0 < a * b; exact mul_pos ha hb

/-- ADDED candidate encoding, adopts nothing. A second admissible gate: the smaller of the two
persuadabilities, cut at zero. Shown only to say that the results are not about the product. -/
def minGate (a b : ℝ) : ℝ := max 0 (min a b)

theorem minGate_persuasionGate : PersuasionGate minGate where
  nonneg _ _ _ _ := le_max_left _ _
  zero_left b := max_eq_left (min_le_left 0 b)
  symm a b := by unfold minGate; rw [min_comm]

theorem minGate_opens : OpensGate minGate where
  pos a b ha _ hb _ := by show 0 < max 0 (min a b); exact lt_max_of_lt_right (lt_min ha hb)

section Strength

variable {Label : Type*}

/-- ADDED candidate encoding, adopts nothing. The strength of a persuasion event from `j` to `i`
at `n`: the reach `w j i n` times the gate of the two persuadabilities. -/
def strength (g : ℝ → ℝ → ℝ) (π : Label → ℕ → ℝ) (w : Label → Label → ℕ → ℝ) (j i : Label)
    (n : ℕ) : ℝ :=
  w j i n * g (π j n) (π i n)

/-- ADDED candidate encoding, adopts nothing. Cell `j` reaches a different cell `i` at `n`: a
persuasion event of positive strength. -/
def Reaches (g : ℝ → ℝ → ℝ) (π : Label → ℕ → ℝ) (w : Label → Label → ℕ → ℝ) (j i : Label)
    (n : ℕ) : Prop :=
  j ≠ i ∧ 0 < strength g π w j i n

variable {g : ℝ → ℝ → ℝ} {π : Label → ℕ → ℝ} {w : Label → Label → ℕ → ℝ} {j i : Label} {n : ℕ}

theorem strength_closed_left (hg : PersuasionGate g) (h : π j n = 0) :
    strength g π w j i n = 0 := by
  unfold strength; rw [h, hg.zero_left, mul_zero]

theorem strength_closed_right (hg : PersuasionGate g) (h : π i n = 0) :
    strength g π w j i n = 0 := by
  unfold strength; rw [h, hg.zero_right, mul_zero]

theorem strength_no_reach (h : w j i n = 0) : strength g π w j i n = 0 := by
  unfold strength; rw [h, zero_mul]

/-- A cell that persuades is not closed. -/
theorem Reaches.left_ne (hg : PersuasionGate g) (h : Reaches g π w j i n) : π j n ≠ 0 := by
  intro h0
  have := h.2
  rw [strength_closed_left hg h0] at this
  exact lt_irrefl _ this

/-- A cell that is persuaded is not closed. -/
theorem Reaches.right_ne (hg : PersuasionGate g) (h : Reaches g π w j i n) : π i n ≠ 0 := by
  intro h0
  have := h.2
  rw [strength_closed_right hg h0] at this
  exact lt_irrefl _ this

/-- **Gated both ways**: both cells of a persuasion event are persuadable at that moment. -/
theorem Reaches.pos (hg : PersuasionGate g) (hπ : ∀ l n, 0 ≤ π l n) (h : Reaches g π w j i n) :
    0 < π j n ∧ 0 < π i n :=
  ⟨lt_of_le_of_ne (hπ j n) (Ne.symm (h.left_ne hg)),
    lt_of_le_of_ne (hπ i n) (Ne.symm (h.right_ne hg))⟩

/-- A persuasion event needs a positive reach. -/
theorem Reaches.w_pos (hg : PersuasionGate g) (hπ : ∀ l n, π l n ∈ Icc (0 : ℝ) 1)
    (h : Reaches g π w j i n) : 0 < w j i n := by
  have hs := h.2
  unfold strength at hs
  have hgn := hg.nonneg _ _ (hπ j n) (hπ i n)
  by_contra hw
  have hw' : w j i n ≤ 0 := not_lt.1 hw
  nlinarith

/-- With an opening gate, two persuadable cells and a positive reach make a persuasion event. -/
theorem reaches_of_open (ho : OpensGate g) (hne : j ≠ i) (hw : 0 < w j i n) (hj : 0 < π j n)
    (hj1 : π j n ≤ 1) (hi : 0 < π i n) (hi1 : π i n ≤ 1) : Reaches g π w j i n :=
  ⟨hne, mul_pos hw (ho.pos _ _ hj hj1 hi hi1)⟩

/-- **Gate open both ways.** With an opening gate, if `j` persuades `i` at `n`, then any positive
reach back from `i` to `j` at `n` is a persuasion event too. Close to a restatement of the gate's
symmetry and positivity; his "high potential perceived for two way persuasion" is not modelled
beyond this. -/
theorem Reaches.reverse (hg : PersuasionGate g) (ho : OpensGate g)
    (hπ : ∀ l n, π l n ∈ Icc (0 : ℝ) 1) (h : Reaches g π w j i n) (hw : 0 < w i j n) :
    Reaches g π w i j n := by
  have hp := h.pos hg (fun l n => (hπ l n).1)
  exact reaches_of_open ho (Ne.symm h.1) hw hp.2 (hπ i n).2 hp.1 (hπ j n).2

/-- With a symmetric gate the gate factor is the same in both directions. -/
theorem gate_same_both_ways (hg : PersuasionGate g) :
    g (π j n) (π i n) = g (π i n) (π j n) := hg.symm _ _

/-- With a symmetric gate, strengths in the two directions differ only through the reaches. -/
theorem strength_cross (hg : PersuasionGate g) :
    strength g π w i j n * w j i n = strength g π w j i n * w i j n := by
  unfold strength
  rw [hg.symm (π i n) (π j n)]
  ring

end Strength

/-! ## 2. The law, tied to stale factspace -/

/-- ADDED candidate encoding, adopts nothing. **Persuasion on a stale factspace `S`, through a
gate `g`.**

* `π l n ∈ [0, 1]`: persuadability (not activation, not activity).
* `w j i n ≥ 0`: the reach of `j` toward `i` at `n`, given from outside; it may be built from
  activity in any way.
* `take n l`: the version a persuaded cell takes at `n`. A **parameter**: no rule is fixed.
* `persuaded_iff`: `S`'s bare persuasion predicate is exactly "some other cell reaches `l` with
  positive strength at `n`".
* `step`: a persuaded cell holds `take n l` at `n + 1`. (Unpersuaded cells keep their version by
  `S.law`.) -/
structure PersuasionLaw {Label V : Type*} {C : Cells Label ℕ} (S : StaleFactspace C V)
    (g : ℝ → ℝ → ℝ) where
  π : Label → ℕ → ℝ
  π_mem : ∀ l n, π l n ∈ Icc (0 : ℝ) 1
  w : Label → Label → ℕ → ℝ
  w_nonneg : ∀ j i n, 0 ≤ w j i n
  take : ℕ → Label → ℕ
  persuaded_iff : ∀ l n, S.persuaded l n ↔ ∃ j, Reaches g π w j l n
  step : ∀ l n, S.persuaded l n → S.held l (n + 1) = take n l

namespace PersuasionLaw

variable {Label V : Type*} {C : Cells Label ℕ} {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ}
  (P : PersuasionLaw S g)

theorem pi_nonneg (l : Label) (n : ℕ) : 0 ≤ P.π l n := (P.π_mem l n).1

/-- Both cells of every persuasion event are persuadable. -/
theorem reaches_pos (hg : PersuasionGate g) {j i : Label} {n : ℕ}
    (h : Reaches g P.π P.w j i n) : 0 < P.π j n ∧ 0 < P.π i n :=
  h.pos hg P.pi_nonneg

/-- A persuaded cell is persuadable. -/
theorem persuaded_pos (hg : PersuasionGate g) {l : Label} {n : ℕ} (h : S.persuaded l n) :
    0 < P.π l n := by
  obtain ⟨j, hj⟩ := (P.persuaded_iff l n).1 h
  exact (P.reaches_pos hg hj).2

/-! ### Item 1: an unpersuadable cell is never persuaded and never persuades -/

theorem not_persuaded_of_closed (hg : PersuasionGate g) {l : Label} {n : ℕ} (h : P.π l n = 0) :
    ¬ S.persuaded l n := fun hp => by
  have := P.persuaded_pos hg hp
  rw [h] at this
  exact lt_irrefl _ this

/-- A closed cell keeps its version over the step. -/
theorem held_succ_of_closed (hg : PersuasionGate g) {l : Label} {n : ℕ} (h : P.π l n = 0) :
    S.held l (n + 1) = S.held l n :=
  S.held_succ_of_not_persuaded (P.not_persuaded_of_closed hg h)

/-- A cell closed at every moment `k` with `a ≤ k < b` holds over `[a, b]` its version of `a`. -/
theorem held_eq_of_closed_on (hg : PersuasionGate g) {l : Label} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → P.π l k = 0) : ∀ k, a ≤ k → k ≤ b → S.held l k = S.held l a :=
  S.held_eq_of_quiet (fun k hak hkb => P.not_persuaded_of_closed hg (h k hak hkb))

theorem unpersuadable_never_persuaded (hg : PersuasionGate g) {l : Label}
    (h : ∀ n, P.π l n = 0) (n : ℕ) : ¬ S.persuaded l n :=
  P.not_persuaded_of_closed hg (h n)

/-- **An unpersuadable cell holds its start version forever.** -/
theorem unpersuadable_held_const (hg : PersuasionGate g) {l : Label} (h : ∀ n, P.π l n = 0)
    (n : ℕ) : S.held l n = S.held l 0 :=
  S.held_eq_start_of_never_persuaded (P.unpersuadable_never_persuaded hg h) n

/-- If factspace keeps moving, an unpersuadable cell's staleness grows without bound. -/
theorem unpersuadable_staleness_unbounded (hg : PersuasionGate g) {l : Label}
    (h : ∀ n, P.π l n = 0) (hcur : ∀ B, ∃ n, B ≤ S.cur n) : ∀ B, ∃ n, B ≤ S.staleness l n :=
  S.staleness_unbounded_of_never_persuaded (P.unpersuadable_never_persuaded hg h) hcur

/-- **An unpersuadable cell never persuades anyone.** -/
theorem unpersuadable_never_persuades (hg : PersuasionGate g) {j : Label}
    (h : ∀ n, P.π j n = 0) (i : Label) (n : ℕ) : ¬ Reaches g P.π P.w j i n :=
  fun hr => hr.left_ne hg (h n)

/-- **"Persuasive must itself be persuadable", as a theorem of the encoding.** If `j` persuades
another cell at `n`, then `j` is persuadable at `n`. (It is forced by the gate's zero on either
side, not assumed. It covers any cell that persuades at all; his "very persuasive" is not
encoded.) -/
theorem persuasive_must_be_persuadable (hg : PersuasionGate g) {j i : Label} {n : ℕ}
    (h : Reaches g P.π P.w j i n) : 0 < P.π j n :=
  (P.reaches_pos hg h).1

/-- **Every change of version takes two persuadable cells.** If `i`'s version changes between `n`
and `n + 1`, some other cell `j` reaches it at `n`, and both are persuadable at `n`. -/
theorem change_needs_two_persuadable (hg : PersuasionGate g) {i : Label} {n : ℕ}
    (h : S.held i (n + 1) ≠ S.held i n) :
    ∃ j, j ≠ i ∧ Reaches g P.π P.w j i n ∧ 0 < P.π j n ∧ 0 < P.π i n := by
  obtain ⟨j, hj⟩ := (P.persuaded_iff i n).1 (S.law i n h)
  exact ⟨j, hj.1, hj, P.reaches_pos hg hj⟩

/-! ### Two named choices of the version taken (properties, not the law) -/

/-- ADDED candidate encoding, adopts nothing. **Choice: adopt a persuader's version.** The
version a persuaded cell takes is held at that moment by some cell that reaches it. -/
def AdoptsPersuader : Prop :=
  ∀ l n, S.persuaded l n → ∃ j, Reaches g P.π P.w j l n ∧ P.take n l = S.held j n

/-- ADDED candidate encoding, adopts nothing. **Choice: adopt the current version.** -/
def AdoptsCurrent : Prop := ∀ l n, S.persuaded l n → P.take n l = S.cur n

/-- Under `AdoptsPersuader`, a changed version comes from a persuadable cell that reaches it. -/
theorem adopted_from_persuadable (hg : PersuasionGate g) (hA : P.AdoptsPersuader) {i : Label}
    {n : ℕ} (h : S.held i (n + 1) ≠ S.held i n) :
    ∃ j, j ≠ i ∧ Reaches g P.π P.w j i n ∧ S.held i (n + 1) = S.held j n ∧ 0 < P.π j n := by
  have hp := S.law i n h
  obtain ⟨j, hj, ht⟩ := hA i n hp
  exact ⟨j, hj.1, hj, (P.step i n hp).trans ht, (P.reaches_pos hg hj).1⟩

/-- Under `AdoptsCurrent`, a persuaded cell holds at `n + 1` the version current at `n`. -/
theorem current_after_persuaded (hA : P.AdoptsCurrent) {l : Label} {n : ℕ}
    (h : S.persuaded l n) : S.held l (n + 1) = S.cur n :=
  (P.step l n h).trans (hA l n h)

/-! ## 3. Item 2: a two-way loop needs both persuadable -/

/-- **A loop of persuasion needs both cells persuadable**, at each moment either direction
occurs. -/
theorem loop_needs_both (hg : PersuasionGate g) {j i : Label} {n m : ℕ}
    (hji : Reaches g P.π P.w j i n) (hij : Reaches g P.π P.w i j m) :
    0 < P.π j n ∧ 0 < P.π i n ∧ 0 < P.π i m ∧ 0 < P.π j m :=
  ⟨(P.reaches_pos hg hji).1, (P.reaches_pos hg hji).2, (P.reaches_pos hg hij).1,
    (P.reaches_pos hg hij).2⟩

/-- **A loop sustained over an interval keeps both cells persuadable throughout it.** -/
theorem robust_loop_both_persuadable (hg : PersuasionGate g) {j i : Label} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → Reaches g P.π P.w j i k ∧ Reaches g P.π P.w i j k) :
    ∀ k, a ≤ k → k < b → 0 < P.π j k ∧ 0 < P.π i k := fun k hak hkb =>
  P.reaches_pos hg (h k hak hkb).1

end PersuasionLaw

/-! ## 4. Item 3: excited, still not updating (witness inside the cylinder) -/

/-- ADDED (witness, agent's numbers): cell `true` fully persuadable, cell `false` closed. -/
def exPi (l : Bool) (_n : ℕ) : ℝ := if l then 1 else 0

/-- ADDED (witness): activity (not activation) of every cell at moment `n` is `n`. -/
def exAct (_l : Bool) (n : ℕ) : ℝ := n

/-- ADDED (witness): the reach grows with both cells' activity. -/
def exW (j i : Bool) (n : ℕ) : ℝ := 1 + exAct j n * exAct i n

theorem exPi_mem (l : Bool) (n : ℕ) : exPi l n ∈ Icc (0 : ℝ) 1 := by
  cases l <;> simp [exPi]

theorem exW_nonneg (j i : Bool) (n : ℕ) : 0 ≤ exW j i n := by
  unfold exW exAct; positivity

/-- ADDED (witness): over `CylinderModel.twoCellsModel`, factspace moves one version per moment
and both cells hold version 0; persuasion is the gated product. -/
def exSF : StaleFactspace CylinderModel.twoCellsModel.toCells ℕ where
  version := id
  cur := id
  cur_mono := monotone_id
  held := fun _ _ => 0
  held_le_cur := fun _ n => Nat.zero_le n
  persuaded := fun l n => ∃ j, Reaches productGate exPi exW j l n
  law := fun _ _ h => absurd rfl h

/-- ADDED (witness): the persuasion law of `exSF`; version taken `0`. -/
def exP : PersuasionLaw exSF productGate where
  π := exPi
  π_mem := exPi_mem
  w := exW
  w_nonneg := exW_nonneg
  take := fun _ _ => 0
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun _ _ _ => rfl

/-- **Excited, still not updating its priors.** Two genuine cells inside the cylinder: the
closed cell's activity grows without bound, so does the reach toward it from a fully persuadable
cell, and yet it keeps its version forever (forced by `unpersuadable_held_const`, not chosen) and
its staleness is `n` at moment `n`. **Not a `piStep` model**: π is given from outside (no
`PiFollows`), and "excited" here is the free activity `exAct` feeding the reach, not
`GateInputs.E`. By `excited_forever_closed_forces`, no `PiFollows` model with `α > 0` realizes
this witness: excitation would reopen the gate. -/
theorem excited_without_updating :
    (∀ B : ℝ, ∃ n, B ≤ exAct false n) ∧ (∀ n, exAct false n * exAct true n < exP.w true false n)
      ∧ (∀ n, exP.π true n = 1 ∧ exP.π false n = 0) ∧
      (∀ n, exSF.held false n = exSF.held false 0 ∧ exSF.staleness false n = n) ∧
      (∀ n, toPoint (CylinderModel.twoCellsModel.place false n) ∈ cylinder) := by
  have hz : ∀ n, exP.π false n = 0 := fun n => by simp [exP, exPi]
  refine ⟨fun B => ?_, fun n => ?_, fun n => ⟨by simp [exP, exPi], hz n⟩, fun n => ?_,
    fun n => CylinderModel.twoCellsModel.toPoint_mem_cylinder false n⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge B
    exact ⟨n, hn⟩
  · show exAct false n * exAct true n < 1 + exAct true n * exAct false n
    rw [mul_comm]; linarith
  · refine ⟨exP.unpersuadable_held_const productGate_persuasionGate hz n, ?_⟩
    show n - 0 = n; omega

/-! ## 5. Item 4: persuadability evolves by the reused step -/

namespace PersuasionLaw

variable {Label V : Type*} {C : Cells Label ℕ} {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ}
  (P : PersuasionLaw S g)

/-- ADDED candidate encoding, adopts nothing. The law's persuadability follows `GatedSlide`'s
step (`CandidateLawFacts.piStep`, close-then-open, Gemini-written, forwarded by him). -/
def PiFollows (G : GatedSlide.GateInputs Label) : Prop :=
  ∀ l n, P.π l (n + 1) = G.piNext l n (P.π l n)

end PersuasionLaw

/-- From a closed gate, the reused step keeps it closed **exactly when** the resting term and the
excitation term are both zero. -/
theorem piNext_zero_eq_zero_iff {Label : Type*} {G : GatedSlide.GateInputs Label}
    (hG : G.Admissible) (l : Label) (n : ℕ) :
    G.piNext l n 0 = 0 ↔ G.lam * G.π₀ l = 0 ∧ G.α * G.E l n = 0 := by
  have hx0 : 0 ≤ G.lam * G.π₀ l := mul_nonneg hG.lam_mem.1 (hG.π₀_mem l).1
  have hx1 : G.lam * G.π₀ l ≤ 1 := by
    nlinarith [hG.lam_mem.2, (hG.π₀_mem l).2, hG.lam_mem.1, (hG.π₀_mem l).1]
  have he := one_sub_exp_neg_mem_Icc (mul_nonneg hG.α_nonneg (hG.E_nonneg l n))
  simp only [GatedSlide.GateInputs.piNext, piStep, zero_mul, sub_zero, zero_add]
  constructor
  · intro h
    have hprod : 0 ≤ (1 - Real.exp (-(G.α * G.E l n))) * (1 - G.lam * G.π₀ l) :=
      mul_nonneg he.1 (by linarith)
    have hx : G.lam * G.π₀ l = 0 := by linarith
    refine ⟨hx, ?_⟩
    rw [hx, sub_zero, mul_one, zero_add] at h
    have hexp : Real.exp (-(G.α * G.E l n)) = 1 := by linarith
    exact neg_eq_zero.1 (Real.exp_eq_one_iff _ |>.1 hexp)
  · rintro ⟨hx, he0⟩
    rw [hx, he0]
    simp

namespace PersuasionLaw

variable {Label V : Type*} {C : Cells Label ℕ} {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ}
  (P : PersuasionLaw S g)

/-- **Closed forever, exactly when.** Under the reused step, a cell closed at moment 0 is closed
at every moment if and only if its resting term `lam · π₀` is zero and `α · E` is zero at every
moment. -/
theorem closed_forever_iff {G : GatedSlide.GateInputs Label} (hG : G.Admissible)
    (hf : P.PiFollows G) {l : Label} (h0 : P.π l 0 = 0) :
    (∀ n, P.π l n = 0) ↔ G.lam * G.π₀ l = 0 ∧ ∀ n, G.α * G.E l n = 0 := by
  constructor
  · intro h
    have key : ∀ n, G.piNext l n 0 = 0 := fun n => by
      have e := hf l n
      rw [h n, h (n + 1)] at e
      exact e.symm
    exact ⟨((piNext_zero_eq_zero_iff hG l 0).1 (key 0)).1,
      fun n => ((piNext_zero_eq_zero_iff hG l n).1 (key n)).2⟩
  · rintro ⟨hx, he⟩ n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hf l n, ih]; exact (piNext_zero_eq_zero_iff hG l n).2 ⟨hx, he n⟩

/-- **What T9's lasting reading forces under the reused step.** A cell excited at some moment and
closed at every moment forces `α = 0` (excitation does not open the gate) and a zero resting
term. With `α > 0`, "highly excited and still not update its priors" through closure can only
be momentary; lasting non-updating then needs no one to reach the cell. -/
theorem excited_forever_closed_forces {G : GatedSlide.GateInputs Label} (hG : G.Admissible)
    (hf : P.PiFollows G) {l : Label} (h : ∀ n, P.π l n = 0) {n : ℕ} (hE : 0 < G.E l n) :
    G.α = 0 ∧ G.lam * G.π₀ l = 0 := by
  obtain ⟨hx, he⟩ := (P.closed_forever_iff hG hf (h 0)).1 h
  exact ⟨(mul_eq_zero.1 (he n)).resolve_right hE.ne', hx⟩

/-- **Reopening by rest**: a closed cell is persuadable at the next moment when relaxation is on
and its resting gate is positive. -/
theorem reopen_of_rest {G : GatedSlide.GateInputs Label} (hG : G.Admissible) (hf : P.PiFollows G)
    {l : Label} {n : ℕ} (h : P.π l n = 0) (hlam : 0 < G.lam) (hπ₀ : 0 < G.π₀ l) :
    0 < P.π l (n + 1) := by
  rw [hf l n, h]; exact GatedSlide.piNext_zero_pos_of_rest hG hlam hπ₀

/-- **Reopening by excitation**: a closed cell is persuadable at the next moment when it is
excited and excitation opens (`α > 0`). -/
theorem reopen_of_excitation {G : GatedSlide.GateInputs Label} (hG : G.Admissible)
    (hf : P.PiFollows G) {l : Label} {n : ℕ} (h : P.π l n = 0) (hα : 0 < G.α)
    (hE : 0 < G.E l n) : 0 < P.π l (n + 1) := by
  rw [hf l n, h]; exact GatedSlide.piNext_zero_pos_of_excitation hG hα hE

/-- **Version change follows only an open gate**: a change between `n` and `n + 1` needs
`π l n > 0`. -/
theorem change_implies_open (hg : PersuasionGate g) {l : Label} {n : ℕ}
    (h : S.held l (n + 1) ≠ S.held l n) : 0 < P.π l n :=
  P.persuaded_pos hg (S.law l n h)

/-- A cell closed at every moment before `m` holds its start version through `m`: the first
change can come only in the step out of the first open moment. -/
theorem held_eq_while_closed (hg : PersuasionGate g) {l : Label} {m : ℕ}
    (h : ∀ k, k < m → P.π l k = 0) : ∀ k, k ≤ m → S.held l k = S.held l 0 :=
  fun k hk => P.held_eq_of_closed_on hg (a := 0) (b := m) (fun k _ hk => h k hk) k
    (Nat.zero_le k) hk

/-- Under the reused step with zero resting term and no excitation opening, a cell closed at 0 is
never persuaded and never persuades. -/
theorem closed_never_persuades_piStep (hg : PersuasionGate g) {G : GatedSlide.GateInputs Label}
    (hG : G.Admissible) (hf : P.PiFollows G) {l : Label} (h0 : P.π l 0 = 0)
    (hx : G.lam * G.π₀ l = 0) (he : ∀ n, G.α * G.E l n = 0) (n : ℕ) :
    ¬ S.persuaded l n ∧ ∀ i, ¬ Reaches g P.π P.w l i n := by
  have hz := (P.closed_forever_iff hG hf h0).2 ⟨hx, he⟩
  exact ⟨P.unpersuadable_never_persuaded hg hz n, fun i => P.unpersuadable_never_persuades hg hz i n⟩

end PersuasionLaw

/-! ### Witness: closed, reopened, then persuaded -/

/-- ADDED (witness, agent's numbers): no uptake, fatigue or excitation; resting gate `1/2`;
`γ = α = 0`, `lam = 1`. The step then sends every persuadability to `1/2`. -/
def roInputs : GatedSlide.GateInputs Bool where
  u _ _ := 0
  F _ _ := 0
  E _ _ := 0
  π₀ _ := 1 / 2
  γ := 0
  α := 0
  lam := 1

theorem roInputs_admissible : roInputs.Admissible where
  u_mem _ _ := ⟨le_rfl, zero_le_one⟩
  F_nonneg _ _ := le_rfl
  E_nonneg _ _ := le_rfl
  π₀_mem _ := ⟨by norm_num [roInputs], by norm_num [roInputs]⟩
  γ_nonneg := le_rfl
  α_nonneg := le_rfl
  lam_mem := ⟨zero_le_one, le_rfl⟩

theorem roInputs_piNext (l : Bool) (n : ℕ) (p : ℝ) : roInputs.piNext l n p = 1 / 2 := by
  simp [GatedSlide.GateInputs.piNext, piStep, roInputs]

/-- ADDED (witness): cell `false` closed at moment 0; every other value `1/2`. -/
def roPi (l : Bool) (n : ℕ) : ℝ := if l = false ∧ n = 0 then 0 else 1 / 2

/-- ADDED (witness): only cell `true` addresses cell `false`, at every moment. -/
def roW (j i : Bool) (_n : ℕ) : ℝ := if j = true ∧ i = false then 1 else 0

/-- ADDED (witness): cell `true` holds version 1; cell `false` holds 0 through moment 1, then 1. -/
def roHeld (l : Bool) (n : ℕ) : ℕ := if l = true then 1 else if 2 ≤ n then 1 else 0

theorem roPi_mem (l : Bool) (n : ℕ) : roPi l n ∈ Icc (0 : ℝ) 1 := by
  unfold roPi; split_ifs <;> norm_num

theorem roW_nonneg (j i : Bool) (n : ℕ) : 0 ≤ roW j i n := by
  unfold roW; split_ifs <;> norm_num

theorem roReach (n : ℕ) : Reaches productGate roPi roW true false (n + 1) := by
  refine ⟨by decide, ?_⟩
  show 0 < roW true false (n + 1) * (roPi true (n + 1) * roPi false (n + 1))
  simp [roW, roPi]

/-- ADDED (witness): the version record; factspace stays at version 1. -/
def roSF : StaleFactspace CylinderModel.twoCellsModel.toCells ℕ where
  version := id
  cur := fun _ => 1
  cur_mono := fun _ _ _ => le_rfl
  held := roHeld
  held_le_cur := fun l n => by unfold roHeld; split_ifs <;> omega
  persuaded := fun l n => ∃ j, Reaches productGate roPi roW j l n
  law := fun l n h => by
    cases l with
    | true => exact absurd (by simp [roHeld]) h
    | false =>
      rcases n with _ | _ | n
      · exact absurd (by simp [roHeld]) h
      · exact ⟨true, roReach 0⟩
      · exact absurd (by simp [roHeld]) h

/-- ADDED (witness): the law of `roSF`; a persuaded cell adopts its only persuader's version. -/
def roP : PersuasionLaw roSF productGate where
  π := roPi
  π_mem := roPi_mem
  w := roW
  w_nonneg := roW_nonneg
  take := fun n _ => roHeld true n
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun l n h => by
    obtain ⟨j, hj⟩ := h
    cases l with
    | true => simp [roSF, roHeld]
    | false =>
      rcases n with _ | n
      · exfalso
        have hs := hj.2
        rw [strength_closed_right productGate_persuasionGate (by simp [roPi])] at hs
        exact lt_irrefl _ hs
      · show roHeld false (n + 1 + 1) = roHeld true (n + 1)
        simp [roHeld]

/-- **Reopened, then updated.** Under the reused step (with admissible inputs), cell `false` is
closed at 0 and persuadable at 1; it is not persuaded at 0 and keeps its version to moment 1;
persuaded at 1 by a persuadable cell, it changes version between 1 and 2; the rule is
adopt-the-persuader. -/
theorem reopen_then_update :
    roInputs.Admissible ∧ roP.PiFollows roInputs ∧ roP.π false 0 = 0 ∧ 0 < roP.π false 1 ∧
      ¬ roSF.persuaded false 0 ∧ roSF.held false 1 = roSF.held false 0 ∧
      roSF.persuaded false 1 ∧ roSF.held false 2 ≠ roSF.held false 1 ∧ roP.AdoptsPersuader := by
  refine ⟨roInputs_admissible, fun l n => ?_, by simp [roP, roPi], by norm_num [roP, roPi],
    roP.not_persuaded_of_closed productGate_persuasionGate (by simp [roP, roPi]),
    by simp [roSF, roHeld], ⟨true, roReach 0⟩, by simp [roSF, roHeld], fun l n hp => ?_⟩
  · show roPi l (n + 1) = roInputs.piNext l n (roPi l n)
    rw [roInputs_piNext]; simp [roPi]
  · obtain ⟨j, hj⟩ := hp
    have hw := hj.w_pos productGate_persuasionGate roPi_mem
    have hj' : j = true ∧ l = false := by
      unfold roW at hw; split_ifs at hw with hc
      · exact hc
      · exact absurd hw (lt_irrefl 0)
    obtain ⟨rfl, rfl⟩ := hj'
    exact ⟨true, hj, rfl⟩

/-! ## 6. Item 5: groups, splits and bridges -/

namespace PersuasionLaw

variable {Label V : Type*} {C : Cells Label ℕ} {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ}
  (P : PersuasionLaw S g)

/-- One step: either the version is kept, or the cell was persuaded and took `take n l`. -/
theorem held_succ_cases (l : Label) (n : ℕ) :
    S.held l (n + 1) = S.held l n ∨ (S.persuaded l n ∧ S.held l (n + 1) = P.take n l) := by
  by_cases h : S.held l (n + 1) = S.held l n
  · exact Or.inl h
  · exact Or.inr ⟨S.law l n h, P.step l n (S.law l n h)⟩

/-- Under `AdoptsPersuader`: either kept, or taken from a cell that reaches it. -/
theorem held_succ_of_adopt (hA : P.AdoptsPersuader) (l : Label) (n : ℕ) :
    S.held l (n + 1) = S.held l n ∨
      ∃ j, Reaches g P.π P.w j l n ∧ S.held l (n + 1) = S.held j n := by
  rcases P.held_succ_cases l n with h | ⟨hp, h⟩
  · exact Or.inl h
  · obtain ⟨j, hj, ht⟩ := hA l n hp
    exact Or.inr ⟨j, hj, h.trans ht⟩

/-- **Under `AdoptsPersuader`, no new version enters.** Every version held at a later moment was
held by some cell at the earlier one (the defect of reading (D) of `VersionReadings2`, here for
the gated law). -/
theorem no_new_version (hA : P.AdoptsPersuader) (m : ℕ) :
    ∀ n, m ≤ n → ∀ l, ∃ l0, S.held l n = S.held l0 m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact fun l => ⟨l, rfl⟩
  | succ n hmn ih =>
    intro l
    rcases P.held_succ_of_adopt hA l n with h | ⟨j, -, h⟩
    · rw [h]; exact ih l
    · rw [h]; exact ih j

/-- Under `AdoptsPersuader`, once factspace is past every start version, every cell is stale for
good: cell-to-cell persuasion alone cannot carry an updated projection in. -/
theorem all_stale_of_adopt (hA : P.AdoptsPersuader) {k : ℕ} (hk : ∀ l, S.held l 0 ≤ k) {n : ℕ}
    (hn : k < S.cur n) (l : Label) : 0 < S.staleness l n := by
  obtain ⟨l0, e⟩ := P.no_new_version hA 0 n (Nat.zero_le n) l
  have := hk l0
  unfold StaleFactspace.staleness
  omega

/-- ADDED candidate encoding, adopts nothing. No persuasion event from outside the group `A`
reaches a cell of `A` at any moment `k` with `a ≤ k < b`. -/
def InflowFree (A : Set Label) (a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → ∀ j i, j ∉ A → i ∈ A → ¬ Reaches g P.π P.w j i k

/-- **A group with no inflow keeps its versions inside its own start set** (under
`AdoptsPersuader`): over `[a, b]` every member holds a version some member held at `a`. -/
theorem stay_in_group (hA : P.AdoptsPersuader) {A : Set Label} {a b : ℕ}
    (hc : P.InflowFree A a b) :
    ∀ k, a ≤ k → k ≤ b → ∀ i ∈ A, ∃ i0 ∈ A, S.held i k = S.held i0 a := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => exact fun i hi => ⟨i, hi, rfl⟩
  | succ k hak ih =>
    intro i hi
    rcases P.held_succ_of_adopt hA i k with h | ⟨j, hj, h⟩
    · rw [h]; exact ih (by omega) i hi
    · have hjA : j ∈ A := by
        by_contra hjA
        exact hc k hak (by omega) j i hjA hi hj
      rw [h]; exact ih (by omega) j hjA

/-- A group with no inflow, all on one version at `a`, stays on it over `[a, b]`. -/
theorem uniform_group_persists (hA : P.AdoptsPersuader) {A : Set Label} {a b v : ℕ}
    (hc : P.InflowFree A a b) (hv : ∀ i ∈ A, S.held i a = v) :
    ∀ k, a ≤ k → k ≤ b → ∀ i ∈ A, S.held i k = v := by
  intro k hak hkb i hi
  obtain ⟨i0, hi0, e⟩ := P.stay_in_group hA hc k hak hkb i hi
  rw [e, hv i0 hi0]

/-- **Split persistence without a counter-cell** (under `AdoptsPersuader`): two groups with no
inflow, on versions `va` and `vb` at `a`, stay on them over `[a, b]`. Nothing holds them apart but
the absence of a crossing event. -/
theorem split_persists (hA : P.AdoptsPersuader) {A B : Set Label} {a b va vb : ℕ}
    (hcA : P.InflowFree A a b) (hcB : P.InflowFree B a b) (hvA : ∀ i ∈ A, S.held i a = va)
    (hvB : ∀ i ∈ B, S.held i a = vb) :
    ∀ k, a ≤ k → k ≤ b → (∀ i ∈ A, S.held i k = va) ∧ (∀ i ∈ B, S.held i k = vb) :=
  fun k hak hkb => ⟨P.uniform_group_persists hA hcA hvA k hak hkb,
    P.uniform_group_persists hA hcB hvB k hak hkb⟩

/-- For two groups covering every cell, "no event crosses from `B` into `A`" is inflow-freedom of
`A`. -/
theorem inflowFree_of_partition {A B : Set Label} {a b : ℕ} (hcov : ∀ l, l ∈ A ∨ l ∈ B)
    (h : ∀ k, a ≤ k → k < b → ∀ j ∈ B, ∀ i ∈ A, ¬ Reaches g P.π P.w j i k) :
    P.InflowFree A a b := fun k hak hkb j i hj hi =>
  h k hak hkb j ((hcov j).resolve_left hj) i hi

/-- **A closed frontier blocks inflow**: if on every link from outside `A` into `A` the reach is
zero or one end is unpersuadable, no event crosses. -/
theorem inflowFree_of_closed_frontier (hg : PersuasionGate g) {A : Set Label} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → ∀ j i, j ∉ A → i ∈ A →
      P.w j i k = 0 ∨ P.π j k = 0 ∨ P.π i k = 0) : P.InflowFree A a b := by
  intro k hak hkb j i hj hi hr
  have hs := hr.2
  rcases h k hak hkb j i hj hi with hw | hπ | hπ
  · rw [strength_no_reach hw] at hs; exact lt_irrefl _ hs
  · exact hr.left_ne hg hπ
  · exact hr.right_ne hg hπ

/-- Under `AdoptsPersuader`, a cell reached by exactly one cell takes that cell's version. -/
theorem adopt_unique (hA : P.AdoptsPersuader) {j i : Label} {n : ℕ}
    (hr : Reaches g P.π P.w j i n) (hu : ∀ j', Reaches g P.π P.w j' i n → j' = j) :
    S.held i (n + 1) = S.held j n := by
  have hp : S.persuaded i n := (P.persuaded_iff i n).2 ⟨j, hr⟩
  obtain ⟨j', hj', ht⟩ := hA i n hp
  rw [P.step i n hp, ht, hu j' hj']

/-- **A bridge carries a version across in two steps** (under `AdoptsPersuader`): `x` alone
reaches `y` at `n`, `y` alone reaches `z` at `n + 1`; then `z` holds at `n + 2` the version `x`
held at `n`. The bridge `y` is persuadable at both moments (`reaches_pos`). -/
theorem bridge_two_step (hA : P.AdoptsPersuader) {x y z : Label} {n : ℕ}
    (h1 : Reaches g P.π P.w x y n) (hu1 : ∀ j', Reaches g P.π P.w j' y n → j' = x)
    (h2 : Reaches g P.π P.w y z (n + 1)) (hu2 : ∀ j', Reaches g P.π P.w j' z (n + 1) → j' = y) :
    S.held z (n + 2) = S.held x n := by
  rw [P.adopt_unique hA h2 hu2, P.adopt_unique hA h1 hu1]

end PersuasionLaw

/-! ### Witnesses on three cells inside the cylinder -/

/-- ADDED (witness): three cell labels. -/
inductive Tri
  | a
  | b
  | c
  deriving DecidableEq

/-- ADDED (witness, construction only): every label stands at `StaleFactspace.basePlace 0`
(height 1/2, axis distance 3/4), inside the cylinder, present at every moment. -/
def standModel (Label : Type*) : CylinderModel.ModelCells Label ℕ where
  place _ _ := basePlace 0
  present _ := Set.univ
  outside _ _ := basePlace_outside 0
  height_lt_one _ _ := by show (1 / 2 : ℝ) < 1; norm_num
  inside_wall _ _ := (CylinderModel.basePlace_inWall 0).2

/-- ADDED (witness): all three cells fully persuadable. -/
def brPi (_l : Tri) (_n : ℕ) : ℝ := 1

/-- ADDED (witness): `a` addresses `b` at moment 0; `b` addresses `c` at moment 1; nothing else. -/
def brW (j i : Tri) (n : ℕ) : ℝ :=
  if (j = .a ∧ i = .b ∧ n = 0) ∨ (j = .b ∧ i = .c ∧ n = 1) then 1 else 0

/-- ADDED (witness): `a` holds version 1; `b` holds 0 at moment 0, then 1; `c` holds 0 through
moment 1, then 1. -/
def brHeld (l : Tri) (n : ℕ) : ℕ :=
  if l = .a then 1 else if l = .b then (if 1 ≤ n then 1 else 0) else (if 2 ≤ n then 1 else 0)

/-- ADDED (witness): whose version each cell adopts. -/
def brFrom : Tri → Tri
  | .a => .a
  | .b => .a
  | .c => .b

theorem brPi_mem (l : Tri) (n : ℕ) : brPi l n ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem brW_nonneg (j i : Tri) (n : ℕ) : 0 ≤ brW j i n := by
  unfold brW; split_ifs <;> norm_num

theorem brW_pos {j i : Tri} {n : ℕ} (h : 0 < brW j i n) :
    (j = .a ∧ i = .b ∧ n = 0) ∨ (j = .b ∧ i = .c ∧ n = 1) := by
  unfold brW at h; split_ifs at h with hc
  · exact hc
  · exact absurd h (lt_irrefl 0)

theorem brReach_ab : Reaches productGate brPi brW .a .b 0 := by
  refine ⟨by decide, ?_⟩
  show 0 < brW .a .b 0 * (brPi .a 0 * brPi .b 0)
  simp [brW, brPi]

theorem brReach_bc : Reaches productGate brPi brW .b .c 1 := by
  refine ⟨by decide, ?_⟩
  show 0 < brW .b .c 1 * (brPi .b 1 * brPi .c 1)
  simp [brW, brPi]

theorem brReach_iff {j i : Tri} {n : ℕ} (h : Reaches productGate brPi brW j i n) :
    (j = .a ∧ i = .b ∧ n = 0) ∨ (j = .b ∧ i = .c ∧ n = 1) :=
  brW_pos (h.w_pos productGate_persuasionGate brPi_mem)

/-- ADDED (witness): the version record of the bridge; factspace stays at version 1. -/
def brSF : StaleFactspace (standModel Tri).toCells ℕ where
  version := id
  cur := fun _ => 1
  cur_mono := fun _ _ _ => le_rfl
  held := brHeld
  held_le_cur := fun l n => by unfold brHeld; split_ifs <;> omega
  persuaded := fun l n => ∃ j, Reaches productGate brPi brW j l n
  law := fun l n h => by
    cases l with
    | a => exact absurd (by simp [brHeld]) h
    | b =>
      rcases n with _ | n
      · exact ⟨.a, brReach_ab⟩
      · exact absurd (by simp [brHeld]) h
    | c =>
      rcases n with _ | _ | n
      · exact absurd (by simp [brHeld]) h
      · exact ⟨.b, brReach_bc⟩
      · exact absurd (by simp [brHeld]) h

/-- ADDED (witness): the bridge law; a persuaded cell adopts its persuader's version. -/
def brP : PersuasionLaw brSF productGate where
  π := brPi
  π_mem := brPi_mem
  w := brW
  w_nonneg := brW_nonneg
  take := fun n l => brHeld (brFrom l) n
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun l n h => by
    obtain ⟨j, hj⟩ := h
    rcases brReach_iff hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [brSF, brHeld, brFrom]

theorem brP_adopts : brP.AdoptsPersuader := by
  intro l n hp
  obtain ⟨j, hj⟩ := hp
  refine ⟨j, hj, ?_⟩
  rcases brReach_iff hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [brP, brSF, brHeld, brFrom]

/-- **One persuadable bridge carries a version across** (under `AdoptsPersuader`, labelled).
`a` and `c` start on different versions; `a` never reaches `c`; only `b` ever reaches `c`; and
at moment 2 `c` holds the version `a` held at 0. The bridge is persuadable when it passes the
version on, as every persuader must be. All three cells are inside the cylinder. -/
theorem bridge_carries_version :
    brSF.held .c 0 ≠ brSF.held .a 0 ∧ brSF.held .c 2 = brSF.held .a 0 ∧
      (∀ n, ¬ Reaches productGate brP.π brP.w .a .c n) ∧
      (∀ j n, Reaches productGate brP.π brP.w j .c n → j = .b) ∧
      0 < brP.π .b 1 ∧ brP.AdoptsPersuader ∧
      (∀ l n, toPoint ((standModel Tri).place l n) ∈ cylinder) := by
  refine ⟨by simp [brSF, brHeld], by simp [brSF, brHeld], fun n h => ?_, fun j n h => ?_,
    by show (0 : ℝ) < 1; norm_num, brP_adopts,
    fun l n => (standModel Tri).toPoint_mem_cylinder l n⟩
  · rcases brReach_iff h with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ <;> exact absurd (by assumption) (by decide)
  · rcases brReach_iff h with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · exact absurd h2 (by decide)
    · exact h1

/-- ADDED (witness): only `a` addresses `b`, at moment 0. -/
def cbW (j i : Tri) (n : ℕ) : ℝ := if j = .a ∧ i = .b ∧ n = 0 then 1 else 0

/-- ADDED (witness): `b` holds 0 at moment 0 and 1 afterwards; `a` and `c` hold 0. -/
def cbHeld (l : Tri) (n : ℕ) : ℕ := if l = .b ∧ 1 ≤ n then 1 else 0

theorem cbW_nonneg (j i : Tri) (n : ℕ) : 0 ≤ cbW j i n := by
  unfold cbW; split_ifs <;> norm_num

theorem cbReach_iff {j i : Tri} {n : ℕ} (h : Reaches productGate brPi cbW j i n) :
    j = .a ∧ i = .b ∧ n = 0 := by
  have hw := h.w_pos productGate_persuasionGate brPi_mem
  unfold cbW at hw; split_ifs at hw with hc
  · exact hc
  · exact absurd hw (lt_irrefl 0)

theorem cbReach_ab : Reaches productGate brPi cbW .a .b 0 := by
  refine ⟨by decide, ?_⟩
  show 0 < cbW .a .b 0 * (brPi .a 0 * brPi .b 0)
  simp [cbW, brPi]

/-- ADDED (witness): factspace moves on (`cur n = n + 1`); persuasion within `{a, b}` only. -/
def cbSF : StaleFactspace (standModel Tri).toCells ℕ where
  version := id
  cur := fun n => n + 1
  cur_mono := fun _ _ h => Nat.add_le_add_right h 1
  held := cbHeld
  held_le_cur := fun l n => by unfold cbHeld; split_ifs <;> omega
  persuaded := fun l n => ∃ j, Reaches productGate brPi cbW j l n
  law := fun l n h => by
    cases l with
    | a => exact absurd (by simp [cbHeld]) h
    | b =>
      rcases n with _ | n
      · exact ⟨.a, cbReach_ab⟩
      · exact absurd (by simp [cbHeld]) h
    | c => exact absurd (by simp [cbHeld]) h

/-- ADDED (witness): the law of `cbSF`, with the adopt-the-current-version choice. -/
def cbP : PersuasionLaw cbSF productGate where
  π := brPi
  π_mem := brPi_mem
  w := cbW
  w_nonneg := cbW_nonneg
  take := fun n _ => n + 1
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun l n h => by
    obtain ⟨j, hj⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := cbReach_iff hj
    simp [cbSF, cbHeld]

/-- **Under `AdoptsCurrent`, a group with no inflow can still leave its versions** (so split
persistence needs the adopt-persuader choice): no event enters `{a, b}` or `{c}` at moment 0, yet
`b` holds at moment 1 a version no member of `{a, b}` held at 0. -/
theorem current_breaks_group :
    cbP.AdoptsCurrent ∧ cbP.InflowFree {Tri.a, Tri.b} 0 1 ∧ cbP.InflowFree {Tri.c} 0 1 ∧
      ∀ i0 ∈ ({Tri.a, Tri.b} : Set Tri), cbSF.held .b 1 ≠ cbSF.held i0 0 := by
  refine ⟨fun _ _ _ => rfl, fun k _ _ j i hj hi hr => ?_, fun k _ _ j i hj hi hr => ?_,
    fun i0 _ => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := cbReach_iff hr
    exact hj (by simp)
  · obtain ⟨rfl, rfl, rfl⟩ := cbReach_iff hr
    simp at hi
  · show cbHeld .b 1 ≠ cbHeld i0 0
    simp [cbHeld]

/-! ## 7. Item 6: persuasion moves no place -/

section Join

variable {Label V : Type*} {g : ℝ → ℝ → ℝ}

/-- Whatever the persuasion record, every cell of the model is inside the cylinder. -/
theorem places_in_cylinder (C : CylinderModel.ModelCells Label ℕ)
    {S : StaleFactspace C.toCells V} (_P : PersuasionLaw S g) (l : Label) (n : ℕ) :
    toPoint (C.place l n) ∈ cylinder :=
  C.toPoint_mem_cylinder l n

/-- ADDED candidate encoding, adopts nothing. The same persuasion record over another cell
history with the same labels (`StaleFactspace.transport`; every field is carried unchanged). It
shows the record does not depend on where cells are. -/
def PersuasionLaw.transport {C : Cells Label ℕ} {S : StaleFactspace C V}
    (P : PersuasionLaw S g) (C' : Cells Label ℕ) : PersuasionLaw (S.transport C') g where
  π := P.π
  π_mem := P.π_mem
  w := P.w
  w_nonneg := P.w_nonneg
  take := P.take
  persuaded_iff := P.persuaded_iff
  step := P.step

/-- ADDED (construction): every cell keeps version `v0`; persuasion is the gated relation of the
given persuadabilities and reaches; the version taken is `v0`. -/
def frozenSF (C : Cells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ) (hcur : Monotone cur)
    (g : ℝ → ℝ → ℝ) (π : Label → ℕ → ℝ) (w : Label → Label → ℕ → ℝ) (v0 : ℕ)
    (hv0 : ∀ n, v0 ≤ cur n) : StaleFactspace C V where
  version := version
  cur := cur
  cur_mono := hcur
  held := fun _ _ => v0
  held_le_cur := fun _ n => hv0 n
  persuaded := fun l n => ∃ j, Reaches g π w j l n
  law := fun _ _ h => absurd rfl h

/-- ADDED (construction): the persuasion law of `frozenSF`. -/
def frozenLaw (C : Cells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ) (hcur : Monotone cur)
    (g : ℝ → ℝ → ℝ) (π : Label → ℕ → ℝ) (hπ : ∀ l n, π l n ∈ Icc (0 : ℝ) 1)
    (w : Label → Label → ℕ → ℝ) (hw : ∀ j i n, 0 ≤ w j i n) (v0 : ℕ) (hv0 : ∀ n, v0 ≤ cur n) :
    PersuasionLaw (frozenSF C version cur hcur g π w v0 hv0) g where
  π := π
  π_mem := hπ
  w := w
  w_nonneg := hw
  take := fun _ _ => v0
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun _ _ _ => rfl

/-- **Persuasion constrains no places.** Over any model cell history whatsoever, any
persuadabilities in `[0, 1]`, any reaches and any forward-moving factspace carry a persuasion
law. -/
theorem exists_over (C : CylinderModel.ModelCells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ)
    (hcur : Monotone cur) (π : Label → ℕ → ℝ) (hπ : ∀ l n, π l n ∈ Icc (0 : ℝ) 1)
    (w : Label → Label → ℕ → ℝ) (hw : ∀ j i n, 0 ≤ w j i n) :
    ∃ (S : StaleFactspace C.toCells V) (P : PersuasionLaw S g), P.π = π ∧ P.w = w ∧
      S.version = version ∧ S.cur = cur :=
  ⟨frozenSF C.toCells version cur hcur g π w (cur 0) (fun n => hcur (Nat.zero_le n)),
    frozenLaw C.toCells version cur hcur g π hπ w hw (cur 0) (fun n => hcur (Nat.zero_le n)),
    rfl, rfl, rfl, rfl⟩

end Join

/-- **The version rule matters; the places do not move.** On the same cells (`standModel Tri`),
with the same persuadabilities, the same reaches and the same persuasion events, the
adopt-the-persuader law of the bridge and the keep-version-0 law give `c` different versions at
moment 2. -/
theorem version_rule_matters :
    let F := frozenLaw (standModel Tri).toCells id (fun _ => 1) (fun _ _ _ => le_rfl)
      productGate brPi brPi_mem brW brW_nonneg 0 (fun _ => zero_le_one)
    F.π = brP.π ∧ F.w = brP.w ∧
      (frozenSF (standModel Tri).toCells id (fun _ => 1) (fun _ _ _ => le_rfl)
        productGate brPi brW 0 (fun _ => zero_le_one)).persuaded = brSF.persuaded ∧
      (frozenSF (standModel Tri).toCells id (fun _ => 1) (fun _ _ _ => le_rfl)
        productGate brPi brW 0 (fun _ => zero_le_one)).held .c 2 ≠ brSF.held .c 2 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  show (0 : ℕ) ≠ brHeld .c 2
  simp [brHeld]

/-! ### Joined with the gated slide -/

section JoinGated

variable {Label V : Type*} {g : ℝ → ℝ → ℝ}

/-- **A closed cell is frozen in place and in version.** In a gated-slide run inside the cylinder
whose persuasion law uses the same persuadability history: a present cell with resting gate 0,
start 0 and no excitation never moves, never changes version, never persuades anyone, and stays in
the cylinder. -/
theorem joint_closed_cell_frozen {G : GatedSlide.GateInputs Label}
    {C : CylinderModel.ModelCells Label ℕ} {π : Label → ℕ → ℝ}
    (hgs : GatedSlide.FollowsGated G C.toCells π) {S : StaleFactspace C.toCells V}
    (P : PersuasionLaw S g) (hP : P.π = π) (hg : PersuasionGate g) {l : Label}
    (hl : l ∈ C.present 0) (hπ₀ : G.π₀ l = 0) (h0 : π l 0 = 0) (hE : ∀ n, G.E l n = 0)
    (n : ℕ) :
    C.place l n = C.place l 0 ∧ S.held l n = S.held l 0 ∧
      (∀ i, ¬ Reaches g P.π P.w l i n) ∧ toPoint (C.place l n) ∈ cylinder := by
  have hz : ∀ k, P.π l k = 0 := fun k => by rw [hP]; exact hgs.pi_stays_zero hπ₀ h0 hE k
  exact ⟨hgs.never_moves_of_closed hl hπ₀ h0 hE n, P.unpersuadable_held_const hg hz n,
    fun i => P.unpersuadable_never_persuades hg hz i n, C.toPoint_mem_cylinder l n⟩

/-- **Places do not depend on persuasion.** Two gated-slide runs on the same inputs and the same
start have the same places at every moment, whatever persuasion laws and version records ride on
them (the records are arguments the conclusion does not use: that is the content). -/
theorem joint_places_independent {G : GatedSlide.GateInputs Label}
    {C C' : CylinderModel.ModelCells Label ℕ} {π π' : Label → ℕ → ℝ}
    (h : GatedSlide.FollowsGated G C.toCells π) (h' : GatedSlide.FollowsGated G C'.toCells π')
    {S : StaleFactspace C.toCells V} {S' : StaleFactspace C'.toCells V}
    (_P : PersuasionLaw S g) (_P' : PersuasionLaw S' g) (h0 : C.present 0 = C'.present 0)
    (hp : ∀ l ∈ C.present 0, C.place l 0 = C'.place l 0) (hπ : ∀ l, π l 0 = π' l 0) (n : ℕ) :
    ∀ l ∈ C.present n, C.place l n = C'.place l n :=
  (GatedSlide.FollowsGated.unique h h' h0 hp hπ n).2.2

/-- **Joined runs exist inside the cylinder**: from any inside start, any start persuadability in
`[0, 1]`, admissible inputs and any reaches, a gated-slide run of model cells carries a persuasion
law whose persuadability is the run's and follows the reused step. -/
theorem exists_joint_model_run (G : GatedSlide.GateInputs Label) (hG : G.Admissible)
    (St : Set Label) (P0 : Label → Place) (hP0 : ∀ l ∈ St, Expressionspace.InWall (P0 l))
    (π0 : Label → ℝ) (hπ0 : ∀ l, π0 l ∈ Icc (0 : ℝ) 1) (w : Label → Label → ℕ → ℝ)
    (hw : ∀ j i n, 0 ≤ w j i n) (version : ℕ → V) (cur : ℕ → ℕ) (hcur : Monotone cur) :
    ∃ (C : CylinderModel.ModelCells Label ℕ) (π : Label → ℕ → ℝ)
      (S : StaleFactspace C.toCells V) (P : PersuasionLaw S g),
      GatedSlide.FollowsGated G C.toCells π ∧ P.π = π ∧ P.w = w ∧ P.PiFollows G ∧
        C.present 0 = St ∧ (∀ l ∈ St, C.place l 0 = P0 l) := by
  obtain ⟨C, π, hgs, hS, hP, hπ⟩ := CylinderModel.exists_gated_model_run G St P0 hP0 π0
  have hmem : ∀ l n, π l n ∈ Icc (0 : ℝ) 1 :=
    hgs.pi_mem hG (fun l => by rw [hπ l]; exact hπ0 l)
  obtain ⟨S, P, hPπ, hPw, -, -⟩ := exists_over (g := g) C version cur hcur π hmem w hw
  refine ⟨C, π, S, P, hgs, hPπ, hPw, fun l n => ?_, hS, hP⟩
  rw [hPπ]; exact hgs.pi_succ l n

end JoinGated

end

end ObeliskV1.PersuasionCoupling
