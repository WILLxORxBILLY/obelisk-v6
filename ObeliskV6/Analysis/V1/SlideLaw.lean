import ObeliskV6.Analysis.V1.Core
import ObeliskV6.Analysis.V1.MoveKinds
import ObeliskV6.Analysis.V1.StateLaw

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/SlideLaw.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The inward slide as a law on `Cells` (work item 2)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. `slideStep`, `slideLaw` and
`FollowsSlide` move each cell's place inward between moments. So these results describe cells that
move, a basis W-090 withdrew. They stand as mathematics under that assumption, not as theory;
whether any of them can be re-read as a change in what fixed places carry is not decided here (see
`FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the drawing-quantified results, 18 of 59 declarations: `Drawing.region`
and `region_hW`, `region_cone`, `region_oneCell_ne_top`, `self_mem`, `slideBy_mem`, `lone_lt`,
`volume_ne_top`, `unionGap_single_pos`, `unionGap_pos_of_mem`, `volume_placesAt_ne_top`,
`unionRule_succ_subset`, `unionRule_antitone`, `volume_le`, `unionGap_le`, `L3_nonneg`,
`windowL3_nonneg`, `H1`. *Do not rest on it:* the law itself and its runs (`slideStep`, `slideBy`,
`slideLaw`, `FollowsSlide`, `runPlace`, `runCells`, `exists_run`, `departure_tendsto_zero`,
`departure_never_reached_but_approached`, ...; 41 declarations).

`SlideLaw.Drawing.region` includes the sector case (`sector => Sec`, and `Sec` is built on
`Interior.Cdir`), so every result quantified over a `Drawing` includes an instance that rests on the
angle test; its tent and sweep instances do not.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

work item 2, session 62d1a55c, 2026-11-10, no tracker issue. Brief:
`records/runs/20261110-slide-law/brief.md`. Outside the build root (`Obelisk.lean` does not import
it); built by `lake build ObeliskV1.SlideLaw`; axioms in `check/SlideLawAxioms.lean`.

**What is Will's** (quoted from the brief and the ledger rows it cites; none of it is a ruling on
this module):

* [the owner's words; kept in the source repository] (ledger `dec-20261110-gradients-cone-is-project`: an idea, not a ruling).
* His answer "A." (ledger `dec-20261110-move-question-answer-A`) to the head's three pictures: a
  cell that only comes to fit A better slides straight in at the same height and direction. The
  option wording is the head's; he picked the picture.
* H1, in the approved text: [the owner's words; kept in the source repository] (S50; `H1_SurfaceAsymptoticLimit`
  in `Core.lean`).
* S27: the governing dynamics are [the owner's words; kept in the source repository] (`Dynamics` in `Core.lean`).
* W-050 ([the owner's words; kept in the source repository]): the theory does not say how cells move.

**What is the agent's** (this session's prover): the law below, the rate, the clock (the moments
are `ℕ`, one step per moment), the choice that presence never changes under the law, the
out-of-range fallback of `slideBy`, the drawing index `Drawing`, and every theorem. Every
definition is an ADDED candidate encoding and adopts nothing; whether anything here is put forward
for [the owner's words; kept in the source repository] is Will's to say. What a moment is (calendar time or moments
of persuasive uptake) is not chosen; nothing here depends on it beyond moments being in order
(S46).

**The law.** At each moment `n`, presence is unchanged and each present label's place moves by
`slideStep (rate l n)`: the slide `mvSlide` of `MoveKinds.lean` with factor `1 − rate`, so rate `0`
is no move and rate `1` lands on the surface, height and direction kept. `rate : Label → ℕ → ℝ` is
a free parameter; the record declares no value.

**Results** (the drawing is a parameter: tent `shadowOf`, sector `Sec` and sweep `sweep` all
appear through `Drawing.region`, and every drawn-volume theorem is stated for all three):

1. Existence and uniqueness: `exists_run` builds a `Cells Label ℕ` that follows the law from any
   start whose present places are cells; `FollowsSlide.unique` (and `slideLaw.unique` on bare
   histories): presence and present places are fixed by the start. `slideLaw.isCell`: the law keeps
   cells cells on any history.
2. Departure: `FollowsSlide.departure_eq`, `d n = (∏_{i<n} (1 − rate l i)) · d 0`;
   `FollowsSlide.departure_pos`, never zero in finitely many steps while every rate is below 1;
   `FollowsSlide.departure_tendsto_zero`, tends to zero when every rate is at least some `ε > 0`;
   `FollowsSlide.departure_never_reached_but_approached`, both at once for rates in `[ε, 1)`.
3. `FollowsSlide.height_eq`, `FollowsSlide.direction_eq`: height and direction never change.
4. `FollowsSlide.unionRule_succ_subset` (region inclusion, any present set), `volume_le`,
   `unionGap_le` (finite present set), `L3_nonneg` and `windowL3_nonneg` (every normalization).
5. `FollowsSlide.H1`: under each of the three drawings, the gap is positive at every moment
   (`H1_SurfaceAsymptoticLimit` of the gap history), when the present set is finite and some present
   cell starts off the surface with that cell's rates in `[0, 1)` (other cells' rates are
   unconstrained). Core's `H1_SurfaceAsymptoticLimit` says only [the owner's words; kept in the source repository]; approach is
   a separate, per-cell result (`departure_tendsto_zero`), and that the gap tends to zero is not
   shown.

**What is not shown.** Strict decrease of the drawn volume with company (only the lone-cell case is
in `MoveKinds.lean`); that the gap tends to zero (only each departure does); anything about which
clock a moment is; anything about the hull; any coupling between cells (rates are given); that H1
is adopted (it is proved as a property of this law's runs).
-/

namespace ObeliskV1.SlideLaw

open MeasureTheory Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds Filter Topology Set

noncomputable section

/-! ## 1. The step -/

/-- ADDED candidate encoding, adopts nothing. One step of the inward slide at rate `r ∈ [0, 1]`:
`mvSlide` with factor `1 − r`, so departure is multiplied by `1 − r`, height and direction kept.
Rate `0` is no move, rate `1` lands on the surface at the same height and direction. -/
def slideStep (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) : Place :=
  mvSlide P (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- ADDED candidate encoding, adopts nothing. `slideStep` made total: a rate outside `[0, 1]` is
read as no move. The fallback exists only so the law can be written with a rate given as a plain
real function; every theorem that reads a departure assumes the rate lies in `[0, 1]`, and the
gated law of `GatedSlide.lean` proves it does. -/
def slideBy (r : ℝ) (P : Place) : Place :=
  if hr : r ∈ Icc (0 : ℝ) 1 then slideStep r hr P else P

theorem slideBy_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    slideBy r P = slideStep r hr P := by
  simp only [slideBy, hr, dite_true]

@[simp] theorem slideBy_height (r : ℝ) (P : Place) : (slideBy r P).height = P.height := by
  unfold slideBy; split_ifs <;> rfl

@[simp] theorem slideBy_direction (r : ℝ) (P : Place) : (slideBy r P).direction = P.direction := by
  unfold slideBy; split_ifs <;> rfl

theorem slideBy_departure {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    (slideBy r P).departure = (1 - r) * P.departure := by
  rw [slideBy_of_mem hr]; exact mvSlide_departure

/-- A slid cell is still a cell, at every rate. -/
theorem slideBy_isCell (r : ℝ) {P : Place} (hP : IsCell P) : IsCell (slideBy r P) := by
  unfold slideBy; split_ifs
  · exact mvSlide_isCell hP
  · exact hP

/-- Rate zero is no move. -/
theorem slideBy_zero (P : Place) : slideBy 0 P = P := by
  rw [slideBy_of_mem ⟨le_rfl, zero_le_one⟩]
  unfold slideStep mvSlide
  obtain ⟨h, d, a, h1, h2⟩ := P
  simp only [Place.mk.injEq, true_and]
  unfold Place.departure coneRadius
  ring

/-! ## 2. The law, as an instance of `Core.Dynamics`

The word "instance" is nominal: `Dynamics M St := (M → St) → Prop` is any predicate on state
histories, so type-checking as one is no evidence that this law fits S27's "the law that drives that
change". -/

/-- ADDED candidate encoding, adopts nothing. The state at a moment: the labels present and a
place per label. -/
abbrev St (Label : Type*) := Set Label × (Label → Place)

/-- ADDED candidate encoding, adopts nothing. **The slide law**, an instance of `Dynamics ℕ St`
(nominally: any predicate on histories is one; S27's "the law that drives that change" is modelled in `Core.lean` as a property of state
histories; this is one candidate, not selected). A history follows it iff at every moment `n`
presence is unchanged and each present label's place at `n + 1` is its place at `n` slid at rate
`rate l n`. -/
def slideLaw {Label : Type*} (rate : Label → ℕ → ℝ) : Dynamics ℕ (St Label) :=
  fun H => ∀ n, (H (n + 1)).1 = (H n).1 ∧
    ∀ l ∈ (H n).1, (H (n + 1)).2 l = slideBy (rate l n) ((H n).2 l)

/-- ADDED candidate encoding, adopts nothing. The state history of a cell placement over `ℕ`. -/
def Cells.history {Label : Type*} (C : Cells Label ℕ) (n : ℕ) : St Label :=
  (C.present n, fun l => C.place l n)

/-- ADDED candidate encoding, adopts nothing. A cell placement follows the slide law at `rate`. -/
def FollowsSlide {Label : Type*} (C : Cells Label ℕ) (rate : Label → ℕ → ℝ) : Prop :=
  slideLaw rate (Cells.history C)

/-! ### On bare histories -/

section History

variable {Label : Type*} {rate : Label → ℕ → ℝ} {H : ℕ → St Label}

theorem slideLaw.present_eq (h : slideLaw rate H) (n : ℕ) : (H n).1 = (H 0).1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(h n).1, ih]

theorem slideLaw.place_succ (h : slideLaw rate H) {l : Label} (hl : l ∈ (H 0).1) (n : ℕ) :
    (H (n + 1)).2 l = slideBy (rate l n) ((H n).2 l) :=
  (h n).2 l (by rw [h.present_eq n]; exact hl)

/-- **The law keeps cells cells**, on any history: if every present place is a cell at the start,
every present place is a cell at every moment. -/
theorem slideLaw.isCell (h : slideLaw rate H) (h0 : ∀ l ∈ (H 0).1, IsCell ((H 0).2 l)) :
    ∀ n, ∀ l ∈ (H n).1, IsCell ((H n).2 l) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro l hl
    have hl' : l ∈ (H n).1 := by rw [← (h n).1]; exact hl
    rw [(h n).2 l hl']
    exact slideBy_isCell _ (ih l hl')

/-- **Uniqueness.** Two histories that follow the law at the same rate and agree at the start on
presence and on present places agree on both at every moment. -/
theorem slideLaw.unique {H' : ℕ → St Label} (h : slideLaw rate H) (h' : slideLaw rate H')
    (h0 : (H 0).1 = (H' 0).1) (hp : ∀ l ∈ (H 0).1, (H 0).2 l = (H' 0).2 l) :
    ∀ n, (H n).1 = (H' n).1 ∧ ∀ l ∈ (H n).1, (H n).2 l = (H' n).2 l := by
  intro n
  induction n with
  | zero => exact ⟨h0, hp⟩
  | succ n ih =>
    refine ⟨by rw [(h n).1, (h' n).1, ih.1], fun l hl => ?_⟩
    have hl' : l ∈ (H n).1 := by rw [← (h n).1]; exact hl
    have hl'' : l ∈ (H' n).1 := by rw [← ih.1]; exact hl'
    rw [(h n).2 l hl', (h' n).2 l hl'', ih.2 l hl']

theorem slideLaw.height_eq (h : slideLaw rate H) {l : Label} (hl : l ∈ (H 0).1) (n : ℕ) :
    ((H n).2 l).height = ((H 0).2 l).height := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h.place_succ hl n, slideBy_height, ih]

theorem slideLaw.direction_eq (h : slideLaw rate H) {l : Label} (hl : l ∈ (H 0).1) (n : ℕ) :
    ((H n).2 l).direction = ((H 0).2 l).direction := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h.place_succ hl n, slideBy_direction, ih]

/-- **Departure along a run**: the start departure times the product of `1 − rate`. -/
theorem slideLaw.departure_eq (h : slideLaw rate H) {l : Label} (hl : l ∈ (H 0).1)
    (hr : ∀ i, rate l i ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ((H n).2 l).departure = (∏ i ∈ Finset.range n, (1 - rate l i)) * ((H 0).2 l).departure := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h.place_succ hl n, slideBy_departure (hr n), ih, Finset.prod_range_succ]
    ring

end History

/-! ### Construction of a run -/

section Construction

variable {Label : Type*}

/-- ADDED candidate encoding, adopts nothing. A label's places along a run of the law from the
start place `P0 l`. -/
def runPlace (rate : Label → ℕ → ℝ) (P0 : Label → Place) (l : Label) : ℕ → Place
  | 0 => P0 l
  | n + 1 => slideBy (rate l n) (runPlace rate P0 l n)

theorem runPlace_isCell (rate : Label → ℕ → ℝ) (P0 : Label → Place) {l : Label}
    (hP : IsCell (P0 l)) (n : ℕ) : IsCell (runPlace rate P0 l n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact slideBy_isCell _ ih

/-- ADDED candidate encoding, adopts nothing. A fixed cell place (height 0, on the surface) given
to labels that are not present, only because `Cells` asks every label for a cell place at every
moment. No theorem reads it. -/
def restCell : Place := ⟨0, 0, 1, ⟨le_rfl, zero_le_one⟩, zero_le_one⟩

theorem restCell_isCell : IsCell restCell :=
  ⟨⟨by norm_num [coneRadius, restCell], by norm_num [restCell]⟩, by norm_num [restCell]⟩

open Classical in
theorem runSel_isCell (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) (l : Label) (n : ℕ) :
    IsCell (if l ∈ S then runPlace rate P0 l n else restCell) := by
  split_ifs with hl
  · exact runPlace_isCell rate P0 (hP0 l hl) n
  · exact restCell_isCell

open Classical in
/-- ADDED candidate encoding, adopts nothing. The run of the law from the start `(S, P0)`, as a
cell placement: present labels follow `runPlace`; labels not present sit at `restCell`. -/
def runCells (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) : Cells Label ℕ where
  place l n := if l ∈ S then runPlace rate P0 l n else restCell
  present _ := S
  outside l n := (runSel_isCell rate S P0 hP0 l n).1
  height_lt_one l n := (runSel_isCell rate S P0 hP0 l n).2

theorem runCells_place (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) {l : Label} (hl : l ∈ S) (n : ℕ) :
    (runCells rate S P0 hP0).place l n = runPlace rate P0 l n := by
  simp [runCells, hl]

theorem runCells_follows (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) : FollowsSlide (runCells rate S P0 hP0) rate := by
  intro n
  refine ⟨rfl, fun l hl => ?_⟩
  change (runCells rate S P0 hP0).place l (n + 1) =
    slideBy (rate l n) ((runCells rate S P0 hP0).place l n)
  rw [runCells_place rate S P0 hP0 hl, runCells_place rate S P0 hP0 hl]
  rfl

/-- **(i) Existence.** From any start whose present places are cells there is a cell placement
over `ℕ` that follows the slide law, with that start. No hypothesis on the rate. -/
theorem exists_run (rate : Label → ℕ → ℝ) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) :
    ∃ C : Cells Label ℕ, FollowsSlide C rate ∧ C.present 0 = S ∧ ∀ l ∈ S, C.place l 0 = P0 l := by
  exact ⟨runCells rate S P0 hP0, runCells_follows rate S P0 hP0, rfl,
    fun l hl => runCells_place rate S P0 hP0 hl 0⟩

end Construction

/-! ### On cell placements -/

/-- Every place of a cell placement is a cell (the two fields of `Cells`). -/
theorem place_isCell {Label M : Type*} (C : Cells Label M) (l : Label) (s : M) :
    IsCell (C.place l s) :=
  ⟨C.outside l s, C.height_lt_one l s⟩

namespace FollowsSlide

variable {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}

theorem present_eq (h : FollowsSlide C rate) (n : ℕ) : C.present n = C.present 0 :=
  slideLaw.present_eq h n

theorem place_succ (h : FollowsSlide C rate) {l : Label} {n : ℕ} (hl : l ∈ C.present n) :
    C.place l (n + 1) = slideBy (rate l n) (C.place l n) :=
  (h n).2 l hl

theorem mem_present (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    l ∈ C.present n := by
  rw [h.present_eq n]; exact hl

/-- **(i) Uniqueness on cells.** -/
theorem unique {C' : Cells Label ℕ} (h : FollowsSlide C rate) (h' : FollowsSlide C' rate)
    (h0 : C.present 0 = C'.present 0) (hp : ∀ l ∈ C.present 0, C.place l 0 = C'.place l 0)
    (n : ℕ) : C.present n = C'.present n ∧ ∀ l ∈ C.present n, C.place l n = C'.place l n :=
  slideLaw.unique h h' h0 hp n

/-- **(iii)** Height never changes. -/
theorem height_eq (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    (C.place l n).height = (C.place l 0).height :=
  slideLaw.height_eq h hl n

/-- **(iii)** Direction never changes. -/
theorem direction_eq (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    (C.place l n).direction = (C.place l 0).direction :=
  slideLaw.direction_eq h hl n

/-- **(ii)** Departure at `n` is the start departure times `∏_{i<n} (1 − rate l i)`. -/
theorem departure_eq (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (C.place l n).departure = (∏ i ∈ Finset.range n, (1 - rate l i)) * (C.place l 0).departure :=
  slideLaw.departure_eq h hl hr n

/-- **(ii) Never reached.** If every rate of the cell is in `[0, 1)` and it starts off the surface,
its departure is positive at every moment: no finite number of steps reaches the surface. -/
theorem departure_pos (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Ico (0 : ℝ) 1) (hd : 0 < (C.place l 0).departure) (n : ℕ) :
    0 < (C.place l n).departure := by
  rw [h.departure_eq hl (fun i => Ico_subset_Icc_self (hr i)) n]
  exact mul_pos (Finset.prod_pos fun i _ => by linarith [(hr i).2]) hd

/-- **(ii) Approached.** If every rate of the cell is at least some `ε > 0`, its departure tends to
zero. -/
theorem departure_tendsto_zero (h : FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (hεr : ∀ i, ε ≤ rate l i) :
    Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) := by
  have hε1 : ε ≤ 1 := (hεr 0).trans (hr 0).2
  have hb : ∀ n, (C.place l n).departure ≤ (1 - ε) ^ n * (C.place l 0).departure := by
    intro n
    rw [h.departure_eq hl hr n]
    apply mul_le_mul_of_nonneg_right _ (C.departure_nonneg l 0)
    calc ∏ i ∈ Finset.range n, (1 - rate l i) ≤ ∏ _i ∈ Finset.range n, (1 - ε) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [(hr i).2]) (fun i _ => by linarith [hεr i])
      _ = (1 - ε) ^ n := by rw [Finset.prod_const, Finset.card_range]
  have ht : Tendsto (fun n : ℕ => (1 - ε) ^ n * (C.place l 0).departure) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ε)
      (by linarith : 1 - ε < 1)).mul_const (C.place l 0).departure
    simpa using this
  exact squeeze_zero (fun n => C.departure_nonneg l n) hb ht

/-- **(ii) Never reached, but approached**, for one cell: if every rate of the cell lies in
`[ε, 1)` for some `ε > 0` and it starts off the surface, its departure is positive at every moment
and tends to zero. This is H1's words "asymptotic limit" read for one cell under this law; it is
not H1 adopted. -/
theorem departure_never_reached_but_approached (h : FollowsSlide C rate) {l : Label}
    (hl : l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε) (hr : ∀ i, ε ≤ rate l i ∧ rate l i < 1)
    (hd : 0 < (C.place l 0).departure) :
    (∀ n, 0 < (C.place l n).departure) ∧
      Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) :=
  ⟨h.departure_pos hl (fun i => ⟨hε.le.trans (hr i).1, (hr i).2⟩) hd,
    h.departure_tendsto_zero hl (fun i => ⟨hε.le.trans (hr i).1, (hr i).2.le⟩) hε
      (fun i => (hr i).1)⟩

end FollowsSlide

/-! ## 3. The three built drawings, as a parameter -/

/-- ADDED candidate encoding, adopts nothing. An index of the three built union-rule drawings, so
that a theorem can be stated once for all three: tent `shadowOf`, sector `Sec`, sweep `sweep`. It
selects no drawing. The hull is not a union rule and is not included. -/
inductive Drawing
  | tent
  | sector
  | sweep

namespace Drawing

/-- ADDED candidate encoding, adopts nothing. The per-place region of each built drawing. -/
def region : Drawing → Point → Set Point
  | tent => shadowOf
  | sector => Sec
  | sweep => ObeliskV1.Interior.sweep

theorem region_hW (D : Drawing) : ∀ p q, q ∈ D.region p → D.region q ⊆ cone ∪ D.region p := by
  cases D
  · exact shadowOf_hW
  · exact Sec_hW
  · exact sweep_hW

theorem region_cone (D : Drawing) : ∀ q ∈ cone, D.region q ⊆ cone := by
  cases D
  · exact shadowOf_cone
  · exact Sec_cone
  · exact sweep_cone'

theorem region_oneCell_ne_top (D : Drawing) {p : Point} (hp : p ∈ slab) :
    volume (cone ∪ D.region p) ≠ ⊤ := by
  cases D
  · exact shadowOf_oneCell_ne_top hp
  · exact Sec_oneCell_ne_top p
  · exact sweep_oneCell_ne_top hp

theorem self_mem (D : Drawing) {p : Point} (hp : p ∈ slab) : p ∈ D.region p := by
  cases D
  · exact mem_shadowOf_self p
  · exact mem_Sec_self hp
  · exact mem_sweep_self hp

/-- The slid cell lies in the old cell's region, for each drawing and every rate. -/
theorem slideBy_mem (D : Drawing) (r : ℝ) {P : Place} (hP : IsCell P) :
    toPoint (slideBy r P) ∈ D.region (toPoint P) := by
  unfold slideBy
  split_ifs with hr
  · cases D
    · exact mvSlide_mem_shadowOf
    · exact mvSlide_mem_Sec hP
    · exact mvSlide_mem_sweep
  · exact D.self_mem (toPoint_mem_slab P)

theorem lone_lt (D : Drawing) {p q : Point} (hp : p ∈ slab) (hpK : p ∉ cone)
    (hcov : q ∈ cone ∪ D.region p) (hsep : p ∉ D.region q) :
    volume (unionRule D.region {q}) < volume (unionRule D.region {p}) := by
  cases D
  · exact shadowOf_lone_lt hp hpK hcov hsep
  · exact Sec_lone_lt hp hpK hcov hsep
  · exact sweep_lone_lt hp hpK hcov hsep

/-- A finite set of slab points has a finite drawn volume, for each drawing. -/
theorem volume_ne_top (D : Drawing) {X : Set Point} (hX : X.Finite) (hXs : X ⊆ slab) :
    volume (unionRule D.region X) ≠ ⊤ :=
  volume_unionRule_ne_top_of_finite hX fun _ hp => D.region_oneCell_ne_top (hXs hp)

/-- One cell off the surface has a positive gap, for each drawing. -/
theorem unionGap_single_pos (D : Drawing) {P : Place} (hP : IsCell P) (hd : 0 < P.departure) :
    0 < unionGap D.region {toPoint P} := by
  have hpK : toPoint P ∉ cone := hP.not_mem_cone_iff.2 hd
  have hs := surfPt_mem_cone P
  have hlt := D.lone_lt (toPoint_mem_slab P) hpK (q := surfPt P) (Or.inl hs)
    (fun hm => hpK (D.region_cone _ hs hm))
  have e : unionRule D.region {surfPt P} = cone := by
    rw [unionRule_singleton]; exact Set.union_eq_left.2 (D.region_cone _ hs)
  rw [e, volume_cone] at hlt
  have hfin : volume (unionRule D.region {toPoint P}) ≠ ⊤ :=
    D.volume_ne_top (Set.finite_singleton _) (Set.singleton_subset_iff.2 (toPoint_mem_slab P))
  have := ENNReal.toReal_strict_mono hfin hlt
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  unfold unionGap
  linarith

/-- A finite set of slab points containing a cell off the surface has a positive gap, for each
drawing. -/
theorem unionGap_pos_of_mem (D : Drawing) {X : Set Point} (hX : X.Finite) (hXs : X ⊆ slab)
    {P : Place} (hP : IsCell P) (hd : 0 < P.departure) (hPX : toPoint P ∈ X) :
    0 < unionGap D.region X :=
  lt_of_lt_of_le (D.unionGap_single_pos hP hd)
    (unionGap_le_of_subset (D.volume_ne_top hX hXs)
      (unionRule_mono _ (Set.singleton_subset_iff.2 hPX)))

end Drawing

/-- Covering lemma for whole configurations: if each point of `Y` lies in the cone or in the region
of some point of `X`, the drawn region of `Y` lies in that of `X` (for regions hereditary relative
to the cone). -/
theorem unionRule_subset_of_covered {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone) {X Y : Set Point}
    (h : ∀ q ∈ Y, ∃ p ∈ X, q ∈ cone ∪ W p) : unionRule W Y ⊆ unionRule W X := by
  intro y hy
  rcases mem_unionRule.1 hy with hy | ⟨q, hq, hyq⟩
  · exact mem_unionRule.2 (Or.inl hy)
  · obtain ⟨p, hp, hqp⟩ := h q hq
    rcases hqp with hqc | hqp
    · exact mem_unionRule.2 (Or.inl (hc q hqc hyq))
    · rcases hW p q hqp hyq with hyc | hyp
      · exact mem_unionRule.2 (Or.inl hyc)
      · exact mem_unionRule.2 (Or.inr ⟨p, hp, hyp⟩)

/-- The places of a finite present set have a finite drawn volume, for each drawing. -/
theorem volume_placesAt_ne_top {Label M : Type*} (C : Cells Label M) (D : Drawing) (s : M)
    (hfin : (C.present s).Finite) : volume (unionRule D.region (C.placesAt s)) ≠ ⊤ :=
  D.volume_ne_top (C.placesAt_finite s hfin) fun p hp => C.slab_placesAt s p hp

/-! ## 4. No drawn volume rise, and L3 never negative, under each drawing -/

namespace FollowsSlide

variable {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}

/-- **(iv) One step, region inclusion.** Under each of the three drawings, the drawn region after
a step lies inside the drawn region before it, for any present set (finite or not) and any rate. -/
theorem unionRule_succ_subset (h : FollowsSlide C rate) (D : Drawing) (n : ℕ) :
    unionRule D.region (C.placesAt (n + 1)) ⊆ unionRule D.region (C.placesAt n) := by
  apply unionRule_subset_of_covered D.region_hW D.region_cone
  rintro _ ⟨l, hl, rfl⟩
  have hl' : l ∈ C.present n := by
    have e : C.present (n + 1) = C.present n := (h n).1
    rw [← e]; exact hl
  refine ⟨C.pt l n, ⟨l, hl', rfl⟩, Or.inr ?_⟩
  show toPoint (C.place l (n + 1)) ∈ D.region (toPoint (C.place l n))
  rw [h.place_succ hl']
  exact D.slideBy_mem _ (place_isCell C l n)

/-- **(iv) Along the run.** The drawn region is antitone in the moment. -/
theorem unionRule_antitone (h : FollowsSlide C rate) (D : Drawing) :
    Antitone fun n => unionRule D.region (C.placesAt n) :=
  antitone_nat_of_succ_le (h.unionRule_succ_subset D)

/-- **(iv)** The drawn volume never rises: for `m ≤ n`, the volume at `n` is at most that at `m`. -/
theorem volume_le (h : FollowsSlide C rate) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  measure_mono (h.unionRule_antitone D hmn)

/-- **(iv)** With a finite present set, the gap never rises. -/
theorem unionGap_le (h : FollowsSlide C rate) (D : Drawing) (hfin : (C.present 0).Finite)
    {m n : ℕ} (hmn : m ≤ n) :
    unionGap D.region (C.placesAt n) ≤ unionGap D.region (C.placesAt m) :=
  unionGap_le_of_subset (volume_placesAt_ne_top C D m (by rw [h.present_eq m]; exact hfin))
    (h.unionRule_antitone D hmn)

/-- **(iv) L3 is never negative** under this law, for every normalization, every drawing and every
pair of moments `m ≤ n` (L3 is the normalization of the earlier gap minus the later). -/
theorem L3_nonneg (h : FollowsSlide C rate) (D : Drawing) (hfin : (C.present 0).Finite)
    (N : Normalization) {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ N.toFun (unionGap D.region (C.placesAt m) - unionGap D.region (C.placesAt n)) := by
  have := h.unionGap_le D hfin hmn
  rw [← N.map_zero]
  exact N.strictMono.monotone (by linarith)

/-- **(iv) L3 in the State Law's own terms.** For any window whose records show this run's gaps at
its start and stop moments, any L3 value the State Law reads is non-negative. -/
theorem windowL3_nonneg {Ax : Type*} (h : FollowsSlide C rate) (D : Drawing)
    (hfin : (C.present 0).Finite) (N : Normalization) (Wd : WindowData ℕ Ax)
    (hs : Wd.gapStart = some (unionGap D.region (C.placesAt Wd.W.start)))
    (ht : Wd.gapStop = some (unionGap D.region (C.placesAt Wd.W.stop)))
    {y : ℝ} (hy : Wd.L3 N = some y) : 0 ≤ y := by
  obtain ⟨r, hr, rfl⟩ := (Wd.L3_eq_some_iff N y).1 hy
  unfold WindowData.rawChange at hr
  rw [hs, ht] at hr
  simp only [Option.some.injEq] at hr
  rw [← hr]
  exact h.L3_nonneg D hfin N Wd.W.lt.le

/-- **(v) H1 for the run, under each of the three drawings.** If the present set is finite and
some present cell starts off the surface with this cell's rates in `[0, 1)` (other cells' rates are
unconstrained), the gap is positive at every moment: `H1_SurfaceAsymptoticLimit` holds of the gap
history. This is H1 proved of this law's runs, not H1 adopted. Core's predicate says only "the gap
is never zero"; approach is a separate, per-cell result (`departure_tendsto_zero`). -/
theorem H1 (h : FollowsSlide C rate) (D : Drawing) (hfin : (C.present 0).Finite) {l : Label}
    (hl : l ∈ C.present 0) (hr : ∀ i, rate l i ∈ Ico (0 : ℝ) 1)
    (hd : 0 < (C.place l 0).departure) :
    H1_SurfaceAsymptoticLimit (fun n => unionGap D.region (C.placesAt n)) := by
  intro n
  exact D.unionGap_pos_of_mem (C.placesAt_finite n (by rw [h.present_eq n]; exact hfin))
    (fun p hp => C.slab_placesAt n p hp) (place_isCell C l n) (h.departure_pos hl hr hd n)
    ⟨l, h.mem_present hl n, rfl⟩

end FollowsSlide

end

end ObeliskV1.SlideLaw
