import ObeliskV6.Analysis.V1.SlideLaw
import ObeliskV6.Analysis.V1.CandidateLawFacts

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/GatedSlide.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The persuadability gate on the slide (work item 3)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. `gatedLaw` and `FollowsGated` gate
the inward slide of `SlideLaw`, which moves each cell's place between moments. So these results
describe cells that move, a basis W-090 withdrew. They stand as mathematics under that assumption,
not as theory; whether any of them can be re-read as a change in what fixed places carry is not
decided here (see `FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the drawing-quantified results only (`unionRule_succ_subset`, `volume_le`,
`unionGap_le`, `L3_nonneg`, `windowL3_nonneg`, `H1`). *Do not rest on it:* the gate and its runs
(`GateInputs`, `gateRate`, `gatedLaw`, `FollowsGated`, the departure and persuadability results,
`exists_gated_run`, `unpersuadable_not_invariant`, ...; 39 declarations).

`SlideLaw.Drawing.region` includes the sector case (`sector => Sec`, and `Sec` is built on
`Interior.Cdir`), so every result quantified over a `Drawing` includes an instance that rests on the
angle test; its tent and sweep instances do not.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

work item 3, session 62d1a55c, 2026-11-10, no tracker issue. Brief:
`records/runs/20261110-gated-slide/brief.md`. Outside the build root; built by
`lake build ObeliskV1.GatedSlide`; axioms in `check/GatedSlideAxioms.lean`.

**What is Will's** (quoted from the brief; Gemini thread, turns 8 and 9, ledger row
`dec-20261108-09-gemini-thread-his-statements`): [the owner's words; kept in the source repository]; [the owner's words; kept in the source repository].

**What is not his.** The close-then-open order of the persuadability step that
`CandidateLawFacts.piStep` encodes was written by the Gemini agent and forwarded by him (brief,
[the owner's words; kept in the source repository]); it is used here because the brief names it and it is faithful to the Python.

**What is the agent's**: the joined law, the choice that the slide's rate is persuadability times
uptake (`CandidateLawFacts.productGate`; the words [the owner's words; kept in the source repository] are the head's, in
`NEXT-SESSION-BRIEF.md` item 3, not Will's), uptake, fatigue and excitation as given inputs, the
update of persuadability for every label (present or not), and every theorem. Every definition is
an ADDED candidate encoding and adopts nothing.

**Order choice (agent's).** At each moment `n`, persuadability is updated first,
`π l (n+1) = piStep γ λ α (π₀ l) (F l n) (E l n) (π l n)` (the faithful close-then-open step,
done [the owner's words; kept in the source repository], in the words of the agent-written
`research/handoffs/cone-dynamics-20261109/DYNAMICS-SPECIFICATION.md`, line 60, not Will's), and
then the place slides at rate
`productGate (π l (n+1)) (u l n)`, the updated persuadability times the uptake at `n`. So a cell
with `π l n = 0` can still move between `n` and `n+1` if the step reopens its gate
(`unpersuadable_not_invariant`, `moves_after_unpersuadable`); what stops the move is
`π l (n+1) = 0` (`unpersuadable_no_move`).

**Cells are not coupled to each other in this law.** Excitation and uptake are given inputs per
cell and moment; no cell's persuadability or place enters another's. So [the owner's words; kept in the source repository] is not represented here.

**Results.** `FollowsGated.pi_mem`: persuadability stays in `[0, 1]` along every run (admissible
inputs, start in range). `FollowsGated.rate_mem`: the rate is in `[0, 1]`. `FollowsGated.toSlide`:
the joined law is an instance of `SlideLaw.slideLaw` with rate `gateRate`, so every item-2 result
transfers: `place_isCell`, `height_eq`, `direction_eq`, `departure_eq`, `departure_pos` (never
reached while uptake stays below 1), `departure_pos_of_rate_lt`, `unionRule_succ_subset`,
`volume_le`, `unionGap_le`, `L3_nonneg`, `windowL3_nonneg`, `H1` (each for all three built drawings). `unpersuadable_no_move`,
`no_uptake_no_move`, `pi_stays_zero`, `never_moves_of_closed`; and the failure of invariance:
`piNext_zero_pos_of_rest`, `piNext_zero_pos_of_excitation`, `moves_after_unpersuadable`,
`unpersuadable_not_invariant` (an explicit run). `exists_gated_run`, `FollowsGated.unique`.

**What is not shown.** Anything that couples cells; anything about which clock a moment is; what
uptake, fatigue or excitation are or where they come from; that the gap tends to zero.
-/

namespace ObeliskV1.GatedSlide

open MeasureTheory ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.SlideLaw
  ObeliskV1.CandidateLawFacts Set Filter Topology

noncomputable section

/-! ## 1. Inputs and the joined law -/

/-- ADDED candidate encoding, adopts nothing. The given inputs of the joined law: per cell and
moment, uptake `u`, fatigue `F` and excitation `E`; per cell, the resting gate `π₀`; and the
constants `γ` (fatigue closing), `α` (excitation opening), `lam` (relaxation toward `π₀`). None is
derived from anything in Obelisk; none is given a value. -/
structure GateInputs (Label : Type*) where
  u : Label → ℕ → ℝ
  F : Label → ℕ → ℝ
  E : Label → ℕ → ℝ
  π₀ : Label → ℝ
  γ : ℝ
  α : ℝ
  lam : ℝ

/-- ADDED candidate encoding, adopts nothing. The ranges of the inputs: `u ∈ [0,1]`, `F ≥ 0`,
`E ≥ 0`, `π₀ ∈ [0,1]`, `γ ≥ 0`, `α ≥ 0`, `lam ∈ [0,1]`. -/
structure GateInputs.Admissible {Label : Type*} (G : GateInputs Label) : Prop where
  u_mem : ∀ l n, G.u l n ∈ Icc (0 : ℝ) 1
  F_nonneg : ∀ l n, 0 ≤ G.F l n
  E_nonneg : ∀ l n, 0 ≤ G.E l n
  π₀_mem : ∀ l, G.π₀ l ∈ Icc (0 : ℝ) 1
  γ_nonneg : 0 ≤ G.γ
  α_nonneg : 0 ≤ G.α
  lam_mem : G.lam ∈ Icc (0 : ℝ) 1

/-- ADDED candidate encoding, adopts nothing. Persuadability's one-moment step for label `l` at
moment `n`: `CandidateLawFacts.piStep` (FAITHFUL close-then-open step) with this label's inputs. -/
def GateInputs.piNext {Label : Type*} (G : GateInputs Label) (l : Label) (n : ℕ) (p : ℝ) : ℝ :=
  piStep G.γ G.lam G.α (G.π₀ l) (G.F l n) (G.E l n) p

/-- ADDED candidate encoding, adopts nothing. The state of the joined law: presence, a place per
label, a persuadability per label. -/
abbrev GSt (Label : Type*) := Set Label × (Label → Place) × (Label → ℝ)

/-- ADDED candidate encoding, adopts nothing. The slide's rate on a persuadability history `π`:
the updated persuadability times the uptake, `productGate (π l (n+1)) (u l n)`. -/
def gateRate {Label : Type*} (G : GateInputs Label) (π : Label → ℕ → ℝ) (l : Label) (n : ℕ) : ℝ :=
  productGate (π l (n + 1)) (G.u l n)

/-- ADDED candidate encoding, adopts nothing. **The joined law**, an instance of `Dynamics` (nominally). At
every moment `n`: presence is unchanged; every label's persuadability takes one `piStep` (first,
before any cell moves); each present label's place slides at rate `productGate` of the updated
persuadability and the uptake at `n`. -/
def gatedLaw {Label : Type*} (G : GateInputs Label) : Dynamics ℕ (GSt Label) :=
  fun H => ∀ n, (H (n + 1)).1 = (H n).1 ∧
    (∀ l, (H (n + 1)).2.2 l = G.piNext l n ((H n).2.2 l)) ∧
    ∀ l ∈ (H n).1, (H (n + 1)).2.1 l =
      slideBy (productGate ((H (n + 1)).2.2 l) (G.u l n)) ((H n).2.1 l)

/-- ADDED candidate encoding, adopts nothing. The joined history of a cell placement and a
persuadability history. -/
def gatedHistory {Label : Type*} (C : Cells Label ℕ) (π : Label → ℕ → ℝ) (n : ℕ) : GSt Label :=
  (C.present n, fun l => C.place l n, fun l => π l n)

/-- ADDED candidate encoding, adopts nothing. A cell placement with a persuadability history
follows the joined law. -/
def FollowsGated {Label : Type*} (G : GateInputs Label) (C : Cells Label ℕ)
    (π : Label → ℕ → ℝ) : Prop :=
  gatedLaw G (gatedHistory C π)

/-! ## 2. Persuadability stays in range; the joined law is an instance of the slide law -/

namespace FollowsGated

variable {Label : Type*} {G : GateInputs Label} {C : Cells Label ℕ} {π : Label → ℕ → ℝ}

theorem pi_succ (h : FollowsGated G C π) (l : Label) (n : ℕ) : π l (n + 1) = G.piNext l n (π l n) :=
  (h n).2.1 l

/-- **The joined law is an instance of the slide law**, at rate `gateRate G π`. -/
theorem toSlide (h : FollowsGated G C π) : FollowsSlide C (gateRate G π) :=
  fun n => ⟨(h n).1, fun l hl => (h n).2.2 l hl⟩

/-- **Persuadability stays in `[0, 1]`** along every run with admissible inputs and a start in
range (induction with `piStep_mem_Icc'`). -/
theorem pi_mem (hG : G.Admissible) (h : FollowsGated G C π) (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1)
    (l : Label) (n : ℕ) : π l n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact h0 l
  | succ n ih =>
    rw [h.pi_succ l n]
    exact piStep_mem_Icc' hG.γ_nonneg (hG.F_nonneg l n) hG.α_nonneg (hG.E_nonneg l n)
      hG.lam_mem (hG.π₀_mem l) ih

/-- **The rate is in `[0, 1]`** along every such run. -/
theorem rate_mem (hG : G.Admissible) (h : FollowsGated G C π) (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1)
    (l : Label) (n : ℕ) : gateRate G π l n ∈ Icc (0 : ℝ) 1 :=
  productGate_mem_Icc (h.pi_mem hG h0 l (n + 1)) (hG.u_mem l n)

/-- With uptake below 1, the rate is below 1. -/
theorem rate_mem_Ico (hG : G.Admissible) (h : FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} {n : ℕ} (hu : G.u l n < 1) :
    gateRate G π l n ∈ Ico (0 : ℝ) 1 :=
  ⟨(h.rate_mem hG h0 l n).1,
    lt_of_le_of_lt (productGate_le_right (h.pi_mem hG h0 l (n + 1)).2 (hG.u_mem l n).1) hu⟩

/-! ### Every item-2 result, for the joined law -/

theorem present_eq (h : FollowsGated G C π) (n : ℕ) : C.present n = C.present 0 :=
  h.toSlide.present_eq n

theorem place_succ (h : FollowsGated G C π) {l : Label} {n : ℕ} (hl : l ∈ C.present n) :
    C.place l (n + 1) = slideBy (gateRate G π l n) (C.place l n) :=
  h.toSlide.place_succ hl

/-- Every place stays a cell (the `Cells` fields; the law keeps cells cells by
`SlideLaw.slideLaw.isCell`). -/
theorem place_isCell (_h : FollowsGated G C π) (l : Label) (n : ℕ) : IsCell (C.place l n) :=
  SlideLaw.place_isCell C l n

theorem height_eq (h : FollowsGated G C π) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    (C.place l n).height = (C.place l 0).height :=
  h.toSlide.height_eq hl n

theorem direction_eq (h : FollowsGated G C π) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    (C.place l n).direction = (C.place l 0).direction :=
  h.toSlide.direction_eq hl n

theorem departure_eq (hG : G.Admissible) (h : FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} (hl : l ∈ C.present 0) (n : ℕ) :
    (C.place l n).departure =
      (∏ i ∈ Finset.range n, (1 - gateRate G π l i)) * (C.place l 0).departure :=
  h.toSlide.departure_eq hl (h.rate_mem hG h0 l) n

/-- **Never reached.** A present cell off the surface whose uptake stays below 1 has positive
departure at every moment. -/
theorem departure_pos (hG : G.Admissible) (h : FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} (hl : l ∈ C.present 0)
    (hu : ∀ i, G.u l i < 1) (hd : 0 < (C.place l 0).departure) (n : ℕ) :
    0 < (C.place l n).departure :=
  h.toSlide.departure_pos hl (fun i => h.rate_mem_Ico hG h0 (hu i)) hd n

/-- **Never reached**, in the slide law's own terms: a present cell off the surface whose gated
rate stays below 1 has positive departure at every moment. -/
theorem departure_pos_of_rate_lt (hG : G.Admissible) (h : FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, gateRate G π l i < 1) (hd : 0 < (C.place l 0).departure) (n : ℕ) :
    0 < (C.place l n).departure :=
  h.toSlide.departure_pos hl (fun i => ⟨(h.rate_mem hG h0 l i).1, hr i⟩) hd n

/-- **Approached**, when the rate is bounded below by some `ε > 0`. -/
theorem departure_tendsto_zero (hG : G.Admissible) (h : FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} (hl : l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ i, ε ≤ gateRate G π l i) :
    Tendsto (fun n => (C.place l n).departure) atTop (𝓝 0) :=
  h.toSlide.departure_tendsto_zero hl (h.rate_mem hG h0 l) hε hεr

theorem unionRule_succ_subset (h : FollowsGated G C π) (D : Drawing) (n : ℕ) :
    unionRule D.region (C.placesAt (n + 1)) ⊆ unionRule D.region (C.placesAt n) :=
  h.toSlide.unionRule_succ_subset D n

theorem volume_le (h : FollowsGated G C π) (D : Drawing) {m n : ℕ} (hmn : m ≤ n) :
    volume (unionRule D.region (C.placesAt n)) ≤ volume (unionRule D.region (C.placesAt m)) :=
  h.toSlide.volume_le D hmn

theorem unionGap_le (h : FollowsGated G C π) (D : Drawing) (hfin : (C.present 0).Finite)
    {m n : ℕ} (hmn : m ≤ n) :
    unionGap D.region (C.placesAt n) ≤ unionGap D.region (C.placesAt m) :=
  h.toSlide.unionGap_le D hfin hmn

theorem L3_nonneg (h : FollowsGated G C π) (D : Drawing) (hfin : (C.present 0).Finite)
    (N : Normalization) {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ N.toFun (unionGap D.region (C.placesAt m) - unionGap D.region (C.placesAt n)) :=
  h.toSlide.L3_nonneg D hfin N hmn

theorem windowL3_nonneg {Ax : Type*} (h : FollowsGated G C π) (D : Drawing)
    (hfin : (C.present 0).Finite) (N : Normalization) (Wd : WindowData ℕ Ax)
    (hs : Wd.gapStart = some (unionGap D.region (C.placesAt Wd.W.start)))
    (ht : Wd.gapStop = some (unionGap D.region (C.placesAt Wd.W.stop)))
    {y : ℝ} (hy : Wd.L3 N = some y) : 0 ≤ y :=
  h.toSlide.windowL3_nonneg D hfin N Wd hs ht hy

/-- **H1 for the joined run**, under each of the three drawings: finite present set, one present
cell off the surface whose uptake stays below 1. -/
theorem H1 (hG : G.Admissible) (h : FollowsGated G C π) (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1)
    (D : Drawing) (hfin : (C.present 0).Finite) {l : Label} (hl : l ∈ C.present 0)
    (hu : ∀ i, G.u l i < 1) (hd : 0 < (C.place l 0).departure) :
    H1_SurfaceAsymptoticLimit (fun n => unionGap D.region (C.placesAt n)) :=
  h.toSlide.H1 D hfin hl (fun i => h.rate_mem_Ico hG h0 (hu i)) hd

/-! ## 3. The gate -/

/-- **An unpersuadable cell does not move**: if its updated persuadability is zero, its place at
`n + 1` is its place at `n`. -/
theorem unpersuadable_no_move (h : FollowsGated G C π) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hπ : π l (n + 1) = 0) : C.place l (n + 1) = C.place l n := by
  rw [h.place_succ hl]
  unfold gateRate
  rw [hπ, productGate_zero_left, slideBy_zero]

/-- **A cell with no uptake does not move**, whatever its persuadability. -/
theorem no_uptake_no_move (h : FollowsGated G C π) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) (hu : G.u l n = 0) : C.place l (n + 1) = C.place l n := by
  rw [h.place_succ hl]
  unfold gateRate
  rw [hu, productGate_zero_right, slideBy_zero]

end FollowsGated

/-- With resting gate zero and no excitation, the step keeps a closed gate closed (any fatigue,
any constants). -/
theorem piNext_closed {Label : Type*} (G : GateInputs Label) {l : Label} {n : ℕ}
    (hπ₀ : G.π₀ l = 0) (hE : G.E l n = 0) : G.piNext l n 0 = 0 := by
  simp [GateInputs.piNext, piStep, hπ₀, hE]

namespace FollowsGated

variable {Label : Type*} {G : GateInputs Label} {C : Cells Label ℕ} {π : Label → ℕ → ℝ}

/-- **Closed stays closed**: resting gate zero, start zero and no excitation at any moment keep
persuadability zero at every moment. -/
theorem pi_stays_zero (h : FollowsGated G C π) {l : Label} (hπ₀ : G.π₀ l = 0) (h0 : π l 0 = 0)
    (hE : ∀ n, G.E l n = 0) (n : ℕ) : π l n = 0 := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [h.pi_succ l n, ih, piNext_closed G hπ₀ (hE n)]

/-- **Such a cell never moves.** -/
theorem never_moves_of_closed (h : FollowsGated G C π) {l : Label} (hl : l ∈ C.present 0)
    (hπ₀ : G.π₀ l = 0) (h0 : π l 0 = 0) (hE : ∀ n, G.E l n = 0) (n : ℕ) :
    C.place l n = C.place l 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h.unpersuadable_no_move (by rw [h.present_eq n]; exact hl)
      (h.pi_stays_zero hπ₀ h0 hE (n + 1)), ih]

end FollowsGated

/-! ## 4. "Unpersuadable" is not invariant -/

/-- From a closed gate, the step reopens it when the resting gate is positive and relaxation is
on: `piNext l n 0 ≥ lam · π₀ l > 0`. -/
theorem piNext_zero_pos_of_rest {Label : Type*} {G : GateInputs Label} (hG : G.Admissible)
    {l : Label} {n : ℕ} (hlam : 0 < G.lam) (hπ₀ : 0 < G.π₀ l) : 0 < G.piNext l n 0 := by
  have he := one_sub_exp_neg_mem_Icc (mul_nonneg hG.α_nonneg (hG.E_nonneg l n))
  have h1 : G.lam * G.π₀ l ≤ 1 := by
    nlinarith [hG.lam_mem.2, (hG.π₀_mem l).2, hG.lam_mem.1, (hG.π₀_mem l).1]
  simp only [GateInputs.piNext, piStep, zero_mul, sub_zero, zero_add]
  have := mul_nonneg he.1 (sub_nonneg.2 h1)
  nlinarith [mul_pos hlam hπ₀]

/-- From a closed gate, the step reopens it when there is excitation (`α > 0`, `E > 0`), whatever
the resting gate. -/
theorem piNext_zero_pos_of_excitation {Label : Type*} {G : GateInputs Label} (hG : G.Admissible)
    {l : Label} {n : ℕ} (hα : 0 < G.α) (hE : 0 < G.E l n) : 0 < G.piNext l n 0 := by
  have h1 : G.lam * G.π₀ l ≤ 1 := by
    nlinarith [hG.lam_mem.2, (hG.π₀_mem l).2, hG.lam_mem.1, (hG.π₀_mem l).1]
  have h0 : 0 ≤ G.lam * G.π₀ l := mul_nonneg hG.lam_mem.1 (hG.π₀_mem l).1
  have hlt : Real.exp (-(G.α * G.E l n)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hα hE))
  have hpos := Real.exp_pos (-(G.α * G.E l n))
  simp only [GateInputs.piNext, piStep, zero_mul, sub_zero, zero_add]
  nlinarith [mul_nonneg hpos.le (sub_nonneg.2 h1)]

namespace FollowsGated

variable {Label : Type*} {G : GateInputs Label} {C : Cells Label ℕ} {π : Label → ℕ → ℝ}

/-- **A cell unpersuadable at `n` can move between `n` and `n + 1`.** If `π l n = 0` but the step
reopens the gate (`0 < π l (n+1)`), the uptake is positive and the cell is off the surface, its
departure strictly falls at that step. -/
theorem moves_after_unpersuadable (hG : G.Admissible) (h : FollowsGated G C π) {l : Label}
    {n : ℕ} (hl : l ∈ C.present n) (hπ : π l n = 0) (hopen : 0 < π l (n + 1))
    (hu : 0 < G.u l n) (hd : 0 < (C.place l n).departure) :
    (C.place l (n + 1)).departure < (C.place l n).departure := by
  have hπ1 : π l (n + 1) ∈ Icc (0 : ℝ) 1 := by
    rw [h.pi_succ l n, hπ]
    exact piStep_mem_Icc' hG.γ_nonneg (hG.F_nonneg l n) hG.α_nonneg (hG.E_nonneg l n)
      hG.lam_mem (hG.π₀_mem l) ⟨le_rfl, zero_le_one⟩
  have hr : gateRate G π l n ∈ Icc (0 : ℝ) 1 := productGate_mem_Icc hπ1 (hG.u_mem l n)
  have hrpos : 0 < gateRate G π l n := mul_pos hopen hu
  rw [h.place_succ hl, slideBy_departure hr]
  nlinarith

end FollowsGated

/-! ### Existence and uniqueness of joined runs -/

section Construction

variable {Label : Type*}

/-- ADDED candidate encoding, adopts nothing. Persuadability along a run from the start `π0`. -/
def piRun (G : GateInputs Label) (π0 : Label → ℝ) (l : Label) : ℕ → ℝ
  | 0 => π0 l
  | n + 1 => G.piNext l n (piRun G π0 l n)

/-- **Existence.** From any start whose present places are cells, and any start persuadability,
there is a joined run. -/
theorem exists_gated_run (G : GateInputs Label) (S : Set Label) (P0 : Label → Place)
    (hP0 : ∀ l ∈ S, IsCell (P0 l)) (π0 : Label → ℝ) :
    ∃ (C : Cells Label ℕ) (π : Label → ℕ → ℝ), FollowsGated G C π ∧ C.present 0 = S ∧
      (∀ l ∈ S, C.place l 0 = P0 l) ∧ ∀ l, π l 0 = π0 l := by
  refine ⟨runCells (gateRate G (piRun G π0)) S P0 hP0, piRun G π0, fun n => ?_, rfl,
    fun l hl => runCells_place _ S P0 hP0 hl 0, fun l => rfl⟩
  exact ⟨rfl, fun l => rfl, fun l hl => (runCells_follows _ S P0 hP0 n).2 l hl⟩

/-- **Uniqueness.** Two joined runs on the same inputs that agree at the start on presence, present
places and every persuadability agree on all three at every moment. -/
theorem FollowsGated.unique {G : GateInputs Label} {C C' : Cells Label ℕ}
    {π π' : Label → ℕ → ℝ} (h : FollowsGated G C π) (h' : FollowsGated G C' π')
    (h0 : C.present 0 = C'.present 0) (hp : ∀ l ∈ C.present 0, C.place l 0 = C'.place l 0)
    (hπ : ∀ l, π l 0 = π' l 0) (n : ℕ) :
    C.present n = C'.present n ∧ (∀ l, π l n = π' l n) ∧
      ∀ l ∈ C.present n, C.place l n = C'.place l n := by
  induction n with
  | zero => exact ⟨h0, hπ, hp⟩
  | succ n ih =>
    have hπs : ∀ l, π l (n + 1) = π' l (n + 1) := fun l => by
      rw [h.pi_succ l n, h'.pi_succ l n, ih.2.1 l]
    refine ⟨by rw [h.present_eq, h'.present_eq, h0], hπs, fun l hl => ?_⟩
    have hl' : l ∈ C.present n := by rw [h.present_eq] at hl ⊢; exact hl
    have hl'' : l ∈ C'.present n := by rw [← ih.1]; exact hl'
    rw [h.place_succ hl', h'.place_succ hl'', ih.2.2 l hl']
    unfold gateRate
    rw [hπs l]

end Construction

/-! ### An explicit case: unpersuadable at one moment, persuadable and moving at the next -/

/-- ADDED candidate encoding, adopts nothing. Witness inputs: one cell, uptake `1/2`, no fatigue,
no excitation, resting gate `1/2`, `γ = α = 0`, `lam = 1`. -/
def witnessInputs : GateInputs Unit where
  u _ _ := 1 / 2
  F _ _ := 0
  E _ _ := 0
  π₀ _ := 1 / 2
  γ := 0
  α := 0
  lam := 1

theorem witnessInputs_admissible : witnessInputs.Admissible where
  u_mem _ _ := ⟨by norm_num [witnessInputs], by norm_num [witnessInputs]⟩
  F_nonneg _ _ := le_rfl
  E_nonneg _ _ := le_rfl
  π₀_mem _ := ⟨by norm_num [witnessInputs], by norm_num [witnessInputs]⟩
  γ_nonneg := le_rfl
  α_nonneg := le_rfl
  lam_mem := ⟨zero_le_one, le_rfl⟩

/-- ADDED candidate encoding, adopts nothing. Witness start place: height 0, distance 2 from the
axis, departure 1. -/
def witnessPlace : Place := ⟨0, 0, 2, ⟨le_rfl, zero_le_one⟩, by norm_num⟩

theorem witnessPlace_isCell : IsCell witnessPlace :=
  ⟨⟨by norm_num [coneRadius, witnessPlace], by norm_num [witnessPlace]⟩, by
    norm_num [witnessPlace]⟩

theorem witnessPlace_departure : witnessPlace.departure = 1 := by
  norm_num [Place.departure, coneRadius, witnessPlace]

/-- **"Unpersuadable" is not invariant.** There is a joined run with admissible inputs in which a
present cell has persuadability `0` at moment `0`, positive persuadability at moment `1`, and
moves between them (its departure strictly falls, so its place changes). -/
theorem unpersuadable_not_invariant :
    ∃ (C : Cells Unit ℕ) (π : Unit → ℕ → ℝ), FollowsGated witnessInputs C π ∧
      () ∈ C.present 0 ∧ π () 0 = 0 ∧ 0 < π () 1 ∧
      (C.place () 1).departure < (C.place () 0).departure ∧ C.place () 1 ≠ C.place () 0 := by
  obtain ⟨C, π, h, hS, hP, hπ⟩ := exists_gated_run witnessInputs Set.univ (fun _ => witnessPlace)
    (fun _ _ => witnessPlace_isCell) (fun _ => 0)
  have hmem : () ∈ C.present 0 := by rw [hS]; trivial
  have h0 : π () 0 = 0 := hπ ()
  have h1 : 0 < π () 1 := by
    rw [h.pi_succ () 0, h0]
    exact piNext_zero_pos_of_rest witnessInputs_admissible (by norm_num [witnessInputs])
      (by norm_num [witnessInputs])
  have hd : 0 < (C.place () 0).departure := by
    rw [hP () (by rw [← hS]; exact hmem), witnessPlace_departure]; norm_num
  have hlt := h.moves_after_unpersuadable witnessInputs_admissible hmem h0 h1
    (by norm_num [witnessInputs]) hd
  exact ⟨C, π, h, hmem, h0, h1, hlt, fun e => by rw [e] at hlt; exact lt_irrefl _ hlt⟩

end

end ObeliskV1.GatedSlide
