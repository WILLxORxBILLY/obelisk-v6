import ObeliskV6.Analysis.V1.PersuasionCoupling

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/OutsideComplexity.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Simple rules on the outside, order on the inside: which notions of complexity prove anything
(candidate, adopts nothing)

**Note, 2026-11-11 (agent-written; Alpha Trion, a subagent of the Claude Code session 62d1a55c;
TC-037, W-092; tracker #133).** The cylinder in this file (`cylinder`, and cells [the owner's words; kept in the source repository] through `PersuasionCoupling.standModel`, a `CylinderModel.ModelCells`) is the cylinder of
W-088, which Will replaced on 2026-11-11: [the owner's words; kept in the source repository] (W-092;
`theory/changes/TC-037-no-cylinder.md`). W-088 is superseded and the cylinder is no longer part of
the model. Where text below says the cells stand inside the cylinder, it records the status of
2026-11-10 and is kept as history. The cylinder bound (`ModelCells.inside_wall`) is an assumption
of the results that use it, not a rule of the model. The results stand as mathematics under that
assumption. This note changes no statement, definition, field, name, import or proof.

Follow-on to `records/runs/20261110-thread-into-lean/brief.md` (T4 [the owner's words; kept in the source repository]). Session
62d1a55c, 2026-11-10, no tracker issue (the brief says so). Outside the build root: build it with
`lake build ObeliskV1.OutsideComplexity`; axioms in `check/OutsideComplexityAxioms.lean`; results in
`records/runs/20261110-thread-into-lean/complexity-RESULTS.md`.

## What is Will's

His words, Gemini thread of 2026-11-08/09 (`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`,
line 337; ledger row `dec-20261108-09-gemini-thread-his-statements`), verbatim. The fragment the
brief names T4:

[the owner's words; kept in the source repository]

The whole sentence it comes from:

[the owner's words; kept in the source repository]

He offers it as a belief. It is not an approved claim, and nothing here makes it one.

## What is the agent's

Everything below the quotations. **The theory defines no measure of complexity.** Every measure
used here is the agent's choice, labelled a candidate, and every definition is an **ADDED
candidate encoding, adopts nothing**. Every theorem is a research consequence with proof status
only.

* **The outside.** Cells inside the cylinder (`PersuasionCoupling.standModel`, which is a
  `CylinderModel.ModelCells`), each holding a factspace version index. A *persuasion event*
  `(j, i)` is one moment at which `j` alone reaches `i` through the two-sided gate. The *simple
  rule* is one of two named combining rules (`adoptComb`: `i` takes `j`'s version, the
  `AdoptsPersuader` choice of `PersuasionCoupling`; `newerComb`: `i` takes the newer of its own
  and `j`'s). Every schedule of events is realized on cells inside the cylinder: the
  `PersuasionLaw` is the construction `schedP` (its type), and `schedule_realized` states the
  cylinder membership, the final held versions and the start. Only the adopt rule gets a named
  choice property (`schedP_adopts`); for the newer rule `take` is a free field of
  `PersuasionLaw`, so `schedP newerComb` is a law only in that trivial sense. Any run under
  `AdoptsPersuader` whose moment carries one event is exactly `applyEv adoptComb`
  (`single_event_moment`). Places never move under these runs (persuasion moves no place).
* **The inside.** A factspace record that only accumulates: additions are joined into one record
  (`accum`, a fold of `⊔` in any join-semilattice; for sets of facts, union). This is the agent's
  reading of his turn-7 question (`TRANSCRIPT.md` line 535, a question, not a statement: [the owner's words; kept in the source repository]) and of `StaleFactspace.cur_mono` (factspace only moves
  forward). Facts are an arbitrary type; what a fact is, is not said. **The inside's order holds
  by construction**: confluence, monotonicity, idempotence and no spread follow from the join
  laws alone, not from anything about the cone's inside.
* **What the contrast is really between.** The two encodings differ in whether an update reads
  other cells. Inside, an addition reads nothing; outside, a persuaded cell reads its persuader.
  `newer_chain_order_dependent` shows that a join-like rule (taking the newer version, a `max`)
  becomes order-dependent as soon as cells read each other. So what is proved separates reading
  each other from not reading, not the outside from the inside as such.
* **Candidate measures** (each the agent's): (a) order-dependence: does the same multiset of
  events, in different orders, give different outcomes; (b) the number of distinct outcomes of
  one fixed multiset of events over its orders; (b') the number of configurations reachable from
  one start over all schedules; (c) spread: at how many cells two outcomes differ when the starts
  differ at one cell; (d) order on the inside: monotone, confluent, idempotent, no spread;
  (e) diversity: the number of distinct versions held at once.

Activity, excitation and L2 activation play no part. No tent, drawing, drawn region or drawn
volume appears (W-085 to W-087). L3, V, the State Law and H1 are not touched.

## Results (sections in file order)

1. Events: `applyEv`, `applyAll`, `adoptComb`, `newerComb`; `applyEv_comm` (a sufficient
   condition only: two events commute when neither writes where the other reads or writes).
2. Realization: `schedSF`, `schedP`, `reaches_sched`, `schedP_adopts`, `schedule_realized`,
   `single_event_moment`.
3. (a) Order-dependence, outside: `two_cell_order_dependent` (adopt rule, two cells persuading
   each other); `chain_order_dependent` (adopt rule, three cells, no two-way pair: a relay);
   `newer_chain_order_dependent` (the newer rule, which never moves a cell's version backward,
   `applyAll_newer_ge`, is still order-dependent on three cells); `newer_pair_comm` (under the
   newer rule two cells alone are order-free: a relay is needed); realized as two gated
   persuasion runs inside the cylinder: `outside_order_dependent_realized`.
4. (d) Order, inside: `accum_perm` (any order of the same additions gives the same record),
   `le_accum`, `mem_le_accum`, `prefix_le_accum`, `accumVersions_mono` (the record only grows),
   `accum_idem` (re-adding changes nothing), `current_facts_mono` (tie to `StaleFactspace`),
   `inside_outcomes_eq` (one outcome over all orders).
5. (b) Outcomes of one multiset of events: `chain_spread`, `orderM_perm`, `orderM_outcome`,
   `outside_outcomes_ge` (a chain of `n` relay events has at least `n` distinct outcomes over its
   orders; a lower bound, the exact count is not computed), `inside_outcomes_encard` (exactly one
   inside); `T4_order_contrast`.
6. (c) Spread: `outside_spread`, `outside_spread_card` (in the ascending order of the chain, a
   difference at one cell becomes a difference at all `n + 1` cells; in other orders it need
   not); `inside_no_spread`, `inside_one_addition` (inside, a difference never spreads beyond
   itself); `T4_spread_contrast`. The units differ: differing cells outside, differing facts
   (`symmDiff`) inside.
7. (b') Reachable configurations: `star_reachable_encard` (outside, at least `2 ^ n` from one
   start on `n + 1` cells) and `inside_reachable_encard` (inside, at least `2 ^ n` from the empty
   record with `n` facts): both lower bounds; **this measure gives no contrast** (two equal
   lower bounds).
8. (e) Diversity: `held_versions_never_grow`, `held_versions_encard_antitone`: under the adopt
   rule the set of versions held at once never grows: **by this outside measure the simple rule
   simplifies**. No inside diversity measure is defined, so there is no comparison.

## What is not shown

That any of these is the complexity he meant. Any chaos, exponential divergence, computational
irreducibility or undecidability (none is claimed or proved; the spread is bounded by the chain,
and every count is a lower bound only).
That the outside's rules are the right rules. Anything about motion, places, L3 or drawings.
-/

namespace ObeliskV1.OutsideComplexity

open ObeliskV1 ObeliskV1.Interior ObeliskV1.Factspace ObeliskV1.CandidateLawFacts
open ObeliskV1.PersuasionCoupling Set

noncomputable section

/-! ## 1. Persuasion events on held versions -/

section Events

variable {Label : Type*} [DecidableEq Label]

/-- ADDED candidate encoding, adopts nothing. One persuasion event `e = (j, i)`: the target `i`
takes `c (own) (persuader's)`; every other cell keeps its version. `c` is the combining rule. -/
def applyEv (c : ℕ → ℕ → ℕ) (e : Label × Label) (σ : Label → ℕ) : Label → ℕ :=
  Function.update σ e.2 (c (σ e.2) (σ e.1))

/-- ADDED candidate encoding, adopts nothing. A finite list of events applied in order. -/
def applyAll (c : ℕ → ℕ → ℕ) (es : List (Label × Label)) (σ : Label → ℕ) : Label → ℕ :=
  es.foldl (fun τ e => applyEv c e τ) σ

@[simp] theorem applyAll_nil (c : ℕ → ℕ → ℕ) (σ : Label → ℕ) : applyAll c [] σ = σ := rfl

@[simp] theorem applyAll_cons (c : ℕ → ℕ → ℕ) (e : Label × Label) (es : List (Label × Label))
    (σ : Label → ℕ) : applyAll c (e :: es) σ = applyAll c es (applyEv c e σ) := rfl

theorem applyAll_append (c : ℕ → ℕ → ℕ) (es fs : List (Label × Label)) (σ : Label → ℕ) :
    applyAll c (es ++ fs) σ = applyAll c fs (applyAll c es σ) := by
  simp [applyAll, List.foldl_append]

/-- Two events commute when the targets differ and neither event's source is the other's target.
A sufficient condition only: overlapping events may still commute (the converse is not shown). -/
theorem applyEv_comm (c : ℕ → ℕ → ℕ) {j i j' i' : Label} (hii : i ≠ i') (hji : j ≠ i')
    (hj'i : j' ≠ i) (σ : Label → ℕ) :
    applyEv c (j, i) (applyEv c (j', i') σ) = applyEv c (j', i') (applyEv c (j, i) σ) := by
  simp only [applyEv]
  rw [Function.update_of_ne hii, Function.update_of_ne hji, Function.update_of_ne hii.symm,
    Function.update_of_ne hj'i]
  exact Function.update_comm hii.symm _ _ _

end Events

/-- ADDED candidate encoding, adopts nothing. **The adopt rule**: the target takes the persuader's
version (the `AdoptsPersuader` choice of `PersuasionCoupling`). -/
def adoptComb (_own persuader : ℕ) : ℕ := persuader

/-- ADDED candidate encoding, adopts nothing. **The newer rule**: the target takes the newer of
its own version and the persuader's (a version never moves backward). -/
def newerComb (own persuader : ℕ) : ℕ := max own persuader

/-- ADDED candidate encoding, adopts nothing. A combining rule never produces a version newer
than both inputs. -/
def Capped (c : ℕ → ℕ → ℕ) : Prop := ∀ x y, c x y ≤ max x y

/-- ADDED candidate encoding, adopts nothing. A cell persuaded by itself (impossible in the gated
law) would not change. -/
def Idem (c : ℕ → ℕ → ℕ) : Prop := ∀ x, c x x = x

theorem adoptComb_capped : Capped adoptComb := fun _ _ => le_max_right _ _
theorem adoptComb_idem : Idem adoptComb := fun _ => rfl
theorem newerComb_capped : Capped newerComb := fun _ _ => le_rfl
theorem newerComb_idem : Idem newerComb := fun x => max_self x

section Bounds

variable {Label : Type*} [DecidableEq Label] {c : ℕ → ℕ → ℕ}

theorem applyEv_le (hc : Capped c) {K : ℕ} {σ : Label → ℕ} (h : ∀ l, σ l ≤ K)
    (e : Label × Label) (l : Label) : applyEv c e σ l ≤ K := by
  unfold applyEv
  rw [Function.update_apply]
  split_ifs
  · exact (hc _ _).trans (max_le (h _) (h _))
  · exact h l

theorem applyAll_le (hc : Capped c) {K : ℕ} :
    ∀ (es : List (Label × Label)) (σ : Label → ℕ), (∀ l, σ l ≤ K) → ∀ l, applyAll c es σ l ≤ K
  | [], _, h => h
  | e :: es, _, h => applyAll_le hc es _ (applyEv_le hc h e)

end Bounds

/-! ## 2. Every schedule of events is a gated persuasion run inside the cylinder -/

section Realize

variable {Label : Type*} [DecidableEq Label]

/-- ADDED (construction): every cell fully persuadable. -/
def onePi (_l : Label) (_n : ℕ) : ℝ := 1

/-- ADDED (construction): the reach of a schedule: at moment `n`, the `n`-th event's source
addresses its target with reach 1; nothing else. -/
def schedW (es : List (Label × Label)) (j i : Label) (n : ℕ) : ℝ :=
  if es[n]? = some (j, i) then 1 else 0

/-- ADDED (construction): the held versions after the first `n` events. -/
def schedRun (c : ℕ → ℕ → ℕ) (es : List (Label × Label)) (σ0 : Label → ℕ) (n : ℕ) :
    Label → ℕ :=
  applyAll c (es.take n) σ0

variable {c : ℕ → ℕ → ℕ} {es : List (Label × Label)} {σ0 : Label → ℕ} {n : ℕ}

theorem schedRun_succ_of_some {e : Label × Label} (h : es[n]? = some e) :
    schedRun c es σ0 (n + 1) = applyEv c e (schedRun c es σ0 n) := by
  unfold schedRun
  rw [List.take_add_one, applyAll_append, h]
  rfl

theorem schedRun_succ_of_none (h : es[n]? = none) :
    schedRun c es σ0 (n + 1) = schedRun c es σ0 n := by
  unfold schedRun
  rw [List.take_add_one, applyAll_append, h]
  rfl

theorem schedRun_of_length_le (h : es.length ≤ n) : schedRun c es σ0 n = applyAll c es σ0 := by
  unfold schedRun
  rw [List.take_of_length_le h]

/-- A schedule's reach counts at `n` exactly for the `n`-th event, when its two ends differ. -/
theorem reaches_sched {j i : Label} :
    Reaches productGate onePi (schedW es) j i n ↔ j ≠ i ∧ es[n]? = some (j, i) := by
  unfold Reaches strength schedW onePi productGate
  constructor
  · rintro ⟨hne, hpos⟩
    refine ⟨hne, ?_⟩
    by_contra h
    simp [h] at hpos
  · rintro ⟨hne, h⟩
    exact ⟨hne, by simp [h]⟩

/-- ADDED (construction): the version record of a schedule on cells inside the cylinder
(`standModel`); factspace stays at version `K`, which bounds every start version. -/
def schedSF (c : ℕ → ℕ → ℕ) (hc : Capped c) (hi : Idem c) (es : List (Label × Label))
    (σ0 : Label → ℕ) (K : ℕ) (h0 : ∀ l, σ0 l ≤ K) :
    StaleFactspace (standModel Label).toCells ℕ where
  version := id
  cur := fun _ => K
  cur_mono := fun _ _ _ => le_rfl
  held := fun l n => schedRun c es σ0 n l
  held_le_cur := fun l n => applyAll_le hc _ _ h0 l
  persuaded := fun l n => ∃ j, Reaches productGate onePi (schedW es) j l n
  law := fun l n hne => by
    change schedRun c es σ0 (n + 1) l ≠ schedRun c es σ0 n l at hne
    rcases h : es[n]? with _ | ⟨j, i⟩
    · exact absurd (by rw [schedRun_succ_of_none h]) hne
    · rw [schedRun_succ_of_some h] at hne
      unfold applyEv at hne
      rcases eq_or_ne l i with rfl | hli
      · rw [Function.update_self] at hne
        have hjl : j ≠ l := by
          rintro rfl
          exact hne (hi _)
        exact ⟨j, reaches_sched.2 ⟨hjl, h⟩⟩
      · rw [Function.update_of_ne hli] at hne
        exact absurd rfl hne

/-- ADDED (construction): the gated persuasion law of a schedule (product gate, every cell fully
persuadable, reach `schedW`); a persuaded cell takes what the combining rule gives. -/
def schedP (c : ℕ → ℕ → ℕ) (hc : Capped c) (hi : Idem c) (es : List (Label × Label))
    (σ0 : Label → ℕ) (K : ℕ) (h0 : ∀ l, σ0 l ≤ K) :
    PersuasionLaw (schedSF c hc hi es σ0 K h0) productGate where
  π := onePi
  π_mem := fun _ _ => ⟨zero_le_one, le_rfl⟩
  w := schedW es
  w_nonneg := fun j i n => by unfold schedW; split_ifs <;> norm_num
  take := fun n l => schedRun c es σ0 (n + 1) l
  persuaded_iff := fun _ _ => Iff.rfl
  step := fun _ _ _ => rfl

/-- Under the adopt rule, the schedule's law is an `AdoptsPersuader` law. -/
theorem schedP_adopts (es : List (Label × Label)) (σ0 : Label → ℕ) (K : ℕ)
    (h0 : ∀ l, σ0 l ≤ K) :
    (schedP adoptComb adoptComb_capped adoptComb_idem es σ0 K h0).AdoptsPersuader := by
  intro l n hp
  obtain ⟨j, hj⟩ := hp
  refine ⟨j, hj, ?_⟩
  obtain ⟨-, h⟩ := reaches_sched.1 hj
  show schedRun adoptComb es σ0 (n + 1) l = schedRun adoptComb es σ0 n j
  rw [schedRun_succ_of_some h]
  simp [applyEv, adoptComb]

/-- **Realization.** For every schedule of single events, under any capped idempotent combining
rule: the cells stand inside the cylinder, the held versions after the schedule are `applyAll`,
and at the start they are `σ0`. That this is a gated persuasion law is carried by the type of the
construction `schedP`, not stated here. Only the adopt rule gets a named choice property
(`schedP_adopts`); under the newer rule the `take` field of `PersuasionLaw` is free, so
`schedP newerComb` is a law only in that trivial sense. -/
theorem schedule_realized (c : ℕ → ℕ → ℕ) (hc : Capped c) (hi : Idem c)
    (es : List (Label × Label)) (σ0 : Label → ℕ) (K : ℕ) (h0 : ∀ l, σ0 l ≤ K) :
    (∀ l n, toPoint ((standModel Label).place l n) ∈ cylinder) ∧
    (∀ m, es.length ≤ m → ∀ l, (schedSF c hc hi es σ0 K h0).held l m = applyAll c es σ0 l) ∧
    (∀ l, (schedSF c hc hi es σ0 K h0).held l 0 = σ0 l) :=
  ⟨fun l n => (standModel Label).toPoint_mem_cylinder l n,
    fun _ hm l => congrFun (schedRun_of_length_le hm) l, fun _ => rfl⟩

end Realize

/-- **A moment carrying one event is `applyEv adoptComb`.** In any gated persuasion law with the
adopt choice, if at moment `n` the only persuasion is `j → i`, the held versions at `n + 1` are
those at `n` with `i` set to `j`'s version. So the event calculus of this file is the
`PersuasionCoupling` law, moment by moment. -/
theorem single_event_moment {Label V : Type*} [DecidableEq Label] {C : Cells Label ℕ}
    {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ} (P : PersuasionLaw S g) (hA : P.AdoptsPersuader)
    {j i : Label} {n : ℕ} (hji : Reaches g P.π P.w j i n)
    (honly : ∀ j' l', Reaches g P.π P.w j' l' n → j' = j ∧ l' = i) :
    (fun l => S.held l (n + 1)) = applyEv adoptComb (j, i) (fun l => S.held l n) := by
  funext l
  unfold applyEv adoptComb
  rcases eq_or_ne l i with rfl | hli
  · rw [Function.update_self]
    exact P.adopt_unique hA hji (fun j' h => (honly j' l h).1)
  · rw [Function.update_of_ne hli]
    apply S.held_succ_of_not_persuaded
    rw [P.persuaded_iff]
    rintro ⟨j', h⟩
    exact hli (honly j' l h).2

/-! ## 3. (a) Order-dependence on the outside -/

/-- ADDED (witness): cell `a` on version 1, `b` and `c` on version 0. -/
def triStart (l : Tri) : ℕ := if l = .a then 1 else 0

theorem triStart_le (l : Tri) : triStart l ≤ 1 := by unfold triStart; split_ifs <;> omega

/-- **Two cells persuading each other, adopt rule**: the same two events in the two orders leave
cell `a` on version 1 in one order and on version 0 in the other. (Only cell `a` is stated; by
evaluation `b` ends equal to `a` in each order, which is not part of the statement.) -/
theorem two_cell_order_dependent :
    [(Tri.a, Tri.b), (Tri.b, Tri.a)].Perm [(Tri.b, Tri.a), (Tri.a, Tri.b)] ∧
      applyAll adoptComb [(Tri.a, Tri.b), (Tri.b, Tri.a)] triStart Tri.a = 1 ∧
      applyAll adoptComb [(Tri.b, Tri.a), (Tri.a, Tri.b)] triStart Tri.a = 0 :=
  ⟨List.Perm.swap _ _ _, by decide, by decide⟩

/-- **A relay, adopt rule**: `a → b` and `b → c`, no two-way pair. In the order `a → b, b → c`
the version of `a` reaches `c`; in the other order it does not. -/
theorem chain_order_dependent :
    [(Tri.a, Tri.b), (Tri.b, Tri.c)].Perm [(Tri.b, Tri.c), (Tri.a, Tri.b)] ∧
      applyAll adoptComb [(Tri.a, Tri.b), (Tri.b, Tri.c)] triStart Tri.c = 1 ∧
      applyAll adoptComb [(Tri.b, Tri.c), (Tri.a, Tri.b)] triStart Tri.c = 0 :=
  ⟨List.Perm.swap _ _ _, by decide, by decide⟩

/-- Under the newer rule no cell's version ever moves backward. -/
theorem applyEv_newer_ge {Label : Type*} [DecidableEq Label] (e : Label × Label)
    (σ : Label → ℕ) (l : Label) : σ l ≤ applyEv newerComb e σ l := by
  unfold applyEv newerComb
  rw [Function.update_apply]
  split_ifs with h
  · subst h; exact le_max_left _ _
  · exact le_rfl

theorem applyAll_newer_ge {Label : Type*} [DecidableEq Label] :
    ∀ (es : List (Label × Label)) (σ : Label → ℕ) (l : Label), σ l ≤ applyAll newerComb es σ l
  | [], _, _ => le_rfl
  | e :: es, σ, l => (applyEv_newer_ge e σ l).trans (applyAll_newer_ge es _ l)

/-- **The newer rule is still order-dependent**, on the same relay: monotone per cell is not
order. The newer rule is a join (`max`) on each cell, like the inside's accumulation; what makes
it order-dependent is that cells read each other. So the order contrast of this file separates
reading each other from not reading, not the outside from the inside as such. -/
theorem newer_chain_order_dependent :
    [(Tri.a, Tri.b), (Tri.b, Tri.c)].Perm [(Tri.b, Tri.c), (Tri.a, Tri.b)] ∧
      applyAll newerComb [(Tri.a, Tri.b), (Tri.b, Tri.c)] triStart Tri.c = 1 ∧
      applyAll newerComb [(Tri.b, Tri.c), (Tri.a, Tri.b)] triStart Tri.c = 0 :=
  ⟨List.Perm.swap _ _ _, by decide, by decide⟩

/-- Under the newer rule, two cells persuading each other end the same in either order (both on
the newer version): with two cells alone the newer rule is order-free; the relay above is what
makes order matter. -/
theorem newer_pair_comm {Label : Type*} [DecidableEq Label] {i j : Label} (hij : i ≠ j)
    (σ : Label → ℕ) :
    applyAll newerComb [(i, j), (j, i)] σ = applyAll newerComb [(j, i), (i, j)] σ := by
  funext l
  simp only [applyAll_cons, applyAll_nil, applyEv, newerComb, Function.update_apply]
  by_cases hl : l = i
  · subst hl
    simp [hij]
    omega
  · by_cases hl' : l = j
    · subst hl'
      simp [hij.symm]
      omega
    · simp [hl, hl']

/-- **Order-dependence, realized.** Two gated persuasion runs (adopt choice) on the same three
cells inside the cylinder, everyone fully persuadable, the same two persuasion events in the two
orders (the reach schedules are permutations of each other), end with `c` on different versions. -/
theorem outside_order_dependent_realized :
    let es : List (Tri × Tri) := [(.a, .b), (.b, .c)]
    let es' : List (Tri × Tri) := [(.b, .c), (.a, .b)]
    es.Perm es' ∧
      (schedP adoptComb adoptComb_capped adoptComb_idem es triStart 1 triStart_le).AdoptsPersuader ∧
      (schedP adoptComb adoptComb_capped adoptComb_idem es' triStart 1 triStart_le).AdoptsPersuader ∧
      (∀ l n, toPoint ((standModel Tri).place l n) ∈ cylinder) ∧
      (schedSF adoptComb adoptComb_capped adoptComb_idem es triStart 1 triStart_le).held .c 2 ≠
        (schedSF adoptComb adoptComb_capped adoptComb_idem es' triStart 1 triStart_le).held .c 2 := by
  intro es es'
  refine ⟨List.Perm.swap _ _ _, schedP_adopts _ _ _ _, schedP_adopts _ _ _ _,
    fun l n => (standModel Tri).toPoint_mem_cylinder l n, ?_⟩
  show schedRun adoptComb es triStart 2 Tri.c ≠ schedRun adoptComb es' triStart 2 Tri.c
  decide

/-! ## 4. (d) Order on the inside: a record that only accumulates -/

section Inside

variable {α : Type*} [SemilatticeSup α]

/-- ADDED candidate encoding, adopts nothing. The inside record after a list of additions, each
joined in (for sets of facts: union). Every order property of the inside below follows from this
choice (the join laws), not from anything about the cone's inside. -/
def accum (s : α) (L : List α) : α := L.foldl (· ⊔ ·) s

@[simp] theorem accum_nil (s : α) : accum s [] = s := rfl

@[simp] theorem accum_cons (s a : α) (L : List α) : accum s (a :: L) = accum (s ⊔ a) L := rfl

theorem accum_append (s : α) (L M : List α) : accum s (L ++ M) = accum (accum s L) M := by
  simp [accum, List.foldl_append]

/-- **Confluence: any order of the same additions gives the same record.** -/
theorem accum_perm {L L' : List α} (h : L.Perm L') (s : α) : accum s L = accum s L' :=
  List.Perm.foldl_eq (rcomm := ⟨fun a b c => sup_right_comm a b c⟩) h s

theorem le_accum : ∀ (s : α) (L : List α), s ≤ accum s L
  | _, [] => le_rfl
  | s, a :: L => le_sup_left.trans (le_accum (s ⊔ a) L)

theorem mem_le_accum : ∀ {a : α} (s : α) {L : List α}, a ∈ L → a ≤ accum s L
  | _, _, [], h => absurd h List.not_mem_nil
  | a, s, b :: L, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_sup_right.trans (le_accum _ L)
    · exact mem_le_accum (s ⊔ b) h

/-- Every intermediate record lies below the final one. -/
theorem prefix_le_accum (s : α) (L : List α) (k : ℕ) : accum s (L.take k) ≤ accum s L := by
  conv_rhs => rw [← List.take_append_drop k L]
  rw [accum_append]
  exact le_accum _ _

/-- The record built up addition by addition only grows. -/
theorem accumVersions_mono (s : α) (L : List α) : Monotone (fun n => accum s (L.take n)) := by
  intro m n hmn
  show accum s (L.take m) ≤ accum s (L.take n)
  have : L.take m = (L.take n).take m := by
    rw [List.take_take, min_eq_left hmn]
  rw [this]
  exact prefix_le_accum _ _ _

theorem accum_of_le : ∀ (t : α) (M : List α), (∀ a ∈ M, a ≤ t) → accum t M = t
  | _, [], _ => rfl
  | t, a :: M, h => by
    rw [accum_cons, sup_eq_left.2 (h a (List.mem_cons_self ..))]
    exact accum_of_le t M (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Idempotent: adding the same additions again changes nothing.** -/
theorem accum_idem (s : α) (L : List α) : accum (accum s L) L = accum s L :=
  accum_of_le _ L (fun _ ha => mem_le_accum s ha)

/-- ADDED candidate encoding, adopts nothing. The outcomes of one list of additions over all its
orders. -/
def insideOutcomes (s : α) (L : List α) : Set α := {t | ∃ L', L'.Perm L ∧ accum s L' = t}

/-- **One outcome over all orders.** -/
theorem inside_outcomes_eq (s : α) (L : List α) : insideOutcomes s L = {accum s L} := by
  ext t
  constructor
  · rintro ⟨L', hp, rfl⟩
    exact (accum_perm hp s)
  · rintro rfl
    exact ⟨L, List.Perm.refl L, rfl⟩

theorem inside_outcomes_encard (s : α) (L : List α) : (insideOutcomes s L).encard = 1 := by
  rw [inside_outcomes_eq, Set.encard_singleton]

end Inside

/-- **Tie to stale factspace.** If the versions of factspace are records that only accumulate
(monotone contents), the current record never loses a fact, because the current version index only
moves forward (`cur_mono`). -/
theorem current_facts_mono {Label F : Type*} {C : Cells Label ℕ} (S : StaleFactspace C (Set F))
    (hv : Monotone S.version) : Monotone (fun n => S.version (S.cur n)) :=
  hv.comp S.cur_mono

/-! ## 5. (b) How many outcomes one multiset of events has -/

/-- ADDED (witness): the relay event from cell `k` to cell `k + 1`. -/
def ev (k : ℕ) : ℕ × ℕ := (k, k + 1)

/-- ADDED (witness): the chain `0 → 1, 1 → 2, …, (n−1) → n`, in that order. -/
def chainAsc (n : ℕ) : List (ℕ × ℕ) := (List.range n).map ev

/-- In ascending order, the chain carries cell 0's version to every cell up to `n`. -/
theorem chain_spread (σ : ℕ → ℕ) (n k : ℕ) :
    applyAll adoptComb (chainAsc n) σ k = if k ≤ n then σ 0 else σ k := by
  induction n generalizing k with
  | zero =>
    show σ k = if k ≤ 0 then σ 0 else σ k
    split_ifs with h
    · rw [Nat.le_zero.1 h]
    · rfl
  | succ n ih =>
    rw [show chainAsc (n + 1) = chainAsc n ++ [ev n] by simp [chainAsc, List.range_succ],
      applyAll_append, applyAll_cons, applyAll_nil]
    simp only [applyEv, ev, adoptComb, Function.update_apply, ih]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- ADDED (witness): cell 0 on version 1, every other cell on version 0. -/
def unitStart (k : ℕ) : ℕ := if k = 0 then 1 else 0

/-- ADDED (witness): the same chain events, those from `m` on first (ascending), then `0 → 1, …,
(m−1) → m`. -/
def orderM (n m : ℕ) : List (ℕ × ℕ) := (List.range' m (n - m)).map ev ++ chainAsc m

theorem orderM_perm {n m : ℕ} (hm : m ≤ n) : (orderM n m).Perm (chainAsc n) := by
  unfold orderM chainAsc
  have h := @List.range'_append 0 m (n - m) 1
  simp only [zero_add, one_mul, Nat.add_sub_cancel' hm] at h
  simp only [List.range_eq_range']
  rw [← h, List.map_append]
  exact List.perm_append_comm

/-- Events that copy a zero onto a zero change nothing. -/
theorem applyAll_zeros (τ : ℕ → ℕ) (m : ℕ) (hτ : ∀ k, m ≤ k → τ k = 0) :
    ∀ L : List ℕ, (∀ k ∈ L, m ≤ k) → applyAll adoptComb (L.map ev) τ = τ
  | [], _ => rfl
  | k :: L, hL => by
    have hk : m ≤ k := hL k (List.mem_cons_self ..)
    have hstep : applyEv adoptComb (ev k) τ = τ := by
      simp only [applyEv, ev, adoptComb]
      rw [show τ k = τ (k + 1) by rw [hτ k hk, hτ (k + 1) (by omega)]]
      exact Function.update_eq_self _ _
    rw [List.map_cons, applyAll_cons, hstep]
    exact applyAll_zeros τ m hτ L (fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'))

/-- The order `orderM n m` (for `1 ≤ m`) ends with exactly cells `0, …, m` on version 1. -/
theorem orderM_outcome {n m : ℕ} (hm1 : 1 ≤ m) (k : ℕ) :
    applyAll adoptComb (orderM n m) unitStart k = if k ≤ m then 1 else 0 := by
  unfold orderM
  rw [applyAll_append,
    applyAll_zeros unitStart m (fun k hk => by
      have : k ≠ 0 := by omega
      simp [unitStart, this]) _
      (fun k hk => (List.mem_range'_1.1 hk).1),
    chain_spread]
  simp only [unitStart]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- ADDED candidate encoding, adopts nothing. **Candidate measure (b)**: the outcomes of the chain
events over all their orders, from `unitStart`, under the adopt rule. -/
def outsideOutcomes (n : ℕ) : Set (ℕ → ℕ) :=
  {τ | ∃ es, es.Perm (chainAsc n) ∧ applyAll adoptComb es unitStart = τ}

/-- **The same `n` relay events have at least `n` distinct outcomes over their orders.** -/
theorem outside_outcomes_ge (n : ℕ) : (n : ℕ∞) ≤ (outsideOutcomes n).encard := by
  let f : ℕ → (ℕ → ℕ) := fun m k => if k ≤ m then 1 else 0
  have hinj : Set.InjOn f (Set.Icc 1 n) := by
    intro m _ m' _ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := congrFun h m'
      simp only [f, le_refl, ↓reduceIte] at this
      split_ifs at this; omega
    · have := congrFun h m
      simp only [f, le_refl, ↓reduceIte] at this
      split_ifs at this; omega
  have hsub : f '' Set.Icc 1 n ⊆ outsideOutcomes n := by
    rintro _ ⟨m, ⟨h1, h2⟩, rfl⟩
    exact ⟨orderM n m, orderM_perm h2, funext (orderM_outcome h1)⟩
  calc (n : ℕ∞) = (Set.Icc 1 n).encard := by
        rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
        simp
    _ = (f '' Set.Icc 1 n).encard := hinj.encard_image.symm
    _ ≤ (outsideOutcomes n).encard := Set.encard_le_encard hsub

/-- **The order contrast (candidate measures (a) and (b)).** Inside, every list of additions has
exactly one outcome over all its orders; this holds by construction, since the inside is encoded
as a join. Outside, under the adopt rule, the `n` relay events of a chain have at least `n`
distinct outcomes over their orders (a lower bound; the exact count is not computed). -/
theorem T4_order_contrast :
    (∀ {α : Type} [SemilatticeSup α] (s : α) (L : List α), (insideOutcomes s L).encard = 1) ∧
      (∀ n : ℕ, (n : ℕ∞) ≤ (outsideOutcomes n).encard) :=
  ⟨fun s L => inside_outcomes_encard s L, outside_outcomes_ge⟩

/-! ## 6. (c) Spread of a one-cell difference -/

/-- **Outside: a difference at one cell becomes a difference at every cell of the chain**, in the
ascending order `chainAsc` (in other orders, e.g. those of `orderM`, it need not). -/
theorem outside_spread (σ σ' : ℕ → ℕ) (h0 : σ 0 ≠ σ' 0) (n : ℕ) :
    ∀ k ≤ n, applyAll adoptComb (chainAsc n) σ k ≠ applyAll adoptComb (chainAsc n) σ' k := by
  intro k hk
  rw [chain_spread, chain_spread]
  simp only [hk, ↓reduceIte]
  exact h0

/-- The count: the outcomes differ at all `n + 1` cells `0, …, n`, and agree beyond, when the
starts differ only at cell 0. -/
theorem outside_spread_card (σ σ' : ℕ → ℕ) (h0 : σ 0 ≠ σ' 0) (hrest : ∀ k, k ≠ 0 → σ k = σ' k)
    (n : ℕ) :
    ((Finset.range (n + 1)).filter
        (fun k => applyAll adoptComb (chainAsc n) σ k ≠ applyAll adoptComb (chainAsc n) σ' k)).card
        = n + 1 ∧
      (∀ k, n < k → applyAll adoptComb (chainAsc n) σ k = applyAll adoptComb (chainAsc n) σ' k) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Finset.filter_true_of_mem (fun k hk => outside_spread σ σ' h0 n k
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))), Finset.card_range]
  · have hk' : ¬ k ≤ n := by omega
    rw [chain_spread, chain_spread]
    simp only [hk', ↓reduceIte]
    exact hrest k (by omega)

section InsideSets

variable {F : Type*}

theorem accum_set_eq : ∀ (s : Set F) (L : List (Set F)), accum s L = s ∪ ⋃ a ∈ L, a
  | s, [] => by simp
  | s, a :: L => by
    rw [accum_cons, accum_set_eq]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
    constructor
    · rintro ((h | h) | ⟨b, hb, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨b, Or.inr hb, hx⟩
    · rintro (h | ⟨b, rfl | hb, hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨b, hb, hx⟩

/-- **Inside: a difference never spreads.** Two records that start differently and receive the
same additions differ at most where they started differently. -/
theorem inside_no_spread (s s' : Set F) (L : List (Set F)) :
    symmDiff (accum s L) (accum s' L) ⊆ symmDiff s s' := by
  intro x hx
  rw [accum_set_eq, accum_set_eq, Set.mem_symmDiff] at hx
  rw [Set.mem_symmDiff]
  simp only [Set.mem_union] at hx
  tauto

/-- Inside: one extra addition changes the record at most by what it adds. -/
theorem inside_one_addition (s x : Set F) (L : List (Set F)) :
    symmDiff (accum s (x :: L)) (accum s L) ⊆ x := by
  intro y hy
  rw [accum_cons, accum_set_eq, accum_set_eq, Set.mem_symmDiff] at hy
  simp only [Set.sup_eq_union, Set.mem_union] at hy
  tauto

end InsideSets

/-- **The spread contrast (candidate measure (c)).** Outside, under the adopt rule and in the
ascending order of the chain (`chainAsc`), starts that differ at one cell give outcomes that
differ at every one of the `n + 1` cells; in other orders the difference need not spread. Inside,
the same additions never carry a difference beyond where it began (by construction, from the join
laws). The units differ: differing cells outside, differing facts (`symmDiff`) inside, so this is
not one measure applied twice. -/
theorem T4_spread_contrast :
    (∀ (σ σ' : ℕ → ℕ), σ 0 ≠ σ' 0 → ∀ n, ∀ k ≤ n,
        applyAll adoptComb (chainAsc n) σ k ≠ applyAll adoptComb (chainAsc n) σ' k) ∧
      (∀ {F : Type} (s s' : Set F) (L : List (Set F)),
        symmDiff (accum s L) (accum s' L) ⊆ symmDiff s s') :=
  ⟨outside_spread, fun s s' L => inside_no_spread s s' L⟩

/-! ## 7. (b') Reachable configurations over all schedules: no contrast -/

section Star

variable {n : ℕ}

/-- ADDED (witness): the source `none` on version 1; the `n` cells `some k` on version 0. -/
def starStart (l : Option (Fin n)) : ℕ := if l = none then 1 else 0

/-- ADDED (witness): the source persuades each listed cell once. -/
def starSched (L : List (Fin n)) : List (Option (Fin n) × Option (Fin n)) :=
  L.map (fun k => (none, some k))

/-- ADDED (witness): the configuration with the source and the cells of `S` on version 1. -/
def starConf (S : Finset (Fin n)) (l : Option (Fin n)) : ℕ :=
  Option.elim l 1 (fun k => if k ∈ S then 1 else 0)

theorem starSched_apply :
    ∀ (L : List (Fin n)) (τ : Option (Fin n) → ℕ), τ none = 1 →
      applyAll adoptComb (starSched L) τ =
        fun l => Option.elim l 1 (fun k => if k ∈ L then 1 else τ (some k))
  | [], τ, hτ => by
    funext l
    rcases l with _ | k
    · exact hτ
    · simp [starSched]
  | k :: L, τ, hτ => by
    have h1 : applyEv adoptComb (none, some k) τ none = 1 := by
      simp only [applyEv, adoptComb]
      rw [Function.update_of_ne (Option.some_ne_none k).symm, hτ]
    rw [starSched, List.map_cons, applyAll_cons, ← starSched, starSched_apply L _ h1]
    funext l
    rcases l with _ | k'
    · rfl
    · simp only [Option.elim, applyEv, adoptComb, List.mem_cons, Function.update_apply,
        Option.some.injEq, hτ]
      by_cases h2 : k' = k
      · simp [h2]
      · by_cases h3 : k' ∈ L <;> simp [h2, h3]

theorem star_reaches (S : Finset (Fin n)) :
    applyAll adoptComb (starSched S.toList) starStart = starConf S := by
  rw [starSched_apply _ _ (by simp [starStart])]
  funext l
  rcases l with _ | k
  · rfl
  · simp [starConf, starStart, Finset.mem_toList]

theorem starConf_injective : Function.Injective (starConf (n := n)) := by
  intro S S' h
  ext k
  have := congrFun h (some k)
  simp only [starConf, Option.elim] at this
  by_cases hk : k ∈ S <;> by_cases hk' : k ∈ S' <;> simp_all

/-- **Outside, at least `2 ^ n` configurations reachable from one start on `n + 1` cells** (a
source and `n` cells it can address), under the adopt rule. A lower bound only. -/
theorem star_reachable_encard :
    ((2 ^ n : ℕ) : ℕ∞) ≤
      {τ | ∃ es, applyAll adoptComb es (starStart (n := n)) = τ}.encard := by
  have hsub : Set.range (starConf (n := n)) ⊆
      {τ | ∃ es, applyAll adoptComb es (starStart (n := n)) = τ} := by
    rintro _ ⟨S, rfl⟩
    exact ⟨starSched S.toList, star_reaches S⟩
  calc ((2 ^ n : ℕ) : ℕ∞) = (Set.univ : Set (Finset (Fin n))).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_finset, Fintype.card_fin]
    _ = (starConf '' Set.univ).encard := (starConf_injective.encard_image _).symm
    _ = (Set.range starConf).encard := by rw [Set.image_univ]
    _ ≤ _ := Set.encard_le_encard hsub

/-- **Inside, also at least `2 ^ n` records reachable from the empty record with `n` facts**,
adding one fact at a time. Both this and `star_reachable_encard` are lower bounds; comparing the
two equal lower bounds, counting reachable configurations gives no contrast between outside and
inside. -/
theorem inside_reachable_encard :
    ((2 ^ n : ℕ) : ℕ∞) ≤
      {t : Set (Fin n) | ∃ L : List (Fin n), accum ∅ (L.map (fun k => {k})) = t}.encard := by
  have hsub : Set.range (fun S : Finset (Fin n) => (S : Set (Fin n))) ⊆
      {t : Set (Fin n) | ∃ L : List (Fin n), accum ∅ (L.map (fun k => {k})) = t} := by
    rintro _ ⟨S, rfl⟩
    refine ⟨S.toList, ?_⟩
    rw [accum_set_eq]
    ext x
    simp [Finset.mem_toList]
  calc ((2 ^ n : ℕ) : ℕ∞) = (Set.univ : Set (Finset (Fin n))).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_finset, Fintype.card_fin]
    _ = ((fun S : Finset (Fin n) => (S : Set (Fin n))) '' Set.univ).encard :=
        (Finset.coe_injective.encard_image _).symm
    _ = (Set.range (fun S : Finset (Fin n) => (S : Set (Fin n)))).encard := by
        rw [Set.image_univ]
    _ ≤ _ := Set.encard_le_encard hsub

end Star

/-! ## 8. (e) Diversity of held versions: the simple rule simplifies -/

/-- **Under the adopt choice, the set of versions held at once never grows** (from
`PersuasionLaw.no_new_version`). -/
theorem held_versions_never_grow {Label V : Type*} {C : Cells Label ℕ} {S : StaleFactspace C V}
    {g : ℝ → ℝ → ℝ} (P : PersuasionLaw S g) (hA : P.AdoptsPersuader) {m n : ℕ} (hmn : m ≤ n) :
    Set.range (fun l => S.held l n) ⊆ Set.range (fun l => S.held l m) := by
  rintro _ ⟨l, rfl⟩
  obtain ⟨l0, e⟩ := P.no_new_version hA m n hmn l
  exact ⟨l0, e.symm⟩

/-- The number of distinct versions held at once is antitone in time under the adopt choice. -/
theorem held_versions_encard_antitone {Label V : Type*} {C : Cells Label ℕ}
    {S : StaleFactspace C V} {g : ℝ → ℝ → ℝ} (P : PersuasionLaw S g) (hA : P.AdoptsPersuader) :
    Antitone (fun n => (Set.range (fun l => S.held l n)).encard) :=
  fun _ _ hmn => Set.encard_le_encard (held_versions_never_grow P hA hmn)

end

end ObeliskV1.OutsideComplexity
