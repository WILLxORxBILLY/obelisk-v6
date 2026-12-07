import ObeliskV6.Analysis.V1.ConeField

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/TwoPartState.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A two-part state at a fixed place, a field that falls off with separation, and back-action
# (candidate encoding)

Session 62d1a55c, 2026-11-11, **no tracker issue** (Will's rules for this line of work do not use
the tracker; the brief says so). Results: `records/runs/20261111-two-part-state/lean-RESULTS.md`.
Outside the build root: build it with `lake build ObeliskV1.TwoPartState`; axioms in
`check/TwoPartStateAxioms.lean`. Nothing here is adopted; nothing here is theory text.

## What is Will's

* Cells are fixed places (W-090: [the owner's words; kept in the source repository]); expression is what sits in the
  space and the cell is the unit of space (`dec-20261110-expression-sits-cell-is-unit`).
* His sentence (Gemini thread, turn 9, typed by him): [the owner's words; kept in the source repository]. A statement, not a ruling.
* The inclusion bar (`dec-20261110-inclusion-bar-hypothesis-testable`): a measurement or rule
  enters only if it is geometrically meaningful as a rule or has a testable hypothesis behind it.
  So every definition below says: ADDED candidate encoding, adopts nothing; the hypothesis it
  encodes (or [the owner's words; kept in the source repository]); and what would test it.
* The angle test from A is out (W-091, `dec-20261110-angle-test-from-a-out`). Nothing here uses
  `Interior.pair`, `fromA`, `pairKernel`, `pairGen`, `resultant` or any dual interior.
* No term is named "distance" (`dec-20261110-why-distance-arm-lengths-law-question`). The
  Euclidean length between two points of the ambient space is used as mathematics and called
  **separation** here.
* No landing or aperture condition (`dec-20261110-cast-landing-on-nothing-not-ruled`).

## What is the agent's (ADDED candidate encodings)

1. **One-part laws cannot carry his sentence.** A *one-part* description: the place's state is one
   object `e : E`, its excitation is a reading `exc e` of that object, and *updating* is any change
   of the object. Then every change of excitation is an update (`excitation_change_is_update`); a
   place excited without bound updates again and again, from any moment on
   (`one_part_excited_updates`); if the state is its excitation (the reading is injective), the
   place updates exactly when its excitation changes (`one_part_update_iff`) and two places with
   equal excitation histories update at the same moments
   (`one_part_same_excitation_same_updates`). The two usual law classes fall under it: the state a
   function of the present field alone (`memoryless_driven_updates`, `memoryless_no_priors`) and
   the state a function of state and field that registers the field
   (`registering_driven_updates`); a law whose state does not register the field leaves no trace
   of any excitation at all (`no_trace`). The honest content: his sentence needs "update" to be
   the change of a *part* of the state, not of the whole.
2. **A two-part state.** A fast part driven by the field at once and a lasting part changed only
   when a gate holds (`TwoPart`, `twoPartStep`). It is a response law of `ConeField` with state
   type `TwoPart` (`followsResponse_iff_law`). Witnesses: a place excited without bound whose
   lasting part never changes (`excited_without_updating`); the gate can open
   (`gate_can_open`); two places with equal excitation histories and different lasting changes
   (`same_excitation_different_updates`), which no description with the state equal to its
   excitation can reproduce (`witness_not_one_part`).
3. **A field from the innards that falls off with separation**, built with `ConeField.kernelGen`
   (`sep`, `Decays`, `sepKernel`, `invSq`, `falloffGen`). Superposition (`falloffGen_append`); a
   single positive fact reads strictly more at a place of smaller separation (`falls_off`,
   `falls_off_field`); two innards with the same weighted sum of points and the same total weight
   give different fields (`same_wsum_different_fields`); one reading place tells them apart
   (`outside_tells_apart`).
4. **Back-action makes look-alike innards part.** Two different innards with the same field at
   every place of a one-place lattice (`lookalike_on_lattice`, `lookalike_differ_elsewhere`). Under
   any update that ignores the state, look-alike innards give identical state histories
   (`oneWay_lookalike_same_history`, `oneWay_lookalike_instance`); under one labelled back-action
   update their histories differ at moment 2 (`backAction_parts_lookalikes`). Any two innards can be
   tuned to agree at a single place, so the look-alike is cheap; the general content is the one-way
   theorem (`oneWay_lookalike_same_history`). (Added 2026-11-13 after the review's recheck, finding
   S3, tracker #211; agent wording.)
-/

namespace ObeliskV1.TwoPartState

open ObeliskV1 ObeliskV1.Interior ObeliskV1.FixedPlaces ObeliskV1.ConeField ObeliskV1.Factspace Set

noncomputable section

/-! ## 1. One-part laws cannot carry [the owner's words; kept in the source repository]

Corrected by the lead after review (`records/runs/20261111-two-part-state/review.md`): the result
is about the definition of "update" (whole-state change against change of a lasting part), not
about classes of laws, and it is about **driven, changing** excitation: [the owner's words; kept in the source repository] is read as
excited without bound. A one-part place held constantly at a high level does not update, so for
constant excitation his sentence already holds in one part. -/

section OnePart

variable {E : Type*}

/-- ADDED candidate encoding, adopts nothing. **Updating, one-part reading**: the place's whole
state changes between moment `n` and moment `n + 1`. Hypothesis: none; a tool only (it fixes what
"update" means in the one-part class so that class can be tested against his sentence). Test: none
needed; it is a definition. -/
def Updates (s : ℕ → E) (n : ℕ) : Prop := s (n + 1) ≠ s n

/-- ADDED candidate encoding, adopts nothing. **Excited without bound**: from any moment on, the
excitation exceeds any level at some later moment ("highly excited", taken as strongly as
possible). Hypothesis: none; a tool only. Test: none needed; it is a definition. -/
def ExcitedWithoutBound (x : ℕ → ℝ) : Prop := ∀ M : ℝ, ∀ N : ℕ, ∃ n, N ≤ n ∧ M < x n

/-- **One part: a change of excitation is an update.** If excitation is a reading of the one
state, any moment at which the excitation changes is a moment at which the state changes. -/
theorem excitation_change_is_update (exc : E → ℝ) (s : ℕ → E) (n : ℕ)
    (h : exc (s (n + 1)) ≠ exc (s n)) : Updates s n := fun he => h (by rw [he])

/-- A state that does not update from moment `N` on stays at its value at `N`. -/
theorem never_updates_const (s : ℕ → E) (N : ℕ) (h : ∀ n, N ≤ n → ¬ Updates s n) :
    ∀ n, N ≤ n → s n = s N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h' := h n hn
    unfold Updates at h'
    push Not at h'
    rw [h', ih]

/-- **One part: a place excited without bound keeps updating.** If excitation is a reading of the
one state and the place is excited without bound, then from any moment on the state changes at
some later moment. So no place is highly excited without updating, in the one-part class. -/
theorem one_part_excited_updates (exc : E → ℝ) (s : ℕ → E)
    (h : ExcitedWithoutBound fun n => exc (s n)) : ∀ N, ∃ n, N ≤ n ∧ Updates s n := by
  intro N
  by_contra hno
  push Not at hno
  obtain ⟨n, hn, hlt⟩ := h (exc (s N)) N
  have hc := never_updates_const s N hno n hn
  simp only [hc] at hlt
  exact lt_irrefl _ hlt

/-- **The state is its excitation: update iff excitation changes.** If the reading is injective
(the state carries nothing beyond its excitation), the place updates exactly when its excitation
changes. -/
theorem one_part_update_iff (exc : E → ℝ) (hinj : Function.Injective exc) (s : ℕ → E) (n : ℕ) :
    Updates s n ↔ exc (s (n + 1)) ≠ exc (s n) :=
  ⟨fun h he => h (hinj he), excitation_change_is_update exc s n⟩

/-- **The state is its excitation: equal excitation histories, equal updates.** Two places whose
excitation histories agree update at exactly the same moments. -/
theorem one_part_same_excitation_same_updates (exc : E → ℝ) (hinj : Function.Injective exc)
    (s s' : ℕ → E) (h : ∀ n, exc (s n) = exc (s' n)) : ∀ n, Updates s n ↔ Updates s' n := by
  intro n
  rw [one_part_update_iff exc hinj, one_part_update_iff exc hinj, h, h]

/-- ADDED candidate encoding, adopts nothing. **The memoryless law class**: the state at the next
moment is a function `g` of the field value at the place now, and of nothing else. Hypothesis
(the one-part hypothesis, memoryless form): a place's state is set by the present field alone.
Test: two places reading the same field value now and differing next moment refute it. -/
def FollowsMemoryless (g : ℝ → E) (v : ℕ → ℝ) (s : ℕ → E) : Prop := ∀ n, s (n + 1) = g (v n)

/-- **Memoryless: no priors.** Under a memoryless law two places (or two histories) reading the
same field value at moment `n` have the same state at `n + 1`, whatever their pasts: nothing of
the past survives a step. -/
theorem memoryless_no_priors {g : ℝ → E} {v v' : ℕ → ℝ} {s s' : ℕ → E}
    (hs : FollowsMemoryless g v s) (hs' : FollowsMemoryless g v' s') {n : ℕ} (h : v n = v' n) :
    s (n + 1) = s' (n + 1) := by
  rw [hs n, hs' n, h]

/-- **Memoryless and registering: driven without bound, it keeps updating.** If the state
registers the field (`exc (g x) = x`: the state is the excitation) and the field at the place is
without bound, the place updates again and again. -/
theorem memoryless_driven_updates {g : ℝ → E} {exc : E → ℝ} (hreg : ∀ x, exc (g x) = x)
    {v : ℕ → ℝ} {s : ℕ → E} (hs : FollowsMemoryless g v s) (hv : ExcitedWithoutBound v) :
    ∀ N, ∃ n, N ≤ n ∧ Updates s n := by
  apply one_part_excited_updates exc s
  intro M N
  obtain ⟨n, hn, hlt⟩ := hv M N
  exact ⟨n + 1, by omega, by simp only [hs n, hreg]; exact hlt⟩

/-- ADDED candidate encoding, adopts nothing. **A law at one place** (the one-place form of
`ConeField.FollowsResponse`): the next state is `resp` of the state now and the field value now.
Hypothesis: none; a tool only (the class of all deterministic local laws). Test: none needed. -/
def FollowsLaw {X : Type*} (resp : X → ℝ → X) (v : ℕ → ℝ) (s : ℕ → X) : Prop :=
  ∀ n, s (n + 1) = resp (s n) (v n)

/-- ADDED candidate encoding, adopts nothing. The run of a law at one place from a start.
Hypothesis: none; a tool only. -/
def lawRun {X : Type*} (resp : X → ℝ → X) (v : ℕ → ℝ) (x0 : X) : ℕ → X
  | 0 => x0
  | n + 1 => resp (lawRun resp v x0 n) (v n)

theorem lawRun_follows {X : Type*} (resp : X → ℝ → X) (v : ℕ → ℝ) (x0 : X) :
    FollowsLaw resp v (lawRun resp v x0) := fun _ => rfl

/-- The lattice law of `ConeField` is the one-place law at every place. -/
theorem followsResponse_iff_law {Label X : Type*} (F : FixedCells Label ℕ) (φ : ℕ → PointField)
    (resp : X → ℝ → X) (σ : Label → ℕ → X) :
    FollowsResponse F φ resp σ ↔ ∀ l, FollowsLaw resp (fun n => placeValue F φ l n) (σ l) :=
  ⟨fun h l n => h l n, fun h l n => h l n⟩

/-- **State and field, registering: driven without bound, it keeps updating.** If the one-part
state registers the field (`exc (resp e x) = x`), a place driven without bound updates again and
again. -/
theorem registering_driven_updates {resp : E → ℝ → E} {exc : E → ℝ}
    (hreg : ∀ e x, exc (resp e x) = x) {v : ℕ → ℝ} {s : ℕ → E} (hs : FollowsLaw resp v s)
    (hv : ExcitedWithoutBound v) : ∀ N, ∃ n, N ≤ n ∧ Updates s n := by
  apply one_part_excited_updates exc s
  intro M N
  obtain ⟨n, hn, hlt⟩ := hv M N
  exact ⟨n + 1, by omega, by simp only [hs n, hreg]; exact hlt⟩

/-- **Not registering: no trace.** If the law leaves the state where it is whatever the field
(`resp e x = e`), the state history is the same under every field history: the place carries no
excitation at all. With `registering_driven_updates`: in one part, either the state carries the
excitation and then a strongly driven place updates, or the excitation leaves no trace. -/
theorem no_trace {resp : E → ℝ → E} (hfix : ∀ e x, resp e x = e) {v : ℕ → ℝ} {s : ℕ → E}
    (hs : FollowsLaw resp v s) : ∀ n, s n = s 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [hs n, hfix, ih]

end OnePart

/-! ## 2. A two-part state: fast part and lasting part -/

section TwoPartSec

variable {Fa La : Type*}

/-- ADDED candidate encoding, adopts nothing. **A two-part state of expression at a place**: a
fast part (how excited it is now) and a lasting part (what it has taken on, his "priors").
Hypothesis (**two parts**): a place's state has two parts, one driven by the field at once and
one that changes only when a gate condition holds. Test: two places with equal excitation
histories and different lasting changes, or a place excited without bound whose lasting part
never changes; either refutes every description whose state is its excitation. -/
structure TwoPart (Fa La : Type*) where
  fast : Fa
  last : La

/-- ADDED candidate encoding, adopts nothing. **The two-part step**: the fast part becomes
`drive` of the fast part and the field value; the lasting part becomes `learn` of the two parts
if the gate holds, and stays otherwise. `drive`, `gate`, `learn` are free parameters; none is put
forward. Hypothesis: the two-part hypothesis of `TwoPart`, with the gate as the only way to the
lasting part. Test: as for `TwoPart`; and a lasting change at a moment when the gate (once
named) fails would refute this form. -/
def twoPartStep (drive : Fa → ℝ → Fa) (gate : Fa → La → Prop) (learn : Fa → La → La)
    (x : TwoPart Fa La) (v : ℝ) : TwoPart Fa La := by
  classical
  exact ⟨drive x.fast v, if gate x.fast x.last then learn x.fast x.last else x.last⟩

/-- ADDED candidate encoding, adopts nothing. **Updating, two-part reading**: the lasting part
changes between moment `n` and `n + 1`. Hypothesis: his "update its priors" is the change of the
lasting part only. Test: as for `TwoPart`. -/
def UpdatesLasting (s : ℕ → TwoPart Fa La) (n : ℕ) : Prop := (s (n + 1)).last ≠ (s n).last

variable {drive : Fa → ℝ → Fa} {gate : Fa → La → Prop} {learn : Fa → La → La}

/-- The fast part is driven by the field at once. -/
theorem fast_driven {v : ℕ → ℝ} {s : ℕ → TwoPart Fa La}
    (hs : FollowsLaw (twoPartStep drive gate learn) v s) (n : ℕ) :
    (s (n + 1)).fast = drive (s n).fast (v n) := by
  rw [hs n]; rfl

/-- With the gate shut at a moment, the lasting part does not change at that moment. -/
theorem last_of_gate_shut {v : ℕ → ℝ} {s : ℕ → TwoPart Fa La}
    (hs : FollowsLaw (twoPartStep drive gate learn) v s) {n : ℕ} (hg : ¬ gate (s n).fast (s n).last) :
    (s (n + 1)).last = (s n).last := by
  rw [hs n]; simp [twoPartStep, hg]

/-- **Gate shut throughout, lasting part constant**, whatever the field does. -/
theorem gate_shut_lasting_constant {v : ℕ → ℝ} {s : ℕ → TwoPart Fa La}
    (hs : FollowsLaw (twoPartStep drive gate learn) v s)
    (hg : ∀ n, ¬ gate (s n).fast (s n).last) : ∀ n, (s n).last = (s 0).last := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [last_of_gate_shut hs (hg n), ih]

/-- **The fast part ignores the lasting part**: two runs from the same fast start under the same
field have the same fast history, whatever their lasting parts. -/
theorem fast_same {v : ℕ → ℝ} {s s' : ℕ → TwoPart Fa La}
    (hs : FollowsLaw (twoPartStep drive gate learn) v s)
    (hs' : FollowsLaw (twoPartStep drive gate learn) v s') (h0 : (s 0).fast = (s' 0).fast) :
    ∀ n, (s n).fast = (s' n).fast := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [fast_driven hs, fast_driven hs', ih]

end TwoPartSec

/-! ### Witnesses (ADDED, witness only, adopt nothing) -/

/-- ADDED, witness only, adopts nothing. One two-part law: the fast part reads the field
(`drive _ x = x`); the gate opens when the reading falls below what the lasting part holds
(`f < l`, a mismatch with what was taken on); on opening the lasting part takes the reading.
Hypothesis: none beyond `TwoPart`; not put forward as a law. Test: none; a witness. -/
def wStep : TwoPart ℝ ℝ → ℝ → TwoPart ℝ ℝ :=
  twoPartStep (fun _ x => x) (fun f l => f < l) (fun f _ => f)

/-- ADDED, witness only, adopts nothing. A field at a place growing without bound: `n` at
moment `n`. -/
def growing : ℕ → ℝ := fun n => n

/-- ADDED, witness only, adopts nothing. The run of `wStep` under `growing` from fast part 0 and
lasting part `l0`. -/
def wRun (l0 : ℝ) : ℕ → TwoPart ℝ ℝ := lawRun wStep growing ⟨0, l0⟩

theorem wRun_fast (l0 : ℝ) : ∀ n, (wRun l0 (n + 1)).fast = n := fun _ => rfl

theorem wRun_fast_nonneg (l0 : ℝ) : ∀ n, 0 ≤ (wRun l0 n).fast := by
  intro n
  cases n with
  | zero => show (0 : ℝ) ≤ 0; exact le_refl _
  | succ n => rw [wRun_fast]; exact Nat.cast_nonneg n

/-- The lasting part of the run from lasting part 0 stays 0: the reading never falls below 0. -/
theorem wRun_last_zero : ∀ n, (wRun 0 n).last = 0 := by
  have hs : FollowsLaw wStep growing (wRun 0) := lawRun_follows _ _ _
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg : ¬ (wRun 0 n).fast < (wRun 0 n).last := by
      rw [ih]; exact not_lt.2 (wRun_fast_nonneg 0 n)
    rw [last_of_gate_shut (gate := fun f l => f < l) hs hg, ih]

/-- **Excited without bound, and the lasting part never changes.** Under `wStep` with the field
growing without bound, from lasting part 0: the place follows the law, its excitation (the fast
part) is without bound, and its lasting part never updates. -/
theorem excited_without_updating :
    FollowsLaw wStep growing (wRun 0) ∧ ExcitedWithoutBound (fun n => (wRun 0 n).fast) ∧
      ∀ n, ¬ UpdatesLasting (wRun 0) n := by
  refine ⟨lawRun_follows _ _ _, ?_, fun n hu => hu (by rw [wRun_last_zero, wRun_last_zero])⟩
  intro M N
  refine ⟨N + ⌈M⌉₊ + 1 + 1, by omega, ?_⟩
  show M < (wRun 0 (N + ⌈M⌉₊ + 1 + 1)).fast
  rw [wRun_fast]
  have := Nat.le_ceil M
  push_cast
  linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- **The gate is not idle.** Under the same law with the field held at `-1`, from fast and
lasting parts 0, the lasting part changes at moment 1 (from 0 to `-1`). -/
theorem gate_can_open :
    UpdatesLasting (lawRun wStep (fun _ => -1) ⟨0, 0⟩) 1 := by
  show (lawRun wStep (fun _ => -1) ⟨0, 0⟩ 2).last ≠ (lawRun wStep (fun _ => -1) ⟨0, 0⟩ 1).last
  simp [lawRun, wStep, twoPartStep]

/-- **Equal excitation histories, different lasting changes** (the observation that tells two
parts from one). Two places under the same growing field, both with fast part 0 at the start, one
holding 0 and one holding 5 in its lasting part: their excitation histories are equal at every
moment, yet at moment 0 the second updates its lasting part and the first does not. -/
theorem same_excitation_different_updates :
    (∀ n, (wRun 0 n).fast = (wRun 5 n).fast) ∧ ¬ UpdatesLasting (wRun 0) 0 ∧
      UpdatesLasting (wRun 5) 0 := by
  refine ⟨fast_same (lawRun_follows _ _ _) (lawRun_follows _ _ _) rfl, ?_, ?_⟩
  · intro h; exact h (by rw [wRun_last_zero, wRun_last_zero])
  · show (wRun 5 1).last ≠ (wRun 5 0).last
    simp [wRun, lawRun, wStep, twoPartStep]

/-- **No one-part description reproduces it.** There is no state type, injective excitation
reading and pair of one-part histories whose excitations are the two places' fast parts and whose
updates are their lasting changes: under one part with the state equal to its excitation, equal
excitation histories force equal updates (`one_part_same_excitation_same_updates`). -/
theorem witness_not_one_part {E : Type*} (exc : E → ℝ) (hinj : Function.Injective exc)
    (t t' : ℕ → E) (ht : ∀ n, exc (t n) = (wRun 0 n).fast) (ht' : ∀ n, exc (t' n) = (wRun 5 n).fast)
    (hu : ∀ n, Updates t n ↔ UpdatesLasting (wRun 0) n)
    (hu' : ∀ n, Updates t' n ↔ UpdatesLasting (wRun 5) n) : False := by
  obtain ⟨hf, h0, h5⟩ := same_excitation_different_updates
  have hsame := one_part_same_excitation_same_updates exc hinj t t'
    (fun n => by rw [ht, ht', hf]) 0
  exact h0 ((hu 0).1 (hsame.2 ((hu' 0).2 h5)))

/-! ## 2. A field from the innards that falls off with separation (does not use A) -/

/-- ADDED candidate encoding, adopts nothing. **Separation**: the Euclidean length between two
points of the ambient space, `√(‖x - y‖² + (h - h')²)` (the product norm on `Point` is not
Euclidean, so it is written out). Mathematics only; not named "distance" and not a theory term.
Hypothesis: none; a tool only. Test: none needed. -/
def sepSq (p q : Point) : ℝ := ‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2

/-- ADDED candidate encoding, adopts nothing. Separation, the square root of `sepSq`. Hypothesis:
none; a tool only. -/
def sep (p q : Point) : ℝ := Real.sqrt (sepSq p q)

theorem sepSq_nonneg (p q : Point) : 0 ≤ sepSq p q := by unfold sepSq; positivity

theorem sep_nonneg (p q : Point) : 0 ≤ sep p q := Real.sqrt_nonneg _

theorem sep_sq (p q : Point) : sep p q ^ 2 = sepSq p q := Real.sq_sqrt (sepSq_nonneg p q)

/-- ADDED candidate encoding, adopts nothing. **The fall-off class**: a profile `k` positive on
`[0, ∞)` and strictly decreasing there. Hypothesis (**fall-off**): the field falls off with
separation from what sits inside the cone. Test: places at different separations from the same
innards read different values (`falls_off`); innards with the same weighted sum of points but a
different arrangement read differently at some place (`same_wsum_different_fields`). -/
def Decays (k : ℝ → ℝ) : Prop := (∀ s, 0 ≤ s → 0 < k s) ∧ StrictAntiOn k (Ici 0)

/-- ADDED candidate encoding, adopts nothing. **The kernel of a profile**: a fact at `q`
contributes `k (sep p q)` per unit weight at `p`. Hypothesis: fall-off (when `k` decays). Test:
as for `Decays`. -/
def sepKernel (k : ℝ → ℝ) (p q : Point) : ℝ := k (sep p q)

/-- ADDED candidate encoding, adopts nothing. **One concrete profile**: `1 / (1 + s²)`.
Hypothesis: fall-off, in this one form (no claim that this form is the right one). Test: as for
`Decays`; the form itself would be tested by how readings fall with separation. -/
def invSq (s : ℝ) : ℝ := 1 / (1 + s ^ 2)

theorem invSq_decays : Decays invSq := by
  refine ⟨fun s _ => by unfold invSq; positivity, ?_⟩
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold invSq
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

theorem sepKernel_invSq (p q : Point) : sepKernel invSq p q = 1 / (1 + sepSq p q) := by
  simp only [sepKernel, invSq, sep_sq]

/-- ADDED candidate encoding, adopts nothing. **The fall-off field of the innards**: the kernel
generator of `ConeField` with the kernel `1 / (1 + separation²)`. It reads no line through A.
Hypothesis: fall-off, in this form. Test: as for `Decays`. -/
def falloffGen {ι : Type*} [Fintype ι] : Generator ι := kernelGen (sepKernel invSq)

/-- **(a) Superposition.** The fall-off field of two innards together is the sum of their
fields. -/
theorem falloffGen_append {ι κ : Type*} [Fintype ι] [Fintype κ] (I : Innards ι) (J : Innards κ) :
    falloffGen (I.append J) = falloffGen I + falloffGen J :=
  kernelGen_append _ I J

/-- **Falls off, one fact.** For any decaying profile and a fact of positive weight, a point at
smaller separation from the fact reads strictly more. -/
theorem falls_off {k : ℝ → ℝ} (hk : Decays k) {w : ℝ} (hw : 0 < w) {p p' q : Point}
    (h : sep p q < sep p' q) : w * sepKernel k p' q < w * sepKernel k p q :=
  mul_lt_mul_of_pos_left (hk.2 (mem_Ici.2 (sep_nonneg _ _)) (mem_Ici.2 (sep_nonneg _ _)) h) hw

theorem kernelGen_unit (K : Point → Point → ℝ) (I : Innards Unit) (p : Point) :
    kernelGen K I p = I.w () * K p (I.q ()) := by
  simp [kernelGen]

/-- **Falls off, as a field.** For one fact of positive weight, two points at different
separations from it read different values: the nearer reads more. -/
theorem falls_off_field {k : ℝ → ℝ} (hk : Decays k) (I : Innards Unit) (hw : 0 < I.w ())
    {p p' : Point} (h : sep p (I.q ()) < sep p' (I.q ())) :
    kernelGen (sepKernel k) I p' < kernelGen (sepKernel k) I p := by
  rw [kernelGen_unit, kernelGen_unit]; exact falls_off hk hw h

/-- ADDED candidate encoding, adopts nothing. **The weighted sum of the innards' points**,
`∑ w i • q i`. Hypothesis: none; a tool only (it is the datum a field linear in the points would
keep; used here to show the fall-off field keeps more). -/
def wsum {ι : Type*} [Fintype ι] (I : Innards ι) : Point := ∑ i, I.w i • I.q i

/-- ADDED candidate encoding, adopts nothing. The total weight of the innards. Hypothesis: none;
a tool only. -/
def totalWeight {ι : Type*} [Fintype ι] (I : Innards ι) : ℝ := ∑ i, I.w i

lemma sepSq_line (a b h h' : ℝ) :
    sepSq (a • dirVec 0, h) (b • dirVec 0, h') = (a - b) ^ 2 + (h - h') ^ 2 := by
  simp only [sepSq]
  rw [← sub_smul, norm_smul, norm_dirVec, Real.norm_eq_abs, mul_one, sq_abs]

/-- ADDED, witness only, adopts nothing. The point of the fixed place `basePlace 0` (half height,
three quarters of a unit from the axis, direction 0). -/
def p0 : Point := toPoint (basePlace 0)

theorem p0_eq : p0 = ((3 / 4 : ℝ) • dirVec 0, (1 / 2 : ℝ)) := rfl

theorem qAxis_eq : qAxis = ((0 : ℝ) • dirVec 0, (1 / 2 : ℝ)) := by
  simp [qAxis]

theorem wsum_ISym : wsum ISym = ((0 : Plane), (1 : ℝ)) := by
  simp only [wsum, ISym, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_smul,
    qLeft, qRight]
  ext
  · simp only [Prod.fst_add]; rw [← add_smul]; norm_num
  · simp only [Prod.snd_add]; norm_num

theorem wsum_IAxis : wsum IAxis = ((0 : Plane), (1 : ℝ)) := by
  simp only [wsum, IAxis, qAxis, Finset.univ_unique, Finset.sum_singleton]
  ext
  · simp
  · simp only [Prod.smul_snd, smul_eq_mul]
    norm_num

theorem totalWeight_ISym_IAxis : totalWeight ISym = totalWeight IAxis := by
  simp [totalWeight, ISym, IAxis]

theorem falloff_ISym_p0 : falloffGen ISym p0 = 13 / 10 := by
  simp only [falloffGen, kernelGen, Fintype.sum_bool, ISym, ite_true, Bool.false_eq_true, ite_false,
    sepKernel_invSq, p0_eq, qLeft, qRight, sepSq_line]
  norm_num

theorem falloff_IAxis_p0 : falloffGen IAxis p0 = 32 / 25 := by
  rw [falloffGen, kernelGen_unit, sepKernel_invSq]
  simp only [IAxis, p0_eq, qAxis_eq, sepSq_line]
  norm_num

/-- **(b) Same weighted sum, different fields.** The two facts of weight 1 a quarter left and
right of the axis at half height (`ISym`) and the one fact of weight 2 on the axis at half height
(`IAxis`) have the same weighted sum of points and the same total weight, yet the fall-off field
differs at the fixed place `basePlace 0`: 13/10 against 32/25. -/
theorem same_wsum_different_fields :
    wsum ISym = wsum IAxis ∧ totalWeight ISym = totalWeight IAxis ∧
      falloffGen ISym p0 = 13 / 10 ∧ falloffGen IAxis p0 = 32 / 25 ∧
      falloffGen ISym ≠ falloffGen IAxis := by
  refine ⟨by rw [wsum_ISym, wsum_IAxis], totalWeight_ISym_IAxis, falloff_ISym_p0,
    falloff_IAxis_p0, fun h => ?_⟩
  have := congrFun h p0
  rw [falloff_ISym_p0, falloff_IAxis_p0] at this
  norm_num at this

/-- **(c) The outside tells them apart.** On the one-place lattice at `basePlace 0`, the reading
response (the new state is the field value at the place) under the two innards held still gives
different states at moment 1, from any start. -/
theorem outside_tells_apart (σ0 : Unit → ℝ) :
    responseRun oneLattice.toFixedCells (fun _ => falloffGen ISym) readResp σ0 () 1 = 13 / 10 ∧
      responseRun oneLattice.toFixedCells (fun _ => falloffGen IAxis) readResp σ0 () 1 = 32 / 25 ∧
      responseRun oneLattice.toFixedCells (fun _ => falloffGen ISym) readResp σ0 ≠
        responseRun oneLattice.toFixedCells (fun _ => falloffGen IAxis) readResp σ0 := by
  have a : responseRun oneLattice.toFixedCells (fun _ => falloffGen ISym) readResp σ0 () 1 =
      13 / 10 := falloff_ISym_p0
  have b : responseRun oneLattice.toFixedCells (fun _ => falloffGen IAxis) readResp σ0 () 1 =
      32 / 25 := falloff_IAxis_p0
  refine ⟨a, b, fun h => ?_⟩
  have := congrFun (congrFun h ()) 1
  rw [a, b] at this
  norm_num at this

/-! ## 3. Back-action makes look-alike innards part -/

/-- ADDED, witness only, adopts nothing. One fact of weight 1 a quarter from the axis at half
height, direction 0. -/
def JNear : Innards Unit := ⟨fun _ => qLeft, fun _ => 1, fun _ => qLeft_strict.1⟩

/-- ADDED, witness only, adopts nothing. One fact of weight 8/5 a quarter from the axis at half
height, direction π (the mirror point), weighted so that it reads the same at `basePlace 0`. -/
def JFar : Innards Unit := ⟨fun _ => qRight, fun _ => 8 / 5, fun _ => qRight_strict.1⟩

theorem falloff_JNear_p0 : falloffGen JNear p0 = 4 / 5 := by
  rw [falloffGen, kernelGen_unit, sepKernel_invSq]
  simp only [JNear, p0_eq, qLeft, sepSq_line]; norm_num

theorem falloff_JFar_p0 : falloffGen JFar p0 = 4 / 5 := by
  rw [falloffGen, kernelGen_unit, sepKernel_invSq]
  simp only [JFar, p0_eq, qRight, sepSq_line]; norm_num

/-- **Look-alike on the lattice.** At every place of the one-place lattice the two innards give
the same field value, 4/5. -/
theorem lookalike_on_lattice :
    ∀ l, falloffGen JNear (toPoint (oneLattice.toFixedCells.place l)) =
      falloffGen JFar (toPoint (oneLattice.toFixedCells.place l)) := by
  intro l
  show falloffGen JNear p0 = falloffGen JFar p0
  rw [falloff_JNear_p0, falloff_JFar_p0]

/-- **But different innards.** Off the lattice, at the centre of the base, the fields differ:
16/21 against 128/105. -/
theorem lookalike_differ_elsewhere :
    falloffGen JNear ((0 : ℝ) • dirVec 0, (0 : ℝ)) = 16 / 21 ∧
      falloffGen JFar ((0 : ℝ) • dirVec 0, (0 : ℝ)) = 128 / 105 ∧ falloffGen JNear ≠ falloffGen JFar := by
  have a : falloffGen JNear ((0 : ℝ) • dirVec 0, (0 : ℝ)) = 16 / 21 := by
    rw [falloffGen, kernelGen_unit, sepKernel_invSq]
    simp only [JNear, qLeft, sepSq_line]; norm_num
  have b : falloffGen JFar ((0 : ℝ) • dirVec 0, (0 : ℝ)) = 128 / 105 := by
    rw [falloffGen, kernelGen_unit, sepKernel_invSq]
    simp only [JFar, qRight, sepSq_line]; norm_num
  refine ⟨a, b, fun h => ?_⟩
  have := congrFun h ((0 : ℝ) • dirVec 0, (0 : ℝ))
  rw [a, b] at this
  norm_num at this

/-- **One way: look-alike innards, identical histories.** For any coupled system whose update
ignores the state (`upd i e = f i`), if the innards' own courses from two starts give the same
field at every place of the lattice at every moment, then from the same state the two coupled
histories have the same state at every place and moment. -/
theorem oneWay_lookalike_same_history {Label E Inn : Type*} (F : FixedCells Label ℕ)
    (K : Coupled Label E Inn) (f : Inn → Inn) (hu : ∀ i e, K.upd i e = f i) (i1 i2 : Inn)
    (σ0 : Label → E)
    (hlook : ∀ n l, K.gen (f^[n] i1) (toPoint (F.place l)) = K.gen (f^[n] i2) (toPoint (F.place l))) :
    ∀ n l, (coupledRun F K i1 σ0 n).2 l = (coupledRun F K i2 σ0 n).2 l := by
  have h1 := oneWay_state_driven hu (coupledRun_follows F K i1 σ0)
  have h2 := oneWay_state_driven hu (coupledRun_follows F K i2 σ0)
  intro n l
  exact response_local h1 h2 (l := l) (l' := l) (fun k => hlook k l) rfl n

/-- ADDED, witness only, adopts nothing: the one-way system, fall-off field, reading response,
innards held still (the update ignores the state). Hypothesis: none (the null case for
back-action). Test: none; a witness. -/
def oneWaySys : Coupled Unit ℝ (Innards Unit) := ⟨falloffGen, readResp, fun i _ => i⟩

/-- **One way, the instance.** Under `oneWaySys` the look-alike innards `JNear` and `JFar` give
the same state history at the lattice place, at every moment, from any start. -/
theorem oneWay_lookalike_instance (σ0 : Unit → ℝ) :
    ∀ n l, (coupledRun oneLattice.toFixedCells oneWaySys JNear σ0 n).2 l =
      (coupledRun oneLattice.toFixedCells oneWaySys JFar σ0 n).2 l := by
  refine oneWay_lookalike_same_history _ _ id (fun _ _ => rfl) _ _ _ fun n l => ?_
  simp only [Function.iterate_id, id]
  exact lookalike_on_lattice l

/-- ADDED, witness only, adopts nothing: **a labelled back-action system**: fall-off field,
reading response, and the update `weightFromState` of `ConeField` (every fact's weight becomes the
state at the one place). Hypothesis (**back-action**): the inside responds to the state of
expression. Test: innards that look alike on the lattice give the same histories under every
one-way update (`oneWay_lookalike_same_history`) and come apart under back-action
(`backAction_parts_lookalikes`); seeing look-alike innards part is evidence of back-action.
Limit (lead, after review): this update sets the weights from the state; an update that only
scales every weight by the state keeps the look-alikes alike, so not every back-action parts them.
The look-alike pair is one place with one tuned weight; the general one-way theorem is the content. -/
def backSys : Coupled Unit ℝ (Innards Unit) := ⟨falloffGen, readResp, weightFromState⟩

/-- **Back-action parts the look-alikes.** Under `backSys`, from state 1 at the place, the
look-alike innards `JNear` and `JFar` give the same state at moments 0 and 1 (1, then 4/5) and
different states at moment 2 (4/5 against 1/2): the state reset the weights, which undid the
compensation that made the far fact look like the near one. -/
theorem backAction_parts_lookalikes :
    let hN := coupledRun oneLattice.toFixedCells backSys JNear (fun _ => 1)
    let hF := coupledRun oneLattice.toFixedCells backSys JFar (fun _ => 1)
    (hN 0).2 () = (hF 0).2 () ∧ (hN 1).2 () = 4 / 5 ∧ (hF 1).2 () = 4 / 5 ∧
      (hN 2).2 () = 4 / 5 ∧ (hF 2).2 () = 1 / 2 ∧ (hN 2).2 () ≠ (hF 2).2 () := by
  intro hN hF
  have n1 : (hN 1).2 () = 4 / 5 := falloff_JNear_p0
  have f1 : (hF 1).2 () = 4 / 5 := falloff_JFar_p0
  have n2 : (hN 2).2 () = 4 / 5 := by
    show falloffGen (JNear.reweight fun _ => (1 : ℝ)) p0 = 4 / 5
    rw [falloffGen, kernelGen_unit, sepKernel_invSq]
    simp only [Innards.reweight, JNear, p0_eq, qLeft, sepSq_line]; norm_num
  have f2 : (hF 2).2 () = 1 / 2 := by
    show falloffGen (JFar.reweight fun _ => (1 : ℝ)) p0 = 1 / 2
    rw [falloffGen, kernelGen_unit, sepKernel_invSq]
    simp only [Innards.reweight, JFar, p0_eq, qRight, sepSq_line]; norm_num
  refine ⟨rfl, n1, f1, n2, f2, ?_⟩
  rw [n2, f2]; norm_num

end

end ObeliskV1.TwoPartState
