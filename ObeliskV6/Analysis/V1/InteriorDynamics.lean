import ObeliskV6.Analysis.V1.TwoPartState

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/InteriorDynamics.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# How the inside of the cone might change, and how it might be coupled to the outside
# (candidate encodings)

Session 62d1a55c, 2026-11-11, **no tracker issue** (Will's rules for this line of work do not use
the tracker; the brief says so). Deliberation: `records/runs/20261111-interior-dynamics/
DELIBERATION.md` (its §4 lists the statements tried here). Results:
`records/runs/20261111-interior-dynamics/lean-RESULTS.md`. Outside the build root (`Obelisk.lean`
does not import it): build it with `lake build ObeliskV1.InteriorDynamics`; axioms in
`check/InteriorDynamicsAxioms.lean`. Nothing here is adopted; nothing here is theory text. Agent
written.

## What is Will's (quoted, ledger rows named; statements, not rulings, unless marked)

* Approved text: the cone has [the owner's words; kept in the source repository];
  line 15: [the owner's words; kept in the source repository] A is not computed from the expressions.
* `dec-20261110-field-determined-by-innards`: [the owner's words; kept in the source repository].
* `dec-20261110-door-open-interior-exterior-feedback`: [the owner's words; kept in the source repository].
* The inclusion bar (`dec-20261110-inclusion-bar-hypothesis-testable`): so every definition below
  says: ADDED candidate encoding, adopts nothing; the hypothesis it encodes (or [the owner's words; kept in the source repository]); what would test it.
* The angle test from A is out (W-091). Nothing here uses `Interior.pair`, `fromA`, `pairKernel`,
  `pairGen`, `resultant` or a dual interior. The field used in instances is `TwoPartState.falloffGen`
  (falls off with separation).
* Nothing is called "distance" as a theory term. Lean's `dist` below is the metric of Mathlib's
  fixed-point theorem on the space of weights and states (mathematics only, not a quantity of the
  theory).
* Activation (L2) is given from outside (W-055) and is not used or mentioned by any definition.
  The stored quantities of §5 are called **dormant pressure** (kept in the innards) or **dormant
  excitement** (kept at outer places); which of the two the Lean says nothing about. A is never
  an updated quantity: §7.

## What is the agent's

Every definition is an ADDED candidate encoding and adopts nothing; every theorem is a research
consequence with proof status only. The plain-words list of results is in `lean-RESULTS.md`.
-/

namespace ObeliskV1.InteriorDynamics

open ObeliskV1 ObeliskV1.Interior ObeliskV1.FixedPlaces ObeliskV1.ConeField ObeliskV1.Factspace
  ObeliskV1.TwoPartState Set Filter Topology

noncomputable section

/-! ## 1. Line 15 cannot be about the cone's region alone -/

section Line15

variable {Ax X C : Type*}

/-- ADDED candidate encoding, adopts nothing. **Line 15, one-direction reading**: a reading
`interior : Ax → X` of "the interior space" of each axiom satisfies line 15 when different axioms
always have different interior spaces. Hypothesis: line 15 says (at least) "A changes ⇒ interior
space changes". Test: exhibit two axioms with the same interior space under the reading. -/
def Line15 (interior : Ax → X) : Prop := ∀ a b, a ≠ b → interior a ≠ interior b

theorem line15_iff_injective (interior : Ax → X) : Line15 interior ↔ Function.Injective interior :=
  ⟨fun h a b hab => by_contra fun hne => h a b hne hab, fun h _ _ hab he => hab (h he)⟩

/-- **The region reading of line 15 fails.** If the interior space of every axiom is read off the
cone's region alone (`interior a = g cone` for some reading `g`; the existing `cone` takes no
axiom, the approved "the same for every A"), then line 15 fails as soon as there are two axioms.
What this shows, if line 15 and "the same for every A" both stand as written: "interior space"
must carry something besides the region. The other reading, that the two sentences are in tension
(register R-16), is not excluded. What it does not show: what that something is (contents,
ownership, or both). -/
theorem region_reading_fails [Nontrivial Ax] (g : Set Point → X) :
    ¬ Line15 (fun _ : Ax => g cone) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ax
  exact fun h => h a b hab rfl

/-- The same, for any reading that depends on the axiom only through a region map that is
constantly the cone. -/
theorem region_reading_fails' [Nontrivial Ax] (region : Ax → Set Point) (hreg : ∀ a, region a = cone)
    (g : Set Point → X) : ¬ Line15 (fun a => g (region a)) := by
  simp only [hreg]; exact region_reading_fails g

/-- **A contents reading can satisfy it.** Reading the interior space as the region together with
what the inside holds (`content a`), line 15 holds exactly when different axioms have different
contents. -/
theorem content_reading_iff (content : Ax → C) :
    Line15 (fun a => (cone, content a)) ↔ Function.Injective content := by
  rw [line15_iff_injective]
  constructor
  · intro h a b hab; exact h (by simp [hab])
  · intro h a b hab; exact h (congrArg Prod.snd hab)

/-- **Line 15 in one direction leaves the inside free to move while A is fixed.** A witness: two
axioms (`Bool`), the region always the cone, the contents a natural number changing at every
moment (`2n` for one axiom, `2n + 1` for the other). Different axioms never share an interior
space at any two moments, and under each fixed axiom the interior space changes from moment 0 to
moment 1. Witness only: the door-shut reading needs line 15 read as an "if and only if" over time,
which is not its plain wording. -/
theorem one_direction_allows_motion :
    ∃ interior : Bool → ℕ → Set Point × ℕ,
      (∀ a n, (interior a n).1 = cone) ∧
      (∀ a b n m, a ≠ b → interior a n ≠ interior b m) ∧
      (∀ a, interior a 0 ≠ interior a 1) := by
  refine ⟨fun a n => (cone, 2 * n + if a then 1 else 0), fun _ _ => rfl, ?_, ?_⟩
  · intro a b n m hab he
    have h2 := congrArg (fun x => x.2 % 2) he
    cases a <;> cases b <;> simp at hab h2
  · intro a he
    have := congrArg Prod.snd he
    cases a <;> simp at this

end Line15

/-! ## 2. The coupled step, and the door shut -/

section Step

variable {Label E Inn : Type*}

/-- ADDED candidate encoding, adopts nothing. **One step of a coupled system** of `ConeField` as a
map on the joint state (innards, state at every fixed place): the innards are updated from the
innards and the state; each place's state responds to the field of the present innards at it.
Hypothesis: none; a tool only (it is `ConeField.coupledRun` written as an iterated map). Test:
none needed (`coupledRun_eq_iterate`). -/
def coupledStep (F : FixedCells Label ℕ) (K : Coupled Label E Inn) (x : Inn × (Label → E)) :
    Inn × (Label → E) :=
  (K.upd x.1 x.2, fun l => K.resp (x.2 l) (K.gen x.1 (toPoint (F.place l))))

/-- The coupled run is the iterated coupled step. -/
theorem coupledRun_eq_iterate (F : FixedCells Label ℕ) (K : Coupled Label E Inn) (i0 : Inn)
    (σ0 : Label → E) (n : ℕ) : coupledRun F K i0 σ0 n = (coupledStep F K)^[n] (i0, σ0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- ADDED candidate encoding, adopts nothing. **The door shut** (DELIBERATION I0): the update
leaves the innards as they are, whatever the state. Hypothesis: while A is fixed nothing inside the
cone changes. Test: any change of the field generated from the innards over a stretch in which A
is fixed and no outside event enters refutes it (`doorShut_field_const`). -/
def DoorShut (K : Coupled Label E Inn) : Prop := ∀ i e, K.upd i e = i

/-- **Door shut, constant field, for every generator.** Under a shut door the innards, and so the
field they generate, are the same at every moment of every coupled history, whatever the
generator. -/
theorem doorShut_innards_const {F : FixedCells Label ℕ} {K : Coupled Label E Inn} (hK : DoorShut K)
    {inn : ℕ → Inn} {σ : Label → ℕ → E} (h : FollowsCoupled F K inn σ) : ∀ n, inn n = inn 0 := by
  intro n
  rw [oneWay_innards (f := id) (fun i e => hK i e) h n, Function.iterate_id, id]

theorem doorShut_field_const {F : FixedCells Label ℕ} {K : Coupled Label E Inn} (hK : DoorShut K)
    {inn : ℕ → Inn} {σ : Label → ℕ → E} (h : FollowsCoupled F K inn σ) :
    ∀ n, K.gen (inn n) = K.gen (inn 0) := fun n => by rw [doorShut_innards_const hK h n]

/-- **Door shut, the outside is the outside alone under constant forcing**: the state follows the
response law under the one constant field of the starting innards. -/
theorem doorShut_state {F : FixedCells Label ℕ} {K : Coupled Label E Inn} (hK : DoorShut K)
    {inn : ℕ → Inn} {σ : Label → ℕ → E} (h : FollowsCoupled F K inn σ) :
    FollowsResponse F (fun _ => K.gen (inn 0)) K.resp σ := by
  intro l n
  rw [h.1 l n]
  simp only [placeValue, doorShut_innards_const hK h n]

end Step

/-! ## 3. The door open: a witness without the angle test -/

lemma falloff_reweight_p0 (I : Innards Unit) (hq : I.q () = qLeft) (c : ℝ) :
    falloffGen (I.reweight fun _ => c) p0 = c * (4 / 5) := by
  rw [falloffGen, kernelGen_unit, sepKernel_invSq]
  simp only [Innards.reweight, hq, p0_eq, qLeft, sepSq_line]; norm_num

/-- **Door open, the field moves.** Under `TwoPartState.backSys` (fall-off field, reading response,
every fact's weight set to the state at the one place), from the innards `JNear` and state 0, the
field at the one fixed place is 4/5 at moment 0 and 0 at moment 1. Under a shut door it would be
4/5 at every moment (`doorShut_field_const`). With `TwoPartState.backAction_parts_lookalikes`
(back-action parts innards that look alike on the lattice), the back-action witnesses of this line
use no angle test. Witness only; the update is not put forward. -/
theorem doorOpen_field_moves :
    let h := coupledRun oneLattice.toFixedCells backSys JNear (fun _ => 0)
    backSys.gen (h 0).1 p0 = 4 / 5 ∧ backSys.gen (h 1).1 p0 = 0 ∧ ¬ DoorShut backSys := by
  intro h
  have a0 : backSys.gen (h 0).1 p0 = 4 / 5 := falloff_JNear_p0
  have a1 : backSys.gen (h 1).1 p0 = 0 := by
    show falloffGen (JNear.reweight fun _ => (0 : ℝ)) p0 = 0
    rw [falloff_reweight_p0 JNear rfl]; norm_num
  refine ⟨a0, a1, fun hK => ?_⟩
  have := doorShut_field_const hK (coupledRun_follows oneLattice.toFixedCells backSys JNear
    (fun _ => 0)) 1
  have := congrFun this p0
  rw [a1, a0] at this
  norm_num at this

/-! ## 4. The weak loop: one settled state, and every history returns to it -/

section WeakLoop

variable {Label E Inn : Type*}

/-- ADDED candidate encoding, adopts nothing. **A settled state** of a coupled system: innards and
state that one coupled step leaves as they are. Hypothesis: none; a tool only. Test: none needed. -/
def Settled (F : FixedCells Label ℕ) (K : Coupled Label E Inn) (x : Inn × (Label → E)) : Prop :=
  coupledStep F K x = x

/-- ADDED candidate encoding, adopts nothing. **The weak loop**: one coupled step (innards to field
to state to innards) shrinks the separation of any two joint states by a fixed factor `k < 1`
(Mathlib's `ContractingWith`). Hypothesis (**weak loop**): disturbances of the outside, carried
into the inside and back out, die out. Test: perturb the outside briefly and see it return to the
same settled state (`weakLoop_perturb_return`); two settled states, or a disturbance that leaves a
lasting change, refute it (`weakLoop_unique_settled`). The predicate is a sufficient condition
for that hypothesis (one-step contraction in the sup metric); the converse fails; the only instance
is the scalar `scalarLoop`. -/
def WeakLoop [MetricSpace Inn] [MetricSpace E] [Fintype Label] (F : FixedCells Label ℕ)
    (K : Coupled Label E Inn) (k : NNReal) : Prop :=
  ContractingWith k (coupledStep F K)

variable [MetricSpace Inn] [MetricSpace E] [Fintype Label] [CompleteSpace Inn] [CompleteSpace E]
  [Nonempty Inn] [Nonempty E] {F : FixedCells Label ℕ} {K : Coupled Label E Inn} {k : NNReal}

/-- ADDED candidate encoding, adopts nothing. The settled state of a weak loop (Banach's fixed
point). Hypothesis: weak loop. Test: as for `WeakLoop`. -/
def settledState (h : WeakLoop F K k) : Inn × (Label → E) := ContractingWith.fixedPoint _ h

/-- **A weak loop has a settled state.** -/
theorem weakLoop_settled (h : WeakLoop F K k) : Settled F K (settledState h) :=
  ContractingWith.fixedPoint_isFixedPt h

/-- **Exactly one**: every settled state is the settled state (so no lock-in, no history-decided
choice between settled states). -/
theorem weakLoop_unique_settled (h : WeakLoop F K k) {x : Inn × (Label → E)}
    (hx : Settled F K x) : x = settledState h :=
  ContractingWith.fixedPoint_unique h hx

/-- **Every history approaches it**: the coupled run from any start converges to the settled
state. -/
theorem weakLoop_converges (h : WeakLoop F K k) (i0 : Inn) (σ0 : Label → E) :
    Tendsto (fun n => coupledRun F K i0 σ0 n) atTop (𝓝 (settledState h)) := by
  simp only [coupledRun_eq_iterate]
  exact ContractingWith.tendsto_iterate_fixedPoint h _

omit [CompleteSpace Inn] [CompleteSpace E] [Nonempty Inn] [Nonempty E] in
/-- **Perturb and see return.** Two coupled runs from any two starts (for instance a settled state
and a disturbed copy of it) are at most `k ^ n` times their starting separation apart at moment
`n`. -/
theorem weakLoop_perturb_return (h : WeakLoop F K k) (i0 i1 : Inn) (σ0 σ1 : Label → E) (n : ℕ) :
    dist (coupledRun F K i0 σ0 n) (coupledRun F K i1 σ1 n) ≤ k ^ n * dist (i0, σ0) (i1, σ1) := by
  simp only [coupledRun_eq_iterate]
  have := (h.2.iterate n).dist_le_mul (i0, σ0) (i1, σ1)
  simpa [NNReal.coe_pow] using this

end WeakLoop

/-! ### A concrete weak loop: one scalar weight at a fixed place inside the cone -/

/-- ADDED, witness only, adopts nothing. **A scalar loop**: the innards are one weight `w` on the
fixed point `qLeft` inside the cone (a quarter from the axis at half height); the field is the
fall-off field; the one fixed place reads it (`readResp`); the update sets the weight to `a` times
the state plus a steady inflow `b`. Hypothesis (**weak loop**, in this form, when `|a| ≤ 4/5`):
as for `WeakLoop`. Test: as for `WeakLoop`. Not put forward. -/
def scalarLoop (a b : ℝ) : Coupled Unit ℝ ℝ :=
  ⟨fun w => falloffGen (JNear.reweight fun _ => w), readResp, fun _ e => a * e () + b⟩

lemma dist_unit_fun (f g : Unit → ℝ) : dist f g = dist (f ()) (g ()) := by
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).2 fun u => by cases u; rfl
  · exact dist_le_pi_dist f g ()

theorem scalarLoop_step (a b : ℝ) (x : ℝ × (Unit → ℝ)) :
    coupledStep oneLattice.toFixedCells (scalarLoop a b) x =
      (a * x.2 () + b, fun _ => x.1 * (4 / 5)) := by
  simp only [coupledStep, scalarLoop, readResp]
  congr 1
  funext l
  exact falloff_reweight_p0 JNear rfl x.1

/-- ADDED, a tool only, adopts nothing: the factor 4/5 as a non-negative real. Hypothesis: none. -/
def k45 : NNReal := ⟨4 / 5, by norm_num⟩

theorem k45_coe : (k45 : ℝ) = 4 / 5 := rfl

/-- **The scalar loop is a weak loop** with factor 4/5 whenever `|a| ≤ 4/5`: the one-step gain from
weight to state is 4/5 (the fall-off kernel at the place) and from state to weight is `|a|`. -/
theorem scalarLoop_weak {a : ℝ} (ha : |a| ≤ 4 / 5) (b : ℝ) :
    WeakLoop oneLattice.toFixedCells (scalarLoop a b) k45 := by
  refine ⟨by rw [← NNReal.coe_lt_coe, k45_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [scalarLoop_step, scalarLoop_step, k45_coe]
  simp only [Prod.dist_eq, dist_unit_fun, Real.dist_eq]
  have hx : |x.1 - y.1| ≤ max |x.1 - y.1| |x.2 () - y.2 ()| := le_max_left _ _
  have hy : |x.2 () - y.2 ()| ≤ max |x.1 - y.1| |x.2 () - y.2 ()| := le_max_right _ _
  apply max_le
  · rw [show a * x.2 () + b - (a * y.2 () + b) = a * (x.2 () - y.2 ()) by ring, abs_mul]
    calc |a| * |x.2 () - y.2 ()| ≤ 4 / 5 * |x.2 () - y.2 ()| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ 4 / 5 * max |x.1 - y.1| |x.2 () - y.2 ()| := by gcongr
  · rw [show x.1 * (4 / 5) - y.1 * (4 / 5) = 4 / 5 * (x.1 - y.1) by ring, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    gcongr

/-- **Its one settled state**, explicitly: weight `5b / (5 - 4a)` and state `4b / (5 - 4a)`. For
`a = 1/2, b = 1`: weight 5/3, state 4/3. -/
theorem scalarLoop_settled {a : ℝ} (ha : |a| ≤ 4 / 5) (b : ℝ) :
    settledState (scalarLoop_weak ha b) = (5 * b / (5 - 4 * a), fun _ => 4 * b / (5 - 4 * a)) := by
  have hne : 5 - 4 * a ≠ 0 := by
    have := (abs_le.1 ha).2; intro h; linarith
  symm
  apply weakLoop_unique_settled
  show coupledStep _ _ _ = _
  rw [scalarLoop_step]
  simp only
  congr 1
  · have hc := mul_inv_cancel₀ hne
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-b) * hc
  · funext _; ring

theorem scalarLoop_example_settled :
    settledState (scalarLoop_weak (a := 1 / 2) (abs_le.2 ⟨by norm_num, by norm_num⟩) 1) =
      (5 / 3, fun _ => 4 / 3) := by
  rw [scalarLoop_settled (abs_le.2 ⟨by norm_num, by norm_num⟩)]; congr 1 <;> norm_num

/-! ## 5. Dormancy: none without carried state; three labelled shapes with it -/

section Dormancy

variable {X : Type*}

/-- ADDED candidate encoding, adopts nothing. **A quiet stretch, then a trigger**: input 0 at the
`q` moments before moment `q`, the trigger `τ` at moment `q`, 0 after. The input is an outside
event added to the step law (`ConeField.Coupled` has no input of its own). Hypothesis: none; a
tool only. Test: none needed. -/
def quietThen (q : ℕ) (τ : ℝ) : ℕ → ℝ := fun n => if n = q then τ else 0

/-- ADDED candidate encoding, adopts nothing. **The response after a quiet of length `q`**: the
reading `read` of the state one moment after the trigger, for the step law `step` (the joint state
`X` may be innards and places together) from the start `x0`. Hypothesis: none; a tool only. -/
def responseAfter (step : X → ℝ → X) (read : X → ℝ) (x0 : X) (τ : ℝ) (q : ℕ) : ℝ :=
  read (lawRun step (quietThen q τ) x0 (q + 1))

/-- ADDED candidate encoding, adopts nothing. **No carried state**: the next joint state is a
function of the present input alone, in the innards and at the places (DELIBERATION §4, item 4).
Hypothesis (**memoryless**): nothing is carried from one moment to the next. Test: any dependence
of the response on the length of the quiet refutes it (`memoryless_no_dormancy`). -/
def Memoryless (step : X → ℝ → X) : Prop := ∀ x x' u, step x u = step x' u

/-- **No dormancy without carried state.** Under a memoryless step law, the response to a trigger
is the same whatever the length of the quiet before it and whatever the start. Near-definitional:
`Memoryless` says the next state ignores the present one. -/
theorem memoryless_no_dormancy {step : X → ℝ → X} (h : Memoryless step) (read : X → ℝ)
    (x0 x1 : X) (τ : ℝ) (q q' : ℕ) :
    responseAfter step read x0 τ q = responseAfter step read x1 τ q' := by
  have e : ∀ q, quietThen q τ q = τ := fun q => by simp [quietThen]
  show read (step _ (quietThen q τ q)) = read (step _ (quietThen q' τ q'))
  rw [e, e, h _ (lawRun step (quietThen q' τ) x1 q')]

/-- **Corollary: dormancy needs carried state.** If the response depends on the length of the
quiet, the step law carries state from one moment to the next. Near-definitional: `Memoryless`
says the next state ignores the present one. -/
theorem dormancy_needs_memory {step : X → ℝ → X} (read : X → ℝ) (x0 : X) (τ : ℝ) {q q' : ℕ}
    (hne : responseAfter step read x0 τ q ≠ responseAfter step read x0 τ q') :
    ¬ Memoryless step :=
  fun h => hne (memoryless_no_dormancy h read x0 x0 τ q q')

/-- ADDED candidate encoding, adopts nothing. **A hidden part and a shown part**: during quiet the
hidden part `h` moves by `quiet` and nothing shows (shown part 0); at a trigger `u ≠ 0` the shown
part is `u * gain h` and the hidden part becomes `after h`. Whether the hidden part is kept in the
innards (dormant pressure) or at outer places (dormant excitement) is not encoded. Hypothesis:
something changes during quiet time and shows only at a later event. Test: the shape of the
response against the length of quiet (`stored_charge`, `recovery`, `fading_memory`). -/
def hiddenStep (quiet after gain : ℝ → ℝ) : ℝ × ℝ → ℝ → ℝ × ℝ := fun x u =>
  if u = 0 then (quiet x.1, 0) else (after x.1, u * gain x.1)

lemma hidden_quiet (quiet after gain : ℝ → ℝ) (h0 : ℝ) (q τ : ℝ) (Q : ℕ) :
    ∀ n, n ≤ Q → lawRun (hiddenStep quiet after gain) (quietThen Q τ) (h0, q) n =
      if n = 0 then (h0, q) else (quiet^[n] h0, 0) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hne : n ≠ Q := by omega
    simp only [lawRun, quietThen, hne, ite_false, hiddenStep, ite_true]
    rw [ih (by omega)]
    split_ifs <;> simp_all [Function.iterate_succ_apply']

/-- The response after a quiet of length `q` is the trigger times the gain of the hidden part after
`q` quiet moments. -/
theorem hidden_response (quiet after gain : ℝ → ℝ) (h0 : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (q : ℕ) :
    responseAfter (hiddenStep quiet after gain) Prod.snd (h0, 0) τ q = τ * gain (quiet^[q] h0) := by
  unfold responseAfter
  rw [lawRun, hidden_quiet quiet after gain h0 0 τ q q le_rfl]
  simp only [quietThen, ite_true, hiddenStep, hτ, ite_false]
  split_ifs with hq
  · subst hq; rfl
  · rfl

/-- ADDED, witness only, adopts nothing. **Stored charge** (DELIBERATION D1): the hidden part gains
1/50 per quiet moment and the response is the trigger times (1 + stored charge); it is released to
0 at the trigger. Hypothesis: dormant pressure (or excitement) builds during quiet. Test: the
response grows without bound with the length of quiet. Toy numbers, not data. -/
def chargeStep : ℝ × ℝ → ℝ → ℝ × ℝ := hiddenStep (fun h => h + 1 / 50) (fun _ => 0) (fun h => 1 + h)

theorem charge_iterate (q : ℕ) : (fun h : ℝ => h + 1 / 50)^[q] 0 = q / 50 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

/-- **Stored charge: the response grows with quiet, without bound.** From a fresh start, the
response to a trigger `τ > 0` after `q` quiet moments is `τ (1 + q/50)`: strictly increasing in
`q` and exceeding any bound. -/
theorem stored_charge {τ : ℝ} (hτ : 0 < τ) :
    (∀ q, responseAfter chargeStep Prod.snd (0, 0) τ q = τ * (1 + q / 50)) ∧
      StrictMono (responseAfter chargeStep Prod.snd (0, 0) τ) ∧
      ∀ M : ℝ, ∃ q, M < responseAfter chargeStep Prod.snd (0, 0) τ q := by
  have hr : ∀ q, responseAfter chargeStep Prod.snd (0, 0) τ q = τ * (1 + q / 50) := fun q => by
    rw [chargeStep, hidden_response _ _ _ _ hτ.ne', charge_iterate]
  refine ⟨hr, fun q q' hq => ?_, fun M => ?_⟩
  · rw [hr, hr]
    have : (q : ℝ) < q' := by exact_mod_cast hq
    gcongr
  · obtain ⟨q, hq⟩ := exists_nat_gt (50 * M / τ)
    refine ⟨q, ?_⟩
    rw [hr]
    have : 50 * M < q * τ := by rwa [div_lt_iff₀ hτ] at hq
    nlinarith

/-- ADDED, witness only, adopts nothing. **Recovery after exhaustion** (DELIBERATION D4): the
hidden part is susceptibility; it recovers half of its remaining gap to 1 per quiet moment, the
response is the trigger times the susceptibility, and the trigger exhausts it to 0. Hypothesis:
after a surge, responsiveness returns with rest. Test: the response rises with quiet to a ceiling
no higher than a fresh response. Toy numbers, not data. -/
def recoveryStep : ℝ × ℝ → ℝ → ℝ × ℝ := hiddenStep (fun s => (1 + s) / 2) (fun _ => 0) id

theorem recovery_iterate (q : ℕ) : (fun s : ℝ => (1 + s) / 2)^[q] 0 = 1 - (1 / 2) ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', ih]; ring

/-- **Recovery: the response rises with quiet to a ceiling.** Just after a surge (susceptibility
0), the response to a trigger `τ > 0` after `q` quiet moments is `τ (1 - (1/2)^q)`: strictly
increasing in `q`, always below the fresh response `τ`, and tending to it. -/
theorem recovery {τ : ℝ} (hτ : 0 < τ) :
    (∀ q, responseAfter recoveryStep Prod.snd (0, 0) τ q = τ * (1 - (1 / 2) ^ q)) ∧
      StrictMono (responseAfter recoveryStep Prod.snd (0, 0) τ) ∧
      (∀ q, responseAfter recoveryStep Prod.snd (0, 0) τ q < τ) ∧
      Tendsto (responseAfter recoveryStep Prod.snd (0, 0) τ) atTop (𝓝 τ) := by
  have hr : ∀ q, responseAfter recoveryStep Prod.snd (0, 0) τ q = τ * (1 - (1 / 2) ^ q) :=
    fun q => by rw [recoveryStep, hidden_response _ _ _ _ hτ.ne', recovery_iterate]; rfl
  refine ⟨hr, fun q q' hq => ?_, fun q => ?_, ?_⟩
  · rw [hr, hr]
    have : ((1 : ℝ) / 2) ^ q' < (1 / 2) ^ q := pow_lt_pow_right_of_lt_one₀ (by norm_num)
      (by norm_num) hq
    nlinarith
  · rw [hr]; have : 0 < ((1 : ℝ) / 2) ^ q := by positivity
    nlinarith
  · have : Tendsto (fun q : ℕ => τ * (1 - ((1 : ℝ) / 2) ^ q)) atTop (𝓝 (τ * (1 - 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_sub 1).const_mul τ
    rw [sub_zero, mul_one] at this
    exact this.congr fun q => (hr q).symm

/-- ADDED, witness only, adopts nothing. **Fading memory of an earlier episode** (DELIBERATION D3):
the hidden part is a trace that halves per quiet moment; the response is the trigger times
(1 + trace). Hypothesis: an earlier episode leaves a trace that boosts a later one. Test: the boost
falls with the length of quiet and is absent with no earlier episode. Toy numbers, not data. -/
def memoryStep : ℝ × ℝ → ℝ → ℝ × ℝ := hiddenStep (fun m => m / 2) id (fun m => 1 + m)

theorem memory_iterate (m : ℝ) (q : ℕ) : (fun m : ℝ => m / 2)^[q] m = m * (1 / 2) ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', ih]; ring

/-- **Fading memory: the response falls with quiet, and equals fresh with no earlier episode.**
With a trace `m > 0` left by an earlier episode, the response to `τ > 0` after `q` quiet moments
is `τ (1 + m (1/2)^q)`, strictly decreasing in `q`; with no earlier episode (`m = 0`) it is `τ`
for every `q`. -/
theorem fading_memory {τ : ℝ} (hτ : 0 < τ) {m : ℝ} (hm : 0 < m) :
    (∀ q, responseAfter memoryStep Prod.snd (m, 0) τ q = τ * (1 + m * (1 / 2) ^ q)) ∧
      StrictAnti (responseAfter memoryStep Prod.snd (m, 0) τ) ∧
      ∀ q, responseAfter memoryStep Prod.snd (0, 0) τ q = τ := by
  have hr : ∀ m q, responseAfter memoryStep Prod.snd (m, 0) τ q = τ * (1 + m * (1 / 2) ^ q) :=
    fun m q => by rw [memoryStep, hidden_response _ _ _ _ hτ.ne', memory_iterate]
  refine ⟨hr m, fun q q' hq => ?_, fun q => by rw [hr]; ring⟩
  rw [hr, hr]
  have : ((1 : ℝ) / 2) ^ q' < (1 / 2) ^ q := pow_lt_pow_right_of_lt_one₀ (by norm_num)
    (by norm_num) hq
  have : m * ((1 : ℝ) / 2) ^ q' < m * (1 / 2) ^ q := mul_lt_mul_of_pos_left this hm
  nlinarith

/-- The three shapes are not memoryless (each response depends on the length of quiet). -/
theorem witnesses_carry_state :
    ¬ Memoryless chargeStep ∧ ¬ Memoryless recoveryStep ∧ ¬ Memoryless memoryStep := by
  refine ⟨dormancy_needs_memory Prod.snd (0, 0) 1 (q := 0) (q' := 1) ?_,
    dormancy_needs_memory Prod.snd (0, 0) 1 (q := 0) (q' := 1) ?_,
    dormancy_needs_memory Prod.snd (1, 0) 1 (q := 0) (q' := 1) ?_⟩
  · exact ((stored_charge one_pos).2.1 zero_lt_one).ne
  · exact ((recovery one_pos).2.1 zero_lt_one).ne
  · exact ((fading_memory one_pos one_pos).2.1 zero_lt_one).ne'

end Dormancy

/-! ## 6. Accretion is a ratchet; with decay it need not be -/

section Accretion

variable {Label E ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. **Accretion** (DELIBERATION I2): the update keeps the
innards' places and never lowers a weight. New facts are read as places already present with
weight 0 that gain weight (the type of places is fixed). Hypothesis: what the outside expresses is
written into the inside and stays. Test: any fall of a weight, or of the total weight, refutes it
(`accretion_total_monotone`). The predicate encodes only the "stays" half: weights never fall
(`upd = id` satisfies it); no accreting example that reads the state is given. -/
def Accretes (upd : Innards ι → (Label → E) → Innards ι) : Prop :=
  ∀ I e, (upd I e).q = I.q ∧ ∀ i, I.w i ≤ (upd I e).w i

/-- **Pure accretion is a ratchet**: the total weight never decreases along any coupled history. -/
theorem accretion_total_monotone {F : FixedCells Label ℕ} {K : Coupled Label E (Innards ι)}
    (hK : Accretes K.upd) (I0 : Innards ι) (σ0 : Label → E) :
    Monotone fun n => totalWeight (coupledRun F K I0 σ0 n).1 := by
  refine monotone_nat_of_le_succ fun n => ?_
  show ∑ i, (coupledRun F K I0 σ0 n).1.w i ≤ ∑ i, (K.upd _ _).w i
  exact Finset.sum_le_sum fun i _ => (hK _ _).2 i

/-- **And the field never decreases at any point**, for any kernel generator with a non-negative
kernel. -/
theorem accretion_field_monotone {F : FixedCells Label ℕ} {K : Coupled Label E (Innards ι)}
    (hK : Accretes K.upd) {Kern : Point → Point → ℝ} (hKern : ∀ p q, 0 ≤ Kern p q)
    (hgen : K.gen = kernelGen Kern) (I0 : Innards ι) (σ0 : Label → E) (p : Point) :
    Monotone fun n => K.gen (coupledRun F K I0 σ0 n).1 p := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [hgen]
  show ∑ i, _ * Kern p ((coupledRun F K I0 σ0 n).1.q i) ≤ ∑ i, (K.upd _ _).w i * Kern p ((K.upd _ _).q i)
  rw [(hK _ _).1]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hK _ _).2 i) (hKern _ _)

/-- The fall-off field has a non-negative kernel, so under pure accretion it never decreases at any
point. -/
theorem accretion_falloff_monotone {F : FixedCells Label ℕ} {K : Coupled Label E (Innards ι)}
    (hK : Accretes K.upd) (hgen : K.gen = falloffGen) (I0 : Innards ι) (σ0 : Label → E)
    (p : Point) : Monotone fun n => K.gen (coupledRun F K I0 σ0 n).1 p :=
  accretion_field_monotone hK (fun p q => (invSq_decays.1 _ (sep_nonneg p q)).le) hgen I0 σ0 p

end Accretion

/-- ADDED, witness only, adopts nothing. **Accretion with decay**: every weight halves and gains
1/10 per moment. Hypothesis (DELIBERATION I2 with I5): the inside takes in expression and also
forgets. Test: the total weight can fall. Not put forward. -/
def decaySys : Coupled Unit ℝ (Innards Unit) :=
  ⟨falloffGen, readResp, fun I _ => I.reweight fun i => I.w i / 2 + 1 / 10⟩

/-- **With decay the ratchet fails**: from `JNear` (weight 1) the total weight falls from 1 to 3/5
in one moment, so the update is not pure accretion. A sharpness witness: it shows that the
hypothesis of `accretion_total_monotone` cannot be dropped; it is not a finding about the inside. -/
theorem decay_not_ratchet :
    totalWeight (coupledRun oneLattice.toFixedCells decaySys JNear (fun _ => 0) 0).1 = 1 ∧
      totalWeight (coupledRun oneLattice.toFixedCells decaySys JNear (fun _ => 0) 1).1 = 3 / 5 ∧
      ¬ Accretes decaySys.upd := by
  refine ⟨by simp [totalWeight, coupledRun, JNear], ?_, fun h => ?_⟩
  · simp [totalWeight, coupledRun, decaySys, Innards.reweight, JNear]; norm_num
  · have := (h JNear (fun _ => 0)).2 ()
    simp [decaySys, Innards.reweight, JNear] at this
    norm_num at this

/-! ## 7. A is untouched -/

section AUntouched

variable {Label E Inn Ax : Type*}

/-- ADDED candidate encoding, adopts nothing. **A carried alongside a coupled history**: a family
of coupled systems, one for each axiom (anything at all may depend on A), stepped with A carried
along. Hypothesis: none; a tool only (it gives A a place in the state so that "no step changes A"
can be stated). Test: none needed. -/
def stepWithA (F : FixedCells Label ℕ) (K : Ax → Coupled Label E Inn)
    (x : Ax × (Inn × (Label → E))) : Ax × (Inn × (Label → E)) :=
  (x.1, coupledStep F (K x.1) x.2)

/-- **A is untouched.** However the coupled systems depend on A, every iterate of the step keeps A
as it was, and the rest is the coupled run under that A. Near-definitional: `stepWithA` keeps A
outside the updatable state by construction; this is a modelling convention, not a result (an A
placed inside `Inn` could be changed by an update). -/
theorem A_untouched (F : FixedCells Label ℕ) (K : Ax → Coupled Label E Inn) (a : Ax) (i0 : Inn)
    (σ0 : Label → E) (n : ℕ) :
    (stepWithA F K)^[n] (a, (i0, σ0)) = (a, coupledRun F (K a) i0 σ0 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, coupledRun_eq_iterate, coupledRun_eq_iterate,
      Function.iterate_succ_apply']
    rfl

/-- **The cone is untouched**: along every coupled history with innards of the `ConeField` form,
every fact sits in the one fixed `cone` at every moment, whatever the update. (The membership is
carried by `Innards`; the cone takes no argument.) That the type `Innards` keeps every fact in the
cone is an assumption on interior dynamics. -/
theorem cone_untouched {ι : Type*} (F : FixedCells Label ℕ) (K : Coupled Label E (Innards ι))
    (I0 : Innards ι) (σ0 : Label → E) (n : ℕ) (i : ι) :
    (coupledRun F K I0 σ0 n).1.q i ∈ cone :=
  (coupledRun F K I0 σ0 n).1.q_mem i

end AUntouched

/-! ## 8. Lock-in (a labelled one-number witness; the contrast with §4) -/

/-- ADDED, witness only, adopts nothing. **A bounded strong loop**: next = `2 · now + push`,
clipped to `[-1, 1]` (gain 2, a ceiling and a floor). Hypothesis (**lock-in**): a strong positive
loop with a ceiling has two settled states and history decides between them. Test: a disturbance
that is removed leaves a lasting change; the forward and backward switching pushes differ. Toy
map, not a model of anything. -/
def lockStep (push x : ℝ) : ℝ := max (-1) (min 1 (2 * x + push))

/-- **Two settled states and hysteresis.** For every push in `[-1, 1]` both -1 and 1 are settled
(so a weak loop's uniqueness fails); low stays low until the push passes 1, high stays high until
it falls below -1: the forward switching push (above 1) and the backward one (below -1) differ. -/
theorem lock_in :
    (∀ p, p ∈ Icc (-1 : ℝ) 1 → lockStep p (-1) = -1 ∧ lockStep p 1 = 1) ∧
      (∀ p, 1 < p → lockStep p (-1) ≠ -1) ∧ (∀ p, p < -1 → lockStep p 1 ≠ 1) := by
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [lockStep]; rw [min_eq_right (by linarith [hp.2])]; exact max_eq_left (by linarith [hp.2])
  · simp only [lockStep]; rw [min_eq_left (by linarith [hp.1])]; norm_num
  · simp only [lockStep]; intro h
    have : -1 < min 1 (2 * -1 + p) := lt_min (by norm_num) (by linarith)
    have h2 : max (-1) (min 1 (2 * -1 + p)) = min 1 (2 * -1 + p) := max_eq_right this.le
    rw [h2] at h; linarith
  · simp only [lockStep]; intro h
    have : min 1 (2 * 1 + p) < 1 := min_lt_iff.2 (Or.inr (by linarith))
    have h2 : max (-1) (min 1 (2 * 1 + p)) < 1 := max_lt (by norm_num) this
    linarith

end

end ObeliskV1.InteriorDynamics
