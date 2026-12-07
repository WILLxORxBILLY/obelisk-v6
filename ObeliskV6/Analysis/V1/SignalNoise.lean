import ObeliskV6.Analysis.V1.CylinderModel

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/SignalNoise.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The same signal every time carries no information (candidate, adopts nothing)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its exhibit
(`noise_excites_opens_moves`) and the gated-slide inputs (`signalInputs`, `noiseInputs`) are about a
cell that moves under the gated slide; the information results (`Distinguishes`, `TimeConstant`,
`posterior_*`) move nothing. So these results describe cells that move, a basis W-090 withdrew. They
stand as mathematics under that assumption, not as theory; whether any of them can be re-read as a
change in what fixed places carry is not decided here (see `FixedCells`). This note changes no
statement, definition or proof.

**Note, 2026-11-11 (agent-written; Alpha Trion, a subagent of the Claude Code session 62d1a55c;
TC-037, W-092; tracker #133).** The cylinder in this file (cells [the owner's words; kept in the source repository] through
`CylinderModel.ModelCells` and `CylinderModel.twoCellsModel`) is the cylinder of W-088, which Will
replaced on 2026-11-11: [the owner's words; kept in the source repository] (W-092;
`theory/changes/TC-037-no-cylinder.md`). W-088 is superseded and the cylinder is no longer part of
the model. Where text below says a model cell is inside the cylinder, it records the status of
2026-11-10 and is kept as history. The cylinder bound (`ModelCells.inside_wall`) is an assumption
of the results that use it, not a rule of the model. The results stand as mathematics under that
assumption. This note changes no statement, definition, field, name, import or proof.

Session 62d1a55c, 2026-11-10, no tracker issue (Will's rules for this work do not use the
tracker). Run folder `records/runs/20261110-thread-into-lean/` (brief `brief.md`, results
`noise-RESULTS.md`). Outside the build root: build it with `lake build ObeliskV1.SignalNoise`; axioms
in `check/SignalNoiseAxioms.lean`.

## What is Will's

Turn 10 of the 2026-11-08/09 thread (`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`,
line 729; ledger row `dec-20261108-09-gemini-thread-his-statements`), verbatim:

> [the owner's words; kept in the source repository]

Turn 9 (same file, line 661), verbatim, the sentence this module uses:

> [the owner's words; kept in the source repository]

These are statements in a conversation, not approved claims; nothing here makes them claims.

**Not his, and not imported.** [the owner's words; kept in the source repository] answers a Gemini message which, among other things,
named [the owner's words; kept in the source repository]. That use of the word is
Gemini's and conflicts with W-082/W-083 (L2 is how strongly actors recognize A, given from
outside). Nothing here is called activation: excitation and the gate are not L2, and L2 does not
appear in this module.

## What is the agent's

Everything below the quotations: reading [the owner's words; kept in the source repository] as distinguishability (what some receiver
can tell apart), the receiver as an arbitrary function, the two readings of [the owner's words; kept in the source repository] (the same in every state of the sender; the same at every moment), the probabilistic form
by Mathlib's independence, the finite Bayes posterior, the receiver run, the signal law on a
stale factspace, the version-carrying channel feeding excitation in the gated slide, every witness
and every theorem. Every definition is an ADDED candidate encoding and adopts nothing.

**Two readings, side by side.** Which one [the owner's words; kept in the source repository] means is his to say; the
module proves what follows under each and chooses neither.
(a) *The same in every state of the sender*: the history a receiver gets does not depend on the
sender's state. Then no receiver distinguishes any two states (`const_channel_no_information`),
the history is independent of the state under every probability measure
(`const_history_indepFun`), and Bayes leaves every belief where it was (`posterior_eq_prior`).
(b) *The same at every moment*: every receiver's output is a function of the first signal alone
(`receiver_factors_first`); a once-only value can pass (`timeConstant_can_distinguish`: a sender
sending its own label every time is told apart from one sending another label); and nothing about
any change of the sender's state after the first moment passes: one sender that updates while its
signal stays the same looks to every receiver like that sender frozen at its first state
(`timeConstant_hides_change`, `recvRun_timeConstant_hides`). The link between them holds only
within one sender's run: along one run, (b) gives (a) for the states that sender passes through.
Across different senders it does not (the witness of `timeConstant_can_distinguish`).

**How strong the distinguishability results are.** [the owner's words; kept in the source repository] is defined here as being told
apart by some arbitrary function of the history, so the results of section 1 are close to
definitional: equal histories give equal outputs. They unpack the agent's definition; they are not
a Shannon theorem.

## Results (sections in file order)

1. Distinguishability: `not_distinguishes_of_eq`, `not_distinguishes_const`,
   `const_channel_no_information`, `exists_receiver_iff`; time-constant histories:
   `receiver_factors_first`, `distinguishes_first_ne`, `timeConstant_can_distinguish`,
   `timeConstant_hides_change`.
2. Probability: `const_history_indepFun`, `const_receiver_indepFun`, `receiver_indepFun` (random
   noise independent of the version gives every measurable receiver an output independent of it);
   `posterior_eq_prior`, `posterior_eq_prior_det`, `posterior_moves_example`. Mutual information is
   not in this Mathlib; independence and the posterior stand in for it.
3. Receivers and cells: `recvRun_congr`, `exists_sig_ne_of_recvRun_ne`, `recvRun_indep_of_version`,
   `enc_ne_of_tracks`, `recvRun_timeConstant_hides`; on a stale factspace: `FollowsSignal`,
   `held_eq_recvRun`, `held_indep_of_sender`, `held_tracks_needs_varying_channel`; witnesses on
   `twoCells` (inside the cylinder as `CylinderModel.twoCellsModel`): `quiet_pair` (the sender's
   versions differ, the receiver's do not) and `copy_pair` (a channel that varies with the version
   carries it).
4. Excitation versus information (T9): `excitation_strictMono_amp` (excitation responds to
   amplitude), `signalInputs_eq_of_const`, `gated_run_indep_of_version` (a channel constant in
   the sender's version leaves the whole gated run, gate and places, the same whatever the sender
   holds), and the exhibit `noise_excites_opens_moves`: a model cell (inside the cylinder) under a
   constant amplitude-1 signal has excitation 1 at every moment, a gate that rises strictly at every
   moment toward 1, a departure that falls strictly at every moment and tends to 0, and a held
   version that, under every receiver law, is the same whatever the sender holds. The held version
   is a separate receiver run on the same signal; it is not coupled to the gate or the place in
   this encoding (see the theorem's docstring).

**What is not shown.** That any law of Obelisk has the form used here; that persuasion is a
signal law; anything about L2, L3, V, the State Law or H1 (none is used or changed); anything
about drawings or drawn volumes (none is used). Mutual information in bits.
-/

namespace ObeliskV1.SignalNoise

open MeasureTheory ProbabilityTheory ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.SlideLaw
  ObeliskV1.CandidateLawFacts ObeliskV1.Factspace ObeliskV1.Expressionspace ObeliskV1.CylinderModel
  ObeliskV1.GatedSlide Set Filter Topology

noncomputable section

/-! ## 1. Information as distinguishability -/

section Distinguish

variable {W σ β : Type*}

/-- ADDED candidate encoding, adopts nothing. A channel `ch` gives, for each state `w` of the
world (a factspace version, a sender's state), the signal history `ch w : ℕ → σ` a receiver gets.
A receiver `R` is any function from signal histories to anything (a belief, a version, an action).
`R` distinguishes `w` from `w'` through `ch` when its outputs on the two histories differ. -/
def Distinguishes (R : (ℕ → σ) → β) (ch : W → ℕ → σ) (w w' : W) : Prop :=
  R (ch w) ≠ R (ch w')

/-- The same history in two states: no receiver distinguishes them. This is the universal-receiver
form: `R` is arbitrary, into any codomain `β`. Close to definitional (equal histories give equal
outputs). -/
theorem not_distinguishes_of_eq {ch : W → ℕ → σ} {w w' : W} (h : ch w = ch w')
    (R : (ℕ → σ) → β) : ¬ Distinguishes R ch w w' :=
  fun hd => hd (by rw [h])

/-- **The same constant signal in both states: no receiver distinguishes them.** -/
theorem not_distinguishes_const {ch : W → ℕ → σ} {w w' : W} {s : σ}
    (hw : ∀ n, ch w n = s) (hw' : ∀ n, ch w' n = s) (R : (ℕ → σ) → β) :
    ¬ Distinguishes R ch w w' :=
  not_distinguishes_of_eq (funext fun n => (hw n).trans (hw' n).symm) R

/-- **A channel sending the same signal every time, in every state, carries no information**: no
receiver distinguishes any two states. -/
theorem const_channel_no_information {ch : W → ℕ → σ} {s : σ} (h : ∀ w n, ch w n = s)
    (R : (ℕ → σ) → β) (w w' : W) : ¬ Distinguishes R ch w w' :=
  not_distinguishes_const (h w) (h w') R

/-- Information is exactly a difference of histories: some receiver (the identity) distinguishes
two states if and only if their histories differ. The existential pins the receiver's codomain to
`ℕ → σ` (witness `id`); the universal direction, for receivers into any codomain, is
`not_distinguishes_of_eq`. -/
theorem exists_receiver_iff {ch : W → ℕ → σ} {w w' : W} :
    (∃ R : (ℕ → σ) → (ℕ → σ), Distinguishes R ch w w') ↔ ch w ≠ ch w' :=
  ⟨fun ⟨R, hR⟩ he => not_distinguishes_of_eq he R hR, fun h => ⟨id, h⟩⟩

/-- ADDED candidate encoding, adopts nothing. A history that is the same signal at every moment. -/
def TimeConstant (h : ℕ → σ) : Prop := ∀ n, h n = h 0

theorem TimeConstant.eq_const {h : ℕ → σ} (hc : TimeConstant h) : h = fun _ => h 0 :=
  funext hc

/-- **Repetition adds nothing.** When every state's history is the same signal at every moment,
every receiver's output is a function of the first signal alone. -/
theorem receiver_factors_first {ch : W → ℕ → σ} (hc : ∀ w, TimeConstant (ch w))
    (R : (ℕ → σ) → β) (w : W) : R (ch w) = R (fun _ => ch w 0) :=
  congrArg R (hc w).eq_const

/-- With time-constant histories, a receiver distinguishes two states only if their first signals
differ. -/
theorem distinguishes_first_ne {ch : W → ℕ → σ} (hc : ∀ w, TimeConstant (ch w))
    {R : (ℕ → σ) → β} {w w' : W} (hd : Distinguishes R ch w w') : ch w 0 ≠ ch w' 0 := by
  intro h0
  apply hd
  rw [receiver_factors_first hc R w, receiver_factors_first hc R w', h0]

/-- A time-constant signal can still carry one value: the sender holding `b` sends `b` every time,
and the receiver reading the first signal tells `false` from `true`. So "the same signal every time"
carries no information only about what it does not vary with. -/
theorem timeConstant_can_distinguish :
    ∃ ch : Bool → ℕ → Bool, (∀ b, TimeConstant (ch b)) ∧
      Distinguishes (fun h : ℕ → Bool => h 0) ch false true :=
  ⟨fun b _ => b, fun _ _ => rfl, Bool.false_ne_true⟩

/-- **A time-constant signal hides every change of the sender's state.** A sender with state
history `v` sends `enc (v n)` at moment `n`. If that signal is the same at every moment, every
receiver gets from it exactly what it gets from a sender frozen at `v 0`: whether and when the
sender changed is invisible. -/
theorem timeConstant_hides_change {V : Type*} (enc : V → σ) (v : ℕ → V)
    (hc : TimeConstant (fun n => enc (v n))) (R : (ℕ → σ) → β) :
    R (fun n => enc (v n)) = R (fun n => enc ((fun _ => v 0) n)) :=
  congrArg R (funext fun n => hc n)

end Distinguish

/-! ## 2. The probabilistic form -/

section Probability

variable {Ω V σ β : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace σ]
  [MeasurableSpace β]

/-- **A constant signal history is independent of the sender's version**, whatever the version is
as a random quantity and under every probability measure. -/
theorem const_history_indepFun (μ : Measure Ω) [IsProbabilityMeasure μ] (ver : Ω → V) (s : σ) :
    IndepFun (fun _ : Ω => fun _ : ℕ => s) ver μ :=
  indepFun_const_left _ ver

omit [MeasurableSpace σ] in
/-- Every receiver's output on a constant history is independent of the version. -/
theorem const_receiver_indepFun (μ : Measure Ω) [IsProbabilityMeasure μ] (ver : Ω → V) (s : σ)
    (R : (ℕ → σ) → β) : IndepFun (fun _ : Ω => R fun _ : ℕ => s) ver μ :=
  indepFun_const_left _ ver

/-- **Noise in the random sense.** A signal history `X` that is random but independent of the
version gives every measurable receiver an output independent of the version. -/
theorem receiver_indepFun {μ : Measure Ω} {X : Ω → ℕ → σ} {ver : Ω → V} (hX : IndepFun X ver μ)
    {R : (ℕ → σ) → β} (hR : Measurable R) : IndepFun (fun ω => R (X ω)) ver μ :=
  hX.comp hR measurable_id

end Probability

section Bayes

variable {W σ : Type*} [Fintype W]

/-- ADDED candidate encoding, adopts nothing. The Bayes posterior over finitely many states `W`,
from the prior `p`, after the signal `s`, when `lik w s` is the chance of `s` in state `w`. -/
def posterior (p : W → ℝ) (lik : W → σ → ℝ) (s : σ) (w : W) : ℝ :=
  p w * lik w s / ∑ w', p w' * lik w' s

/-- **A channel whose law does not depend on the state leaves every belief where it was**: the
posterior after any signal that can occur is the prior. -/
theorem posterior_eq_prior {p : W → ℝ} (hp : ∑ w, p w = 1) {q : σ → ℝ} {s : σ} (hs : q s ≠ 0)
    (w : W) : posterior p (fun _ => q) s w = p w := by
  unfold posterior
  rw [← Finset.sum_mul, hp, one_mul, mul_div_assoc, div_self hs, mul_one]

/-- The deterministic case: the channel sends `s₀` in every state; after `s₀` the posterior is the
prior. -/
theorem posterior_eq_prior_det [DecidableEq σ] {p : W → ℝ} (hp : ∑ w, p w = 1) (s₀ : σ) (w : W) :
    posterior p (fun _ s => if s = s₀ then (1 : ℝ) else 0) s₀ w = p w :=
  posterior_eq_prior (q := fun s => if s = s₀ then (1 : ℝ) else 0) hp (by simp) w

/-- Not vacuous: a channel that sends the state itself moves an even prior on `Bool` to certainty. -/
theorem posterior_moves_example :
    posterior (fun _ : Bool => (1 / 2 : ℝ)) (fun w s => if s = w then (1 : ℝ) else 0) true true =
      1 := by
  simp [posterior]

end Bayes

/-! ## 3. Receivers and cells -/

section Receiver

variable {X σ V : Type*}

/-- ADDED candidate encoding, adopts nothing. A receiver's state run under a signal history:
`x 0 = x0`, `x (n+1) = upd n (x n) (sig n)`, for any update law `upd` (which may depend on the
moment and the receiver's own state in any way). -/
def recvRun (upd : ℕ → X → σ → X) (x0 : X) (sig : ℕ → σ) : ℕ → X
  | 0 => x0
  | n + 1 => upd n (recvRun upd x0 sig n) (sig n)

/-- The receiver's state at `n` depends on the signal history only through the signals before
`n`. -/
theorem recvRun_congr (upd : ℕ → X → σ → X) (x0 : X) {sig sig' : ℕ → σ} {n : ℕ}
    (h : ∀ k < n, sig k = sig' k) : recvRun upd x0 sig n = recvRun upd x0 sig' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [recvRun]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- A receiver's state differs between two runs only if some earlier signal differed. -/
theorem exists_sig_ne_of_recvRun_ne {upd : ℕ → X → σ → X} {x0 : X} {sig sig' : ℕ → σ} {n : ℕ}
    (h : recvRun upd x0 sig n ≠ recvRun upd x0 sig' n) : ∃ k < n, sig k ≠ sig' k := by
  by_contra hc
  exact h (recvRun_congr upd x0 fun k hk =>
    Classical.byContradiction fun hne => hc ⟨k, hk, hne⟩)

/-- **A channel constant in the sender's version: the receiver's run is the same function of time
whatever the sender holds.** The sender holds `vj n` at moment `n` and sends `enc n (vj n)`. -/
theorem recvRun_indep_of_version (upd : ℕ → X → σ → X) (x0 : X) {enc : ℕ → V → σ}
    (henc : ∀ n a b, enc n a = enc n b) (vj vj' : ℕ → V) :
    recvRun upd x0 (fun n => enc n (vj n)) = recvRun upd x0 (fun n => enc n (vj' n)) :=
  funext fun _ => recvRun_congr upd x0 fun k _ => henc k _ _

/-- **Persuasion that carries a version needs signals that differ with the version.** If the
receiver ends in different states under two sender histories, the signals differed at some
earlier moment. -/
theorem enc_ne_of_tracks {upd : ℕ → X → σ → X} {x0 : X} {enc : ℕ → V → σ} {vj vj' : ℕ → V}
    {n : ℕ}
    (h : recvRun upd x0 (fun n => enc n (vj n)) n ≠ recvRun upd x0 (fun n => enc n (vj' n)) n) :
    ∃ k < n, enc k (vj k) ≠ enc k (vj' k) :=
  exists_sig_ne_of_recvRun_ne h

/-- **An updating sender with a time-constant signal looks, to every receiver law, like a sender
that never changed.** -/
theorem recvRun_timeConstant_hides (upd : ℕ → X → σ → X) (x0 : X) (enc : V → σ) (v : ℕ → V)
    (hc : TimeConstant (fun n => enc (v n))) :
    recvRun upd x0 (fun n => enc (v n)) = recvRun upd x0 (fun _ => enc (v 0)) :=
  timeConstant_hides_change enc v hc (recvRun upd x0)

end Receiver

/-! ### On a stale factspace -/

section Factspace

variable {Label σ V V' : Type*}

/-- ADDED candidate encoding, adopts nothing. In the stale factspace `S`, cell `i`'s held version
follows the signals from cell `j` through the update law `upd` and the channel `enc`:
`held i (n+1) = upd n (held i n) (enc n (held j n))`. The agent's reading of "persuasion" as a
signal law; it is not L2 activation and not the gate. -/
def FollowsSignal {C : Cells Label ℕ} (S : StaleFactspace C V) (i j : Label)
    (upd : ℕ → ℕ → σ → ℕ) (enc : ℕ → ℕ → σ) : Prop :=
  ∀ n, S.held i (n + 1) = upd n (S.held i n) (enc n (S.held j n))

theorem held_eq_recvRun {C : Cells Label ℕ} {S : StaleFactspace C V} {i j : Label}
    {upd : ℕ → ℕ → σ → ℕ} {enc : ℕ → ℕ → σ} (h : FollowsSignal S i j upd enc) (n : ℕ) :
    S.held i n = recvRun upd (S.held i 0) (fun n => enc n (S.held j n)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h n, ih]; rfl

/-- **If the signal channel from `j` to `i` is constant in `j`'s version, `i`'s held version is the
same function of time whatever `j` holds.** Two stale factspaces, possibly over different cell
histories and version contents, in which `i` follows `j` through the same law and channel and
starts at the same version. -/
theorem held_indep_of_sender {C C' : Cells Label ℕ} {S : StaleFactspace C V}
    {S' : StaleFactspace C' V'} {i j : Label} {upd : ℕ → ℕ → σ → ℕ} {enc : ℕ → ℕ → σ}
    (h : FollowsSignal S i j upd enc) (h' : FollowsSignal S' i j upd enc)
    (henc : ∀ n a b, enc n a = enc n b) (h0 : S.held i 0 = S'.held i 0) (n : ℕ) :
    S.held i n = S'.held i n := by
  rw [held_eq_recvRun h, held_eq_recvRun h', h0,
    recvRun_indep_of_version upd _ henc (S.held j) (S'.held j)]

/-- **Contrapositive.** If `i` ends at different versions in two such factspaces, the channel
sent different signals at some earlier moment: `j`'s versions differed there and the channel told
them apart. -/
theorem held_tracks_needs_varying_channel {C C' : Cells Label ℕ} {S : StaleFactspace C V}
    {S' : StaleFactspace C' V'} {i j : Label} {upd : ℕ → ℕ → σ → ℕ} {enc : ℕ → ℕ → σ}
    (h : FollowsSignal S i j upd enc) (h' : FollowsSignal S' i j upd enc)
    (h0 : S.held i 0 = S'.held i 0) {n : ℕ} (hne : S.held i n ≠ S'.held i n) :
    ∃ k < n, S.held j k ≠ S'.held j k ∧ enc k (S.held j k) ≠ enc k (S'.held j k) := by
  rw [held_eq_recvRun h, held_eq_recvRun h', h0] at hne
  obtain ⟨k, hk, he⟩ := enc_ne_of_tracks hne
  exact ⟨k, hk, fun e => he (by rw [e]), he⟩

end Factspace

/-! ### Witnesses on two cells inside the cylinder -/

section Witness

variable {V : Type*}

/-- ADDED candidate encoding, adopts nothing. Over `twoCells`: factspace moves one version per
moment, and every cell holds version 0 forever (`frozenAt0`); no cell is persuaded. -/
def frozenSF (version : ℕ → V) : StaleFactspace twoCells V :=
  frozenAt0 twoCells version id monotone_id (fun _ _ => False)

/-- **The sender's versions differ, the receiver's do not.** Receiver `false`, sender `true`, a
channel that sends `()` every time and the law "keep your version". In `twoCellsSF` the sender is
current at every moment; in `frozenSF` it holds version 0 forever. Both follow the signal law, the
sender's held versions differ at moment 1, and the receiver's are equal at every moment. -/
theorem quiet_pair (version : ℕ → V) :
    FollowsSignal (twoCellsSF version) false true (fun _ x _ => x) (fun _ _ => ()) ∧
      FollowsSignal (frozenSF version) false true (fun _ x _ => x) (fun _ _ => ()) ∧
      (twoCellsSF version).held true 1 ≠ (frozenSF version).held true 1 ∧
      ∀ n, (twoCellsSF version).held false n = (frozenSF version).held false n := by
  have h1 : FollowsSignal (twoCellsSF version) false true (fun _ x _ => x) (fun _ _ => ()) :=
    fun _ => rfl
  have h2 : FollowsSignal (frozenSF version) false true (fun _ x _ => x) (fun _ _ => ()) :=
    fun _ => rfl
  refine ⟨h1, h2, ?_, held_indep_of_sender h1 h2 (fun _ _ _ => rfl) rfl⟩
  show (1 : ℕ) ≠ 0
  norm_num

/-- ADDED candidate encoding, adopts nothing. Over `twoCells`: factspace moves one version per
moment; the sender `true` is current; the receiver `false` holds the version the sender held one
moment earlier (`n - 1`); every cell is persuaded at every moment. -/
def copySF (version : ℕ → V) : StaleFactspace twoCells V where
  version := version
  cur := id
  cur_mono := monotone_id
  held := fun l n => if l then n else n - 1
  held_le_cur := fun l n => by cases l <;> simp
  persuaded := fun _ _ => True
  law := fun _ _ _ => trivial

/-- **A channel that varies with the version carries it.** Channel "send your version", law
"take the version received". In `copySF` the receiver follows a current sender; in `frozenSF` it
follows a sender frozen at 0. The receiver's held versions differ at moment 2. -/
theorem copy_pair (version : ℕ → V) :
    FollowsSignal (copySF version) false true (fun _ _ s => s) (fun _ v => v) ∧
      FollowsSignal (frozenSF version) false true (fun _ _ s => s) (fun _ v => v) ∧
      (copySF version).held false 2 ≠ (frozenSF version).held false 2 := by
  refine ⟨fun n => ?_, fun _ => rfl, ?_⟩
  · show n + 1 - 1 = n
    omega
  · show (2 - 1 : ℕ) ≠ 0
    norm_num

end Witness

/-! ## 4. Excitation versus information (T9) -/

/-- **Excitation responds to amplitude**: with `1 + κπ·nAll > 0`, the excitation of
`CandidateLawFacts.excitation` is strictly increasing in the amplitude `I`. -/
theorem excitation_strictMono_amp {lit κπ nAll : ℝ} (h : 0 < 1 + κπ * nAll) :
    StrictMono (fun I => excitation lit I κπ nAll) := by
  intro a b hab
  simp only [excitation]
  exact mul_lt_mul_of_pos_right (by linarith) h

section Gated

variable {Label V : Type*}

/-- ADDED candidate encoding, adopts nothing. Gate inputs whose excitation is read from a signal
sent by a sender holding the version history `vj`: cell `l` at moment `n` receives the amplitude
`amp l n (vj n)` and its excitation is `excitation (lit l n) (amp l n (vj n)) κπ (nAll l n)`
(`CandidateLawFacts.excitation`); every other input is `base`'s. -/
def signalInputs (base : GateInputs Label) (lit nAll : Label → ℕ → ℝ) (κπ : ℝ)
    (amp : Label → ℕ → V → ℝ) (vj : ℕ → V) : GateInputs Label :=
  { base with E := fun l n => excitation (lit l n) (amp l n (vj n)) κπ (nAll l n) }

/-- An amplitude constant in the sender's version gives the same inputs whatever the sender
holds. -/
theorem signalInputs_eq_of_const {base : GateInputs Label} {lit nAll : Label → ℕ → ℝ} {κπ : ℝ}
    {amp : Label → ℕ → V → ℝ} (hamp : ∀ l n a b, amp l n a = amp l n b) (vj vj' : ℕ → V) :
    signalInputs base lit nAll κπ amp vj = signalInputs base lit nAll κπ amp vj' := by
  unfold signalInputs
  congr 1
  funext l n
  rw [hamp l n (vj n) (vj' n)]

/-- **A channel constant in the sender's version leaves the whole gated run the same whatever the
sender holds**: presence, every gate value and every present place agree at every moment, for two
runs from the same start under two sender histories. -/
theorem gated_run_indep_of_version {base : GateInputs Label} {lit nAll : Label → ℕ → ℝ} {κπ : ℝ}
    {amp : Label → ℕ → V → ℝ} (hamp : ∀ l n a b, amp l n a = amp l n b) {vj vj' : ℕ → V}
    {C C' : Cells Label ℕ} {π π' : Label → ℕ → ℝ}
    (h : FollowsGated (signalInputs base lit nAll κπ amp vj) C π)
    (h' : FollowsGated (signalInputs base lit nAll κπ amp vj') C' π')
    (h0 : C.present 0 = C'.present 0) (hp : ∀ l ∈ C.present 0, C.place l 0 = C'.place l 0)
    (hπ : ∀ l, π l 0 = π' l 0) (n : ℕ) :
    C.present n = C'.present n ∧ (∀ l, π l n = π' l n) ∧
      ∀ l ∈ C.present n, C.place l n = C'.place l n := by
  rw [signalInputs_eq_of_const hamp vj vj'] at h
  exact h.unique h' h0 hp hπ n

end Gated

/-! ### The exhibit: excited, opening, moving, and told nothing -/

/-- ADDED candidate encoding, adopts nothing. Base inputs for one cell: uptake `1/2`, no fatigue,
resting gate `0`, `γ = 0`, `α = 1`, `lam = 0` (no relaxation). Its own excitation field is replaced
in `noiseInputs`. -/
def noiseBase : GateInputs Unit where
  u _ _ := 1 / 2
  F _ _ := 0
  E _ _ := 0
  π₀ _ := 0
  γ := 0
  α := 1
  lam := 0

/-- ADDED candidate encoding, adopts nothing. The amplitude the cell receives: `1` at every moment,
whatever version the sender holds. -/
def noiseAmp : Unit → ℕ → ℕ → ℝ := fun _ _ _ => 1

/-- ADDED candidate encoding, adopts nothing. The inputs when the sender holds the version history
`vj` (versions as indices, as in `StaleFactspace`): excitation from the amplitude `noiseAmp`, with
no lit count and no newly read amount. -/
def noiseInputs (vj : ℕ → ℕ) : GateInputs Unit :=
  signalInputs noiseBase (fun _ _ => 0) (fun _ _ => 0) 0 noiseAmp vj

theorem noiseInputs_E (vj : ℕ → ℕ) (n : ℕ) : (noiseInputs vj).E () n = 1 := by
  simp [noiseInputs, signalInputs, noiseAmp, excitation]

theorem noiseInputs_admissible (vj : ℕ → ℕ) : (noiseInputs vj).Admissible where
  u_mem _ _ := ⟨by norm_num [noiseInputs, signalInputs, noiseBase],
    by norm_num [noiseInputs, signalInputs, noiseBase]⟩
  F_nonneg _ _ := by simp [noiseInputs, signalInputs, noiseBase]
  E_nonneg _ n := by rw [noiseInputs_E]; norm_num
  π₀_mem _ := ⟨by simp [noiseInputs, signalInputs, noiseBase],
    by simp [noiseInputs, signalInputs, noiseBase]⟩
  γ_nonneg := by simp [noiseInputs, signalInputs, noiseBase]
  α_nonneg := by simp [noiseInputs, signalInputs, noiseBase]
  lam_mem := ⟨by simp [noiseInputs, signalInputs, noiseBase],
    by simp [noiseInputs, signalInputs, noiseBase]⟩

theorem noiseInputs_eq (vj vj' : ℕ → ℕ) : noiseInputs vj = noiseInputs vj' :=
  signalInputs_eq_of_const (fun _ _ _ _ => rfl) vj vj'

/-- The gate's step under the noise: `π ↦ 1 − e⁻¹ (1 − π)`. -/
theorem noise_piNext (vj : ℕ → ℕ) (n : ℕ) (p : ℝ) :
    (noiseInputs vj).piNext () n p = 1 - Real.exp (-1) * (1 - p) := by
  simp only [GateInputs.piNext, piStep]
  rw [noiseInputs_E]
  simp [noiseInputs, signalInputs, noiseBase]
  ring

/-- Along a gated run under the noise from a closed gate, the gate is `1 − e⁻ⁿ`. -/
theorem noise_pi_eq {vj : ℕ → ℕ} {C : Cells Unit ℕ} {π : Unit → ℕ → ℝ}
    (h : FollowsGated (noiseInputs vj) C π) (h0 : π () 0 = 0) (n : ℕ) :
    π () n = 1 - Real.exp (-1) ^ n := by
  induction n with
  | zero => rw [h0]; simp
  | succ n ih => rw [h.pi_succ () n, noise_piNext, ih]; ring

/-- **Excited, opening, moving, and insensitive to the sender's version.** There is a model cell
(inside the cylinder, starting at `basePlace 0`) and a gate history such that, for every version
history the sender holds, the run follows the gated slide with excitation read from the sender's
signal, and: the excitation is `1` at every moment; the gate rises strictly at every moment, stays
below `1` and tends to `1`; the departure falls strictly at every moment and tends to `0`; and
every receiver run on the same signal is the same whatever the sender holds.

Special parameters (the agent's): constant amplitude `1` whatever the sender holds (so that the
signal carries nothing about the version is built in, not found), no lit count, `κπ = 0` (so
excitation equals the amplitude), no fatigue (`F = 0`, `γ = 0`), no relaxation (`lam = 0`),
resting gate `0`, `α = 1`, uptake `1/2`.

What it does not say. The last conjunct is about a separate, arbitrary receiver run (`recvRun`,
update law `upd : ℕ → ℕ → ℝ → ℕ`) on the same amplitude signal. The held version and the gate are
not coupled in this encoding: `upd` cannot read the gate `π` or the place, and the held version is
not a field of `C`. So this is a conjunction of two facts about one signal, not a statement that
this cell's held version is unchanged. It shows the held version is insensitive to what the sender
holds; it does not show the cell does not update (an `upd` that counts moments updates at every
step, identically whatever the sender holds). "Priors" (T9) is encoded only as a held version
index. -/
theorem noise_excites_opens_moves :
    ∃ (C : ModelCells Unit ℕ) (π : Unit → ℕ → ℝ),
      (∀ vj, FollowsGated (noiseInputs vj) C.toCells π) ∧ () ∈ C.present 0 ∧
      C.place () 0 = basePlace 0 ∧
      (∀ vj n, (noiseInputs vj).E () n = 1) ∧
      (∀ n, π () n < π () (n + 1)) ∧ (∀ n, π () n < 1) ∧
      Tendsto (π ()) atTop (𝓝 1) ∧
      (∀ n, (C.place () (n + 1)).departure < (C.place () n).departure) ∧
      Tendsto (fun n => (C.place () n).departure) atTop (𝓝 0) ∧
      (∀ (upd : ℕ → ℕ → ℝ → ℕ) (x0 : ℕ) (vj vj' : ℕ → ℕ),
        recvRun upd x0 (fun n => noiseAmp () n (vj n)) =
          recvRun upd x0 (fun n => noiseAmp () n (vj' n))) := by
  obtain ⟨C, π, h, hS, hP, hπ⟩ := exists_gated_model_run (noiseInputs (fun _ => 0)) Set.univ
    (fun _ => basePlace 0) (fun _ _ => basePlace_inWall 0) (fun _ => 0)
  have hall : ∀ vj, FollowsGated (noiseInputs vj) C.toCells π := fun vj => by
    rw [noiseInputs_eq vj (fun _ => 0)]; exact h
  have hmem : () ∈ C.present 0 := by rw [hS]; trivial
  have hP0 : C.place () 0 = basePlace 0 := hP () trivial
  have hG := noiseInputs_admissible (fun _ => 0)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hπe := noise_pi_eq h (hπ ())
  have hπ0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1 := fun l => by
    rw [hπ l]; exact ⟨le_rfl, zero_le_one⟩
  have hinc : ∀ n, π () n < π () (n + 1) := fun n => by
    rw [hπe, hπe, pow_succ]
    have := mul_lt_of_lt_one_right (pow_pos he0 n) he1
    linarith
  have hlt1 : ∀ n, π () n < 1 := fun n => by
    rw [hπe]; have := pow_pos he0 n; linarith
  have hlim : Tendsto (π ()) atTop (𝓝 1) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one he0.le he1).const_sub (1 : ℝ)
    rw [sub_zero] at ht
    exact ht.congr (fun n => (hπe n).symm)
  have hmono : StrictMono (π ()) := strictMono_nat_of_lt_succ hinc
  -- the rate at moment `n` is `π () (n+1) / 2`
  have hrate : ∀ n, gateRate (noiseInputs (fun _ => 0)) π () n = π () (n + 1) * (1 / 2) :=
    fun n => rfl
  have hp1 : 0 < π () 1 := by
    have := hinc 0; rw [hπ ()] at this; exact this
  have hdpos : ∀ n, 0 < (C.place () n).departure := fun n =>
    h.departure_pos hG hπ0 hmem (fun _ => by norm_num [noiseInputs, signalInputs, noiseBase])
      (by rw [hP0, basePlace_departure]; norm_num) n
  have hfall : ∀ n, (C.place () (n + 1)).departure < (C.place () n).departure := fun n => by
    have hl : () ∈ C.present n := by rw [h.present_eq n]; exact hmem
    rw [h.place_succ hl, slideBy_departure (h.rate_mem hG hπ0 () n), hrate]
    have hpos : 0 < π () (n + 1) := lt_of_lt_of_le hp1 (hmono.monotone (by omega))
    have := hdpos n
    nlinarith
  have hdlim : Tendsto (fun n => (C.place () n).departure) atTop (𝓝 0) := by
    refine h.departure_tendsto_zero hG hπ0 hmem (ε := π () 1 * (1 / 2)) (by positivity) ?_
    intro i
    rw [hrate]
    have := hmono.monotone (show 1 ≤ i + 1 by omega)
    nlinarith
  refine ⟨C, π, hall, hmem, hP0, fun vj n => noiseInputs_E vj n, hinc, hlt1, hlim, hfall, hdlim,
    fun upd x0 vj vj' => recvRun_indep_of_version upd x0 (fun _ _ _ => rfl) vj vj'⟩

end

end ObeliskV1.SignalNoise
