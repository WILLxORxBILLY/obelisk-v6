import Obelisk.Readings.Dynamics.Agents

/-!
# Reading: actions, policies and feedback, and when a merge of states is exact under them

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible`, the pooling of
`Dynamics.Lumpable` and the composites of `Dynamics.Closure`.

An agent with states `0, …, N − 1` and actions `0, …, A − 1` has one stochastic table `K a` for
each action (its update given the action, the feedback folded into the state it reads) and a policy
`π a j`, the chance of action `a` in state `j`. Its step under the policy is
`policyT A K π i j = Σ_a π a j K a i j`, one stochastic table used the same way at every step
(`policyT_stochastic`), so the agent's own sequence is a semigroup: its update is Markov given its
state, action and feedback.

**Feedback.** `feedbackT`: feedback `f` drawn by a table `F f j` from the state, then the action by
`π a f`; this is again a policy table (`feedback_is_policy`), so feedback read from the agent's own
state adds no memory. Feedback read from a stateful environment is the case of
`Agents.agent_not_chain`.

**A merge is exact under every policy that reads only the merged state.** `policy_blockMass`: the
mass into a block under the policy is the policy's average of the actions' masses.
`merge_exact`: if a consolidation `q` is lumpable for every action and the policy reads only `q`,
it is lumpable for the policy's step, and then for every sequence of steps (`Closure.closes_word`):
the merged states behave the same for every later input. `policy_reads_hidden`: the condition on
the policy is needed. Four states in two blocks `{0, 1}`, `{2, 3}`, the actions stay and swap the
blocks (each lumpable), and the policy that stays in `0` and swaps in `1` is not lumpable.
-/

namespace Obelisk.Readings.Dynamics.Policy

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Closure Obelisk.Readings.Dynamics.Observed

theorem sumTo_swap (n A : Nat) (f : Nat → Nat → Rat) :
    sumTo n (fun i => sumTo A (fun a => f a i)) = sumTo A (fun a => sumTo n (fun i => f a i)) := by
  induction n with
  | zero => simp only [sumTo]; exact (sumTo_zero A _ (fun _ _ => rfl)).symm
  | succ n ih => simp only [sumTo]; rw [ih, ← sumTo_add_eq]

theorem sumTo_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

/-- The agent's step under the policy `π`. -/
def policyT (A : Nat) (K : Nat → ChanceTable) (π : Nat → Nat → Rat) : ChanceTable :=
  fun i j => sumTo A (fun a => π a j * K a i j)

/-- A policy: for each state, a chance distribution over the `A` actions. -/
def IsPolicy (N A : Nat) (π : Nat → Nat → Rat) : Prop :=
  (∀ a j, a < A → j < N → 0 ≤ π a j) ∧ ∀ j, j < N → sumTo A (fun a => π a j) = 1

theorem policyT_stochastic (N A : Nat) (K : Nat → ChanceTable) (π : Nat → Nat → Rat)
    (hK : ∀ a, a < A → Stochastic N (K a)) (hπ : IsPolicy N A π) :
    Stochastic N (policyT A K π) := by
  refine ⟨fun i j hi hj => sumTo_nonneg A _ (fun a ha =>
    Rat.mul_nonneg (hπ.1 a j ha hj) ((hK a ha).1 i j hi hj)), fun j hj => ?_⟩
  unfold policyT
  rw [sumTo_swap]
  rw [sumTo_congr A _ (fun a => π a j) (fun a ha => by
    rw [sumTo_mul_left, (hK a ha).2 j hj]; grind)]
  exact hπ.2 j hj

/-- Feedback `F f j` read from the state, then the action by `π a f`. -/
def feedbackT (Fb : Nat) (F : ChanceTable) (π : Nat → Nat → Rat) : Nat → Nat → Rat :=
  fun a j => sumTo Fb (fun f => π a f * F f j)

/-- **Feedback from the agent's own state is a policy.** -/
theorem feedback_is_policy (N A Fb : Nat) (F : ChanceTable) (π : Nat → Nat → Rat)
    (hFpos : ∀ f j, f < Fb → j < N → 0 ≤ F f j)
    (hFsum : ∀ j, j < N → sumTo Fb (fun f => F f j) = 1) (hπ : IsPolicy Fb A π) :
    IsPolicy N A (feedbackT Fb F π) := by
  refine ⟨fun a j ha hj => sumTo_nonneg Fb _ (fun f hf =>
    Rat.mul_nonneg (hπ.1 a f ha hf) (hFpos f j hf hj)), fun j hj => ?_⟩
  unfold feedbackT
  rw [sumTo_swap]
  rw [sumTo_congr Fb _ (fun f => F f j) (fun f hf => by
    rw [show (fun a => π a f * F f j) = (fun a => F f j * π a f) from funext fun _ => Rat.mul_comm _ _,
      sumTo_mul_left, hπ.2 f hf]; grind)]
  exact hFsum j hj

/-- **The mass into a block under the policy** is the policy's average of the actions' masses. -/
theorem policy_blockMass (N A : Nat) (q : Nat → Nat) (K : Nat → ChanceTable) (π : Nat → Nat → Rat)
    (b j : Nat) :
    blockMass N q (policyT A K π) b j = sumTo A (fun a => π a j * blockMass N q (K a) b j) := by
  unfold blockMass policyT
  rw [sumTo_congr A _ (fun a => sumTo N (fun i => π a j * (if q i = b then K a i j else 0)))
    (fun a _ => (sumTo_mul_left N _ _).symm), ← sumTo_swap]
  apply sumTo_congr; intro i _
  split
  · rfl
  · exact (sumTo_zero A _ (fun _ _ => by grind)).symm

/-- **A merge lumpable for every action is exact under every policy that reads only the merge.** -/
theorem merge_exact (N A : Nat) (q : Nat → Nat) (K : Nat → ChanceTable) (π : Nat → Nat → Rat)
    (hK : ∀ a, a < A → Lumpable N q (K a))
    (hπ : ∀ a j j', a < A → j < N → j' < N → q j = q j' → π a j = π a j') :
    Lumpable N q (policyT A K π) := by
  intro b j j' hj hj' h
  rw [policy_blockMass, policy_blockMass]
  apply sumTo_congr; intro a ha
  rw [hπ a j j' ha hj hj' h, hK a ha b j j' hj hj' h]

/-! ## The policy must read only the merge -/

/-- Two blocks `{0, 1}`, `{2, 3}`. -/
def blocks (j : Nat) : Nat := j / 2

/-- Action `0` stays; action `1` swaps the blocks. -/
def act (a : Nat) : ChanceTable := fun i j =>
  if j < 4 ∧ i = (if a = 0 then j else (j + 2) % 4) then 1 else 0

/-- Stay in state `0`, swap everywhere else. -/
def hiddenPolicy (a j : Nat) : Rat := if (j = 0) = (a = 0) then 1 else 0

theorem act_lumpable : ∀ a, a < 2 → Lumpable 4 blocks (act a) := by
  intro a ha
  have h : ∀ a, a < 2 → ∀ b, b < 2 → ∀ j, j < 4 → ∀ j', j' < 4 → blocks j = blocks j' →
      blockMass 4 blocks (act a) b j = blockMass 4 blocks (act a) b j' := by
    decide +kernel
  intro b j j' hj hj' hq
  by_cases hb : b < 2
  · exact h a ha b hb j hj j' hj' hq
  · have z : ∀ k, blockMass 4 blocks (act a) b k = 0 := by
      intro k
      unfold blockMass
      exact sumTo_zero 4 _ (fun i hi => by
        have : blocks i ≠ b := by unfold blocks; omega
        simp [this])
    rw [z, z]

theorem hiddenPolicy_policy : IsPolicy 4 2 hiddenPolicy := by
  refine ⟨?_, ?_⟩
  · intro a j _ _; unfold hiddenPolicy; split <;> decide +kernel
  · have h : ∀ j, j < 4 → sumTo 2 (fun a => hiddenPolicy a j) = 1 := by decide +kernel
    exact h

/-- **A policy reading the hidden distinction breaks the merge.** -/
theorem policy_reads_hidden : ¬ Lumpable 4 blocks (policyT 2 act hiddenPolicy) := by
  intro h
  have := h 0 0 1 (by omega) (by omega) rfl
  revert this
  decide +kernel

end Obelisk.Readings.Dynamics.Policy
