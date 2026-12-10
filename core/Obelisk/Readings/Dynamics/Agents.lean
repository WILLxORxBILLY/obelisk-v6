import Obelisk.Readings.Dynamics.Observed

/-!
# Reading: agents coupled to an environment

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible`, the pooling of
`Dynamics.Lumpable` and the witness of `Dynamics.Observed`.

An agent is a part of a larger state; its step is a stochastic table on the whole. Every map here
is a stochastic table used the same way at every step, so each process is a semigroup.

**1. Isolation is factorisation.** Two parts on `n` and `m` states as the state `x m + y`. When the
whole step is the product `A ⊗ B` of a table `A` on the first part and a stochastic `B` on the
second (`pairT`), the first part's reading is lumpable (`isolated_lumpable`), with mass `A b x` into
reading `b` from any `(x, y)` (`isolated_blockMass`): the first part evolves by `A` whatever the
second does. So an isolated agent's own sequence is a chain.

**2. A stateful environment breaks that.** `Observed.observed_not_chain`: an agent `x` with an
environment `u`, the whole step `(x, u) ↦ (x + u, −u)` a permutation, has an own sequence that is
indivisible and no chain on its readings (`agent_not_chain`, restated here).

**3. Coupled through the environment without communicating.** Two agents `a₁`, `a₂` and an
environment bit `e`, as the state `a₁ + 2 e + 4 a₂`. In one step agent 1 keeps its bit and writes it
into the environment, and agent 2 copies the environment. `relay_reads_environment`: agent 2's next
bit depends on the environment alone, never on agent 1; `relay_channel`: after two steps agent 2
holds agent 1's bit, from every start. The shared environment is a perfect one-bit channel between
two agents that never read each other.

**4. Sampling and resets.** `sampled_semigroup`: the chain read every `k` steps is again a
semigroup, so the post-compaction states of a Markov whole form a Markov sequence.
`reset_semigroup`, `reset_forgets`: the reset to one state is stochastic and idempotent, so the
process `1, R, R, …` is a semigroup and divisible, yet every column is the same: a Markov sequence
need not keep anything.
-/

namespace Obelisk.Readings.Dynamics.Agents

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Closure Obelisk.Readings.Dynamics.Observed

/-! ## 1. Isolation -/

theorem sumTo_append (a b : Nat) (f : Nat → Rat) :
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [sumTo, Nat.add_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, sumTo, ih, sumTo]; grind

/-- A sum over the pairs `x m + y` as a double sum. -/
theorem sumTo_pairs (n m : Nat) (f : Nat → Rat) :
    sumTo (n * m) f = sumTo n (fun x => sumTo m (fun y => f (x * m + y))) := by
  induction n with
  | zero => simp only [Nat.zero_mul, sumTo]
  | succ n ih => rw [Nat.succ_mul, sumTo_append, ih, sumTo]

/-- The product step: `A` on the first part, `B` on the second. -/
def pairT (m : Nat) (A B : ChanceTable) : ChanceTable :=
  fun i j => A (i / m) (j / m) * B (i % m) (j % m)

/-- The first part's reading. -/
def first (m i : Nat) : Nat := i / m

private theorem div_pair (m x y : Nat) (hm : 0 < m) (hy : y < m) : (x * m + y) / m = x := by
  rw [Nat.add_comm, Nat.add_mul_div_right y x hm, Nat.div_eq_of_lt hy, Nat.zero_add]

private theorem mod_pair (m x y : Nat) (hy : y < m) : (x * m + y) % m = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-- **The first part's mass into reading `b` is `A b x`**, whatever the second part. -/
theorem isolated_blockMass (n m : Nat) (A B : ChanceTable) (hm : 0 < m) (hB : Stochastic m B)
    (b j : Nat) : blockMass (n * m) (first m) (pairT m A B) b j =
      if b < n then A b (j / m) else 0 := by
  unfold blockMass
  rw [sumTo_pairs]
  have hcol : sumTo m (fun y => B y (j % m)) = 1 := hB.2 _ (Nat.mod_lt _ hm)
  have inner : ∀ x, sumTo m (fun y =>
      if first m (x * m + y) = b then pairT m A B (x * m + y) j else 0) =
      if x = b then A x (j / m) else 0 := by
    intro x
    have e : ∀ y, y < m → (if first m (x * m + y) = b then pairT m A B (x * m + y) j else 0) =
        (if x = b then A x (j / m) * B y (j % m) else 0) := by
      intro y hy
      simp only [first, pairT, div_pair m x y hm hy, mod_pair m x y hy]
    rw [sumTo_congr m _ _ e, sumTo_ite_const, sumTo_mul, hcol]
    split <;> grind
  rw [sumTo_congr n _ _ (fun x _ => inner x)]
  split
  · next hb => exact sumTo_eq_single n b hb _
  · next hb =>
    exact sumTo_zero n _ (fun x hx => by
      have : x ≠ b := fun e => hb (e ▸ hx)
      simp [this])

/-- **An isolated part's reading is lumpable**: the first part evolves by `A` on its own. -/
theorem isolated_lumpable (n m : Nat) (A B : ChanceTable) (hm : 0 < m) (hB : Stochastic m B) :
    Lumpable (n * m) (first m) (pairT m A B) := by
  intro b j j' _ _ h
  rw [isolated_blockMass n m A B hm hB b j, isolated_blockMass n m A B hm hB b j']
  simp only [first] at h
  rw [h]

/-! ## 2. A stateful environment -/

/-- **An agent with a stateful environment** (`Observed`): its own sequence is no chain on its
three readings. -/
theorem agent_not_chain : ¬ ∃ P, Stochastic 3 P ∧ ∀ k, TEq 3 (observed k) (iter 3 P k) :=
  observed_not_chain

/-! ## 3. Two agents and a shared environment -/

/-- Agent 1's bit, the environment's bit, agent 2's bit, of the state `a₁ + 2 e + 4 a₂`. -/
def agent1 (j : Nat) : Nat := j % 2
def env (j : Nat) : Nat := j / 2 % 2
def agent2 (j : Nat) : Nat := j / 4 % 2

/-- Agent 1 keeps its bit and writes it into the environment; agent 2 copies the environment. -/
def relay (j : Nat) : Nat := agent1 j + 2 * agent1 j + 4 * env j

theorem relay_lt : ∀ j, j < 8 → relay j < 8 := by decide

/-- **Agent 2 reads only the environment**: equal environments give equal next bits for agent 2. -/
theorem relay_reads_environment :
    ∀ j j', j < 8 → j' < 8 → env j = env j' → agent2 (relay j) = agent2 (relay j') := by
  have h : ∀ j, j < 8 → ∀ j', j' < 8 → env j = env j' → agent2 (relay j) = agent2 (relay j') := by
    decide
  exact fun j j' hj hj' => h j hj j' hj'

/-- **After two steps agent 2 holds agent 1's bit**, from every start. -/
theorem relay_channel : ∀ j, j < 8 → agent2 (relay (relay j)) = agent1 j := by decide

/-! ## 4. Sampling and resets -/

/-- **A chain read every `k` steps is a semigroup.** -/
theorem sampled_semigroup (n k : Nat) (P : ChanceTable) :
    Semigroup n (fun t => iter n P (k * t)) := by
  intro s t
  have h := iterate_semigroup n P (k * s) (k * t)
  simp only at h ⊢
  rw [Nat.mul_add]
  exact h

/-- The reset to state `0`. -/
def reset : ChanceTable := fun i _ => if i = 0 then 1 else 0

theorem reset_stochastic (n : Nat) (hn : 0 < n) : Stochastic n reset := by
  refine ⟨fun i j _ _ => by unfold reset; split <;> decide, fun j _ => ?_⟩
  unfold reset
  exact sumTo_eq_single n 0 hn (fun _ => 1)

/-- **The reset is idempotent.** -/
theorem reset_idem (n : Nat) (hn : 0 < n) : TEq n (tmul n reset reset) reset := by
  intro i k _ _
  unfold tmul
  have : sumTo n (fun j => reset i j * reset j k) = sumTo n (fun j => if j = 0 then reset i 0 else 0) := by
    apply sumTo_congr; intro j _
    unfold reset; split <;> simp_all
  rw [this, sumTo_eq_single n 0 hn]
  unfold reset; simp

/-- **The reset process is a semigroup, so divisible.** -/
theorem reset_semigroup (n : Nat) : Semigroup n (iter n reset) := iterate_semigroup n reset

theorem reset_divisible (n : Nat) (hn : 0 < n) : Divisible n (iter n reset) :=
  Semigroup.divisible n _ (iter_stochastic n reset (reset_stochastic n hn)) (reset_semigroup n)

/-- **Yet it keeps nothing**: every column of the reset is the same. -/
theorem reset_forgets (i j j' : Nat) : reset i j = reset i j' := rfl

end Obelisk.Readings.Dynamics.Agents
