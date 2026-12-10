import Obelisk.Readings.Dynamics.Lumpable

/-!
# Reading: a Markov whole of three agents whose memory is one bit no coalition sees

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible` and the lumpability of
`Dynamics.Lumpable`. Every step here is the same stochastic table at every use, so the process is a
semigroup, and divisible.

**The process.** Three agents each hold a sign, as the eight states `j < 8` (bit `a` of `j` set when
agent `a` holds `−1`); the parity of `j` is `par j = ±1`, the product of the three signs. At each
step a shared port hands agent `a` a sign `s_a`, with the three signs drawn from
`P_λ(s) = (1 + λ par s)/8` for one `−1 ≤ λ ≤ 1`, and each agent multiplies its own sign by its own
input. No agent reads another. The step is the table `K λ i j = (1 + λ par i par j)/8`
(`step_local`: it is `P_λ` of the product of the old and new signs) and is stochastic
(`step_stochastic`). This family is the one of Rosas et al. on causal emergence; the reading here adds
the local implementation through a shared port.

**Proved.**
* `parity_chain`: the parity is lumpable (`parity_lumpable`); it moves as the two-state chain that
  keeps the parity with chance `(1 + λ)/2`.
* `predictive_classes`: for `λ ≠ 0` two states have the same next law exactly when their parities
  agree. So the least deterministic record that keeps the whole future law is exactly the parity:
  one bit.
* `pair_uniform`, `single_uniform`: from every state, the next signs of any two agents are uniform on
  their four values and the next sign of any one agent is uniform on its two, whatever `λ` and the
  present state. So every proper coalition sees an independent, uniformly distributed sequence and
  learns nothing of the bit.
* `pair_and_parity`: more, the next value of a pair and the next parity are independent given the
  present state, with the parity following its chain: the coalition's sequence is independent of the
  parity's.
The same holds for `n = 2, …, 6` agents and every proper coalition (exact certificate
`engine/dynamics/parity.py`).
-/

namespace Obelisk.Readings.Dynamics.ParityProcess

open Obelisk Obelisk.Readings.Dynamics

/-- The parity bit of the three agents' signs (`1` when the product is `−1`). -/
def pbit (j : Nat) : Nat := (j % 2 + j / 2 % 2 + j / 4 % 2) % 2

/-- The parity as a sign. -/
def par (j : Nat) : Rat := if pbit j = 0 then 1 else -1

/-- The port's law on the three input signs. -/
def portLaw (l : Rat) (s : Nat) : Rat := (1 + l * par s) / 8

/-- One step: `K λ i j = (1 + λ par i par j)/8`. -/
def step (l : Rat) : ChanceTable := fun i j => (1 + l * par i * par j) / 8

theorem pbit_xor : ∀ i, i < 8 → ∀ j, j < 8 → pbit (i ^^^ j) = (pbit i + pbit j) % 2 := by decide

private theorem eight (j : Nat) (hj : j < 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega

/-- **Local**: the step is the port law of the change of signs, `s = old xor new`. -/
theorem step_local (l : Rat) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    step l i j = portLaw l (i ^^^ j) := by
  have h := pbit_xor i hi j hj
  simp only [step, portLaw, par, h]
  have hi2 : pbit i = 0 ∨ pbit i = 1 := by unfold pbit; omega
  have hj2 : pbit j = 0 ∨ pbit j = 1 := by unfold pbit; omega
  rcases hi2 with a | a <;> rcases hj2 with b | b <;> simp [a, b] <;> grind

theorem step_stochastic (l : Rat) (h0 : -1 ≤ l) (h1 : l ≤ 1) : Stochastic 8 (step l) := by
  refine ⟨fun i j hi hj => ?_, fun j hj => ?_⟩
  · simp only [step, par]
    split <;> split <;> grind
  · rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sumTo, step, par, pbit] <;> grind

/-- **The parity is lumpable**: the step's mass on parity bit `b` depends only on the input's parity,
and is `(1 + λ par j · (±1))/2`. -/
theorem parity_chain (l : Rat) (b j : Nat) (hb : b < 2) (hj : j < 8) :
    blockMass 8 pbit (step l) b j = (1 + l * par j * (if b = 0 then 1 else -1)) / 2 := by
  have hb2 : b = 0 ∨ b = 1 := by omega
  rcases hb2 with rfl | rfl <;>
    rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [blockMass, sumTo, step, par, pbit] <;> grind

theorem parity_lumpable (l : Rat) : Lumpable 8 pbit (step l) := by
  intro b j j' hj hj' hq
  by_cases hb : b < 2
  · rw [parity_chain l b j hb hj, parity_chain l b j' hb hj']
    simp only [par, hq]
  · have z : ∀ k, k < 8 → blockMass 8 pbit (step l) b k = 0 := by
      intro k hk
      unfold blockMass
      apply sumTo_zero
      intro i hi
      have : pbit i < 2 := by unfold pbit; omega
      simp; omega
    rw [z j hj, z j' hj']

/-- **One bit of predictive state**: for `λ ≠ 0`, two states have the same next law exactly when
their parities agree. -/
theorem predictive_classes (l : Rat) (hl : l ≠ 0) (j j' : Nat) :
    (∀ i, i < 8 → step l i j = step l i j') ↔ pbit j = pbit j' := by
  constructor
  · intro h
    have e := h 0 (by omega)
    simp only [step, par] at e
    have p0 : pbit 0 = 0 := by decide
    simp only [p0, ↓reduceIte] at e
    have hj2 : pbit j = 0 ∨ pbit j = 1 := by unfold pbit; omega
    have hj2' : pbit j' = 0 ∨ pbit j' = 1 := by unfold pbit; omega
    rcases hj2 with a | a <;> rcases hj2' with b | b
    · rw [a, b]
    · simp [a, b] at e; exact absurd (by grind) hl
    · simp [a, b] at e; exact absurd (by grind) hl
    · rw [a, b]
  · intro h i _
    simp only [step, par, h]

/-- **A pair sees noise**: from every state, the next signs of agents `0, 1` are uniform. -/
theorem pair_uniform (l : Rat) (c j : Nat) (hc : c < 4) (hj : j < 8) :
    sumTo 8 (fun i => if i % 4 = c then step l i j else 0) = 1 / 4 := by
  have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc4 with rfl | rfl | rfl | rfl <;>
    rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sumTo, step, par, pbit] <;> grind

/-- The same for the pairs `0, 2` and `1, 2`. -/
theorem pair_uniform' (l : Rat) (c j : Nat) (hc : c < 4) (hj : j < 8) :
    sumTo 8 (fun i => if i % 2 + 2 * (i / 4) = c then step l i j else 0) = 1 / 4 ∧
    sumTo 8 (fun i => if i / 2 = c then step l i j else 0) = 1 / 4 := by
  have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc4 with rfl | rfl | rfl | rfl <;>
    rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;> simp [sumTo, step, par, pbit] <;> grind

/-- **One agent sees noise**: the next sign of each agent is uniform. -/
theorem single_uniform (l : Rat) (a c j : Nat) (ha : a < 3) (hc : c < 2) (hj : j < 8) :
    sumTo 8 (fun i => if i / 2 ^ a % 2 = c then step l i j else 0) = 1 / 2 := by
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hc2 : c = 0 ∨ c = 1 := by omega
  rcases ha3 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl <;>
    rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sumTo, step, par, pbit] <;> grind

/-- **The pair and the bit are independent**: the chance of the next pair value `c` and next
parity `b` is `1/4` times the parity chain's chance of `b`. -/
theorem pair_and_parity (l : Rat) (c b j : Nat) (hc : c < 4) (hb : b < 2) (hj : j < 8) :
    sumTo 8 (fun i => if i % 4 = c ∧ pbit i = b then step l i j else 0)
      = 1 / 4 * ((1 + l * par j * (if b = 0 then 1 else -1)) / 2) := by
  have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hb2 : b = 0 ∨ b = 1 := by omega
  rcases hc4 with rfl | rfl | rfl | rfl <;> rcases hb2 with rfl | rfl <;>
    rcases eight j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sumTo, step, par, pbit] <;> grind

end Obelisk.Readings.Dynamics.ParityProcess
