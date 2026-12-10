import Obelisk.Readings.Dynamics.Closure

/-!
# Reading: a Markov whole, an observed part that is not; what a consolidation must keep

Lean core only, over `ℚ`. Uses `Dynamics.Divisible`, `Dynamics.Lumpable`, `Dynamics.Closure`.

**1. Markov in the full state, not in the observed direction.** The full state is a pair `(x, u)`,
`x ∈ ℤ/3` (the observed direction) and `u ∈ {1, 2} = {1, −1}` (the step, its own inverse class),
with the deterministic step `(x, u) ↦ (x + u, −u)`. It is a permutation of six states, so the full
process is a semigroup and divisible (`hidden_divisible`). Prepared with `u` uniform, the observed
`x` leaves its start uniformly onto the other two values and returns there with certainty two steps
later (`observed_tables`): the tables `(J − I)/2` and then `I`. **No table joins them**
(`observed_no_divider`), so the observed process is indivisible, and by `Closure.indivisible_not_chain`
it is no three-state chain: the step taken is remembered by the hidden `u`, which no reading of `x`
alone carries. The same pair reads as an agent `x` coupled to a stateful environment `u`: the agent's
own sequence, with the environment marginalised, is not Markov.

**2. What a consolidation keeps.** A consolidation `q` keeps exactly what a deterministic step `T`
needs when `q x = q y` implies `q (T x) = q (T y)` (`Descends`). `descends_iff_lumpable`: that is
Kemeny–Snell lumpability of `T`'s table, so (`Closure.closes_pool_iff_lumpable`) the consolidated
reading closes under `T` and, by `Closure.closes_word`, under every later sequence of such steps.

**3. A memory in the present state.** If every allowed step preserves a function `q` of the present
state (`q (T x) = q x`), the reading by `q` closes under each step with the identity table
(`invariant_closes`), and `q` is carried unchanged across any number of steps with no separate
register (`invariant_persists`). (The holonomy of `ℤ/2` labels round a cycle is such a `q`; the
lattice gauge statement is the Sandwich lane's.)
-/

namespace Obelisk.Readings.Dynamics.Observed

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Closure

/-! ## 1. The witness -/

/-- Hidden states `2 x + k`, `x < 3`, `k < 2`, with `u = 1` for `k = 0` and `u = 2` for `k = 1`. -/
def hstep (h : Nat) : Nat :=
  let x := h / 2
  let k := h % 2
  -- `(x, u) ↦ (x + u mod 3, −u)`: `u = 1 ↦ 2`, `u = 2 ↦ 1`
  2 * ((x + (k + 1)) % 3) + (1 - k)

/-- The hidden step as a table. -/
def hiddenT : ChanceTable := fun i j => if j < 6 ∧ i = hstep j then 1 else 0

/-- The reading `x` of a hidden state. -/
def readX : ChanceTable := fun x h => if h < 6 ∧ h / 2 = x then 1 else 0

/-- Preparing `x` with `u` uniform. -/
def prepX : ChanceTable := fun h x => if h < 6 ∧ h / 2 = x then 1/2 else 0

/-- The observed tables after `t` hidden steps. -/
def observed (t : Nat) : ChanceTable := tmul 6 readX (tmul 6 (iter 6 hiddenT t) prepX)

/-- `(J − I)/2` on three readings. -/
def away : ChanceTable := fun i j => if i = j then 0 else 1/2

private def check3 (A B : ChanceTable) : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun k => A i k == B i k

private theorem check3_sound (A B : ChanceTable) (h : check3 A B = true) : TEq 3 A B := by
  intro i k hi hk
  unfold check3 at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  exact beq_iff_eq.1 (h1 k (List.mem_range.2 hk))

/-- **The observed tables**: `x` leaves its start uniformly, then returns surely. -/
theorem observed_tables : TEq 3 (observed 1) away ∧ TEq 3 (observed 2) idT :=
  ⟨check3_sound _ _ (by decide +kernel), check3_sound _ _ (by decide +kernel)⟩

theorem hiddenT_stochastic : Stochastic 6 hiddenT := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 6 → ∀ j, j < 6 → 0 ≤ hiddenT i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 6 → sumTo 6 (fun i => hiddenT i j) = 1 := by decide +kernel
    exact h

/-- **The full process is divisible** (one table iterated). -/
theorem hidden_divisible : Divisible 6 (iter 6 hiddenT) :=
  Semigroup.divisible 6 _ (iter_stochastic 6 hiddenT hiddenT_stochastic) (iterate_semigroup 6 hiddenT)

/-- **No stochastic table joins `(J − I)/2` to `I`.** -/
theorem away_no_divider : ¬ DividesFrom 3 away idT := by
  rintro ⟨K, ⟨hKp, hKs⟩, hJ⟩
  have e00 := hJ 0 0 (by omega) (by omega)
  have e11 := hJ 1 1 (by omega) (by omega)
  have c0 := hKs 0 (by omega)
  have c1 := hKs 1 (by omega)
  have c2 := hKs 2 (by omega)
  have p00 := hKp 0 0 (by omega) (by omega)
  have p20 := hKp 2 0 (by omega) (by omega)
  have p11 := hKp 1 1 (by omega) (by omega)
  have p21 := hKp 2 1 (by omega) (by omega)
  have p12 := hKp 1 2 (by omega) (by omega)
  have p22 := hKp 2 2 (by omega) (by omega)
  have p01 := hKp 0 1 (by omega) (by omega)
  have p02 := hKp 0 2 (by omega) (by omega)
  have p10 := hKp 1 0 (by omega) (by omega)
  simp [tmul, sumTo, away, idT] at e00 e11 c0 c1 c2
  grind

/-- **The observed process is indivisible.** -/
theorem observed_no_divider : Indivisible 3 observed := by
  intro h
  obtain ⟨K, hK, hJ⟩ := h 1 2 (by omega)
  apply away_no_divider
  obtain ⟨o1, o2⟩ := observed_tables
  exact divides_congr_n 3 _ _ _ _ o1 o2 ⟨K, hK, hJ⟩

/-- **The observed process is no three-state chain.** -/
theorem observed_not_chain : ¬ ∃ P, Stochastic 3 P ∧ ∀ k, TEq 3 (observed k) (iter 3 P k) :=
  indivisible_not_chain 3 observed observed_no_divider

/-! ## 2. What a consolidation keeps -/

/-- A deterministic step as a table on `N` states. -/
def detT (N : Nat) (T : Nat → Nat) : ChanceTable := fun i j => if j < N ∧ i = T j then 1 else 0

/-- The consolidation `q` keeps what `T` needs. -/
def Descends (N : Nat) (q T : Nat → Nat) : Prop :=
  ∀ j j', j < N → j' < N → q j = q j' → q (T j) = q (T j')

theorem blockMass_det (N : Nat) (q T : Nat → Nat) (hT : ∀ j, j < N → T j < N) (b j : Nat)
    (hj : j < N) : blockMass N q (detT N T) b j = if q (T j) = b then 1 else 0 := by
  unfold blockMass detT
  rw [sumTo_single N (T j) _ (hT j hj) (fun i _ hne => by simp [hj, hne])]
  simp [hj]

/-- **Descending is lumpability of the step's table.** -/
theorem descends_iff_lumpable (N : Nat) (q T : Nat → Nat) (hT : ∀ j, j < N → T j < N) :
    Descends N q T ↔ Lumpable N q (detT N T) := by
  constructor
  · intro hD b j j' hj hj' hq
    rw [blockMass_det N q T hT b j hj, blockMass_det N q T hT b j' hj', hD j j' hj hj' hq]
  · intro hL j j' hj hj' hq
    have h := hL (q (T j)) j j' hj hj' hq
    rw [blockMass_det N q T hT _ j hj, blockMass_det N q T hT _ j' hj'] at h
    apply Classical.byContradiction; intro hne
    have hne' : q (T j') ≠ q (T j) := fun e => hne e.symm
    simp [hne'] at h

/-! ## 3. A memory in the present state -/

/-- **An invariant persists** across any number of steps. -/
def steps (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => steps T n (T x)

theorem invariant_persists (T q : Nat → Nat) (hq : ∀ x, q (T x) = q x) (n x : Nat) :
    q (steps T n x) = q x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [steps]; rw [ih, hq]

/-- **An invariant's reading closes under the step**, with the identity on the readings. -/
theorem invariant_closes (N : Nat) (q T : Nat → Nat) (hT : ∀ j, j < N → T j < N)
    (hq : ∀ j, j < N → q (T j) = q j) : Lumpable N q (detT N T) := by
  rw [← descends_iff_lumpable N q T hT]
  intro j j' hj hj' h
  rw [hq j hj, hq j' hj', h]

end Obelisk.Readings.Dynamics.Observed
