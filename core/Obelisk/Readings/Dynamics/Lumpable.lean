import Obelisk.Readings.Dynamics.Divisible

/-!
# Reading: a pooled reading evolves on its own exactly when the table is lumpable

Lean core only. Uses the stochastic tables of `Dynamics.Divisible`; adds a *pooling* `q` of the `N`
states into blocks `0, …, B − 1` (`q j < B` for every state `j < N`).

Kind of map: `K` is any table (stochastic or a generator); nothing about its powers is assumed.

* `blockMass N q K b j`: the mass that column `j` of `K` sends into block `b`.
* `Lumpable` (Kemeny–Snell, strong lumpability): states in one block send the same mass into every
  block.
* `Closes`: there is one table `M` on the blocks with `pool (K p) = M (pool p)` for **every** amount
  vector `p`: the pooled reading after a step is a function of the pooled reading before it.

Proved: `lumpable_iff_closes`, closure ⇔ lumpability. With `Closes`, the reading after `k` steps
is `M^k` of the first reading, so the read process is a semigroup of its own and divisible; when
`Lumpable` fails, the step of the reading depends on more than the reading. Instances in this
lane: the flat rival's pooled reading closes and the grid's does not (`Dynamics.PooledReading`); the
grid's fold fails it at fibre `(0, 1)`, whose partners send `−4` and `−3` into their own fibre under
`L₀` (`Dynamics.FoldMemory`).
-/

namespace Obelisk.Readings.Dynamics

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel

/-- The mass column `j` of `K` sends into block `b`. -/
def blockMass (N : Nat) (q : Nat → Nat) (K : ChanceTable) (b j : Nat) : Rat :=
  sumTo N (fun i => if q i = b then K i j else 0)

/-- **Strong lumpability** (Kemeny–Snell): states in one block send equal mass into every block. -/
def Lumpable (N : Nat) (q : Nat → Nat) (K : ChanceTable) : Prop :=
  ∀ b j j', j < N → j' < N → q j = q j' → blockMass N q K b j = blockMass N q K b j'

/-- The pooled reading of an amount vector `p`. -/
def pool (N : Nat) (q : Nat → Nat) (p : Nat → Rat) (c : Nat) : Rat :=
  sumTo N (fun j => if q j = c then p j else 0)

/-- One step of `K` on an amount vector. -/
def stepV (N : Nat) (K : ChanceTable) (p : Nat → Rat) (i : Nat) : Rat :=
  sumTo N (fun j => K i j * p j)

/-- **The pooled reading closes**: one table `M` on the blocks carries it, for every start. -/
def Closes (N B : Nat) (q : Nat → Nat) (K : ChanceTable) : Prop :=
  ∃ M : ChanceTable, ∀ p : Nat → Rat, ∀ b, b < B →
    pool N q (stepV N K p) b = sumTo B (fun c => M b c * pool N q p c)

/-- The unit amount at state `j`. -/
def unitAt (j : Nat) : Nat → Rat := fun i => if i = j then 1 else 0

theorem stepV_unit (N : Nat) (K : ChanceTable) (j : Nat) (hj : j < N) (i : Nat) :
    stepV N K (unitAt j) i = K i j := by
  unfold stepV
  rw [sumTo_single N j _ hj (fun k _ hne => by simp [unitAt, hne])]
  simp [unitAt]

theorem pool_unit (N : Nat) (q : Nat → Nat) (j : Nat) (hj : j < N) (c : Nat) :
    pool N q (unitAt j) c = if q j = c then 1 else 0 := by
  unfold pool
  rw [sumTo_single N j _ hj (fun k _ hne => by simp [unitAt, hne])]
  simp [unitAt]

/-- A pooled sum against a function of the block alone picks the state's own block. -/
theorem sum_blocks_single (B : Nat) (f : Nat → Rat) (c₀ : Nat) (hc : c₀ < B) (x : Rat) :
    sumTo B (fun c => if c₀ = c then f c * x else 0) = f c₀ * x := by
  rw [sumTo_single B c₀ _ hc (fun c _ hne => by simp [Ne.symm hne])]
  simp

/-- **Closure ⇔ lumpability.** -/
theorem lumpable_iff_closes (N B : Nat) (q : Nat → Nat) (K : ChanceTable)
    (hq : ∀ j, j < N → q j < B) : Lumpable N q K ↔ Closes N B q K := by
  classical
  constructor
  · intro hL
    -- On each block, the common column mass; zero on an empty block.
    let M : ChanceTable := fun b c =>
      if h : ∃ j, j < N ∧ q j = c then blockMass N q K b (Classical.choose h) else 0
    have hM : ∀ b j, j < N → M b (q j) = blockMass N q K b j := by
      intro b j hj
      have h : ∃ j', j' < N ∧ q j' = q j := ⟨j, hj, rfl⟩
      have hs := Classical.choose_spec h
      show (if h : ∃ j', j' < N ∧ q j' = q j then blockMass N q K b (Classical.choose h) else 0) =
        blockMass N q K b j
      rw [dif_pos h]
      exact hL b _ j hs.1 hj hs.2
    refine ⟨M, fun p b _ => ?_⟩
    -- Left side: regroup by the starting state.
    have lhs : pool N q (stepV N K p) b = sumTo N (fun j => M b (q j) * p j) := by
      unfold pool stepV
      have e1 : sumTo N (fun i => if q i = b then sumTo N (fun j => K i j * p j) else 0) =
          sumTo N (fun i => sumTo N (fun j => (if q i = b then K i j else 0) * p j)) := by
        apply sumTo_congr; intro i _
        split
        · rfl
        · symm; exact sumTo_zero N _ (fun j _ => by grind)
      rw [e1, sumTo_comm]
      apply sumTo_congr; intro j hj
      rw [hM b j hj]
      unfold blockMass
      rw [Rat.mul_comm, ← sumTo_mul]
      apply sumTo_congr; intro i _
      grind
    -- Right side: regroup by the starting state, then pick its block.
    have rhs : sumTo B (fun c => M b c * pool N q p c) = sumTo N (fun j => M b (q j) * p j) := by
      unfold pool
      have e2 : sumTo B (fun c => M b c * sumTo N (fun j => if q j = c then p j else 0)) =
          sumTo B (fun c => sumTo N (fun j => if q j = c then M b c * p j else 0)) := by
        apply sumTo_congr; intro c _
        rw [← sumTo_mul]
        apply sumTo_congr; intro j _
        split <;> grind
      rw [e2, sumTo_comm]
      apply sumTo_congr; intro j hj
      exact sum_blocks_single B (fun c => M b c) (q j) (hq j hj) (p j)
    rw [lhs, rhs]
  · rintro ⟨M, hM⟩ b j j' hj hj' hqq
    -- A block beyond the last receives nothing.
    by_cases hb : b < B
    · have key : ∀ k, k < N → blockMass N q K b k = M b (q k) := by
        intro k hk
        have h := hM (unitAt k) b hb
        have l : pool N q (stepV N K (unitAt k)) b = blockMass N q K b k := by
          unfold pool blockMass
          apply sumTo_congr; intro i _
          rw [stepV_unit N K k hk]
        rw [l] at h
        rw [h]
        have r : sumTo B (fun c => M b c * pool N q (unitAt k) c) =
            sumTo B (fun c => if q k = c then M b c * 1 else 0) := by
          apply sumTo_congr; intro c _
          rw [pool_unit N q k hk]
          split <;> grind
        rw [r, sum_blocks_single B (fun c => M b c) (q k) (hq k hk) 1]
        grind
      rw [key j hj, key j' hj', hqq]
    · have z : ∀ k, blockMass N q K b k = 0 := by
        intro k
        unfold blockMass
        exact sumTo_zero N _ (fun i hi => by
          have := hq i hi
          have hne : q i ≠ b := by omega
          simp [hne])
      rw [z j, z j']

end Obelisk.Readings.Dynamics
