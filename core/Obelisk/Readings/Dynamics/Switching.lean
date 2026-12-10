import Obelisk.Readings.Dynamics.Consolidation

/-!
# Reading: polarity signs on a network cost exactly one bit per independent loop, and a count that
an intervention on one agent breaks

Lean core only. Uses `Dynamics.Observed` (`Descends`, the lumpability of a deterministic step) and
`Dynamics.Consolidation` (`countValues`, the triangle's holonomy). Every step here is a deterministic
map, so a stochastic table that is the same at every use: a semigroup.

**1. Signs on the complete graph on four ports.** Each of the six links `01, 02, 03, 12, 13, 23`
carries a polarity sign, as the sixty-four states `j < 64` (bit `e` the sign of link `e`). Changing
which of a port's two directions is called positive flips the signs of its three links
(`flipAt`); the classes under these moves are the switching classes of the signed graph (Harary).
The loop response is read by the product of signs round each of the three triangles through port
`0`, packed as one number `loops j < 8`. These three loops are independent: the graph has six links,
four ports and one component, so its first Betti number is `6 − 4 + 1 = 3`.
* `flip_keeps`: every flip keeps every loop's product.
* `loops_complete`: two labellings have the same three loop products exactly when a set of flips
  joins them. So the loop products are a complete invariant of the switching class.
* `loops_count`: there are eight classes, `2³ = 2^{b₁}`.
* `memory_bound`: any compaction of the labelling that keeps every loop's product takes at least
  eight values, three bits, on the eight labellings `loopRep k`; and `loops` itself attains it.
So the memory a compaction must keep is exactly one bit per independent loop.

**2. A count is not kept by a role-specific intervention.** Two agents with binary states, the four
states `a₁ + 2 a₂`, observed through the count `a₁ + a₂` of ones. Exchanging the agents and
toggling both keep the count (`swap_descends`, `toggleBoth_descends`): symmetric moves descend to
the symmetry orbits. Toggling agent `1` alone does not (`toggleOne_not_descends`): `(1, 0)` and
`(0, 1)` both have count one, and after the toggle they have counts zero and two.
-/

namespace Obelisk.Readings.Dynamics.Switching

open Obelisk Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Consolidation (countValues)
open Obelisk.Readings.Dynamics.Observed (Descends)

/-! ## 1. Signs on four ports -/

/-- The links at port `v` (bits of `01, 02, 03, 12, 13, 23`). -/
def linksAt (v : Nat) : Nat := if v = 0 then 7 else if v = 1 then 25 else if v = 2 then 42 else 52

/-- Reverse the polarity of port `v`: flip its three links. -/
def flipAt (v j : Nat) : Nat := j ^^^ linksAt v

/-- The flips of the ports in the set `g < 16` (bit `v` set when port `v` is reversed). -/
def flipSet (g : Nat) : Nat :=
  (if g % 2 = 1 then 7 else 0) ^^^ (if g / 2 % 2 = 1 then 25 else 0) ^^^
  (if g / 4 % 2 = 1 then 42 else 0) ^^^ (if g / 8 % 2 = 1 then 52 else 0)

private def bit (j e : Nat) : Nat := j / 2 ^ e % 2

/-- The products round the triangles `012` (links `01, 12, 02`), `013` (`01, 13, 03`) and `023`
(`02, 23, 03`), each as a bit, packed as one number below eight. -/
def loops (j : Nat) : Nat :=
  (bit j 0 + bit j 3 + bit j 1) % 2 + 2 * ((bit j 0 + bit j 4 + bit j 2) % 2) +
    4 * ((bit j 1 + bit j 5 + bit j 2) % 2)

theorem flip_keeps : ∀ v, v < 4 → ∀ j, j < 64 → loops (flipAt v j) = loops j := by decide

/-- A labelling with each loop reading `k`: the signs of `12`, `13`, `23` set from the bits of `k`. -/
def loopRep (k : Nat) : Nat := 8 * (k % 2) + 16 * (k / 2 % 2) + 32 * (k / 4 % 2)

theorem loopRep_loops : ∀ k, k < 8 → loops (loopRep k) = k := by decide

/-- Every labelling is a set of flips away from the representative of its loop reading. -/
theorem to_rep : ∀ j, j < 64 → ∃ g, g < 16 ∧ j ^^^ flipSet g = loopRep (loops j) := by decide

theorem loops_complete (j j' : Nat) (hj : j < 64) (hj' : j' < 64) :
    loops j = loops j' ↔ ∃ g, g < 16 ∧ j' = j ^^^ flipSet g := by
  have hflip : ∀ g, g < 16 → ∀ j, j < 64 → loops (j ^^^ flipSet g) = loops j := by decide
  have hlt : ∀ g, g < 16 → ∀ j, j < 64 → j ^^^ flipSet g < 64 := by decide
  have hcomb : ∀ g, g < 16 → ∀ g', g' < 16 → ∃ h, h < 16 ∧ flipSet g ^^^ flipSet g' = flipSet h := by
    decide
  constructor
  · intro h
    obtain ⟨g, hg, e⟩ := to_rep j hj
    obtain ⟨g', hg', e'⟩ := to_rep j' hj'
    obtain ⟨k, hk, ek⟩ := hcomb g hg g' hg'
    refine ⟨k, hk, ?_⟩
    rw [h] at e
    rw [← ek, ← Nat.xor_assoc, e, ← e', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨g, hg, rfl⟩
    exact (hflip g hg j hj).symm

theorem loops_count : countValues 64 loops = 8 := by decide

/-- **The memory bound.** A compaction `q` of the labelling that keeps every loop's product takes
eight distinct values on the representatives, so needs three bits. -/
theorem memory_bound (q : Nat → Nat)
    (hq : ∀ j j', j < 64 → j' < 64 → q j = q j' → loops j = loops j') :
    ∀ k k', k < 8 → k' < 8 → k ≠ k' → q (loopRep k) ≠ q (loopRep k') := by
  intro k k' hk hk' hne heq
  have hr : ∀ k, k < 8 → loopRep k < 64 := by decide
  have := hq _ _ (hr k hk) (hr k' hk') heq
  rw [loopRep_loops k hk, loopRep_loops k' hk'] at this
  exact hne this

/-! ## 2. A count and a role-specific intervention -/

/-- The number of ones among two agents, state `a₁ + 2 a₂`. -/
def count (j : Nat) : Nat := j % 2 + j / 2 % 2

def swapAgents (j : Nat) : Nat := 2 * (j % 2) + j / 2 % 2
def toggleBoth (j : Nat) : Nat := j ^^^ 3
def toggleOne (j : Nat) : Nat := j ^^^ 1

theorem swap_descends : Descends 4 count swapAgents := by
  have h : ∀ j, j < 4 → ∀ j', j' < 4 → count j = count j' →
      count (swapAgents j) = count (swapAgents j') := by decide
  exact fun j j' hj hj' => h j hj j' hj'

theorem toggleBoth_descends : Descends 4 count toggleBoth := by
  have h : ∀ j, j < 4 → ∀ j', j' < 4 → count j = count j' →
      count (toggleBoth j) = count (toggleBoth j') := by decide
  exact fun j j' hj hj' => h j hj j' hj'

/-- **Toggling one agent breaks the count**: `(1, 0)` and `(0, 1)`. -/
theorem toggleOne_not_descends : ¬ Descends 4 count toggleOne := by
  intro h
  have := h 1 2 (by omega) (by omega) (by decide)
  revert this; decide

end Obelisk.Readings.Dynamics.Switching
