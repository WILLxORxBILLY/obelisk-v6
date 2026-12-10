import Obelisk.Readings.Games.Congestion
import Obelisk.Readings.Games.Triangle
import Obelisk.Readings.Games.PortGraph

/-!
# Games on hypergraphs: agents wired to any number of ports

Lean core only, over `ℚ`. Reading: it adds a payoff. Finite sums over agents and ports; no
distance, angle or measure.

Agents relate only through the ports they are wired to. A port to which several agents are wired
at once is one attachment of all of them, a hyperedge; an agent may be wired to any number `k i`
of ports (`port i r`, `r < k i`; at the rung `n = 3` an agent has three ports). The graph of
`Obelisk.Readings.Games.PortGraph` is the case `k = 2`, and keeps the incidence (ports as
vertices), so it already does not lose the information that the pairwise graph of agents loses.

* **The pairwise graph of agents loses information; the triple number does not.** `config_one`,
  `config_two`: three agents sharing one port (one three-way attachment) and three agents sharing
  ports pairwise (three two-way attachments) have the same pairwise relation, every two meet
  (`config_both_meet`); their triple numbers are `0` and `−8[a,b][b,c][c,a]`
  (`Obelisk.Readings.Games.Triangle`): the triple number tells the two configurations apart.
* **The potential survives**: `Obelisk.Readings.Games.Congestion.rosenthal` is stated for any choice
  of one port per agent, so on a hypergraph congestion is still an exact potential game with
  potential `Σ_v load(v)²` (`hyper_rosenthal`).
* **What replaces "regular"** (`uniform_rest_iff`): the mix in which every agent uses each of its
  `k i` ports with chance `1/k i` is a rest point exactly when the ports of every agent have the
  same *weighted degree* `w(v) = Σ_{j wired to v} 1/k j`. For `k = 2` this is "every agent joins
  two ports of equal degree" (`Congestion.half_rest_iff`); for agents of one size `k` it is equal
  degree on each agent's ports.

Exact certificate: `engine/games/hypergraph.py`.
-/
namespace Obelisk.Games
open Obelisk

/-! ## The two configurations -/

open Obelisk.ExteriorField in
theorem config_one (a b c d : Port Rat) : triple (el ⟨a, b⟩) (el ⟨a, c⟩) (el ⟨a, d⟩) = 0 :=
  triple_star a b c d

open Obelisk.ExteriorField in
theorem config_two (a b c : Port Rat) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) : triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) ≠ 0 :=
  triangle_ne_zero a b c hab hbc hca

/-- In both configurations every two of the three agents meet. -/
theorem config_both_meet {P : Type} (a b c d : P) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) :
    let A : Agent P := ⟨a, b, hab⟩
    let B : Agent P := ⟨a, c, hac⟩
    let C : Agent P := ⟨a, d, had⟩
    let B' : Agent P := ⟨b, c, hbc⟩
    let C' : Agent P := ⟨c, a, fun h => hac h.symm⟩
    (A.Meet B ∧ B.Meet C ∧ C.Meet A) ∧ (A.Meet B' ∧ B'.Meet C' ∧ C'.Meet A) := by
  intro A B C B' C'
  refine ⟨⟨⟨a, ?_, ?_⟩, ⟨a, ?_, ?_⟩, ⟨a, ?_, ?_⟩⟩, ⟨⟨b, ?_, ?_⟩, ⟨c, ?_, ?_⟩, ⟨a, ?_, ?_⟩⟩⟩ <;>
    simp [Agent.Has, A, B, C, B', C']

/-! ## The potential survives -/

theorem hyper_rosenthal {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) (k : Nat) (hk : k < m)
    (w : P) : pot m (update σ k w) - pot m σ = 2 * (cost m (update σ k w) k - cost m σ k) :=
  rosenthal m σ k hk w

/-! ## The uniform mix and the weighted degree -/

section Uniform
variable {P : Type} [DecidableEq P] (m : Nat) (k : Nat → Nat) (port : Nat → Nat → P)

/-- How strongly agent `j` sits on `v` in the uniform mix: `1/k j` if `v` is one of its ports. -/
def share (j : Nat) (v : P) : Rat := sumTo (k j) (fun r => ind v (port j r)) / (k j : Rat)

/-- The weighted degree `Σ_j share j v`. -/
def wdeg (v : P) : Rat := sumTo m (fun j => share k port j v)

/-- The expected load seen by agent `i` on `v` in the uniform mix. -/
def ucost (i : Nat) (v : P) : Rat := sumTo m (fun j => if j = i then 0 else share k port j v)

theorem ucost_eq (i : Nat) (hi : i < m) (v : P) :
    ucost m k port i v = wdeg m k port v - share k port i v := by
  simp only [ucost, wdeg]; exact sum_drop m i hi _

/-- An agent sits on each of its own ports with share `1/k`. -/
theorem share_own (i : Nat) (r : Nat) (hr : r < k i)
    (hnd : ∀ r s, r < k i → s < k i → port i r = port i s → r = s) :
    share k port i (port i r) = 1 / (k i : Rat) := by
  simp only [share]
  rw [sumTo_single (k i) r _ hr (fun s _ hs => by
    simp only [ind]
    have : port i r ≠ port i s := fun h => hs (hnd r s hr (by assumption) h).symm
    simp only [this, ↓reduceIte])]
  simp only [ind, ↓reduceIte]

/-- **What replaces "regular".** The uniform mix rests exactly when the ports of every agent have
the same weighted degree. -/
theorem uniform_rest_iff
    (hnd : ∀ i r s, r < k i → s < k i → port i r = port i s → r = s) :
    (∀ i, i < m → ∀ r s, r < k i → s < k i →
        ucost m k port i (port i r) = ucost m k port i (port i s)) ↔
      (∀ i, i < m → ∀ r s, r < k i → s < k i → wdeg m k port (port i r) = wdeg m k port (port i s)) := by
  constructor
  · intro h i hi r s hr hs
    have := h i hi r s hr hs
    rw [ucost_eq m k port i hi, ucost_eq m k port i hi, share_own k port i r hr (hnd i),
      share_own k port i s hs (hnd i)] at this
    grind
  · intro h i hi r s hr hs
    rw [ucost_eq m k port i hi, ucost_eq m k port i hi, share_own k port i r hr (hnd i),
      share_own k port i s hs (hnd i), h i hi r s hr hs]

end Uniform

end Obelisk.Games
