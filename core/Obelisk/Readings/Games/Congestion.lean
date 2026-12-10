import Obelisk.Readings.Games.Split

/-!
# Congestion on ports: the potential, the half-and-half mix, and where it breaks

Lean core only, over `ℚ`. Reading: it adds a payoff (the load on a port). Finite sums over the
agents `0, …, m − 1`; no distance, angle or measure.

A population of `m` agents: agent `i` has the two ports `a i ≠ b i` (an edge of the graph of
agents, `Obelisk.Readings.Games.PortGraph`). Each agent uses one of its ports. The payoff is
read from incidence alone: an agent pays the number of agents on the port it uses (itself
included). Two agents that share no port never meet; two that share a port meet exactly when both
use it.

**Pure play.** `load σ v` counts the agents on `v`, `cost σ i = load σ (σ i)`.
* `rosenthal`: the number `pot σ` of ordered pairs of agents on the same port
  (`Σ_v load(v)²`) changes, when one agent changes port, by exactly twice that agent's change of
  cost. So congestion on ports is an exact potential game, and the potential is the sum of the
  squared counts per port; the count per port is its sufficient statistic.

**Mixed play.** Agent `j` uses `a j` with chance `x j`; `on x j v` is its chance of being on `v`,
`ecost x i v` the expected number of other agents on `v`, `deg v` the number of agents with port
`v`, and `rep x i = x i (1 − x i) (ecost x i (b i) − ecost x i (a i))` the replicator field (an
agent's share moves to its cheaper port).
* `half_rest_iff`: the half-and-half mix at every agent is a rest point exactly when every agent
  joins two ports of the same degree: exactly when every connected part of the graph is regular.
* `half_breaks_along_cycles`: at such a graph, move the mix by `ε y` along a circulation `y` (a
  cycle of the graph: at every port the shares in and out balance, the blind patterns of
  `IntervalCochains`). Then the field is exactly `(1/4 − ε² y_i²) · 2 ε y_i`: it points along `y`,
  away from the half-and-half mix. So the swap-symmetric mix rests on every regular graph and
  breaks along every cycle of agents: a cycle settles on one of its two orientations.

Exact certificate: `engine/games/port_graph.py` (all graphs on at most five ports).
-/
namespace Obelisk.Games
open Obelisk

variable {P : Type} [DecidableEq P]

/-- `1` if `v = w`, else `0`. -/
def ind (v w : P) : Rat := if v = w then 1 else 0

theorem sum_drop (m i : Nat) (hi : i < m) (g : Nat → Rat) :
    sumTo m (fun j => if j = i then 0 else g j) = sumTo m g - g i := by
  have h : sumTo m g - sumTo m (fun j => if j = i then 0 else g j) = g i := by
    rw [sumTo_sub]
    rw [sumTo_single m i _ hi (fun j _ hj => by simp only [hj, ↓reduceIte]; grind)]
    simp only [↓reduceIte]; grind
  grind

/-! ## Pure play: the potential -/

section Pure
variable (m : Nat)

def load (σ : Nat → P) (v : P) : Rat := sumTo m (fun j => ind (σ j) v)
def cost (σ : Nat → P) (i : Nat) : Rat := load m σ (σ i)
def pot (σ : Nat → P) : Rat := sumTo m (fun i => cost m σ i)
def update (σ : Nat → P) (k : Nat) (w : P) : Nat → P := fun j => if j = k then w else σ j

/-- **Rosenthal.** One agent's change of port changes the potential by twice its change of cost. -/
theorem rosenthal (σ : Nat → P) (k : Nat) (hk : k < m) (w : P) :
    pot m (update σ k w) - pot m σ = 2 * (cost m (update σ k w) k - cost m σ k) := by
  -- for i ≠ k only the term j = k of cost i changes
  have hoff : ∀ i, i < m → i ≠ k →
      cost m (update σ k w) i - cost m σ i = ind w (σ i) - ind (σ k) (σ i) := by
    intro i _ hik
    simp only [cost, load]
    rw [sumTo_sub]
    have hui : update σ k w i = σ i := by simp only [update, hik, ↓reduceIte]
    rw [hui, sumTo_single m k _ hk (fun j _ hj => by
      simp only [update, hj, ↓reduceIte]; grind)]
    simp only [update, ↓reduceIte]
  have huk : update σ k w k = w := by simp only [update, ↓reduceIte]
  -- the change at k, written with the counts before the move
  have hk' : cost m (update σ k w) k - cost m σ k =
      (load m σ w - ind (σ k) w + 1) - load m σ (σ k) := by
    simp only [cost, huk]
    have e : load m (update σ k w) w = load m σ w - ind (σ k) w + 1 := by
      simp only [load]
      have := sum_drop m k hk (fun j => ind (σ j) w)
      have h2 : sumTo m (fun j => ind (update σ k w j) w) =
          sumTo m (fun j => if j = k then 0 else ind (σ j) w) + 1 := by
        have h3 : sumTo m (fun j => ind (update σ k w j) w) -
            sumTo m (fun j => if j = k then 0 else ind (σ j) w) = 1 := by
          rw [sumTo_sub, sumTo_single m k _ hk (fun j _ hj => by
            simp only [update, hj, ↓reduceIte]; grind)]
          simp only [update, ↓reduceIte, ind]; try grind
        grind
      rw [h2, this]
    rw [e]
  -- sum the changes
  have hsum : pot m (update σ k w) - pot m σ =
      sumTo m (fun i => if i = k then 0 else ind w (σ i) - ind (σ k) (σ i)) +
        (cost m (update σ k w) k - cost m σ k) := by
    simp only [pot]
    rw [sumTo_sub]
    have := sum_drop m k hk (fun i => cost m (update σ k w) i - cost m σ i)
    have hc : sumTo m (fun i => if i = k then 0 else cost m (update σ k w) i - cost m σ i) =
        sumTo m (fun i => if i = k then 0 else ind w (σ i) - ind (σ k) (σ i)) := by
      apply sumTo_congr; intro i hi
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]
      · simp only [hik, ↓reduceIte]; exact hoff i hi hik
    grind
  have hrest : sumTo m (fun i => if i = k then 0 else ind w (σ i) - ind (σ k) (σ i)) =
      (load m σ w - ind (σ k) w) - (load m σ (σ k) - 1) := by
    rw [sum_drop m k hk]
    have e1 : sumTo m (fun i => ind w (σ i) - ind (σ k) (σ i)) =
        load m σ w - load m σ (σ k) := by
      simp only [load]; rw [sumTo_sub]
      apply sumTo_congr; intro i _
      simp only [ind]
      by_cases h1 : w = σ i <;> by_cases h2 : σ k = σ i <;>
        simp only [h1, h2, ↓reduceIte] <;> grind
    rw [e1]
    have e2 : ind w (σ k) = ind (σ k) w := by
      simp only [ind]; by_cases h : w = σ k <;> simp only [h, ↓reduceIte] <;> grind
    have e3 : ind (σ k) (σ k) = 1 := by simp only [ind, ↓reduceIte]
    rw [e2, e3]; grind
  rw [hsum, hrest, hk']; grind

end Pure

/-! ## Mixed play: the half-and-half mix -/

section Mixed
variable (m : Nat) (a b : Nat → P)

/-- The chance that agent `j` is on `v`. -/
def on (x : Nat → Rat) (j : Nat) (v : P) : Rat := x j * ind v (a j) + (1 - x j) * ind v (b j)

/-- The expected number of other agents on `v`, seen by agent `i`. -/
def ecost (x : Nat → Rat) (i : Nat) (v : P) : Rat :=
  sumTo m (fun j => if j = i then 0 else on a b x j v)

/-- The number of agents with port `v`. -/
def deg (v : P) : Rat := sumTo m (fun j => ind v (a j) + ind v (b j))

/-- The net share at `v` of a direction `y` of change: `Σ_j y_j ([v = a j] − [v = b j])`. -/
def flow (y : Nat → Rat) (v : P) : Rat := sumTo m (fun j => y j * (ind v (a j) - ind v (b j)))

/-- The replicator field: an agent's share moves toward its cheaper port. -/
def rep (x : Nat → Rat) (i : Nat) : Rat :=
  x i * (1 - x i) * (ecost m a b x i (b i) - ecost m a b x i (a i))

theorem sum_on (ε : Rat) (y : Nat → Rat) (v : P) :
    sumTo m (fun j => on a b (fun j => 1 / 2 + ε * y j) j v) =
      (1 / 2) * deg m a b v + ε * flow m a b y v := by
  simp only [deg, flow]
  rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add']
  apply sumTo_congr; intro j _
  simp only [on]; grind

theorem ecost_shift (ε : Rat) (y : Nat → Rat) (i : Nat) (hi : i < m) (v : P) :
    ecost m a b (fun j => 1 / 2 + ε * y j) i v =
      (1 / 2) * deg m a b v + ε * flow m a b y v -
        on a b (fun j => 1 / 2 + ε * y j) i v := by
  simp only [ecost]
  rw [sum_drop m i hi, sum_on]

/-- **The half-and-half mix rests exactly on graphs whose agents join ports of equal degree.** -/
theorem half_rest_iff (hab : ∀ i, a i ≠ b i) :
    (∀ i, i < m → ecost m a b (fun _ => 1 / 2) i (a i) = ecost m a b (fun _ => 1 / 2) i (b i)) ↔
      ∀ i, i < m → deg m a b (a i) = deg m a b (b i) := by
  have e : ∀ i, i < m → ∀ v, ecost m a b (fun _ => 1 / 2) i v =
      (1 / 2) * deg m a b v - on a b (fun _ => 1 / 2) i v := by
    intro i hi v
    simp only [ecost]
    rw [sum_drop m i hi]
    have : sumTo m (fun j => on a b (fun _ => 1 / 2) j v) = (1 / 2) * deg m a b v := by
      simp only [deg]; rw [← sumTo_mul]
      apply sumTo_congr; intro j _; simp only [on]; grind
    rw [this]
  have ha : ∀ i, on a b (fun _ => 1 / 2) i (a i) = 1 / 2 := by
    intro i; have := hab i
    simp only [on, ind, ↓reduceIte]; grind
  have hb : ∀ i, on a b (fun _ => 1 / 2) i (b i) = 1 / 2 := by
    intro i; have := hab i
    simp only [on, ind, ↓reduceIte]; grind
  constructor
  · intro h i hi
    have := h i hi
    rw [e i hi, e i hi, ha, hb] at this; grind
  · intro h i hi
    rw [e i hi, e i hi, ha, hb, h i hi]

/-- **The half-and-half mix breaks along every cycle of agents.** On a graph whose agents join
ports of equal degree, along a circulation `y` the replicator field at `1/2 + ε y` is exactly
`(1/4 − ε² y_i²) · 2 ε y_i`. -/
theorem half_breaks_along_cycles (hab : ∀ i, a i ≠ b i)
    (hdeg : ∀ i, i < m → deg m a b (a i) = deg m a b (b i))
    (y : Nat → Rat) (hy : ∀ v, flow m a b y v = 0) (ε : Rat) (i : Nat) (hi : i < m) :
    rep m a b (fun j => 1 / 2 + ε * y j) i =
      (1 / 4 - ε * ε * (y i * y i)) * (2 * ε * y i) := by
  simp only [rep]
  rw [ecost_shift m a b ε y i hi, ecost_shift m a b ε y i hi, hy, hy, hdeg i hi]
  have h := hab i
  simp only [on, ind, ↓reduceIte, h, Ne.symm h]
  grind

end Mixed

end Obelisk.Games
