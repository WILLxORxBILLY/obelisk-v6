import Obelisk.EndpointKernel

/-!
# Pure gauge ⇔ zero around every plaquette of cells

Lean core only. Finite sums and differences of rationals over pairs of setpoint levels.

A reading `f` assigns a number to each pair of setpoint levels `(a, b)`; the cells are the pairs
`a ≤ b` (`Obelisk/ThreeOrders.lean`, `Obelisk/Pairs.lean`). A *plaquette* is a unit square of
cells, `(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)` with `a + 1 ≤ b`; its value is
`squareSum f a b = f (a+1) (b+1) − f a (b+1) − f (a+1) b + f a b`.

* `flat_iff_endpoint_sum`: on the cells of `n` levels, every plaquette of `f` is zero exactly
  when `f a b = F a + G b`: a function of the radial setpoint plus a function of the vertical
  setpoint.
* `flat_iff_determined`: with `Obelisk.EndpointKernel.determined_iff_endpoint_sum`, those are
  exactly the readings fixed by the totals at the two setpoints.
* `flat_count`: the plaquettes number `(n − 1)(n − 2) / 2`, the same as the unit squares that
  span what the totals miss (`Obelisk.EndpointKernel.twice_free_coordinate_count`).

*Reading (not proved):* `F a + G b` is the form of a pure gauge field `Λ` on a bipartite
structure, `Λ(x) − Λ'(y)`; a plaquette is a loop around one square; flat means zero around every
loop. Then: the totals see exactly the pure-gauge part, and what they miss is the plaquettes.
-/
namespace Obelisk.Plaquette

open Obelisk Obelisk.EndpointKernel

/-- Plaquettes with all four corners cells, within `n` levels: `a + 1 ≤ b` and `b + 1 < n`. -/
def Flat (n : Nat) (f : Grid) : Prop := ∀ a b, a + 1 ≤ b → b + 1 < n → squareSum f a b = 0

/-- Under flatness, the column step `f a (b+1) − f a b` does not depend on the row `a ≤ b`. -/
private theorem step_indep (n : Nat) (f : Grid) (hf : Flat n f) :
    ∀ a b, a ≤ b → b + 1 < n → f a (b + 1) - f a b = f 0 (b + 1) - f 0 b := by
  intro a
  induction a with
  | zero => intro b _ _; rfl
  | succ a ih =>
    intro b hab hb
    have h1 := ih b (by omega) hb
    have h2 := hf a b (by omega) hb
    simp only [squareSum] at h2
    grind

/-- Under flatness, `f a b − f 0 b` does not depend on the column `b ≥ a`. -/
private theorem diff_const (n : Nat) (f : Grid) (hf : Flat n f) (a : Nat) :
    ∀ k b, a ≤ b → b + k = n - 1 → f a b - f 0 b = f a (n - 1) - f 0 (n - 1) := by
  intro k
  induction k with
  | zero => intro b _ hb; rw [show b = n - 1 by omega]
  | succ k ih =>
    intro b hab hb
    have h1 := step_indep n f hf a b hab (by omega)
    have h2 := ih (b + 1) (by omega) (by omega)
    grind

/-- **Zero around every plaquette of cells ⇔ a function of each setpoint, added.** -/
theorem flat_iff_endpoint_sum (n : Nat) (f : Grid) :
    Flat n f ↔ ∃ F G : Nat → Rat, ∀ a b, a ≤ b → b < n → f a b = F a + G b := by
  constructor
  · intro hf
    refine ⟨fun a => f a (n - 1) - f 0 (n - 1), fun b => f 0 b, ?_⟩
    intro a b hab hb
    have := diff_const n f hf a (n - 1 - b) b hab (by omega)
    grind
  · rintro ⟨F, G, h⟩ a b hab hb
    simp only [squareSum]
    rw [h (a + 1) (b + 1) (by omega) (by omega), h a (b + 1) (by omega) (by omega),
      h (a + 1) b (by omega) (by omega), h a b (by omega) (by omega)]
    grind

/-- **Flat ⇔ fixed by the totals at the two setpoints.** -/
theorem flat_iff_determined (n : Nat) (f : Grid) : Flat n f ↔ determined n f := by
  rw [flat_iff_endpoint_sum, determined_iff_endpoint_sum]

/-- The plaquettes are indexed by the corners `0 < a < b < n`, `(n − 1)(n − 2) / 2` of them. -/
theorem flat_count (n : Nat) :
    (∀ a b, (a, b) ∈ corners n ↔ 0 < a ∧ a < b ∧ b < n) ∧
    2 * (corners n).length = (n - 1) * (n - 2) :=
  ⟨corner_membership n, twice_free_coordinate_count n⟩

end Obelisk.Plaquette
