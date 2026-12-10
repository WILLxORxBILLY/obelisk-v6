import Obelisk.EndpointKernel
import Obelisk.Readings.Games.Tables

/-!
# Every zero-sum game splits into a transitive part and a cyclic part

Lean core only. Reading: it adds a payoff to the primitives. Finite sums of rationals over the
strategies `0, …, n − 1`; no distance, angle, measure or step in time.

For a zero-sum table `G` on `n > 0` strategies, the *rating* of `i` is its mean payoff
`rating i = (Σ_j G i j) / n`, and the *cyclic part* is what the rating leaves,
`cyc i j = G i j − (rating i − rating j)`.

* `total_zero`, `rating_sum_zero`: the payoffs of a zero-sum table add to zero, and so do the ratings.
* `cyc_zeroSum`, `cyc_row_zero`: the cyclic part is zero-sum and every strategy's payoffs in it add
  to zero; it has no transitive part left.
* `split_orthogonal`: the gradient part and the cyclic part are orthogonal,
  `Σ_i Σ_j (rating i − rating j) · cyc i j = 0`.
* `triangle_sees_cyc`: every triangle sum of `G` is the triangle sum of its cyclic part. The
  1-cocycle condition of `Obelisk.Readings.Games.Tables` reads the cyclic part only.
* `gradient_iff_cyc_zero`: `G` is a gradient on the `n` strategies exactly when its cyclic part
  vanishes, and then `rating` is the rating up to a constant.

This is the finite form of the transitive/cyclic split of a zero-sum game (Balduzzi et al. 2018, a
combinatorial Hodge decomposition on the complete graph).
-/
namespace Obelisk.Games
open Obelisk

/-! ## Finite sums over `0, …, n − 1` -/

theorem sumTo_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add' (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g :=
  EndpointKernel.sum_add n f g

theorem sumTo_neg (n : Nat) (f : Nat → Rat) : sumTo n (fun i => - f i) = - sumTo n f := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

theorem sumTo_mul (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

theorem sumTo_const (n : Nat) (c : Rat) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; push_cast; grind

theorem sumTo_comm (n : Nat) (v : Nat → Nat → Rat) :
    sumTo n (fun i => sumTo n (v i)) = sumTo n (fun j => sumTo n (fun i => v i j)) :=
  EndpointKernel.prefix_transpose v n n

/-! ## The rating and the cyclic part -/

/-- The rating of strategy `i`: its mean payoff. -/
def rating (n : Nat) (G : Nat → Nat → Rat) (i : Nat) : Rat := sumTo n (G i) / n

/-- The cyclic part: what the rating leaves. -/
def cyc (n : Nat) (G : Nat → Nat → Rat) (i j : Nat) : Rat := G i j - (rating n G i - rating n G j)

variable (n : Nat) (G : Nat → Nat → Rat)

theorem total_zero (h : ∀ i j, G i j + G j i = 0) :
    sumTo n (fun i => sumTo n (G i)) = 0 := by
  have hc := sumTo_comm n G
  have hneg : sumTo n (fun j => sumTo n (fun i => G i j)) = - sumTo n (fun i => sumTo n (G i)) := by
    rw [← sumTo_neg]
    apply sumTo_congr; intro j _
    rw [← sumTo_neg]
    apply sumTo_congr; intro i _
    have := h i j; grind
  grind

theorem rating_sum_zero (h : ∀ i j, G i j + G j i = 0) : sumTo n (rating n G) = 0 := by
  have : sumTo n (rating n G) = (1 / (n : Rat)) * sumTo n (fun i => sumTo n (G i)) := by
    rw [← sumTo_mul]; apply sumTo_congr; intro i _; simp only [rating]; grind
  rw [this, total_zero n G h]; grind

theorem cyc_zeroSum (h : ∀ i j, G i j + G j i = 0) (i j : Nat) :
    cyc n G i j + cyc n G j i = 0 := by
  have := h i j; simp only [cyc]; grind

theorem cyc_row_zero (hn : 0 < n) (h : ∀ i j, G i j + G j i = 0) (i : Nat) :
    sumTo n (cyc n G i) = 0 := by
  have e : sumTo n (cyc n G i) =
      sumTo n (G i) + (- sumTo n (fun _ => rating n G i)) + sumTo n (rating n G) := by
    rw [← sumTo_neg, ← sumTo_add', ← sumTo_add']
    apply sumTo_congr; intro j _; simp only [cyc]; grind
  rw [e, sumTo_const, rating_sum_zero n G h]
  have hn' : (n : Rat) ≠ 0 := by
    have : (0 : Rat) < n := by exact_mod_cast hn
    grind
  simp only [rating]
  have hinv := Rat.mul_inv_cancel (n : Rat) hn'
  rw [Rat.div_def]
  generalize sumTo n (G i) = s at *
  generalize (n : Rat)⁻¹ = t at *
  grind

/-- **Orthogonality.** The gradient part and the cyclic part of a zero-sum table are orthogonal. -/
theorem split_orthogonal (hn : 0 < n) (h : ∀ i j, G i j + G j i = 0) :
    sumTo n (fun i => sumTo n (fun j => (rating n G i - rating n G j) * cyc n G i j)) = 0 := by
  have e1 : sumTo n (fun i => sumTo n (fun j => (rating n G i - rating n G j) * cyc n G i j)) =
      sumTo n (fun i => rating n G i * sumTo n (cyc n G i)) +
        - sumTo n (fun i => sumTo n (fun j => rating n G j * cyc n G i j)) := by
    rw [← sumTo_neg, ← sumTo_add']
    apply sumTo_congr; intro i _
    rw [← sumTo_mul, ← sumTo_neg, ← sumTo_add']
    apply sumTo_congr; intro j _; grind
  have e2 : sumTo n (fun i => rating n G i * sumTo n (cyc n G i)) = 0 := by
    apply sumTo_zero; intro i _; rw [cyc_row_zero n G hn h i]; grind
  have e3 : sumTo n (fun i => sumTo n (fun j => rating n G j * cyc n G i j)) = 0 := by
    rw [sumTo_comm n (fun i j => rating n G j * cyc n G i j)]
    apply sumTo_zero; intro j _
    have : sumTo n (fun i => rating n G j * cyc n G i j) =
        rating n G j * (- sumTo n (cyc n G j)) := by
      rw [← sumTo_neg, ← sumTo_mul]
      apply sumTo_congr; intro i _
      have := cyc_zeroSum n G h i j; grind
    rw [this, cyc_row_zero n G hn h j]; grind
  rw [e1, e2, e3]; grind

/-- Every triangle sum of a table is the triangle sum of its cyclic part. -/
theorem triangle_sees_cyc (i j k : Nat) : triangle G i j k = triangle (cyc n G) i j k := by
  simp only [triangle, cyc]; grind

/-- A zero-sum table is a gradient on its `n` strategies exactly when its cyclic part vanishes. -/
theorem gradient_iff_cyc_zero (hn : 0 < n) :
    (∃ r : Nat → Rat, ∀ i j, i < n → j < n → G i j = r i - r j) ↔
      ∀ i j, i < n → j < n → cyc n G i j = 0 := by
  have hn' : (n : Rat) ≠ 0 := by
    have : (0 : Rat) < n := by exact_mod_cast hn
    grind
  constructor
  · intro ⟨r, hr⟩
    have hrat : ∀ i, i < n → rating n G i = r i - sumTo n r / n := by
      intro i hi
      simp only [rating]
      have : sumTo n (G i) = sumTo n (fun _ => r i) + - sumTo n r := by
        rw [← sumTo_neg, ← sumTo_add']
        apply sumTo_congr; intro j hj; rw [hr i j hi hj]; grind
      rw [this, sumTo_const, Rat.div_def, Rat.div_def]
      have hinv := Rat.mul_inv_cancel (n : Rat) hn'
      generalize sumTo n r = s at *
      generalize (n : Rat)⁻¹ = t at *
      grind
    intro i j hi hj
    simp only [cyc]; rw [hrat i hi, hrat j hj, hr i j hi hj]; grind
  · intro hc
    exact ⟨rating n G, fun i j hi hj => by have := hc i j hi hj; simp only [cyc] at this; grind⟩

end Obelisk.Games
