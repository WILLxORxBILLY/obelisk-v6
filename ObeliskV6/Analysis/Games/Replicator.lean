import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# The replicator flow of a zero-sum game conserves relative entropy

Reading, on Mathlib: real numbers, logarithms and derivatives in time.

A zero-sum table `A` (`A i j + A j i = 0`, as `Obelisk.Games.ZeroSum`) on `n` strategies. A
population `x t` (all shares positive) follows the replicator flow
`ẋ_i = x_i ((A x)_i − xᵀ A x)`. A rest point `p` has `A p = 0` (an interior rest point of a
zero-sum game; with `Σ p = 1` this is `(A p)_i = pᵀ A p` for all `i`).

* `quad_zero`: `xᵀ A x = 0`. In a zero-sum game the mean payoff of every population is zero.
* `rest_pairing_zero`: `pᵀ A x = 0` for every `x` when `A p = 0`.
* `potential_hasDerivAt_zero`, `potential_const`: `V(t) = Σ_i p_i log x_i(t)` has derivative zero
  and is constant along the flow.
* `relEntropy_const`: so the relative entropy `D(p ‖ x(t)) = Σ_i p_i log (p_i / x_i(t))` of the
  rest point to the population is constant: the flow neither approaches nor leaves the rest point.

`relEntropy` is stated here for this file only; it is to be replaced by the Information lane's
definition once that is on `main`.
-/
namespace ObeliskV6.Analysis.Games
open Finset

variable {n : ℕ}

/-- A zero-sum table. -/
def ZeroSum (A : Fin n → Fin n → ℝ) : Prop := ∀ i j, A i j + A j i = 0

/-- The payoff to strategy `i` against the population `x`: `(A x)_i`. -/
def payoff (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, A i j * x j

/-- The mean payoff `xᵀ A x`. -/
def meanPayoff (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, x i * payoff A x i

/-- The relative entropy `D(p ‖ x) = Σ_i p_i log (p_i / x_i)`. -/
noncomputable def relEntropy (p x : Fin n → ℝ) : ℝ := ∑ i, p i * Real.log (p i / x i)

theorem quad_zero (A : Fin n → Fin n → ℝ) (hA : ZeroSum A) (x : Fin n → ℝ) :
    meanPayoff A x = 0 := by
  have h : meanPayoff A x = ∑ i, ∑ j, x i * A i j * x j := by
    simp only [meanPayoff, payoff, mul_sum]; congr 1; ext i; congr 1; ext j; ring
  have h2 : ∑ i, ∑ j, x i * A i j * x j = -∑ i, ∑ j, x i * A i j * x j := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]; congr 1; ext i
    rw [← sum_neg_distrib]; congr 1; ext j
    have := hA i j; linear_combination x i * x j * this
  linarith

theorem rest_pairing_zero (A : Fin n → Fin n → ℝ) (hA : ZeroSum A) (p : Fin n → ℝ)
    (hp : ∀ i, payoff A p i = 0) (x : Fin n → ℝ) : ∑ i, p i * payoff A x i = 0 := by
  have h : ∑ i, p i * payoff A x i = ∑ j, x j * -payoff A p j := by
    simp only [payoff, mul_sum, ← sum_neg_distrib]
    rw [sum_comm]; congr 1; ext j; congr 1; ext i
    have := hA i j; linear_combination p i * x j * this
  rw [h]; simp [hp]

/-- The potential `V = Σ_i p_i log x_i`. -/
noncomputable def potential (p x : Fin n → ℝ) : ℝ := ∑ i, p i * Real.log (x i)

variable (A : Fin n → Fin n → ℝ) (hA : ZeroSum A) (p : Fin n → ℝ) (hp : ∀ i, payoff A p i = 0)
  (x : ℝ → Fin n → ℝ) (hx : ∀ t i, 0 < x t i)
  (hflow : ∀ t i, HasDerivAt (fun s => x s i) (x t i * (payoff A (x t) i - meanPayoff A (x t))) t)
include hA hp hx hflow

theorem potential_hasDerivAt_zero (t : ℝ) : HasDerivAt (fun s => potential p (x s)) 0 t := by
  have hsum : HasDerivAt (fun s => ∑ i, p i * Real.log (x s i))
      (∑ i, p i * ((x t i * (payoff A (x t) i - meanPayoff A (x t))) / x t i)) t :=
    HasDerivAt.fun_sum (fun i _ => ((hflow t i).log (hx t i).ne').const_mul (p i))
  have e : ∑ i, p i * ((x t i * (payoff A (x t) i - meanPayoff A (x t))) / x t i) = 0 := by
    rw [quad_zero A hA (x t)]
    have : ∀ i, p i * ((x t i * (payoff A (x t) i - 0)) / x t i) = p i * payoff A (x t) i := by
      intro i; rw [sub_zero, mul_div_cancel_left₀ _ (hx t i).ne']
    simp only [this]
    exact rest_pairing_zero A hA p hp (x t)
  rw [e] at hsum
  exact hsum

theorem potential_const (s t : ℝ) : potential p (x s) = potential p (x t) := by
  have hd : ∀ u, HasDerivAt (fun s => potential p (x s)) 0 u :=
    potential_hasDerivAt_zero A hA p hp x hx hflow
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s t

/-- **Conservation.** Along the replicator flow of a zero-sum game, the relative entropy of a rest
point `p` (all `p_i > 0`) to the population is constant. -/
theorem relEntropy_const (hp0 : ∀ i, 0 < p i) (s t : ℝ) :
    relEntropy p (x s) = relEntropy p (x t) := by
  have e : ∀ u, relEntropy p (x u) = ∑ i, p i * Real.log (p i) - potential p (x u) := by
    intro u
    simp only [relEntropy, potential, ← sum_sub_distrib]
    congr 1; ext i
    rw [Real.log_div (hp0 i).ne' (hx u i).ne']; ring
  rw [e s, e t, potential_const A hA p hp x hx hflow s t]

end ObeliskV6.Analysis.Games
