import Obelisk.Readings.Games.Split

/-!
# The replicator step is Bayes' rule

Lean core only. Finite sums of rationals over the types `0, …, n − 1`; no distance, angle or
measure. Reading: it adds a fitness (a payoff that does not depend on the population).

With a fitness `f` that does not depend on the population, one discrete replicator step sends the
shares `x` to `x_i f_i / Σ_j x_j f_j`. Bayes' rule sends a prior `x` and a likelihood `f` of the
observed datum to the posterior `x_i f_i / Σ_j x_j f_j`. They are one map (`repStep_eq_posterior`).

* `repStep_sum`: the step keeps the total share at one.
* `repStep_comp` (**sequential is batch**): two steps with fitnesses `f` and then `g` are one
  step with fitness `f g`. In Bayes' words: updating on two independent data in turn is updating
  once on their joint likelihood. The steps compose with no memory of the order.
* `repStep_const`: a fitness equal on every type leaves the population where it is: an
  uninformative datum leaves the prior unchanged.
-/
namespace Obelisk.Games
open Obelisk

/-- The mean fitness `Σ_j x_j f_j`. -/
def meanFit (n : Nat) (x f : Nat → Rat) : Rat := sumTo n (fun j => x j * f j)

/-- One replicator step with a fitness that does not depend on the population. -/
def repStep (n : Nat) (x f : Nat → Rat) (i : Nat) : Rat := x i * f i / meanFit n x f

/-- Bayes' rule: posterior proportional to prior times likelihood. -/
def posterior (n : Nat) (prior lik : Nat → Rat) (i : Nat) : Rat :=
  prior i * lik i / sumTo n (fun j => prior j * lik j)

theorem repStep_eq_posterior (n : Nat) (x f : Nat → Rat) : repStep n x f = posterior n x f := rfl

theorem repStep_sum (n : Nat) (x f : Nat → Rat) (hZ : meanFit n x f ≠ 0) :
    sumTo n (repStep n x f) = 1 := by
  have e : sumTo n (repStep n x f) = (meanFit n x f)⁻¹ * meanFit n x f := by
    show sumTo n (repStep n x f) = (meanFit n x f)⁻¹ * sumTo n (fun j => x j * f j)
    rw [← sumTo_mul]
    apply sumTo_congr; intro i _
    simp only [repStep, Rat.div_def]; grind
  rw [e, Rat.inv_mul_cancel _ hZ]

theorem meanFit_repStep (n : Nat) (x f g : Nat → Rat) :
    meanFit n (repStep n x f) g = (meanFit n x f)⁻¹ * meanFit n x (fun i => f i * g i) := by
  show sumTo n (fun j => repStep n x f j * g j) =
    (meanFit n x f)⁻¹ * sumTo n (fun j => x j * (f j * g j))
  rw [← sumTo_mul]
  apply sumTo_congr; intro i _
  simp only [repStep, Rat.div_def]; grind

/-- **Sequential is batch.** Two steps are one step with the product fitness. -/
theorem repStep_comp (n : Nat) (x f g : Nat → Rat) (hZ : meanFit n x f ≠ 0)
    (hW : meanFit n x (fun i => f i * g i) ≠ 0) (i : Nat) :
    repStep n (repStep n x f) g i = repStep n x (fun i => f i * g i) i := by
  simp only [repStep]
  rw [meanFit_repStep]
  simp only [Rat.div_def]
  have h1 := Rat.mul_inv_cancel _ hZ
  have h2 := Rat.mul_inv_cancel _ hW
  have hZi : (meanFit n x f)⁻¹ ≠ 0 := by
    intro h; rw [h] at h1; grind
  have hprod : ((meanFit n x f)⁻¹ * meanFit n x (fun i => f i * g i)) ≠ 0 := by
    intro h
    have : meanFit n x f * ((meanFit n x f)⁻¹ * meanFit n x (fun i => f i * g i)) = 0 := by
      rw [h]; grind
    grind
  have h3 := Rat.mul_inv_cancel _ hprod
  generalize meanFit n x f = Z at *
  generalize meanFit n x (fun i => f i * g i) = W at *
  generalize (Z⁻¹ * W)⁻¹ = P at *
  generalize Z⁻¹ = Zi at *
  generalize W⁻¹ = Wi at *
  -- x f Zi g P = x (f g) Wi, using Zi W P = 1, Z Zi = 1, W Wi = 1
  have hP : P = Z * Wi := by
    have : P = P * (Zi * W) * (Z * Wi) := by grind
    rw [this]; grind
  rw [hP]; grind

/-- A fitness equal on every type leaves a population of total one where it is. -/
theorem repStep_const (n : Nat) (x : Nat → Rat) (c : Rat) (hc : c ≠ 0) (hx : sumTo n x = 1)
    (i : Nat) : repStep n x (fun _ => c) i = x i := by
  have hm : meanFit n x (fun _ => c) = c := by
    simp only [meanFit]
    have : sumTo n (fun j => x j * c) = c * sumTo n x := by
      rw [← sumTo_mul]; apply sumTo_congr; intro j _; grind
    rw [this, hx]; grind
  simp only [repStep]; rw [hm, Rat.mul_div_cancel hc]

end Obelisk.Games
