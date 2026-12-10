import Mathlib
import ObeliskV6.Analysis.Information.Shannon

/-!
# Reconstructing a whole from a reduction: the loss splits into a lift and a reduced part

Mathlib, natural logarithm. Uses `Shannon` (`relEnt`, `ent`, `avg`, `loss`, `loss_eq_ent_sub`).

A reduction `q : X → B` groups the states of a whole into classes; `push q p` is the reduced law.
A law `r` on the classes is *lifted* to the whole by spreading each class's mass evenly over the
class (`lift q r`); lifting the reduced law itself is `avg q p` of `Shannon` (`lift_push`).

**Proved.**
* `lift_chain`: for every law `p` on the whole and every positive law `r` on the classes,
  `D(p ‖ lift r) = D(p ‖ lift (push p)) + D(push p ‖ r)`. The cost of reconstructing the whole from
  a reduced model `r` is the cost of reconstructing it from its own reduction (the loss of `q`), plus
  how far the reduced model is from the reduction.
* `lift_loss`: the first term is the entropy deficit of uniform reconstruction:
  `D(p ‖ lift (push p)) = H(push p) + Σ_x p x · log |q⁻¹(q x)| − H(p)`.
Applied to laws of whole paths, with `q` reducing each time step, this is the identity for path laws
`D(P_X ‖ R_B↑) = D(P_X ‖ P_B↑) + D(P_B ‖ R_B)`. Both parts are of the information-projection
(Pythagorean) kind; what is added here is the form in which a reduction of a whole meets a model of
the reduced process.
-/

namespace ObeliskV6.Analysis.Information.LiftChain

open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- The reduced law: the mass of each class. -/
def push (q : X → B) (p : X → ℝ) (b : B) : ℝ := ∑ x ∈ univ.filter (fun x => q x = b), p x

/-- A law on the classes, spread evenly over each class. -/
def lift (q : X → B) (r : B → ℝ) (x : X) : ℝ := r (q x) / (fibre q x).card

omit [Fintype B] in
theorem fibre_sum (q : X → B) (p : X → ℝ) (x : X) : ∑ y ∈ fibre q x, p y = push q p (q x) := rfl

omit [Fintype B] in
theorem lift_push (q : X → B) (p : X → ℝ) : lift q (push q p) = avg q p := by
  funext x; simp only [lift, avg, fibre_sum]

omit [Fintype B] in
theorem push_nonneg (q : X → B) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (b : B) : 0 ≤ push q p b :=
  Finset.sum_nonneg fun x _ => hp x

/-- Summing a function of the class against `p` is summing it against the reduced law. -/
theorem sum_class (q : X → B) (p : X → ℝ) (h : B → ℝ) :
    ∑ x, p x * h (q x) = ∑ b, push q p b * h b := by
  rw [← Finset.sum_fiberwise Finset.univ q (fun x => p x * h (q x))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [push, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- **The chain rule for a reduction.** -/
theorem lift_chain (q : X → B) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {r : B → ℝ} (hr : ∀ b, 0 < r b) :
    relEnt p (lift q r) = loss q p + relEnt (push q p) r := by
  have hsplit : ∀ x, p x * Real.log (p x / lift q r x) =
      p x * Real.log (p x / avg q p x) + p x * Real.log (push q p (q x) / r (q x)) := by
    intro x
    rcases (hp x).lt_or_eq with h | h
    · have ha := avg_pos_of q hp h
      have hc : (0 : ℝ) < (fibre q x).card := card_fibre_pos q x
      have hs : 0 < push q p (q x) := by
        rw [← fibre_sum]
        exact lt_of_lt_of_le h (Finset.single_le_sum (f := p) (fun y _ => hp y) (mem_fibre_self q x))
      have hl : lift q r x = r (q x) / (fibre q x).card := rfl
      have hav : avg q p x = push q p (q x) / (fibre q x).card := by
        simp only [avg, fibre_sum]
      rw [← mul_add, ← Real.log_mul (div_pos h ha).ne' (div_pos hs (hr _)).ne', hl, hav]
      congr 2
      field_simp
    · rw [← h]; simp
  unfold relEnt loss
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib]
  congr 1
  exact sum_class q p (fun b => Real.log (push q p b / r b))

/-- **The loss is the deficit of uniform reconstruction.** -/
theorem lift_loss (q : X → B) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    loss q p = ent (push q p) + ∑ x, p x * Real.log (fibre q x).card - ent p := by
  rw [loss_eq_ent_sub q hp]
  have key : ent (avg q p) = ent (push q p) + ∑ x, p x * Real.log (fibre q x).card := by
    -- `ent (avg q p) = −Σ p log avg` (`avg` is constant on fibres with the same fibre mass)
    have e1 : ent (avg q p) = -∑ x, p x * Real.log (avg q p x) := by
      have := relEnt_eq_sub (p := p) (q := avg q p) hp (fun x hx => avg_pos_of q hp hx)
      have h2 := loss_eq_ent_sub q hp
      unfold loss at h2
      linarith
    have e2 : ∀ x, p x * Real.log (avg q p x) =
        p x * Real.log (push q p (q x)) - p x * Real.log (fibre q x).card := by
      intro x
      rcases (hp x).lt_or_eq with h | h
      · have hc : (0 : ℝ) < (fibre q x).card := card_fibre_pos q x
        have hs : 0 < push q p (q x) := by
          rw [← fibre_sum]
          exact lt_of_lt_of_le h
            (Finset.single_le_sum (f := p) (fun y _ => hp y) (mem_fibre_self q x))
        simp only [avg, fibre_sum]
        rw [Real.log_div hs.ne' hc.ne']; ring
      · rw [← h]; simp
    have e3 : ∑ x, p x * Real.log (push q p (q x)) = -ent (push q p) := by
      rw [sum_class q p (fun b => Real.log (push q p b))]
      unfold ent
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Real.negMulLog]; ring
    rw [e1, Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_sub_distrib, e3]; ring
  rw [key]

end

end ObeliskV6.Analysis.Information.LiftChain
