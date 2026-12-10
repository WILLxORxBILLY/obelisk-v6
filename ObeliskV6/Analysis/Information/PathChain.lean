import Mathlib
import ObeliskV6.Analysis.Information.EntropicOrder

/-!
# The chain rule for path laws: what a retained record keeps of the arrow of time, and that this is
# a different condition from keeping the future

Mathlib. Natural logarithm. A path law `P` on `I × J` (the retained record `y ∈ I`, the rest of
the path `x ∈ J`), a second law `Q` (the reversed experiment on the same paths). Both positive.

Proved:
* `relEnt_chain`: **`D(P ‖ Q) = D(P_Y ‖ Q_Y) + Σ_y P_Y(y) · D(P(·|y) ‖ Q(·|y))`** on
  `Shannon.relEnt`. The second term is the time-direction information the record `Y` loses; it is
  `≥ 0` (`lost_nonneg`), so the record never shows more arrow than the path (`record_le`).
* **Two different conditions.** Keeping the future (the record fixes the law of what comes next)
  and keeping the arrow (`D(P_Y ‖ Q_Y) = D(P ‖ Q)`) are separate:
  - `arrow_lost_future_kept`: a biased cycle on three states (stay `1/3`, step forward `1/2`, step
    back `1/6`), started in its uniform law, one step. The record is the present state, which by the
    Markov law fixes the whole future. The record's law is uniform under both `P` and its reversal,
    so `D(P_Y ‖ Q_Y) = 0`, while `D(P ‖ Q) = (1/3) log 3 > 0`: the present keeps the future and none
    of the arrow.
  - `arrow_kept_future_lost`: two equal bits (`x₀ = x₁`, each value with chance `½`) are reversible
    (`P` equals its reversal, so every record keeps the whole arrow, `D = 0`), yet the past shares
    `log 2` with the future (`EntropicOrder.diagonal_shared`): a record that drops the past keeps the
    arrow and loses the future.
-/

namespace ObeliskV6.Analysis.Information.PathChain

open Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The conditional law `P(· | y)`. -/
def cond (P : I × J → ℝ) (y : I) : J → ℝ := fun x => P (y, x) / rowTot P y

theorem rowTot_pos {P : I × J → ℝ} (hP : ∀ z, 0 < P z) [Nonempty J] (y : I) : 0 < rowTot P y :=
  Finset.sum_pos (fun x _ => hP (y, x)) Finset.univ_nonempty

/-- **The chain rule for relative entropy of path laws.** -/
theorem relEnt_chain [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ z, 0 < P z) (hQ : ∀ z, 0 < Q z) :
    relEnt P Q = relEnt (rowTot P) (rowTot Q) +
      ∑ y, rowTot P y * relEnt (cond P y) (cond Q y) := by
  unfold relEnt cond
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpy := rowTot_pos hP y
  have hqy := rowTot_pos hQ y
  rw [Finset.mul_sum]
  have hsum : rowTot P y = ∑ x, P (y, x) := rfl
  rw [show rowTot P y * Real.log (rowTot P y / rowTot Q y) =
      ∑ x, P (y, x) * Real.log (rowTot P y / rowTot Q y) by rw [hsum, Finset.sum_mul]]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp := hP (y, x)
  have hq := hQ (y, x)
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hpy.ne' hqy.ne',
    Real.log_div (div_pos hp hpy).ne' (div_pos hq hqy).ne', Real.log_div hp.ne' hpy.ne',
    Real.log_div hq.ne' hqy.ne']
  field_simp
  ring

theorem lost_nonneg [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ z, 0 < P z) (hQ : ∀ z, 0 < Q z) :
    0 ≤ ∑ y, rowTot P y * relEnt (cond P y) (cond Q y) := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (rowTot_pos hP y).le ?_
  have hpy := rowTot_pos hP y
  have hqy := rowTot_pos hQ y
  apply relEnt_nonneg (fun x => (div_pos (hP _) hpy).le) (fun x => (div_pos (hQ _) hqy).le)
    (fun x _ => div_pos (hQ _) hqy)
  rw [← Finset.sum_div, ← Finset.sum_div]
  show rowTot P y / rowTot P y = rowTot Q y / rowTot Q y
  rw [div_self hpy.ne', div_self hqy.ne']

/-- The record never shows more arrow than the whole path. -/
theorem record_le [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ z, 0 < P z) (hQ : ∀ z, 0 < Q z) :
    relEnt (rowTot P) (rowTot Q) ≤ relEnt P Q := by
  rw [relEnt_chain hP hQ]; linarith [lost_nonneg hP hQ]

/-! ## Keeping the future without the arrow -/

/-- The biased cycle on three states: stay `1/3`, forward `1/2`, back `1/6`. -/
def cyc (a b : Fin 3) : ℝ :=
  if b = a then 1 / 3 else if b = a + 1 then 1 / 2 else 1 / 6

/-- The one-step path law `(y, x)` = (present, past), started uniform: `P = T(x, y)/3`. -/
def fwd : Fin 3 × Fin 3 → ℝ := fun z => cyc z.2 z.1 / 3

/-- Its reversal: `Q = T(y, x)/3`. -/
def bwd : Fin 3 × Fin 3 → ℝ := fun z => cyc z.1 z.2 / 3

/-- **The present keeps none of the arrow; the path carries `(1/3) log 3` of it.** -/
theorem arrow_lost_future_kept :
    relEnt (rowTot fwd) (rowTot bwd) = 0 ∧ relEnt fwd bwd = (1 / 3) * Real.log 3 := by
  constructor
  · have h1 : rowTot fwd = fun _ => 1 / 3 := by
      funext y; fin_cases y <;> simp [rowTot, fwd, cyc, Fin.sum_univ_three] <;> norm_num
    have h2 : rowTot bwd = fun _ => 1 / 3 := by
      funext y; fin_cases y <;> simp [rowTot, bwd, cyc, Fin.sum_univ_three] <;> norm_num
    rw [h1, h2]; simp [relEnt]
  · simp only [relEnt, fwd, bwd, cyc, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
    rw [show (1 : ℝ) / 3 = 3⁻¹ by norm_num, Real.log_inv]
    ring

/-! ## Keeping the arrow without the future -/

/-- Two equal bits. -/
def copy : Fin 2 × Fin 2 → ℝ := fun z => if z.1 = z.2 then 1 / 2 else 0

/-- The reversal of `copy` is `copy`: no arrow at all, so every record keeps all of it. -/
theorem copy_reversible : (fun z : Fin 2 × Fin 2 => copy (z.2, z.1)) = copy := by
  funext z; simp only [copy, eq_comm]

/-- **The past shares `log 2` with the future**, which a record that drops the past loses. -/
theorem arrow_kept_future_lost :
    sharedInfo copy = Real.log 2 := by
  have h : copy = EntropicOrder.diagonal (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    funext z; simp [copy, EntropicOrder.diagonal]
  rw [h, EntropicOrder.diagonal_shared _ (fun _ => by norm_num) (by norm_num)]
  simp [ent, negMulLog]

end

end ObeliskV6.Analysis.Information.PathChain
