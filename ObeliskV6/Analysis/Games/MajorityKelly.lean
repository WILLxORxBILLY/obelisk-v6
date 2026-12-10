import ObeliskV6.Analysis.Games.Credit
import ObeliskV6.Analysis.Games.CubicEntropy

/-!
# Kelly on the majority response: worth nothing exactly at one bit

Reading, on Mathlib. Uses `Games.Credit`, `Games.CubicEntropy` and `Information.Shannon`.

A bettor bets each round on whether the drawn response is the majority one; it is with chance
`m`. Its credit (growth over the bettor that predicts nothing, `Games.Credit`) when it stakes the
true law `(m, 1 − m)` is the relative entropy of that law to the even one
(`majority_credit`), so `majority_credit_zero_iff`: **the majority is worth something exactly
when `m ≠ ½`**, and `collision_half_iff`: for the two-point law the collision probability
`m² + (1 − m)²` is `½` exactly when `m = ½`. So at one bit a bettor on the majority earns nothing,
and below one bit (`C > ½`) it earns `D((m, 1 − m) ‖ (½, ½)) > 0` per round.
-/
namespace ObeliskV6.Analysis.Games
open Real ObeliskV6.Analysis.Information.Shannon

theorem evenLaw_two : (evenLaw : Fin 2 → ℝ) = fun _ => 1 / 2 := by
  funext i; simp [evenLaw]

theorem twoLaw_pos (m : ℝ) (h0 : 0 < m) (h1 : m < 1) : ∀ i, 0 < twoLaw m i := by
  intro i; fin_cases i <;> simp [twoLaw] <;> linarith

/-- **The majority bettor's credit is the relative entropy to the even law.** -/
theorem majority_credit (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (o : Fin 2 → ℝ) (ho : ∀ i, 0 < o i) :
    credit (twoLaw m) o (twoLaw m) = relEnt (twoLaw m) evenLaw := by
  have hp := twoLaw_pos m h0 h1
  rw [credit_eq _ o _ hp ho hp]
  have : relEnt (twoLaw m) (twoLaw m) = 0 := by
    simp only [relEnt]
    exact Finset.sum_eq_zero fun i _ => by rw [div_self (hp i).ne', Real.log_one, mul_zero]
  rw [this, sub_zero]

/-- **Worth nothing exactly at the even mix.** -/
theorem majority_credit_zero_iff (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (o : Fin 2 → ℝ)
    (ho : ∀ i, 0 < o i) : credit (twoLaw m) o (twoLaw m) = 0 ↔ m = 1 / 2 := by
  rw [majority_credit m h0 h1 o ho]
  have hp := twoLaw_pos m h0 h1
  have htot : ∑ i, twoLaw m i = ∑ i, (evenLaw : Fin 2 → ℝ) i := by
    rw [evenLaw_sum]; simp [twoLaw, Fin.sum_univ_two]
  rw [relEnt_eq_zero_iff hp evenLaw_pos htot, evenLaw_two]
  constructor
  · intro h; have := congrFun h 0; simpa [twoLaw] using this
  · intro h; funext i; fin_cases i <;> norm_num [twoLaw, h]

/-- For the two-point law, collision probability `½` is the even mix. -/
theorem collision_half_iff (m : ℝ) : m * m + (1 - m) * (1 - m) = 1 / 2 ↔ m = 1 / 2 := by
  constructor
  · intro h
    have : (m - 1 / 2) * (m - 1 / 2) = 0 := by nlinarith
    have := mul_self_eq_zero.1 this
    linarith
  · intro h; subst h; norm_num

end ObeliskV6.Analysis.Games
