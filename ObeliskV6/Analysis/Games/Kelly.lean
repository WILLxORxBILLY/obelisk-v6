import ObeliskV6.Analysis.Information.Shannon

/-!
# Kelly growth: the best bet is the law, and side information is worth exactly the shared information

Reading, on Mathlib: real numbers and logarithms. Uses `Information.Shannon`'s `relEnt` and
`sharedInfo`, the repository's one relative entropy and one mutual information.

A *race* on a finite set of outcomes `ι`: the outcome has law `p`, and a unit staked on `i` returns
`o i`. A bettor who stakes the fractions `b` (`Σ b = 1`) of their wealth every round grows it at
the rate `growth p o b = Σ_i p_i log (b_i o_i)` per round (Kelly 1956).

* `growth_gap`: `growth p o p − growth p o b = relEnt p b`.
* `kelly_optimal`, `kelly_unique`: so the best fractions are the law itself, and only the law
  (Gibbs).
* `sideInfo_gain` (**Kelly growth as a channel rate**): with a joint law `P` of the outcome (rows)
  and a side reading (columns), a bettor who stakes the conditional law of the outcome given the
  side reading gains over the best bettor without it exactly `sharedInfo P`, the mutual information
  between the outcome and the side reading: the rate of the channel from the outcome to the side
  reading at that law.

The conditional law the informed bettor stakes is `P(i, j) / colTot P j`: the prior `rowTot P`
updated by the likelihood of the side reading, which is the replicator step of
`Obelisk.Readings.Games.Bayes`.
-/
namespace ObeliskV6.Analysis.Games
open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

section Race
variable {ι : Type*} [Fintype ι]

/-- The growth rate of the fractions `b` at the odds `o` when the outcome has law `p`. -/
def growth (p o b : ι → ℝ) : ℝ := ∑ i, p i * Real.log (b i * o i)

theorem growth_gap (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i) :
    growth p o p - growth p o b = relEnt p b := by
  simp only [growth, relEnt, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (hp i).ne' (ho i).ne', Real.log_mul (hb i).ne' (ho i).ne',
    Real.log_div (hp i).ne' (hb i).ne']
  ring

/-- **Kelly.** No fractions grow faster than the law itself. -/
theorem kelly_optimal (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i)
    (hps : ∑ i, p i = 1) (hbs : ∑ i, b i = 1) : growth p o b ≤ growth p o p := by
  have h := relEnt_nonneg (p := p) (q := b) (fun i => (hp i).le) (fun i => (hb i).le)
    (fun i _ => hb i) (by rw [hps, hbs])
  have := growth_gap p o b hp ho hb
  linarith

/-- Only the law itself grows that fast. -/
theorem kelly_unique (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i)
    (hps : ∑ i, p i = 1) (hbs : ∑ i, b i = 1) : growth p o b = growth p o p ↔ b = p := by
  have hgap := growth_gap p o b hp ho hb
  have hz := relEnt_eq_zero_iff (p := p) (q := b) hp hb (by rw [hps, hbs])
  constructor
  · intro h; exact (hz.1 (by linarith)).symm
  · rintro rfl; rfl

end Race

section Side
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The best growth of a bettor who sees the side reading `j` before betting on the outcome `i`:
they stake the conditional law `P(i, j) / colTot P j`. -/
def informedGrowth (P : I × J → ℝ) (o : I → ℝ) : ℝ :=
  ∑ z, P z * Real.log (P z / colTot P z.2 * o z.1)

/-- **Kelly growth as a channel rate.** Side information raises the best growth by exactly the
shared information between the outcome and the side reading. -/
theorem sideInfo_gain (P : I × J → ℝ) (o : I → ℝ) (hP : ∀ z, 0 < P z) (ho : ∀ i, 0 < o i)
    (hg : grand P = 1) :
    informedGrowth P o - growth (rowTot P) o (rowTot P) = sharedInfo P := by
  -- the uninformed growth as a sum over the rectangle
  have e1 : growth (rowTot P) o (rowTot P) =
      ∑ z, P z * Real.log (rowTot P z.1 * o z.1) := by
    simp only [growth, rowTot, Fintype.sum_prod_type, sum_mul]
  simp only [informedGrowth, sharedInfo, relEnt, productPart, hg, div_one, e1, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have hz := hP z
  have hrz : 0 < rowTot P z.1 := lt_of_lt_of_le hz (le_rowTot (fun z => (hP z).le) z)
  have hcz : 0 < colTot P z.2 := lt_of_lt_of_le hz (le_colTot (fun z => (hP z).le) z)
  have hoz := ho z.1
  rw [← mul_sub, Real.log_mul (div_pos hz hcz).ne' hoz.ne', Real.log_mul hrz.ne' hoz.ne',
    Real.log_div hz.ne' hcz.ne', Real.log_div hz.ne' (mul_pos hrz hcz).ne',
    Real.log_mul hrz.ne' hcz.ne']
  ring

end Side

end

end ObeliskV6.Analysis.Games
