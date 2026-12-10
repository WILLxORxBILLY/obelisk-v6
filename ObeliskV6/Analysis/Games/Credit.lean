import ObeliskV6.Analysis.Games.Kelly

/-!
# Credit: a mismatch buys nothing, and a prediction that says nothing earns nothing

Reading, on Mathlib: real numbers and logarithms. Uses `Games.Kelly` and `Information.Shannon`.

An agent predicts the outcome of a race by the law `b` it stakes; its *credit* is how much faster it
grows than the agent that predicts nothing (the even law `u` on the `n` outcomes):
`credit p o b = growth p o b − growth p o u`.

* `credit_eq`: `credit(b) = D(p ‖ u) − D(p ‖ b)`.
* `credit_uniform_zero` (**a zero witness earns nothing**): predicting nothing earns exactly zero.
* `credit_le`, `credit_eq_max_iff` (**a mismatch buys nothing**): no prediction earns more than the
  true law, `D(p ‖ u)`, and only the true law earns that much; a prediction earns credit only to
  the extent it is closer to the outcome than the even law.
* `credit_pos_iff`: credit is positive exactly when the prediction is closer to the outcome's law
  than the even law is: a positive adequacy condition.
-/
namespace ObeliskV6.Analysis.Games
open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The even law. -/
def evenLaw : ι → ℝ := fun _ => 1 / (Fintype.card ι : ℝ)

theorem evenLaw_pos : ∀ i : ι, 0 < (evenLaw : ι → ℝ) i := fun _ => by
  simp only [evenLaw]; have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  positivity

theorem evenLaw_sum : ∑ i : ι, (evenLaw : ι → ℝ) i = 1 := by
  simp only [evenLaw, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- How much faster `b` grows than the even law. -/
def credit (p o b : ι → ℝ) : ℝ := growth p o b - growth p o evenLaw

theorem credit_eq (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i) :
    credit p o b = relEnt p evenLaw - relEnt p b := by
  have h1 := growth_gap p o b hp ho hb
  have h2 := growth_gap p o evenLaw hp ho evenLaw_pos
  simp only [credit]; linarith

omit [Nonempty ι] in
/-- **A zero witness earns nothing.** -/
theorem credit_uniform_zero (p o : ι → ℝ) : credit p o evenLaw = 0 := by
  simp [credit]

omit [Nonempty ι] in
/-- **A mismatch buys nothing**: no prediction earns more than the true law. -/
theorem credit_le (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i)
    (hps : ∑ i, p i = 1) (hbs : ∑ i, b i = 1) : credit p o b ≤ credit p o p := by
  simp only [credit]
  have := kelly_optimal p o b hp ho hb hps hbs
  linarith

omit [Nonempty ι] in
theorem credit_eq_max_iff (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i)
    (hb : ∀ i, 0 < b i) (hps : ∑ i, p i = 1) (hbs : ∑ i, b i = 1) :
    credit p o b = credit p o p ↔ b = p := by
  simp only [credit]
  have := kelly_unique p o b hp ho hb hps hbs
  constructor
  · intro h; exact this.1 (by linarith)
  · intro h; rw [h]

/-- **Positive adequacy**: credit is positive exactly when `b` is closer to `p` than the even law. -/
theorem credit_pos_iff (p o b : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (hb : ∀ i, 0 < b i) :
    0 < credit p o b ↔ relEnt p b < relEnt p evenLaw := by
  rw [credit_eq p o b hp ho hb]; constructor <;> intro h <;> linarith

end

end ObeliskV6.Analysis.Games
