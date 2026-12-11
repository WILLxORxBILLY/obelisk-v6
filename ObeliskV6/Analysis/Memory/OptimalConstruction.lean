import Mathlib
import ObeliskV6.Analysis.Memory.OptimalWitness

/-!
# The equal-error model: the witness distance is exact

Mathlib, over `ℝ`. Branch-gaps item 80, after BM-005 (section 6): the model that attains the lower
bound of `OptimalWitness` at `s = 3/4`. With `σ = √3` and `r = r_s = (8 − √61)/12` (the root of
`48 r² − 64 r + 1 = 0`), every entry of the model lies in `ℚ(σ, r)` and is written as
`a + bσ + c r + d σ r` with rational `a, b, c, d` (rationalised from BM-005's formulas: the response
triangle `q₁ = (1, z)`, `z = (σ − k)/(σk + 1)`, `k = 5/2 − 2r`, its rotations by `∓2π/3`; gates
`U = x P₁ + (1 − x) P₂`, `V = (1 − x) P₁ + x P₂` with `x = (1 + s/(σ (s − 2r)))/2`; preparations
`P_ij = (1 + 2 v_i · q_j / |q₁|²)/3` encoding `v_i = λ u_i C₀`, `C₀ = (1 + r) I + r J`). The gates
are stochastic (convex combinations of two transpositions); nothing about divisibility is used.

**Proved.**
* `err_g_i_c` (24 identities): every one of the 24 probabilities is off by exactly `± r/4`, reduced
  in `ℚ(σ, r)` by `σ² = 3` and `48 r² − 64 r + 1 = 0`.
* `witness_admissible`: the model is admissible (rows nonnegative and summing to one, responses in
  `[−1, 1]`), from `1.7320508 < √3 < 1.7320509` and `7.8102496 < √61 < 7.8102497`; the tightest entry
  is `P(−X, 1) ≈ 0.00048`.
* `dist_eq`: **`dist (3/4) (3/4) λ = λ (8 − √61)/24` for `0 < λ ≤ 1/2`**; at `λ = 1/2`,
  `(8 − √61)/48 ≈ 0.0039531`. The lower bound is `OptimalWitness.witness_lower`; the upper bound is
  this model at `λ = 1/2` and response scaling (`BoundaryMemory.dist_scale`) below it.
-/

namespace ObeliskV6.Analysis.Memory.OptimalConstruction

open ObeliskV6.Analysis.Memory.BoundaryMemory ObeliskV6.Analysis.Memory.OptimalWitness

noncomputable section

/-- `σ = √3`. -/
def σ : ℝ := Real.sqrt 3
/-- `r = r_s` at `s = 3/4`. -/
def rr : ℝ := (8 - Real.sqrt 61) / 12

theorem hσ2 : σ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem hσ3 : σ ^ 3 = 3 * σ := by rw [pow_succ, hσ2]
theorem hr0 : 48 * rr ^ 2 - 64 * rr + 1 = 0 := by
  simp only [rr]; have := Real.sq_sqrt (show (0 : ℝ) ≤ 61 by norm_num); nlinarith
theorem hr2 : rr ^ 2 = (64 * rr - 1) / 48 := by linear_combination hr0 / 48
theorem hr3 : rr ^ 3 = (4048 * rr - 64) / 2304 := by linear_combination (rr / 48 + 1 / 36) * hr0

/-- Reduce a polynomial identity in `σ, r` by `σ² = 3` and `48 r² − 64 r + 1 = 0`. -/
macro "reduce_alg" : tactic =>
  `(tactic| (ring_nf <;> (try simp only [hσ2, hσ3, hr2, hr3]) <;> (try ring_nf) <;>
    (try simp only [hσ2, hσ3, hr2, hr3]) <;> (try ring_nf)))

/-- The mixing weight of the two transpositions. -/
def xw : ℝ := ((1 / 2 : ℝ) + (23 / 130 : ℝ) * σ + (0 : ℝ) * rr + (-12 / 65 : ℝ) * σ * rr)

/-- **The equal-error model.** -/
def witness : Model where
  P := ![![((9 / 16 : ℝ) + (1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (-1 / 6 : ℝ) * σ * rr), ((1 / 8 : ℝ) + (0 : ℝ) * σ + (1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr), ((5 / 16 : ℝ) + (-1 / 16 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)],
      ![((5 / 48 : ℝ) + (-1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (1 / 6 : ℝ) * σ * rr), ((13 / 24 : ℝ) + (0 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr), ((17 / 48 : ℝ) + (1 / 16 : ℝ) * σ + (1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)],
      ![((19 / 48 : ℝ) + (-1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (1 / 6 : ℝ) * σ * rr), ((5 / 24 : ℝ) + (-1 / 12 : ℝ) * σ + (1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr), ((19 / 48 : ℝ) + (7 / 48 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)],
      ![((13 / 48 : ℝ) + (1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (-1 / 6 : ℝ) * σ * rr), ((11 / 24 : ℝ) + (1 / 12 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr), ((13 / 48 : ℝ) + (-7 / 48 : ℝ) * σ + (1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)]]
  U := ![![xw, 0, 1 - xw], ![0, 1 - xw, xw], ![1 - xw, xw, 0]]
  V := ![![1 - xw, 0, xw], ![0, xw, 1 - xw], ![xw, 1 - xw, 0]]
  Q := ![![((1 : ℝ) + (0 : ℝ) * σ + (0 : ℝ) * rr + (0 : ℝ) * σ * rr), ((4 / 7 : ℝ) + (-3 / 7 : ℝ) * σ + (0 : ℝ) * rr + (8 / 7 : ℝ) * σ * rr)],
      ![((-8 / 7 : ℝ) + (2 / 7 : ℝ) * σ + (12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr), ((-2 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr)],
      ![((1 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (-12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr), ((-2 / 7 : ℝ) + (5 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr)]]

theorem rr_bounds' : (8 - 7.8102497) / 12 < rr := by
  have h2 : Real.sqrt 61 < 7.8102497 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [rr]; linarith

theorem rr_pos : 0 < rr := by linarith [rr_bounds']

theorem err_0_0_0 : pred witness 0 0 0 - target (3 / 4) (3 / 4) (1 / 2) 0 0 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_0_0 : |pred witness 0 0 0 - target (3 / 4) (3 / 4) (1 / 2) 0 0 0| ≤ rr / 4 := by
  rw [err_0_0_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_0_1 : pred witness 0 0 1 - target (3 / 4) (3 / 4) (1 / 2) 0 0 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_0_1 : |pred witness 0 0 1 - target (3 / 4) (3 / 4) (1 / 2) 0 0 1| ≤ rr / 4 := by
  rw [err_0_0_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_1_0 : pred witness 1 0 0 - target (3 / 4) (3 / 4) (1 / 2) 1 0 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_1_0 : |pred witness 1 0 0 - target (3 / 4) (3 / 4) (1 / 2) 1 0 0| ≤ rr / 4 := by
  rw [err_0_1_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_1_1 : pred witness 1 0 1 - target (3 / 4) (3 / 4) (1 / 2) 1 0 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_1_1 : |pred witness 1 0 1 - target (3 / 4) (3 / 4) (1 / 2) 1 0 1| ≤ rr / 4 := by
  rw [err_0_1_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_2_0 : pred witness 2 0 0 - target (3 / 4) (3 / 4) (1 / 2) 2 0 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_2_0 : |pred witness 2 0 0 - target (3 / 4) (3 / 4) (1 / 2) 2 0 0| ≤ rr / 4 := by
  rw [err_0_2_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_2_1 : pred witness 2 0 1 - target (3 / 4) (3 / 4) (1 / 2) 2 0 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_2_1 : |pred witness 2 0 1 - target (3 / 4) (3 / 4) (1 / 2) 2 0 1| ≤ rr / 4 := by
  rw [err_0_2_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_3_0 : pred witness 3 0 0 - target (3 / 4) (3 / 4) (1 / 2) 3 0 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_3_0 : |pred witness 3 0 0 - target (3 / 4) (3 / 4) (1 / 2) 3 0 0| ≤ rr / 4 := by
  rw [err_0_3_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_0_3_1 : pred witness 3 0 1 - target (3 / 4) (3 / 4) (1 / 2) 3 0 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_0_3_1 : |pred witness 3 0 1 - target (3 / 4) (3 / 4) (1 / 2) 3 0 1| ≤ rr / 4 := by
  rw [err_0_3_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_0_0 : pred witness 0 1 0 - target (3 / 4) (3 / 4) (1 / 2) 0 1 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_0_0 : |pred witness 0 1 0 - target (3 / 4) (3 / 4) (1 / 2) 0 1 0| ≤ rr / 4 := by
  rw [err_1_0_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_0_1 : pred witness 0 1 1 - target (3 / 4) (3 / 4) (1 / 2) 0 1 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_0_1 : |pred witness 0 1 1 - target (3 / 4) (3 / 4) (1 / 2) 0 1 1| ≤ rr / 4 := by
  rw [err_1_0_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_1_0 : pred witness 1 1 0 - target (3 / 4) (3 / 4) (1 / 2) 1 1 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_1_0 : |pred witness 1 1 0 - target (3 / 4) (3 / 4) (1 / 2) 1 1 0| ≤ rr / 4 := by
  rw [err_1_1_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_1_1 : pred witness 1 1 1 - target (3 / 4) (3 / 4) (1 / 2) 1 1 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_1_1 : |pred witness 1 1 1 - target (3 / 4) (3 / 4) (1 / 2) 1 1 1| ≤ rr / 4 := by
  rw [err_1_1_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_2_0 : pred witness 2 1 0 - target (3 / 4) (3 / 4) (1 / 2) 2 1 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_2_0 : |pred witness 2 1 0 - target (3 / 4) (3 / 4) (1 / 2) 2 1 0| ≤ rr / 4 := by
  rw [err_1_2_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_2_1 : pred witness 2 1 1 - target (3 / 4) (3 / 4) (1 / 2) 2 1 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_2_1 : |pred witness 2 1 1 - target (3 / 4) (3 / 4) (1 / 2) 2 1 1| ≤ rr / 4 := by
  rw [err_1_2_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_3_0 : pred witness 3 1 0 - target (3 / 4) (3 / 4) (1 / 2) 3 1 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_3_0 : |pred witness 3 1 0 - target (3 / 4) (3 / 4) (1 / 2) 3 1 0| ≤ rr / 4 := by
  rw [err_1_3_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_1_3_1 : pred witness 3 1 1 - target (3 / 4) (3 / 4) (1 / 2) 3 1 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_1_3_1 : |pred witness 3 1 1 - target (3 / 4) (3 / 4) (1 / 2) 3 1 1| ≤ rr / 4 := by
  rw [err_1_3_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_0_0 : pred witness 0 2 0 - target (3 / 4) (3 / 4) (1 / 2) 0 2 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_0_0 : |pred witness 0 2 0 - target (3 / 4) (3 / 4) (1 / 2) 0 2 0| ≤ rr / 4 := by
  rw [err_2_0_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_0_1 : pred witness 0 2 1 - target (3 / 4) (3 / 4) (1 / 2) 0 2 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_0_1 : |pred witness 0 2 1 - target (3 / 4) (3 / 4) (1 / 2) 0 2 1| ≤ rr / 4 := by
  rw [err_2_0_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_1_0 : pred witness 1 2 0 - target (3 / 4) (3 / 4) (1 / 2) 1 2 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_1_0 : |pred witness 1 2 0 - target (3 / 4) (3 / 4) (1 / 2) 1 2 0| ≤ rr / 4 := by
  rw [err_2_1_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_1_1 : pred witness 1 2 1 - target (3 / 4) (3 / 4) (1 / 2) 1 2 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_1_1 : |pred witness 1 2 1 - target (3 / 4) (3 / 4) (1 / 2) 1 2 1| ≤ rr / 4 := by
  rw [err_2_1_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_2_0 : pred witness 2 2 0 - target (3 / 4) (3 / 4) (1 / 2) 2 2 0 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_2_0 : |pred witness 2 2 0 - target (3 / 4) (3 / 4) (1 / 2) 2 2 0| ≤ rr / 4 := by
  rw [err_2_2_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_2_1 : pred witness 2 2 1 - target (3 / 4) (3 / 4) (1 / 2) 2 2 1 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_2_1 : |pred witness 2 2 1 - target (3 / 4) (3 / 4) (1 / 2) 2 2 1| ≤ rr / 4 := by
  rw [err_2_2_1, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_3_0 : pred witness 3 2 0 - target (3 / 4) (3 / 4) (1 / 2) 3 2 0 = (1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_3_0 : |pred witness 3 2 0 - target (3 / 4) (3 / 4) (1 / 2) 3 2 0| ≤ rr / 4 := by
  rw [err_2_3_0, abs_le]; constructor <;> linarith [rr_pos]

theorem err_2_3_1 : pred witness 3 2 1 - target (3 / 4) (3 / 4) (1 / 2) 3 2 1 = (-1 / 4 : ℝ) * rr := by
  simp [pred, target, gate, witness, xw, u, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two] <;> reduce_alg

theorem ab_2_3_1 : |pred witness 3 2 1 - target (3 / 4) (3 / 4) (1 / 2) 3 2 1| ≤ rr / 4 := by
  rw [err_2_3_1, abs_le]; constructor <;> linarith [rr_pos]

theorem sqrt3_bounds : 1.7320508 < σ ∧ σ < 1.7320509 := by
  constructor
  · rw [σ, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [σ, Real.sqrt_lt' (by norm_num)]; norm_num

theorem rr_bounds : (8 - 7.8102497) / 12 < rr ∧ rr < (8 - 7.8102496) / 12 := by
  have h1 : 7.8102496 < Real.sqrt 61 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 61 < 7.8102497 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> simp only [rr] <;> linarith

def σL : ℝ := 1.7320508
def σU : ℝ := 1.7320509
def rL : ℝ := (8 - 7.8102497) / 12
def rU : ℝ := (8 - 7.8102496) / 12

/-- **A bilinear expression in `σ, r` is nonnegative on the box if it is at its four corners.** -/
theorem bil (a b c d : ℝ) (h1 : 0 ≤ a + b * σL + c * rL + d * σL * rL)
    (h2 : 0 ≤ a + b * σL + c * rU + d * σL * rU) (h3 : 0 ≤ a + b * σU + c * rL + d * σU * rL)
    (h4 : 0 ≤ a + b * σU + c * rU + d * σU * rU) : 0 ≤ a + b * σ + c * rr + d * σ * rr := by
  obtain ⟨s1, s2⟩ := sqrt3_bounds
  obtain ⟨r1, r2⟩ := rr_bounds
  have key : (σU - σL) * (rU - rL) * (a + b * σ + c * rr + d * σ * rr) =
      (σU - σ) * (rU - rr) * (a + b * σL + c * rL + d * σL * rL) +
      (σU - σ) * (rr - rL) * (a + b * σL + c * rU + d * σL * rU) +
      (σ - σL) * (rU - rr) * (a + b * σU + c * rL + d * σU * rL) +
      (σ - σL) * (rr - rL) * (a + b * σU + c * rU + d * σU * rU) := by ring
  have hs1 : 0 ≤ σU - σ := by simp only [σU]; linarith
  have hs2 : 0 ≤ σ - σL := by simp only [σL]; linarith
  have hr1 : 0 ≤ rU - rr := by simp only [rU]; linarith
  have hr2' : 0 ≤ rr - rL := by simp only [rL]; linarith
  have hpos : 0 < (σU - σL) * (rU - rL) := by norm_num [σU, σL, rU, rL]
  have : 0 ≤ (σU - σL) * (rU - rL) * (a + b * σ + c * rr + d * σ * rr) := by
    rw [key]
    have := mul_nonneg (mul_nonneg hs1 hr1) h1
    have := mul_nonneg (mul_nonneg hs1 hr2') h2
    have := mul_nonneg (mul_nonneg hs2 hr1) h3
    have := mul_nonneg (mul_nonneg hs2 hr2') h4
    linarith
  exact (mul_nonneg_iff_of_pos_left hpos).1 this

/-- `bil` at explicit coefficients, corners checked by `norm_num`. -/
theorem bilQ (a b c d : ℝ) (h1 : 0 ≤ a + b * σL + c * rL + d * σL * rL)
    (h2 : 0 ≤ a + b * σL + c * rU + d * σL * rU) (h3 : 0 ≤ a + b * σU + c * rL + d * σU * rL)
    (h4 : 0 ≤ a + b * σU + c * rU + d * σU * rU) :
    0 ≤ a + b * σ + c * rr + d * σ * rr := bil a b c d h1 h2 h3 h4

theorem P_0_0 : 0 ≤ witness.P 0 0 := by
  show 0 ≤ ((9 / 16 : ℝ) + (1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (-1 / 6 : ℝ) * σ * rr)
  exact (bilQ (9 / 16 : ℝ) (1 / 16 : ℝ) (0 : ℝ) (-1 / 6 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_0_1 : 0 ≤ witness.P 0 1 := by
  show 0 ≤ ((1 / 8 : ℝ) + (0 : ℝ) * σ + (1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)
  exact (bilQ (1 / 8 : ℝ) (0 : ℝ) (1 / 4 : ℝ) (1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_0_2 : 0 ≤ witness.P 0 2 := by
  show 0 ≤ ((5 / 16 : ℝ) + (-1 / 16 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)
  exact (bilQ (5 / 16 : ℝ) (-1 / 16 : ℝ) (-1 / 4 : ℝ) (1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_1_0 : 0 ≤ witness.P 1 0 := by
  show 0 ≤ ((5 / 48 : ℝ) + (-1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (1 / 6 : ℝ) * σ * rr)
  exact (bilQ (5 / 48 : ℝ) (-1 / 16 : ℝ) (0 : ℝ) (1 / 6 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_1_1 : 0 ≤ witness.P 1 1 := by
  show 0 ≤ ((13 / 24 : ℝ) + (0 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)
  exact (bilQ (13 / 24 : ℝ) (0 : ℝ) (-1 / 4 : ℝ) (-1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_1_2 : 0 ≤ witness.P 1 2 := by
  show 0 ≤ ((17 / 48 : ℝ) + (1 / 16 : ℝ) * σ + (1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)
  exact (bilQ (17 / 48 : ℝ) (1 / 16 : ℝ) (1 / 4 : ℝ) (-1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_2_0 : 0 ≤ witness.P 2 0 := by
  show 0 ≤ ((19 / 48 : ℝ) + (-1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (1 / 6 : ℝ) * σ * rr)
  exact (bilQ (19 / 48 : ℝ) (-1 / 16 : ℝ) (0 : ℝ) (1 / 6 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_2_1 : 0 ≤ witness.P 2 1 := by
  show 0 ≤ ((5 / 24 : ℝ) + (-1 / 12 : ℝ) * σ + (1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)
  exact (bilQ (5 / 24 : ℝ) (-1 / 12 : ℝ) (1 / 4 : ℝ) (-1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_2_2 : 0 ≤ witness.P 2 2 := by
  show 0 ≤ ((19 / 48 : ℝ) + (7 / 48 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (-1 / 12 : ℝ) * σ * rr)
  exact (bilQ (19 / 48 : ℝ) (7 / 48 : ℝ) (-1 / 4 : ℝ) (-1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_3_0 : 0 ≤ witness.P 3 0 := by
  show 0 ≤ ((13 / 48 : ℝ) + (1 / 16 : ℝ) * σ + (0 : ℝ) * rr + (-1 / 6 : ℝ) * σ * rr)
  exact (bilQ (13 / 48 : ℝ) (1 / 16 : ℝ) (0 : ℝ) (-1 / 6 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_3_1 : 0 ≤ witness.P 3 1 := by
  show 0 ≤ ((11 / 24 : ℝ) + (1 / 12 : ℝ) * σ + (-1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)
  exact (bilQ (11 / 24 : ℝ) (1 / 12 : ℝ) (-1 / 4 : ℝ) (1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem P_3_2 : 0 ≤ witness.P 3 2 := by
  show 0 ≤ ((13 / 48 : ℝ) + (-7 / 48 : ℝ) * σ + (1 / 4 : ℝ) * rr + (1 / 12 : ℝ) * σ * rr)
  exact (bilQ (13 / 48 : ℝ) (-7 / 48 : ℝ) (1 / 4 : ℝ) (1 / 12 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem xw_nonneg : 0 ≤ xw := by
  show 0 ≤ ((1 / 2 : ℝ) + (23 / 130 : ℝ) * σ + (0 : ℝ) * rr + (-12 / 65 : ℝ) * σ * rr)
  exact (bilQ (1 / 2 : ℝ) (23 / 130 : ℝ) (0 : ℝ) (-12 / 65 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))

theorem xw_le : xw ≤ 1 := by
  have := (bilQ (1 / 2 : ℝ) (-23 / 130 : ℝ) (0 : ℝ) (12 / 65 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  simp only [xw]; linarith

theorem Q_0_0 : -1 ≤ witness.Q 0 0 ∧ witness.Q 0 0 ≤ 1 := by
  show -1 ≤ ((1 : ℝ) + (0 : ℝ) * σ + (0 : ℝ) * rr + (0 : ℝ) * σ * rr) ∧ ((1 : ℝ) + (0 : ℝ) * σ + (0 : ℝ) * rr + (0 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem Q_0_1 : -1 ≤ witness.Q 0 1 ∧ witness.Q 0 1 ≤ 1 := by
  show -1 ≤ ((4 / 7 : ℝ) + (-3 / 7 : ℝ) * σ + (0 : ℝ) * rr + (8 / 7 : ℝ) * σ * rr) ∧ ((4 / 7 : ℝ) + (-3 / 7 : ℝ) * σ + (0 : ℝ) * rr + (8 / 7 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (11 / 7 : ℝ) (-3 / 7 : ℝ) (0 : ℝ) (8 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (3 / 7 : ℝ) (3 / 7 : ℝ) (0 : ℝ) (-8 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem Q_1_0 : -1 ≤ witness.Q 1 0 ∧ witness.Q 1 0 ≤ 1 := by
  show -1 ≤ ((-8 / 7 : ℝ) + (2 / 7 : ℝ) * σ + (12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr) ∧ ((-8 / 7 : ℝ) + (2 / 7 : ℝ) * σ + (12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (-1 / 7 : ℝ) (2 / 7 : ℝ) (12 / 7 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (15 / 7 : ℝ) (-2 / 7 : ℝ) (-12 / 7 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem Q_1_1 : -1 ≤ witness.Q 1 1 ∧ witness.Q 1 1 ≤ 1 := by
  show -1 ≤ ((-2 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr) ∧ ((-2 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (5 / 7 : ℝ) (-2 / 7 : ℝ) (0 : ℝ) (-4 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (9 / 7 : ℝ) (2 / 7 : ℝ) (0 : ℝ) (4 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem Q_2_0 : -1 ≤ witness.Q 2 0 ∧ witness.Q 2 0 ≤ 1 := by
  show -1 ≤ ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (-12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr) ∧ ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * σ + (-12 / 7 : ℝ) * rr + (0 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (8 / 7 : ℝ) (-2 / 7 : ℝ) (-12 / 7 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (6 / 7 : ℝ) (2 / 7 : ℝ) (12 / 7 : ℝ) (0 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem Q_2_1 : -1 ≤ witness.Q 2 1 ∧ witness.Q 2 1 ≤ 1 := by
  show -1 ≤ ((-2 / 7 : ℝ) + (5 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr) ∧ ((-2 / 7 : ℝ) + (5 / 7 : ℝ) * σ + (0 : ℝ) * rr + (-4 / 7 : ℝ) * σ * rr) ≤ 1
  have h1 := (bilQ (5 / 7 : ℝ) (5 / 7 : ℝ) (0 : ℝ) (-4 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  have h2 := (bilQ (9 / 7 : ℝ) (-5 / 7 : ℝ) (0 : ℝ) (4 / 7 : ℝ) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]) (by norm_num [σL, σU, rL, rU]))
  constructor <;> linarith

theorem witness_admissible : Admissible witness := by
  have x0 := xw_nonneg; have x1 := xw_le
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, ⟨fun i j => ?_, fun i => ?_⟩, ⟨fun i j => ?_, fun i => ?_⟩,
    fun j c => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [P_0_0, P_0_1, P_0_2, P_1_0, P_1_1, P_1_2, P_2_0, P_2_1, P_2_2, P_3_0, P_3_1, P_3_2]
  · fin_cases i <;> simp [witness, Fin.sum_univ_three] <;> ring_nf
  · fin_cases i <;> fin_cases j <;> simp [witness] <;> linarith
  · fin_cases i <;> simp [witness, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> simp [witness] <;> linarith
  · fin_cases i <;> simp [witness, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases c
    exacts [Q_0_0, Q_0_1, Q_1_0, Q_1_1, Q_2_0, Q_2_1]


theorem witness_err : err (3 / 4) (3 / 4) (1 / 2) witness ≤ rr / 4 := by
  rw [ObeliskV6.Analysis.Memory.DesignGap.err_le_iff]
  intro i g c
  match i, g, c with
  | 0, 0, 0 => exact ab_0_0_0
  | 0, 0, 1 => exact ab_0_0_1
  | 1, 0, 0 => exact ab_0_1_0
  | 1, 0, 1 => exact ab_0_1_1
  | 2, 0, 0 => exact ab_0_2_0
  | 2, 0, 1 => exact ab_0_2_1
  | 3, 0, 0 => exact ab_0_3_0
  | 3, 0, 1 => exact ab_0_3_1
  | 0, 1, 0 => exact ab_1_0_0
  | 0, 1, 1 => exact ab_1_0_1
  | 1, 1, 0 => exact ab_1_1_0
  | 1, 1, 1 => exact ab_1_1_1
  | 2, 1, 0 => exact ab_1_2_0
  | 2, 1, 1 => exact ab_1_2_1
  | 3, 1, 0 => exact ab_1_3_0
  | 3, 1, 1 => exact ab_1_3_1
  | 0, 2, 0 => exact ab_2_0_0
  | 0, 2, 1 => exact ab_2_0_1
  | 1, 2, 0 => exact ab_2_1_0
  | 1, 2, 1 => exact ab_2_1_1
  | 2, 2, 0 => exact ab_2_2_0
  | 2, 2, 1 => exact ab_2_2_1
  | 3, 2, 0 => exact ab_2_3_0
  | 3, 2, 1 => exact ab_2_3_1

/-- **The exact distance** at `s = 3/4`, for every `0 < λ ≤ 1/2`. -/
theorem dist_eq (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    dist (3 / 4) (3 / 4) l = l * (8 - Real.sqrt 61) / 24 := by
  apply le_antisymm
  · have h1 := dist_scale (3 / 4) (3 / 4) l hl.le hl1
    have h2 := (dist_le _ _ _ witness witness_admissible).trans witness_err
    have : rr / 4 = (8 - Real.sqrt 61) / 48 := by simp only [rr]; ring
    rw [this] at h2
    calc dist (3 / 4) (3 / 4) l ≤ 2 * l * dist (3 / 4) (3 / 4) (1 / 2) := h1
      _ ≤ 2 * l * ((8 - Real.sqrt 61) / 48) := by gcongr
      _ = l * (8 - Real.sqrt 61) / 24 := by ring
  · exact witness_lower l hl

end

end ObeliskV6.Analysis.Memory.OptimalConstruction
