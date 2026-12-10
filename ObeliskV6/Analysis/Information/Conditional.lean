import Mathlib
import ObeliskV6.Analysis.Information.Shannon

/-!
# Conditional entropy, and what coarsening the condition costs

Mathlib. Natural logarithm. For the Dynamics lane's entropy test of strong lumpability: with `X_t`
the fine state, `Z_t = f(X_t)` the pooled reading and `Y = Z_{t+1}`, the test compares
`H(Y | Z_t)` with `H(Y | X_t)`. This module gives the inequality between them and the exact
size of the gap.

For a pattern `P` on `I × J` (a joint law of a condition `x` and an outcome `y`):
* `condEnt P = H(P) − H(P_I)`: the conditional entropy `H(Y | X)`.
* `coarse f P`: the joint law of `(f x, y)`, for a coarse-graining `f : I → K` of the condition.
* `glue f P`: the law that keeps `P_I` and makes `y` depend on `x` only through `f x`,
  `glue f P (x, y) = P_I(x) · P'(f x, y) / P'_K(f x)` with `P' = coarse f P`.
* `condEnt_coarse_sub`: **`H(Y | f X) − H(Y | X) = D(P ‖ glue f P)`**, the conditional mutual
  information `I(Y ; X | f X)`.
* `condEnt_coarse_ge`: so coarsening the condition never lowers the conditional entropy, and the
  gap is zero exactly when `P` already depends on `x` only through `f x` (`condEnt_coarse_eq_iff`,
  for positive laws): the outcome is lumpable through `f`.
-/

namespace ObeliskV6.Analysis.Information.Conditional

open Real Finset ObeliskV6.Analysis.Information.Shannon

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

/-- `H(Y | X) = H(X, Y) − H(X)`. -/
def condEnt (P : I × J → ℝ) : ℝ := ent P - ent (rowTot P)

/-- The joint law of `(f x, y)`. -/
def coarse (f : I → K) (P : I × J → ℝ) : K × J → ℝ :=
  fun z => ∑ x ∈ univ.filter (fun x => f x = z.1), P (x, z.2)

/-- `P_I(x) · P'(f x, y) / P'_K(f x)`. -/
def glue (f : I → K) (P : I × J → ℝ) : I × J → ℝ :=
  fun z => rowTot P z.1 * coarse f P (f z.1, z.2) / rowTot (coarse f P) (f z.1)

theorem rowTot_coarse (f : I → K) (P : I × J → ℝ) (k : K) :
    rowTot (coarse f P) k = ∑ x ∈ univ.filter (fun x => f x = k), rowTot P x := by
  simp only [rowTot, coarse]; rw [Finset.sum_comm]

/-- Summing `P` against a function of `(f x, y)` is summing `coarse f P` against it. -/
theorem sum_coarse (f : I → K) (P : I × J → ℝ) (g : K × J → ℝ) :
    ∑ z, P z * g (f z.1, z.2) = ∑ w, coarse f P w * g w := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [coarse, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))
      (f := fun x y => P (x, y) * g (f x, y)),
    Finset.sum_comm (s := (univ : Finset K)) (t := (univ : Finset J))
      (f := fun k y => ∑ x ∈ univ.filter (fun x => f x = k), P (x, y) * g (k, y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_fiberwise univ f (fun x => P (x, y) * g (f x, y))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Summing `P` against a function of `x` alone is summing `P_I` against it. -/
theorem sum_row (P : I × J → ℝ) (g : I → ℝ) : ∑ z, P z * g z.1 = ∑ x, rowTot P x * g x := by
  simp only [Fintype.sum_prod_type, rowTot, Finset.sum_mul]

/-- Summing `P_I` against a function of `f x` is summing `P'_K` against it. -/
theorem sum_row_coarse (f : I → K) (P : I × J → ℝ) (g : K → ℝ) :
    ∑ x, rowTot P x * g (f x) = ∑ k, rowTot (coarse f P) k * g k := by
  simp only [rowTot_coarse, Finset.sum_mul]
  rw [← Finset.sum_fiberwise univ f (fun x => rowTot P x * g (f x))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

theorem sum_mul_log_eq_neg_ent {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    ∑ i, p i * log (p i) = -ent p := by
  unfold ent; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [negMulLog]; ring

variable (f : I → K) {P : I × J → ℝ}

theorem coarse_ge (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ coarse f P (f z.1, z.2) :=
  Finset.single_le_sum (f := fun x => P (x, z.2)) (fun _ _ => hP _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem coarse_nonneg (hP : ∀ z, 0 ≤ P z) (w : K × J) : 0 ≤ coarse f P w :=
  Finset.sum_nonneg fun _ _ => hP _

theorem glue_pos_of (hP : ∀ z, 0 ≤ P z) {z : I × J} (hz : 0 < P z) : 0 < glue f P z := by
  have h1 : 0 < rowTot P z.1 := lt_of_lt_of_le hz (le_rowTot hP z)
  have h2 : 0 < coarse f P (f z.1, z.2) := lt_of_lt_of_le hz (coarse_ge f hP z)
  have h3 : 0 < rowTot (coarse f P) (f z.1) :=
    lt_of_lt_of_le h2 (le_rowTot (coarse_nonneg f hP) (f z.1, z.2))
  exact div_pos (mul_pos h1 h2) h3

theorem glue_nonneg (hP : ∀ z, 0 ≤ P z) (z : I × J) : 0 ≤ glue f P z :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => hP _) (coarse_nonneg f hP _))
    (Finset.sum_nonneg fun _ _ => coarse_nonneg f hP _)

/-- **The gap is a conditional mutual information:** `H(Y | f X) − H(Y | X) = D(P ‖ glue f P)`. -/
theorem condEnt_coarse_sub (hP : ∀ z, 0 ≤ P z) :
    condEnt (coarse f P) - condEnt P = relEnt P (glue f P) := by
  rw [relEnt_eq_sub hP (fun z hz => glue_pos_of f hP hz)]
  -- split `log glue` into three logs where `P > 0`
  have hsplit : ∑ z, P z * log (glue f P z) =
      ∑ z, P z * log (rowTot P z.1) + ∑ z, P z * log (coarse f P (f z.1, z.2))
        - ∑ z, P z * log (rowTot (coarse f P) (f z.1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases (hP z).lt_or_eq with hz | hz
    · have h1 : 0 < rowTot P z.1 := lt_of_lt_of_le hz (le_rowTot hP z)
      have h2 : 0 < coarse f P (f z.1, z.2) := lt_of_lt_of_le hz (coarse_ge f hP z)
      have h3 : 0 < rowTot (coarse f P) (f z.1) :=
        lt_of_lt_of_le h2 (le_rowTot (coarse_nonneg f hP) (f z.1, z.2))
      simp only [glue]
      rw [log_div (mul_pos h1 h2).ne' h3.ne', log_mul h1.ne' h2.ne']; ring
    · rw [← hz]; ring
  have e1 : ∑ z, P z * log (rowTot P z.1) = -ent (rowTot P) := by
    rw [sum_row P (fun x => log (rowTot P x)), sum_mul_log_eq_neg_ent]
  have e2 : ∑ z, P z * log (coarse f P (f z.1, z.2)) = -ent (coarse f P) := by
    rw [sum_coarse f P (fun w => log (coarse f P w)), sum_mul_log_eq_neg_ent]
  have e3 : ∑ z, P z * log (rowTot (coarse f P) (f z.1)) = -ent (rowTot (coarse f P)) := by
    rw [sum_row P (fun x => log (rowTot (coarse f P) (f x))),
      sum_row_coarse f P (fun k => log (rowTot (coarse f P) k)), sum_mul_log_eq_neg_ent]
  rw [hsplit, e1, e2, e3]
  unfold condEnt
  ring

theorem sum_glue (hP : ∀ z, 0 ≤ P z) : ∑ z, glue f P z = ∑ z, P z := by
  -- `Σ_y glue (x, y) = P_I(x)` wherever the fibre of `f x` carries mass
  have hrow : ∀ x, ∑ y, glue f P (x, y) = rowTot P x := by
    intro x
    simp only [glue]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change rowTot P x * rowTot (coarse f P) (f x) / rowTot (coarse f P) (f x) = rowTot P x
    by_cases h : rowTot (coarse f P) (f x) = 0
    · have hx : rowTot P x = 0 := by
        apply le_antisymm _ (Finset.sum_nonneg fun _ _ => hP _)
        rw [← h, rowTot_coarse]
        exact Finset.single_le_sum (f := rowTot P) (fun _ _ => Finset.sum_nonneg fun _ _ => hP _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      rw [hx]; simp
    · field_simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hrow, rowTot]

/-- **Coarsening the condition never lowers the conditional entropy.** -/
theorem condEnt_coarse_ge (hP : ∀ z, 0 ≤ P z) : condEnt P ≤ condEnt (coarse f P) := by
  have := relEnt_nonneg hP (glue_nonneg f hP) (fun _ hz => glue_pos_of f hP hz)
    (sum_glue f hP).symm
  linarith [condEnt_coarse_sub f hP]

/-- For a positive law, equality holds exactly when `P` depends on the condition only through
`f`: `P = glue f P`. -/
theorem condEnt_coarse_eq_iff (hP : ∀ z, 0 < P z) :
    condEnt (coarse f P) = condEnt P ↔ P = glue f P := by
  have hP' : ∀ z, 0 ≤ P z := fun z => (hP z).le
  rw [← sub_eq_zero, condEnt_coarse_sub f hP']
  exact relEnt_eq_zero_iff hP (fun z => glue_pos_of f hP' (hP z)) (sum_glue f hP').symm

end

end ObeliskV6.Analysis.Information.Conditional
