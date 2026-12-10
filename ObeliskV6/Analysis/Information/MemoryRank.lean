import Mathlib

/-!
# What a memory must hold: rank bounds for response tables, and the price of identifying histories

Mathlib. A **response table** `H i j` is the probability that future test `j` succeeds after
preparation history `i`. Suppose every dependence of the future tests on the past passes through a
memory.

Proved:
* `classical_rank_le`: a **classical** memory with `k` states gives `H = P · Q` (`P i m` the
  chance the history leaves the memory in state `m`, `Q m j` the chance test `j` succeeds from `m`),
  so `rank H ≤ k`: a classical memory needs at least `rank H` states.
* `quantum_rank_le`: a **quantum** memory of dimension `d` gives `H i j = tr(ρ_i E_j)`, and
  `rank H ≤ d²`: a quantum memory needs dimension at least `⌈√(rank H)⌉`
  (`quantum_dim_ge`).
  These are lower bounds only: positivity can force more. The four-preparation table of the
  planar directions `±X`, `±Z` with contrast `λ` has rank `3` for every `λ > 0`
  (`engine/information/check.py`, exact), so the rank bound allows three classical states; the
  Dynamics lane's threshold (four classical states needed above `λ = 2/3`) is the matched control
  that the rank bound is not attained.
* `tv_identify`: **identifying two histories costs at least half their distance.** If two
  histories have future laws `p`, `q` at total-variation distance `Δ = ½ Σ|p − q|`, any reduced
  description that gives both the same law `r` errs by at least `Δ/2` on one of them:
  `max(TV(p, r), TV(q, r)) ≥ TV(p, q)/2`.
-/

namespace ObeliskV6.Analysis.Information.MemoryRank

open Matrix

noncomputable section

/-- **Classical memory:** a factorisation through `k` states has rank at most `k`. -/
theorem classical_rank_le {a b k : ℕ} (P : Matrix (Fin a) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin b) ℝ) :
    (P * Q).rank ≤ k := by
  exact (Matrix.rank_mul_le_left P Q).trans (by simpa using Matrix.rank_le_width P)

/-- The response table of a quantum memory: `H i j = tr(ρ_i E_j)`. -/
def qTable {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ) (E : Fin b → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin a) (Fin b) ℂ := fun i j => (ρ i * E j).trace

/-- The table's left factor: each memory state as a vector of `d²` entries. -/
def qA {a d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin a) (Fin d × Fin d) ℂ :=
  fun i pq => ρ i pq.1 pq.2

/-- The table's right factor: each test, transposed, as a vector of `d²` entries. -/
def qB {b d : ℕ} (E : Fin b → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin b) ℂ :=
  fun pq j => E j pq.2 pq.1

theorem qTable_eq {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
    (E : Fin b → Matrix (Fin d) (Fin d) ℂ) : qTable ρ E = qA ρ * qB E := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [qTable, Matrix.trace, Matrix.diag, Matrix.mul_apply, qA, qB]

/-- **Quantum memory:** `rank H ≤ d²`. -/
theorem quantum_rank_le {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
    (E : Fin b → Matrix (Fin d) (Fin d) ℂ) : (qTable ρ E).rank ≤ d * d := by
  rw [qTable_eq]
  have h1 := Matrix.rank_mul_le_left (qA ρ) (qB E)
  have h2 := Matrix.rank_le_card_width (qA ρ)
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  exact h1.trans h2

/-- So the dimension is at least `⌈√(rank H)⌉`: `rank H ≤ d²`, read as `√(rank H) ≤ d`. -/
theorem quantum_dim_ge {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
    (E : Fin b → Matrix (Fin d) (Fin d) ℂ) : Real.sqrt ((qTable ρ E).rank) ≤ d := by
  have h := quantum_rank_le ρ E
  rw [Real.sqrt_le_left (by positivity)]
  exact_mod_cast (show (qTable ρ E).rank ≤ d ^ 2 by rw [sq]; exact h)

/-! ## Identifying two histories -/

variable {ι : Type*} [Fintype ι]

/-- Total-variation distance `½ Σ |p − q|`. -/
def tv (p q : ι → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem tv_triangle (p q r : ι → ℝ) : tv p q ≤ tv p r + tv r q := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => by
    calc |p i - q i| = |(p i - r i) + (r i - q i)| := by ring_nf
      _ ≤ |p i - r i| + |r i - q i| := abs_add_le _ _

theorem tv_comm (p q : ι → ℝ) : tv p q = tv q p := by
  unfold tv; congr 1; exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

/-- **A reduced description that identifies two histories errs by at least half their distance on
one of them.** -/
theorem tv_identify (p q r : ι → ℝ) : tv p q / 2 ≤ max (tv p r) (tv q r) := by
  have h := tv_triangle p q r
  rw [tv_comm r q] at h
  have := le_max_left (tv p r) (tv q r)
  have := le_max_right (tv p r) (tv q r)
  linarith

end

end ObeliskV6.Analysis.Information.MemoryRank
