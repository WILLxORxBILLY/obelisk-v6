import ObeliskV6.Analysis.BetheN

/-!
# Analysis — the Bethe permanent on a single cycle

Mathlib layer.

Rows and columns are `Fin (m + 2)`, so the cycle has at least two rows. The nonzero entries of
`A` lie on the diagonal `(i, i)` and on the shifted diagonal `(i, i + 1)` (addition mod `m + 2`):
as a bipartite graph this is one cycle of length `2(m + 2)`, with two perfect matchings, of
weights `w₁ = ∏ A i i` and `w₂ = ∏ A i (i + 1)`.

* `cycle_alternates`: a feasible `X` is `x` on the diagonal and `1 − x` on the shifted diagonal,
  with `x = X 0 0 ∈ [0, 1]`.
* `betaN_cycle_eq`: then `β(A, X) = x log w₁ + (1 − x) log w₂` (with `cycle_beta`).
* `bethe_cycle`: the Bethe permanent is `max(w₁, w₂)`.
-/

open Finset Real Matrix Equiv

namespace ObeliskV6.Analysis.Bethe

section Cycle

variable {m : ℕ}

lemma fin_ne_add_one (i : Fin (m + 2)) : i ≠ i + 1 := by
  intro h
  have h01 : (0 : Fin (m + 2)) = 1 := by
    have := congrArg (· - i) h
    simpa using this.symm
  exact absurd (congrArg Fin.val h01) (by simp)

lemma fin_ne_sub_one (j : Fin (m + 2)) : j ≠ j - 1 := by
  intro h
  apply fin_ne_add_one (j - 1)
  rw [sub_add_cancel]
  exact h.symm

variable {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}

lemma cycle_row (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (hX : Feasible A X)
    (f : Fin (m + 2) → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) (i : Fin (m + 2)) :
    ∑ j, f j (X i j) = f i (X i i) + f (i + 1) (X i (i + 1)) := by
  refine Fintype.sum_eq_add i (i + 1) (fin_ne_add_one i) fun j ⟨h1, h2⟩ => ?_
  have : X i j = 0 := by
    by_contra h
    rcases hA i j (fun h0 => h (hX.2 i j h0)) with rfl | rfl <;> contradiction
  rw [this, hf]

lemma cycle_col (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (hX : Feasible A X)
    (j : Fin (m + 2)) : ∑ i, X i j = X j j + X (j - 1) j := by
  refine Fintype.sum_eq_add j (j - 1) (fin_ne_sub_one j) fun i ⟨h1, h2⟩ => ?_
  by_contra h
  rcases hA i j (fun h0 => h (hX.2 i j h0)) with rfl | rfl
  · exact h1 rfl
  · exact h2 (by simp)

/-- **Cycle lemma.** On a single cycle, a feasible `X` alternates `x, 1 − x`. -/
theorem cycle_alternates (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (hX : Feasible A X) :
    0 ≤ X 0 0 ∧ X 0 0 ≤ 1 ∧ ∀ i, X i i = X 0 0 ∧ X i (i + 1) = 1 - X 0 0 := by
  have hrow : ∀ i, X i i + X i (i + 1) = 1 := fun i => by
    have := sum_row_of_mem_doublyStochastic hX.1 i
    rwa [cycle_row hA hX (fun _ x => x) (fun _ => rfl) i] at this
  have hcol : ∀ j, X j j + X (j - 1) j = 1 := fun j => by
    have := sum_col_of_mem_doublyStochastic hX.1 j
    rwa [cycle_col hA hX j] at this
  have hstep : ∀ i, X (i + 1) (i + 1) = X i i := fun i => by
    have h1 := hcol (i + 1)
    rw [add_sub_cancel_right] at h1
    linarith [hrow i]
  have hall : ∀ i : Fin (m + 2), X i i = X 0 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]
  refine ⟨nonneg_of_mem_doublyStochastic hX.1, le_one_of_mem_doublyStochastic hX.1,
    fun i => ⟨hall i, ?_⟩⟩
  linarith [hrow i, hall i]

lemma betaN_cycle (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (hX : Feasible A X) :
    betaN A X = ∑ i, (term (A i i) (X i i) + term (A i (i + 1)) (X i (i + 1))) := by
  unfold betaN
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cycle_row hA hX (fun j x => term (A i j) x) (fun j => term_zero_right _) i

/-- On a single cycle, `β(A, X) = x log w₁ + (1 − x) log w₂` with `x = X 0 0`. -/
theorem betaN_cycle_eq (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (ha : ∀ i, 0 < A i i)
    (hb : ∀ i, 0 < A i (i + 1)) (hX : Feasible A X) :
    betaN A X = X 0 0 * log (∏ i, A i i) + (1 - X 0 0) * log (∏ i, A i (i + 1)) := by
  obtain ⟨-, -, halt⟩ := cycle_alternates hA hX
  rw [betaN_cycle hA hX]
  have : ∑ i, (term (A i i) (X i i) + term (A i (i + 1)) (X i (i + 1))) =
      ∑ i, (term (A i i) (X 0 0) + term (A i (i + 1)) (1 - X 0 0)) :=
    Finset.sum_congr rfl fun i _ => by rw [(halt i).1, (halt i).2]
  rw [this, cycle_beta (m + 2) (fun i => A i i) (fun i => A i (i + 1)) ha hb,
    Real.log_prod (fun i _ => (ha i).ne'), Real.log_prod (fun i _ => (hb i).ne')]

/-- **The Bethe permanent on a single cycle** is the larger of the two matching weights. -/
theorem bethe_cycle (hA : ∀ i j, A i j ≠ 0 → j = i ∨ j = i + 1) (ha : ∀ i, 0 < A i i)
    (hb : ∀ i, 0 < A i (i + 1)) :
    IsGreatest (betheSet A) (max (∏ i, A i i) (∏ i, A i (i + 1))) := by
  set P := ∏ i, A i i with hP
  set Q := ∏ i, A i (i + 1) with hQ
  have hP0 : 0 < P := Finset.prod_pos fun i _ => ha i
  have hQ0 : 0 < Q := Finset.prod_pos fun i _ => hb i
  constructor
  · rcases le_total Q P with h | h
    · refine ⟨1, ⟨(doublyStochastic ℝ _).one_mem, fun i j hij => ?_⟩, ?_⟩
      · by_cases hij' : i = j
        · subst hij'; exact absurd hij (ha i).ne'
        · exact one_apply_ne hij'
      · have hX1 : Feasible A 1 := ⟨(doublyStochastic ℝ _).one_mem, fun i j hij => by
          by_cases hij' : i = j
          · subst hij'; exact absurd hij (ha i).ne'
          · exact one_apply_ne hij'⟩
        rw [betaN_cycle_eq hA ha hb hX1, ← hP, ← hQ, max_eq_left h]
        simp [exp_log hP0]
    · let σ : Perm (Fin (m + 2)) := Equiv.addRight 1
      have hent : ∀ i j, σ.permMatrix ℝ i j = if i + 1 = j then 1 else 0 := fun i j => by
        simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      have hXs : Feasible A (σ.permMatrix ℝ) := ⟨permMatrix_mem_doublyStochastic, fun i j hij => by
        rw [hent]
        split_ifs with h'
        · subst h'; exact absurd hij (hb i).ne'
        · rfl⟩
      refine ⟨σ.permMatrix ℝ, hXs, ?_⟩
      have h00 : ¬ ((0 : Fin (m + 2)) + 1 = 0) := (fin_ne_add_one 0).symm
      rw [betaN_cycle_eq hA ha hb hXs, ← hP, ← hQ, max_eq_right h, hent]
      simp only [h00, ↓reduceIte]
      simp [exp_log hQ0]
  · rintro y ⟨X, hX, rfl⟩
    obtain ⟨hx0, hx1, -⟩ := cycle_alternates hA hX
    rw [betaN_cycle_eq hA ha hb hX]
    have hM : 0 < max P Q := lt_max_of_lt_left hP0
    rw [← exp_log hM]
    apply exp_le_exp.mpr
    have h1 : log P ≤ log (max P Q) := log_le_log hP0 (le_max_left _ _)
    have h2 : log Q ≤ log (max P Q) := log_le_log hQ0 (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hx0, mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - X 0 0)]

end Cycle

end ObeliskV6.Analysis.Bethe
