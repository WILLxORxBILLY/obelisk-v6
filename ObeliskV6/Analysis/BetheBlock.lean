import Obelisk.Readings.Block
import ObeliskV6.Analysis.BetheN

/-!
# Analysis — block-diagonal sums, and Theorem A ("if")

Mathlib layer.

* `permanent_blockDiagonal`: the permanent of a block-diagonal matrix is the product of the
  permanents of its blocks. (Mathlib has this for the determinant, `det_blockDiagonal`, and not
  for the permanent; the proof here follows Mathlib's.)
* `isGreatest_blockDiagonal`, `bethe_blockDiagonal`: the Bethe permanent of a block-diagonal
  matrix is the product of the Bethe permanents of its blocks. Every feasible `X` is itself
  block diagonal, and its Bethe objective is the sum of the objectives of its blocks.
* `isGreatest_two`, `permanent_fin_two`: a positive 2×2 matrix has Bethe permanent
  `max(ad, bc)` (from `bethe_two`) and permanent `ad + bc`.
* `perm_eq_two_pow_mul_bethe` (**Theorem A, "if"**): if the entries of `A` that lie in a perfect
  matching form `k` disjoint 2×2 blocks (`InM A i j ↔ (e₁ i).2 = (e₂ j).2`), each with `ad = bc`,
  then `per A = 2 ^ k · bethe A`. Here `n = 2k`, so `2 ^ k = √2 ^ n`.
-/

open Finset Real Matrix Equiv

namespace ObeliskV6.Analysis.Bethe

section Block

variable {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]

/-- The permanent of a block-diagonal matrix is the product of the permanents of the blocks. -/
theorem permanent_blockDiagonal (M : o → Matrix m m ℝ) :
    (blockDiagonal M).permanent = ∏ k, (M k).permanent := by
  simp_rw [permanent]
  rw [Finset.prod_sum]
  simp_rw [Finset.prod_attach_univ, Finset.univ_pi_univ]
  let preserving_snd : Finset (Equiv.Perm (m × o)) := {σ | ∀ x, (σ x).snd = x.snd}
  have mem_preserving_snd :
      ∀ {σ : Equiv.Perm (m × o)}, σ ∈ preserving_snd ↔ ∀ x, (σ x).snd = x.snd := fun {σ} =>
    Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [← Finset.sum_subset (Finset.subset_univ preserving_snd) _]
  · refine (Finset.sum_bij (fun σ _ => prodCongrLeft fun k ↦ σ k (mem_univ k)) ?_ ?_ ?_ ?_).symm
    · intro σ _
      rw [mem_preserving_snd]
      rintro ⟨-, x⟩
      simp only [prodCongrLeft_apply]
    · intro σ _ σ' _ eq
      ext x hx k
      have :
          ∀ k x,
            prodCongrLeft (fun k => σ k (Finset.mem_univ _)) (k, x) =
              prodCongrLeft (fun k => σ' k (Finset.mem_univ _)) (k, x) :=
        fun k x => by rw [eq]
      simp only [prodCongrLeft_apply, Prod.mk_inj] at this
      exact (this k x).1
    · intro σ hσ
      rw [mem_preserving_snd] at hσ
      have hσ' x : (σ.symm x).snd = x.snd := by simpa [eq_comm] using hσ (σ.symm x)
      have mk_apply_eq : ∀ k x, ((σ (x, k)).fst, k) = σ (x, k) := by
        intro k x
        ext
        · simp only
        · simp only [hσ]
      have mk_inv_apply_eq : ∀ k x, ((σ.symm (x, k)).fst, k) = σ.symm (x, k) := by
        intro k x
        ext
        · simp only
        · simp only [hσ']
      refine ⟨fun k _ => ⟨fun x => (σ (x, k)).fst, fun x => (σ.symm (x, k)).fst, ?_, ?_⟩, ?_, ?_⟩
      · intro x
        simp [mk_apply_eq]
      · intro x
        simp [mk_inv_apply_eq]
      · apply Finset.mem_univ
      · ext ⟨k, x⟩
        · simp only [coe_fn_mk, prodCongrLeft_apply]
        · simp only [prodCongrLeft_apply, hσ]
    · intro σ _
      rw [← Finset.univ_product_univ, Finset.prod_product_right]
      simp only [blockDiagonal_apply_eq, prodCongrLeft_apply]
  · intro σ _ hσ
    rw [mem_preserving_snd] at hσ
    obtain ⟨⟨k, x⟩, hkx⟩ := not_forall.mp hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ (k, x))]
    rw [blockDiagonal_apply_ne]
    exact hkx

/-- The `k`-th diagonal block of a matrix indexed by `m × o`. -/
def blockOf (X : Matrix (m × o) (m × o) ℝ) (k : o) : Matrix m m ℝ := fun a b => X (a, k) (b, k)

omit [DecidableEq m] in
/-- A matrix that is zero off the diagonal blocks has Bethe objective equal to the sum of the
objectives of its blocks. -/
lemma betaN_blockDiagonal (M : o → Matrix m m ℝ) (X : Matrix (m × o) (m × o) ℝ)
    (hX : ∀ a b k k', k ≠ k' → X (a, k) (b, k') = 0) :
    betaN (blockDiagonal M) X = ∑ k, betaN (M k) (blockOf X k) := by
  unfold betaN
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · simp [blockDiagonal_apply_eq, blockOf]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hX a b k k' (Ne.symm hk'), term_zero_right]
  · simp

omit [DecidableEq m] [DecidableEq o] in
lemma sum_row_block (X : Matrix (m × o) (m × o) ℝ)
    (hX : ∀ a b k k', k ≠ k' → X (a, k) (b, k') = 0) (a : m) (k : o) :
    ∑ y, X (a, k) y = ∑ b, X (a, k) (b, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single k]
  · intro k' _ hk'
    exact hX a b k k' (Ne.symm hk')
  · simp

omit [DecidableEq m] [DecidableEq o] in
lemma sum_col_block (X : Matrix (m × o) (m × o) ℝ)
    (hX : ∀ a b k k', k ≠ k' → X (a, k) (b, k') = 0) (b : m) (k : o) :
    ∑ x, X x (b, k) = ∑ a, X (a, k) (b, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single k]
  · intro k' _ hk'
    exact hX a b k' k hk'
  · simp

lemma feasible_block {M : o → Matrix m m ℝ} {X : Matrix (m × o) (m × o) ℝ}
    (hX : Feasible (blockDiagonal M) X) :
    (∀ a b k k', k ≠ k' → X (a, k) (b, k') = 0) ∧
      ∀ k, Feasible (M k) (blockOf X k) := by
  have hoff : ∀ a b k k', k ≠ k' → X (a, k) (b, k') = 0 := fun a b k k' h =>
    hX.2 _ _ (blockDiagonal_apply_ne M a b h)
  refine ⟨hoff, fun k => ⟨?_, fun a b h => hX.2 _ _ (by simp [blockDiagonal_apply_eq, h])⟩⟩
  have hds := (mem_doublyStochastic_iff_sum).1 hX.1
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun a b => hds.1 _ _, fun a => ?_, fun b => ?_⟩
  · change ∑ b, X (a, k) (b, k) = 1
    rw [← sum_row_block X hoff a k]; exact hds.2.1 _
  · change ∑ a, X (a, k) (b, k) = 1
    rw [← sum_col_block X hoff b k]; exact hds.2.2 _

lemma feasible_blockDiagonal {M Y : o → Matrix m m ℝ} (hY : ∀ k, Feasible (M k) (Y k)) :
    Feasible (blockDiagonal M) (blockDiagonal Y) := by
  have hoff : ∀ a b k k', k ≠ k' → blockDiagonal Y (a, k) (b, k') = 0 := fun a b k k' h =>
    blockDiagonal_apply_ne Y a b h
  refine ⟨?_, fun ⟨a, k⟩ ⟨b, k'⟩ h => ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun ⟨a, k⟩ ⟨b, k'⟩ => ?_, fun ⟨a, k⟩ => ?_, fun ⟨b, k⟩ => ?_⟩
    · rw [blockDiagonal_apply]
      split_ifs with hk
      · subst hk; exact nonneg_of_mem_doublyStochastic (hY _).1
      · exact le_rfl
    · rw [sum_row_block _ hoff a k]
      simpa [blockDiagonal_apply_eq] using sum_row_of_mem_doublyStochastic (hY k).1 a
    · rw [sum_col_block _ hoff b k]
      simpa [blockDiagonal_apply_eq] using sum_col_of_mem_doublyStochastic (hY k).1 b
  · by_cases hk : k = k'
    · subst hk
      rw [blockDiagonal_apply_eq] at h ⊢
      exact (hY k).2 a b h
    · exact blockDiagonal_apply_ne Y a b hk

/-- **Block multiplicativity of the Bethe permanent**, given the maxima of the blocks. -/
theorem isGreatest_blockDiagonal (M : o → Matrix m m ℝ) (v : o → ℝ)
    (hv : ∀ k, IsGreatest (betheSet (M k)) (v k)) :
    IsGreatest (betheSet (blockDiagonal M)) (∏ k, v k) := by
  constructor
  · choose Y hY hYv using fun k => (hv k).1
    refine ⟨blockDiagonal Y, feasible_blockDiagonal hY, ?_⟩
    rw [betaN_blockDiagonal M _ (fun a b k k' h => blockDiagonal_apply_ne Y a b h), Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hYv k]
    congr 2
    ext a b
    simp [blockDiagonal_apply_eq, blockOf]
  · rintro y ⟨X, hX, rfl⟩
    obtain ⟨hoff, hk⟩ := feasible_block hX
    rw [betaN_blockDiagonal M X hoff, Real.exp_sum]
    gcongr with k
    exact (hv k).2 ⟨_, hk k, rfl⟩

/-- **Block multiplicativity of the Bethe permanent.** -/
theorem bethe_blockDiagonal (M : o → Matrix m m ℝ) (h : ∀ k, ∃ X, Feasible (M k) X) :
    bethe (blockDiagonal M) = ∏ k, bethe (M k) :=
  (isGreatest_blockDiagonal M _ fun k => bethe_isGreatest (M k) (h k)).csSup_eq

end Block

section TwoByTwo

/-- The permanent of a 2×2 matrix. -/
theorem permanent_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
  have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [permanent, huniv, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

lemma feasible_two_iff {B X : Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ i j, 0 < B i j) :
    Feasible B X ↔ DS2 X := by
  rw [Feasible, mem_doublyStochastic_iff_sum]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i j hij => absurd hij (hB i j).ne'⟩⟩

/-- A positive 2×2 matrix has Bethe permanent `max(ad, bc)` (the n×n definition). -/
theorem isGreatest_two (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : ∀ i j, 0 < B i j) :
    IsGreatest (betheSet B) (max (B 0 0 * B 1 1) (B 0 1 * B 1 0)) := by
  have hS : betheSet B = {y | ∃ X, DS2 X ∧ y = exp (beta B X)} := by
    ext y
    simp only [betheSet, feasible_two_iff hB]
    rfl
  rw [hS]
  exact bethe_two B hB

/-- The selected `2 × 2` table `[[1 − h, r], [r, 1 − h]]` of `Obelisk.Readings.Block` as a real
matrix. -/
def blockMatrix {Θ : Type} (pt : Obelisk.Pt ℝ Θ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - pt.h, pt.r; pt.r, 1 - pt.h]

/-- The matrix permanent of `blockMatrix pt` agrees with `Obelisk.Readings.Block.perm pt`. -/
theorem permanent_blockMatrix {Θ : Type} (pt : Obelisk.Pt ℝ Θ) :
    (blockMatrix pt).permanent = Obelisk.Readings.Block.perm pt := by
  rw [permanent_fin_two, Obelisk.Readings.Block.perm_eq]
  simp [blockMatrix]
  ring

/-- **Join to `Obelisk.Readings.Block`:** whenever `0 < r` and `h < 1`, the core-Lean quantity
`Obelisk.Readings.Block.bethe pt = max((1 − h)², r²)` is the greatest value of the real Bethe
permanent set `betheSet (blockMatrix pt)`, hence equals `bethe (blockMatrix pt)`. -/
theorem isGreatest_blockMatrix {Θ : Type} (pt : Obelisk.Pt ℝ Θ) (hr : 0 < pt.r) (hh : pt.h < 1) :
    IsGreatest (betheSet (blockMatrix pt)) (Obelisk.Readings.Block.bethe pt) ∧
      bethe (blockMatrix pt) = Obelisk.Readings.Block.bethe pt := by
  have hpos : ∀ i j, 0 < blockMatrix pt i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [blockMatrix] <;> linarith
  have hmax : max (blockMatrix pt 0 0 * blockMatrix pt 1 1)
      (blockMatrix pt 0 1 * blockMatrix pt 1 0) = Obelisk.Readings.Block.bethe pt := by
    rw [Obelisk.Readings.Block.bethe_eq]
    simp only [blockMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    by_cases hle : (1 - pt.h) ^ 2 ≤ pt.r ^ 2
    · rw [ite_eq_left_iff.mpr (fun h => absurd hle h), max_eq_right (by nlinarith)]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), max_eq_left (by nlinarith)]; ring
  have hg : IsGreatest (betheSet (blockMatrix pt)) (Obelisk.Readings.Block.bethe pt) := by
    rw [← hmax]
    exact isGreatest_two (blockMatrix pt) hpos
  exact ⟨hg, hg.csSup_eq⟩

end TwoByTwo

section TheoremA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The 2×2 blocks of `A` picked out by the bijections `e₁` (rows) and `e₂` (columns). -/
def blocks (A : Matrix ι ι ℝ) (e₁ e₂ : ι ≃ Fin 2 × Fin k) : Fin k → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t a b => A (e₁.symm (a, t)) (e₂.symm (b, t))

/-- **Theorem A ("if").** If the entries of a nonnegative `A` that lie in some perfect matching
are exactly the entries of `k` disjoint 2×2 blocks, and each block has `ad = bc`, then
`per A = 2 ^ k · bethe A`. -/
theorem perm_eq_two_pow_mul_bethe (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (e₁ e₂ : ι ≃ Fin 2 × Fin k) (hM : ∀ i j, InM A i j ↔ (e₁ i).2 = (e₂ j).2)
    (hdet : ∀ t, blocks A e₁ e₂ t 0 0 * blocks A e₁ e₂ t 1 1 =
      blocks A e₁ e₂ t 0 1 * blocks A e₁ e₂ t 1 0) :
    A.permanent = 2 ^ k * bethe A := by
  set B := blocks A e₁ e₂ with hBdef
  have hpos : ∀ t a b, 0 < B t a b := fun t a b => by
    have hin : InM A (e₁.symm (a, t)) (e₂.symm (b, t)) := (hM _ _).2 (by simp)
    exact lt_of_le_of_ne (hA _ _) (Ne.symm hin.ne_zero)
  have hdel : del A = (blockDiagonal B).submatrix e₁ e₂ := by
    ext i j
    rw [submatrix_apply, blockDiagonal_apply]
    by_cases h : (e₁ i).2 = (e₂ j).2
    · simp only [h, ↓reduceIte]
      rw [del_apply_of_InM ((hM i j).2 h), hBdef, blocks]
      have hi : ((e₁ i).1, (e₂ j).2) = e₁ i := by rw [← h]
      simp [hi]
    · simp only [h, ↓reduceIte]
      rw [del_apply_of_not_InM (fun hin => h ((hM i j).1 hin))]
  have hper : A.permanent = ∏ t, 2 * max (B t 0 0 * B t 1 1) (B t 0 1 * B t 1 0) := by
    rw [← permanent_del, hdel, permanent_submatrix_equiv, permanent_blockDiagonal]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [permanent_fin_two, ← hdet t, max_self]
    ring
  have hbethe : bethe A = ∏ t, max (B t 0 0 * B t 1 1) (B t 0 1 * B t 1 0) := by
    rw [← bethe_del, hdel, bethe_submatrix_equiv]
    exact (isGreatest_blockDiagonal B _ fun t => isGreatest_two (B t) (hpos t)).csSup_eq
  rw [hper, hbethe, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end TheoremA

end ObeliskV6.Analysis.Bethe
