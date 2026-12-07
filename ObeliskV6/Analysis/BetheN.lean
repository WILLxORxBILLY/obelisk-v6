import ObeliskV6.Analysis.Bethe
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Analysis — the Bethe permanent of an `n × n` nonnegative matrix

Mathlib layer. Source of the definition: Anari–Rezaei, "A tight analysis of Bethe approximation
for permanent", arXiv:1811.02933, Def. 2.

For a square matrix `A` on a finite index type, `X` is **feasible** when it is doubly stochastic
and `X i j = 0` wherever `A i j = 0`. The Bethe objective is
`β(A, X) = Σ_{i,j} X_ij log(A_ij / X_ij) + (1 − X_ij) log(1 − X_ij)` (`betaN`), and the Bethe
permanent `bethe A` is the supremum of `exp β(A, X)` over feasible `X`.

The support condition matters in Lean: there `log 0 = 0`, so an `X` with `X i j > 0` where
`A i j = 0` would score `X i j · log 0 = 0` instead of `−∞`.

Proved here:
* `bethe_isGreatest`: if some `X` is feasible, the supremum is attained (the feasible set is
  compact by Birkhoff's theorem, and `β(A, ·)` is continuous).
* `support_lemma`: every feasible `X` is zero off `M(A)`, the entries that lie in some perfect
  matching of the nonzero entries of `A` (`InM`). The proof uses Birkhoff's theorem from Mathlib.
* `permanent_del`, `bethe_del`: deleting the entries off `M(A)` (`del`) changes neither the
  permanent nor the Bethe permanent.
* `permanent_submatrix_equiv`, `bethe_submatrix_equiv`: both are unchanged when rows and columns
  are relabelled by two (possibly different) bijections.
-/

open Finset Real Matrix Equiv

namespace ObeliskV6.Analysis.Bethe

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Bethe objective `β(A, X)` of an `n × n` matrix. -/
noncomputable def betaN (A X : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, term (A i j) (X i j)

/-- `X` is feasible for `A`: doubly stochastic, and zero wherever `A` is zero. -/
def Feasible (A X : Matrix ι ι ℝ) : Prop :=
  X ∈ doublyStochastic ℝ ι ∧ ∀ i j, A i j = 0 → X i j = 0

/-- The values `exp β(A, X)` over feasible `X`. -/
def betheSet (A : Matrix ι ι ℝ) : Set ℝ := {y | ∃ X, Feasible A X ∧ y = exp (betaN A X)}

/-- The Bethe permanent: the supremum of `betheSet A` (`0` if no `X` is feasible). -/
noncomputable def bethe (A : Matrix ι ι ℝ) : ℝ := sSup (betheSet A)

lemma term_zero_right (a : ℝ) : term a 0 = 0 := by simp [term]

lemma continuous_term (a : ℝ) : Continuous (term a) := by
  have h2 : Continuous fun x : ℝ => (1 - x) * log (1 - x) :=
    continuous_mul_log.comp (continuous_const.sub continuous_id)
  by_cases ha : a = 0
  · have : term a = fun x => (1 - x) * log (1 - x) := by
      funext x; simp [term, ha]
    rw [this]; exact h2
  · have : term a = fun x => x * log a - x * log x + (1 - x) * log (1 - x) := by
      funext x; simp only [term]; rw [mul_log_div a x ha]
    rw [this]
    exact ((continuous_id.mul continuous_const).sub continuous_mul_log).add h2

omit [DecidableEq ι] in
lemma continuous_betaN (A : Matrix ι ι ℝ) : Continuous (betaN A) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_term _).comp (continuous_id.matrix_elem i j)

lemma isCompact_doublyStochastic : IsCompact (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  rw [doublyStochastic_eq_convexHull_permMatrix]
  have hfin : Set.Finite {x : Matrix ι ι ℝ | ∃ σ : Perm ι, σ.permMatrix ℝ = x} :=
    Set.finite_range _
  exact hfin.isCompact_convexHull (𝕜 := ℝ)

lemma isCompact_feasible (A : Matrix ι ι ℝ) : IsCompact {X | Feasible A X} := by
  have hc : IsClosed {X : Matrix ι ι ℝ | ∀ i j, A i j = 0 → X i j = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases h : A i j = 0
    · simpa [h] using isClosed_eq (continuous_id.matrix_elem i j) continuous_const
    · simp [h]
  exact isCompact_doublyStochastic.inter_right hc

/-- If some `X` is feasible, the Bethe permanent is attained. -/
theorem bethe_isGreatest (A : Matrix ι ι ℝ) (h : ∃ X, Feasible A X) :
    IsGreatest (betheSet A) (bethe A) := by
  have hS : betheSet A = (fun X => exp (betaN A X)) '' {X | Feasible A X} := by
    ext y; simp only [betheSet, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨X, hX, hy⟩ => ⟨X, hX, hy.symm⟩, fun ⟨X, hX, hy⟩ => ⟨X, hX, hy.symm⟩⟩
  have hc : IsCompact (betheSet A) :=
    hS ▸ (isCompact_feasible A).image (continuous_exp.comp (continuous_betaN A))
  obtain ⟨X, hX⟩ := h
  have hne : (betheSet A).Nonempty := ⟨_, X, hX, rfl⟩
  exact ⟨hc.sSup_mem hne, fun y hy => le_csSup hc.bddAbove hy⟩

/-- The entry `(i, j)` lies in a perfect matching of the nonzero entries of `A`. -/
def InM (A : Matrix ι ι ℝ) (i j : ι) : Prop := ∃ σ : Perm ι, σ i = j ∧ ∀ k, A k (σ k) ≠ 0

omit [Fintype ι] [DecidableEq ι] in
lemma InM.ne_zero {A : Matrix ι ι ℝ} {i j : ι} (h : InM A i j) : A i j ≠ 0 := by
  obtain ⟨σ, hσ, hk⟩ := h
  simpa [hσ] using hk i

lemma entry_eq_sum_of_ds {X : Matrix ι ι ℝ} (hX : X ∈ doublyStochastic ℝ ι) :
    ∃ w : Perm ι → ℝ, (∀ σ, 0 ≤ w σ) ∧
      ∀ a b, X a b = ∑ σ, w σ * (if σ a = b then 1 else 0) := by
  obtain ⟨w, hw0, -, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hX
  refine ⟨w, hw0, fun a b => ?_⟩
  rw [← hw]
  simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- **Support lemma.** A feasible `X` is zero off `M(A)`. -/
theorem support_lemma {A X : Matrix ι ι ℝ} (hX : Feasible A X) {i j : ι} (hij : X i j ≠ 0) :
    InM A i j := by
  obtain ⟨w, hw0, entry⟩ := entry_eq_sum_of_ds hX.1
  have hex : ∃ σ, σ i = j ∧ 0 < w σ := by
    by_contra hcon
    push Not at hcon
    apply hij
    rw [entry]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases h : σ i = j
    · simp [h, le_antisymm (hcon σ h) (hw0 σ)]
    · simp [h]
  obtain ⟨σ, hσi, hσw⟩ := hex
  refine ⟨σ, hσi, fun k hk => ?_⟩
  have hX0 : X k (σ k) = 0 := hX.2 k (σ k) hk
  have hle : w σ ≤ X k (σ k) := by
    rw [entry]
    have := Finset.single_le_sum (f := fun τ => w τ * (if τ k = σ k then (1 : ℝ) else 0))
      (fun τ _ => mul_nonneg (hw0 τ) (by split_ifs <;> norm_num)) (Finset.mem_univ σ)
    simpa using this
  linarith

open scoped Classical in
/-- `A` with every entry off `M(A)` set to zero. -/
noncomputable def del (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := fun i j => if InM A i j then A i j else 0

omit [Fintype ι] [DecidableEq ι] in
lemma del_apply_of_InM {A : Matrix ι ι ℝ} {i j : ι} (h : InM A i j) : del A i j = A i j := by
  classical
  simp [del, h]

omit [Fintype ι] [DecidableEq ι] in
lemma del_apply_of_not_InM {A : Matrix ι ι ℝ} {i j : ι} (h : ¬ InM A i j) : del A i j = 0 := by
  classical
  simp [del, h]

omit [Fintype ι] [DecidableEq ι] in
lemma del_eq_zero_of_eq_zero {A : Matrix ι ι ℝ} {i j : ι} (h : A i j = 0) : del A i j = 0 := by
  classical
  by_cases hM : InM A i j
  · rw [del_apply_of_InM hM, h]
  · exact del_apply_of_not_InM hM

/-- Deleting the entries off `M(A)` does not change the permanent. -/
theorem permanent_del (A : Matrix ι ι ℝ) : (del A).permanent = A.permanent := by
  unfold permanent
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ i, A (σ i) i ≠ 0
  · refine Finset.prod_congr rfl fun i _ => del_apply_of_InM ?_
    exact ⟨σ⁻¹, by simp, fun k => by simpa using h (σ⁻¹ k)⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun x => del A (σ x) x) (Finset.mem_univ i)
      (del_eq_zero_of_eq_zero hi), Finset.prod_eq_zero (f := fun x => A (σ x) x)
      (Finset.mem_univ i) hi]

theorem feasible_del_iff {A X : Matrix ι ι ℝ} : Feasible (del A) X ↔ Feasible A X := by
  constructor
  · rintro ⟨hds, hs⟩
    exact ⟨hds, fun i j hij => hs i j (del_eq_zero_of_eq_zero hij)⟩
  · intro hX
    refine ⟨hX.1, fun i j hij => ?_⟩
    by_contra hne
    have hM := support_lemma hX hne
    rw [del_apply_of_InM hM] at hij
    exact hM.ne_zero hij

theorem betaN_del {A X : Matrix ι ι ℝ} (hX : Feasible A X) : betaN (del A) X = betaN A X := by
  unfold betaN
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hM : InM A i j
  · rw [del_apply_of_InM hM]
  · have : X i j = 0 := by
      by_contra h
      exact hM (support_lemma hX h)
    rw [this, term_zero_right, term_zero_right]

theorem betheSet_del (A : Matrix ι ι ℝ) : betheSet (del A) = betheSet A := by
  ext y
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hX' := feasible_del_iff.1 hX
    exact ⟨X, hX', by rw [betaN_del hX']⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, feasible_del_iff.2 hX, by rw [betaN_del hX]⟩

/-- Deleting the entries off `M(A)` does not change the Bethe permanent. -/
theorem bethe_del (A : Matrix ι ι ℝ) : bethe (del A) = bethe A := by
  simp only [bethe, betheSet_del]

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The permanent is unchanged when rows and columns are relabelled by two bijections. -/
theorem permanent_submatrix_equiv (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    (A.submatrix e₁ e₂).permanent = A.permanent := by
  unfold permanent
  let f : Perm κ ≃ Perm ι :=
    { toFun := fun σ => (e₂.symm.trans σ).trans e₁
      invFun := fun τ => (e₂.trans τ).trans e₁.symm
      left_inv := fun σ => by ext; simp
      right_inv := fun τ => by ext; simp }
  refine Fintype.sum_equiv f _ _ fun σ => ?_
  rw [← Equiv.prod_comp e₂]
  simp [f]

lemma ds_submatrix {X : Matrix ι ι ℝ} (hX : X ∈ doublyStochastic ℝ ι) (e₁ e₂ : κ ≃ ι) :
    X.submatrix e₁ e₂ ∈ doublyStochastic ℝ κ := by
  rw [mem_doublyStochastic_iff_sum] at hX ⊢
  obtain ⟨h0, hr, hc⟩ := hX
  refine ⟨fun i j => h0 _ _, fun i => ?_, fun j => ?_⟩
  · simpa [Equiv.sum_comp e₂ (fun j => X (e₁ i) j)] using hr (e₁ i)
  · simpa [Equiv.sum_comp e₁ (fun i => X i (e₂ j))] using hc (e₂ j)

lemma feasible_submatrix {A X : Matrix ι ι ℝ} (hX : Feasible A X) (e₁ e₂ : κ ≃ ι) :
    Feasible (A.submatrix e₁ e₂) (X.submatrix e₁ e₂) :=
  ⟨ds_submatrix hX.1 e₁ e₂, fun _ _ h => hX.2 _ _ h⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma betaN_submatrix (A X : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    betaN (A.submatrix e₁ e₂) (X.submatrix e₁ e₂) = betaN A X := by
  unfold betaN
  rw [← Equiv.sum_comp e₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e₂]
  simp

theorem betheSet_submatrix_equiv (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    betheSet (A.submatrix e₁ e₂) = betheSet A := by
  ext y
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨Y.submatrix e₁.symm e₂.symm, ?_, ?_⟩
    · simpa using feasible_submatrix hY e₁.symm e₂.symm
    · rw [← betaN_submatrix A _ e₁ e₂]
      simp
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.submatrix e₁ e₂, feasible_submatrix hX e₁ e₂, by rw [betaN_submatrix]⟩

/-- The Bethe permanent is unchanged when rows and columns are relabelled by two bijections. -/
theorem bethe_submatrix_equiv (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    bethe (A.submatrix e₁ e₂) = bethe A := by
  simp only [bethe, betheSet_submatrix_equiv]

end Reindex

end General

end ObeliskV6.Analysis.Bethe
