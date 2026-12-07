import ObeliskV6.Analysis.BetheN
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Analysis — a cited lemma as a hypothesis; Theorem A ("only if") and Theorem B

Mathlib layer. The cited lemma needs real numbers, so it is stated here as a `def … : Prop`, not
in the core-only `Cited/` layer. A theorem that uses it takes it as a hypothesis, so the hypothesis
shows in the statement that `Guardrails/` locks. It is never an `axiom`.

**Source.** I. Narang and W. Perkins, "Structural Corrections to the Bethe Approximation of the
Permanent", arXiv:2608.31061, §4, Lemma 4.5. In the paper: fix `α ∈ (0, 1)`; there is `δ₀ > 0`
such that for every `δ ∈ (0, δ₀]` there is `c = c(α, δ) > 0`; let `A` be nonnegative with
`per(A) > 0` and `P` its marginal matrix under the Gibbs measure; if
`per(A) / per_B(A) > (√2 − c)ⁿ`, then the threshold graph `P_δ` (the edges `e` of the support of
`A` with `|P_e − 1/2| ≤ δ`) has `C₄`-components covering at least `(1 − α) n` left vertices.
(This is a close paraphrase; the paper's text was read through a tool that limits verbatim quotes.)

What the Lean statement `NarangPerkins45` does not capture, or adds:
* `per_B` is `bethe`: the supremum of `exp β(A, X)` over doubly stochastic `X` with
  `supp X ⊆ supp A`. With `0 log 0 = 0` and `log 0 = −∞` this is the paper's Bethe permanent.
* Lean asks `c < √2`. The paper's `c` is a small positive constant; the lemma is only used with
  `√2 − c > 0`.
* A `C₄`-component covering row `i` is stated as `C4At`: rows `i ≠ i'`, columns `j ≠ j'`, all four
  edges present, and no other edge at these four vertices.

Anari's Lemmas 8–9 (arXiv:2608.28031) are not needed for the theorems below and are not stated.

Proved here, with `NarangPerkins45` as a hypothesis where named:
* `marg`: the Gibbs marginals `P i j = Pr[σ i = j]`, `σ` drawn with weight `∏ A r (σ r)`; its rows
  and columns sum to `1`, and `P i j > 0` exactly on `M(A)` (`marg_pos_iff`).
* `angle_of_C4` (no hypothesis): on a `C₄`-component of `P_δ` with `δ < 1/6`, the two matching
  weights `U = A i j · A i' j'` and `V = A i j' · A i' j` satisfy
  `min(U, V) / max(U, V) ≥ (1 − 6δ) / (1 + 2δ)`.
* `block_angle_stability` (**Theorem B**): near `√2ⁿ`, at least `(1 − α) n` rows lie in
  `C₄`-components of `P_δ`, and each such block satisfies the bound above. So
  `min(U, V) / max(U, V) → 1` as `δ → 0`: each block tends to the cone `U = V` of its own entries.
* `perm_eq_two_pow_mul_bethe_only_if` (**Theorem A, "only if"**): if `per A = √2ⁿ · bethe A`
  (and `per A > 0`), then `n` is even and every row lies in a 2×2 block `{i, i'} × {j, j'}` that
  holds all entries of `M(A)` in those rows and columns, with `A i j · A i' j' = A i j' · A i' j`.
-/

open Finset Real Matrix Equiv

namespace ObeliskV6.Analysis.Bethe

section Marginals

variable {n : ℕ}

/-- The Gibbs marginals: `marg A i j = Pr[σ i = j]` when `σ` has probability proportional to
`wt A σ = ∏ r, A r (σ r)`. -/
noncomputable def marg (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j), wt A σ) / ∑ σ, wt A σ

/-- The threshold graph `P_δ`: edges of the support of `A` whose marginal is within `δ` of `1/2`. -/
def thr (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j : Fin n) : Prop :=
  A i j ≠ 0 ∧ |marg A i j - 1 / 2| ≤ δ

/-- Rows `i, i'` and columns `j, j'` form a `C₄`-component of the bipartite graph `G`. -/
def C4At (G : Fin n → Fin n → Prop) (i i' j j' : Fin n) : Prop :=
  i ≠ i' ∧ j ≠ j' ∧ G i j ∧ G i j' ∧ G i' j ∧ G i' j' ∧
    (∀ b, (G i b ∨ G i' b) → b = j ∨ b = j') ∧ (∀ a, (G a j ∨ G a j') → a = i ∨ a = i')

/-- Row `i` lies in a `C₄`-component of `G`. -/
def Covered (G : Fin n → Fin n → Prop) (i : Fin n) : Prop := ∃ i' j j', C4At G i i' j j'

open scoped Classical in
/-- The number of rows that lie in `C₄`-components of `G`. -/
noncomputable def coveredCount (G : Fin n → Fin n → Prop) : ℕ := (univ.filter (Covered G)).card

/-- **Cited: Narang–Perkins, arXiv:2608.31061, Lemma 4.5** (see the module header). -/
def NarangPerkins45 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ c : ℝ, 0 < c ∧ c < √2 ∧ ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, 0 ≤ A i j) → 0 < A.permanent → (√2 - c) ^ m < A.permanent / bethe A →
      (1 - α) * m ≤ (coveredCount (thr A δ) : ℝ)

variable {A : Matrix (Fin n) (Fin n) ℝ}

lemma sum_wt_eq_permanent (A : Matrix (Fin n) (Fin n) ℝ) : ∑ σ, wt A σ = A.permanent := by
  unfold permanent wt
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ (fun r => A r ((Equiv.inv (Perm (Fin n))) σ r))]
  simp

lemma wt_nonneg (hA : ∀ i j, 0 ≤ A i j) (σ : Perm (Fin n)) : 0 ≤ wt A σ :=
  Finset.prod_nonneg fun r _ => hA r (σ r)

lemma wt_pos_iff (hA : ∀ i j, 0 ≤ A i j) (σ : Perm (Fin n)) :
    0 < wt A σ ↔ ∀ k, A k (σ k) ≠ 0 := by
  constructor
  · intro h k hk
    have : wt A σ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    linarith
  · intro h
    exact Finset.prod_pos fun k _ => lt_of_le_of_ne (hA k (σ k)) (Ne.symm (h k))

lemma marg_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ marg A i j :=
  div_nonneg (Finset.sum_nonneg fun σ _ => wt_nonneg hA σ)
    (Finset.sum_nonneg fun σ _ => wt_nonneg hA σ)

lemma marg_mul (hT : ∑ σ, wt A σ ≠ 0) (i j : Fin n) :
    marg A i j * ∑ σ, wt A σ = ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j), wt A σ :=
  div_mul_cancel₀ _ hT

lemma marg_row_sum (hT : ∑ σ, wt A σ ≠ 0) (i : Fin n) : ∑ j, marg A i j = 1 := by
  simp only [marg, ← Finset.sum_div]
  rw [Finset.sum_fiberwise univ (fun σ : Perm (Fin n) => σ i) (wt A), div_self hT]

lemma marg_col_sum (hT : ∑ σ, wt A σ ≠ 0) (j : Fin n) : ∑ i, marg A i j = 1 := by
  simp only [marg, ← Finset.sum_div]
  have h : ∀ i, (univ.filter fun σ : Perm (Fin n) => σ i = j) =
      univ.filter fun σ : Perm (Fin n) => σ.symm j = i := by
    intro i; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro rfl <;> simp
  simp_rw [h]
  rw [Finset.sum_fiberwise univ (fun σ : Perm (Fin n) => σ.symm j) (wt A), div_self hT]

/-- `P i j > 0` exactly on `M(A)`. -/
lemma marg_pos_iff (hA : ∀ i j, 0 ≤ A i j) (hT : 0 < ∑ σ, wt A σ) {i j : Fin n} :
    0 < marg A i j ↔ InM A i j := by
  unfold marg
  rw [div_pos_iff_of_pos_right hT]
  constructor
  · intro h
    by_contra hcon
    have : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j), wt A σ ≤ 0 := by
      refine Finset.sum_nonpos fun σ hσ => ?_
      by_contra hw
      push Not at hw
      exact hcon ⟨σ, (Finset.mem_filter.1 hσ).2, (wt_pos_iff hA σ).1 hw⟩
    linarith
  · rintro ⟨σ, hσ, hk⟩
    exact lt_of_lt_of_le ((wt_pos_iff hA σ).2 hk)
      (Finset.single_le_sum (fun τ _ => wt_nonneg hA τ)
        (Finset.mem_filter.2 ⟨Finset.mem_univ σ, hσ⟩))

/-- If two entries of a nonnegative vector summing to `1` are both `1/2`, the rest are `0`. -/
lemma eq_zero_of_two_half {f : Fin n → ℝ} (hf : ∀ b, 0 ≤ f b) (hs : ∑ b, f b = 1)
    {j j' : Fin n} (hjj : j ≠ j') (h1 : f j = 1 / 2) (h2 : f j' = 1 / 2) {b : Fin n}
    (hb : b ≠ j ∧ b ≠ j') : f b = 0 := by
  by_contra hne
  have hpos : 0 < f b := lt_of_le_of_ne (hf b) (Ne.symm hne)
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, j', b} : Finset (Fin n)))
    (fun x _ _ => hf x)
  rw [Finset.sum_insert (by simp [hjj, Ne.symm hb.1]), Finset.sum_insert (by simp [Ne.symm hb.2]),
    Finset.sum_singleton] at this
  linarith

lemma sum_outside (i' : Fin n) {j j' : Fin n} (hjj : j ≠ j') :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' ≠ j ∧ σ i' ≠ j'), wt A σ =
      ∑ σ, wt A σ - ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' = j), wt A σ -
        ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' = j'), wt A σ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
    (fun σ : Perm (Fin n) => σ i' = j ∨ σ i' = j') (wt A)
  rw [Finset.filter_or, Finset.sum_union (Finset.disjoint_filter.2 fun σ _ h1 h2 =>
    hjj (h1.symm.trans h2))] at hsplit
  have hnot : (univ.filter fun σ : Perm (Fin n) => ¬(σ i' = j ∨ σ i' = j')) =
      univ.filter fun σ : Perm (Fin n) => σ i' ≠ j ∧ σ i' ≠ j' := by
    ext σ; simp [not_or]
  rw [hnot] at hsplit
  linarith

end Marginals

section TheoremB

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- **The block angle on a `C₄`-component of `P_δ`.** -/
theorem angle_of_C4 (hA : ∀ i j, 0 ≤ A i j) (hper : 0 < A.permanent) {δ : ℝ} (hδ : δ < 1 / 6)
    {i i' j j' : Fin n} (h : C4At (thr A δ) i i' j j') :
    (1 - 6 * δ) / (1 + 2 * δ) ≤
      min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j) := by
  obtain ⟨hii, hjj, h1, h2, h3, h4, -, -⟩ := h
  have hT : 0 < ∑ σ, wt A σ := by rw [sum_wt_eq_permanent]; exact hper
  have pos : ∀ {a b}, thr A δ a b → 0 < A a b := fun {a b} hab =>
    lt_of_le_of_ne (hA a b) (Ne.symm hab.1)
  have hU : 0 < A i j * A i' j' := mul_pos (pos h1) (pos h4)
  have hV : 0 < A i j' * A i' j := mul_pos (pos h2) (pos h3)
  have bnd : ∀ {a b}, thr A δ a b → 1 / 2 - δ ≤ marg A a b ∧ marg A a b ≤ 1 / 2 + δ :=
    fun {a b} hab => by
      have := abs_le.1 hab.2
      constructor <;> linarith [this.1, this.2]
  obtain ⟨b1l, b1u⟩ := bnd h1
  obtain ⟨b2l, b2u⟩ := bnd h2
  obtain ⟨b3l, -⟩ := bnd h3
  obtain ⟨b4l, -⟩ := bnd h4
  -- the masses, as plain real numbers
  have hrel := mass_swap A (j := j) (j' := j') hii
  have mbI := marginal_bound A hA (j := j) (j' := j') hii
  have mbII := marginal_bound A hA (j := j') (j' := j) hii
  have hout := sum_outside (A := A) i' hjj
  have hout' : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' ≠ j' ∧ σ i' ≠ j), wt A σ =
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' ≠ j ∧ σ i' ≠ j'), wt A σ := by
    congr 1; ext σ; simp [and_comm]
  have subI : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'), wt A σ ≤
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j), wt A σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun σ => by simp; tauto) (fun σ _ _ => wt_nonneg hA σ)
  have subII : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j' ∧ σ i' = j), wt A σ ≤
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j'), wt A σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun σ => by simp; tauto) (fun σ _ _ => wt_nonneg hA σ)
  have m1 := marg_mul hT.ne' i j
  have m2 := marg_mul hT.ne' i j'
  have m3 := marg_mul hT.ne' i' j
  have m4 := marg_mul hT.ne' i' j'
  generalize ∑ σ, wt A σ = T at *
  generalize ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'), wt A σ = SI at *
  generalize ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j' ∧ σ i' = j), wt A σ = SII at *
  have e1 : (1 / 2 - δ) * T ≤ marg A i j * T := mul_le_mul_of_nonneg_right b1l hT.le
  have e1' : marg A i j * T ≤ (1 / 2 + δ) * T := mul_le_mul_of_nonneg_right b1u hT.le
  have e2 : (1 / 2 - δ) * T ≤ marg A i j' * T := mul_le_mul_of_nonneg_right b2l hT.le
  have e2' : marg A i j' * T ≤ (1 / 2 + δ) * T := mul_le_mul_of_nonneg_right b2u hT.le
  have e3 : (1 / 2 - δ) * T ≤ marg A i' j * T := mul_le_mul_of_nonneg_right b3l hT.le
  have e4 : (1 / 2 - δ) * T ≤ marg A i' j' * T := mul_le_mul_of_nonneg_right b4l hT.le
  refine angle_bound (mI := SI / T) (mII := SII / T) hU hV hδ ?_ ?_ ?_ ?_ ?_
  · rw [le_div_iff₀ hT]; linarith
  · rw [div_le_iff₀ hT]; linarith
  · rw [le_div_iff₀ hT]; linarith
  · rw [div_le_iff₀ hT]; linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hrel]

/-- **Theorem B.** Near `√2ⁿ`, most rows lie in `C₄`-components of `P_δ`, and on each such
component the two matching weights are within the factor `(1 − 6δ) / (1 + 2δ)`. -/
theorem block_angle_stability (hNP : NarangPerkins45) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → δ < 1 / 6 →
      ∃ c : ℝ, 0 < c ∧ c < √2 ∧ ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
        (∀ i j, 0 ≤ A i j) → 0 < A.permanent → (√2 - c) ^ m < A.permanent / bethe A →
        (1 - α) * m ≤ (coveredCount (thr A δ) : ℝ) ∧
        ∀ i i' j j', C4At (thr A δ) i i' j j' →
          (1 - 6 * δ) / (1 + 2 * δ) ≤
            min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j) := by
  obtain ⟨δ₀, hδ₀, hNP'⟩ := hNP α hα0 hα1
  refine ⟨δ₀, hδ₀, fun δ hδ hδ₀' hδ6 => ?_⟩
  obtain ⟨c, hc0, hc1, hcov⟩ := hNP' δ hδ hδ₀'
  exact ⟨c, hc0, hc1, fun m A hA hper hlt =>
    ⟨hcov m A hA hper hlt, fun i i' j j' h => angle_of_C4 hA hper hδ6 h⟩⟩

end TheoremB

section TheoremA

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

lemma exists_gap (f : Fin n → Fin n → ℝ) (x : ℝ) :
    ∃ ε > 0, ∀ i j, f i j ≠ x → ε ≤ |f i j - x| := by
  classical
  by_cases he : ∃ e : Fin n × Fin n, f e.1 e.2 ≠ x
  · have hne : ((univ : Finset (Fin n × Fin n)).filter (fun e => f e.1 e.2 ≠ x)).Nonempty := by
      obtain ⟨e, he⟩ := he
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    obtain ⟨e, hes, hmin⟩ :=
      Finset.exists_min_image _ (fun e : Fin n × Fin n => |f e.1 e.2 - x|) hne
    have he' : f e.1 e.2 ≠ x := (Finset.mem_filter.1 hes).2
    exact ⟨|f e.1 e.2 - x|, abs_pos.2 (sub_ne_zero.2 he'), fun i j hij =>
      hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)⟩
  · push Not at he
    exact ⟨1, one_pos, fun i j hij => absurd (he (i, j)) hij⟩

lemma all_covered {G : Fin n → Fin n → Prop} (hn : 0 < n)
    (h : (1 - 1 / (2 * (n : ℝ))) * n ≤ (coveredCount G : ℝ)) : ∀ i, Covered G i := by
  classical
  intro i
  by_contra hi
  have hlt : (univ.filter (Covered G)).card < n := by
    calc (univ.filter (Covered G)).card < (univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, hi⟩)
      _ = n := by simp
  have hle : (coveredCount G : ℝ) + 1 ≤ n := by
    have := Nat.succ_le_of_lt hlt
    unfold coveredCount
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 - 1 / (2 * (n : ℝ))) * n = n - 1 / 2 := by field_simp
  linarith

lemma one_le_of_forall_angle {x δ : ℝ} (hδ : 0 < δ)
    (h : ∀ δ', 0 < δ' → δ' ≤ δ → (1 - 6 * δ') / (1 + 2 * δ') ≤ x) : 1 ≤ x := by
  by_contra hx
  push Not at hx
  have hd0 : 0 < min δ ((1 - x) / 16) := lt_min hδ (by linarith)
  have hle := h _ hd0 (min_le_left _ _)
  have hd1 : min δ ((1 - x) / 16) ≤ (1 - x) / 16 := min_le_right _ _
  rw [div_le_iff₀ (by linarith)] at hle
  nlinarith [mul_lt_mul_of_pos_left hx hd0]

/-- **Theorem A ("only if").** If `per A = √2ⁿ · bethe A` and `per A > 0`, then `n` is even and
every row `i` lies in a 2×2 block `{i, i'} × {j, j'}`: all four entries lie in `M(A)`, no other
entry of `M(A)` lies in these rows or columns, and `A i j · A i' j' = A i j' · A i' j`. -/
theorem perm_eq_two_pow_mul_bethe_only_if (hNP : NarangPerkins45) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hper : 0 < A.permanent) (heq : A.permanent = √2 ^ n * bethe A) :
    Even n ∧ ∀ i, ∃ i' j j', i ≠ i' ∧ j ≠ j' ∧
      InM A i j ∧ InM A i j' ∧ InM A i' j ∧ InM A i' j' ∧
      (∀ a b, InM A a b → ((a = i ∨ a = i') ↔ (b = j ∨ b = j'))) ∧
      A i j * A i' j' = A i j' * A i' j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨0, rfl⟩, fun i => i.elim0⟩
  have hT : 0 < ∑ σ, wt A σ := by rw [sum_wt_eq_permanent]; exact hper
  obtain ⟨ε, hε, hgap⟩ := exists_gap (marg A) (1 / 2)
  have hα0 : (0 : ℝ) < 1 / (2 * n) := by positivity
  have hα1 : 1 / (2 * (n : ℝ)) < 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨δ₀, hδ₀, hNP'⟩ := hNP _ hα0 hα1
  have hδ : 0 < min δ₀ (ε / 2) := lt_min hδ₀ (by linarith)
  obtain ⟨c, hc0, hc1, hcov⟩ := hNP' _ hδ (min_le_left _ _)
  have hs2 : 0 < √2 ^ n := pow_pos (Real.sqrt_pos.2 (by norm_num)) n
  have hbethe : 0 < bethe A := by
    by_contra hb
    push Not at hb
    have : A.permanent ≤ 0 := by rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hs2.le hb
    linarith
  have hratio : A.permanent / bethe A = √2 ^ n := by
    rw [heq, mul_div_assoc, div_self hbethe.ne', mul_one]
  have hlt : (√2 - c) ^ n < A.permanent / bethe A := by
    rw [hratio]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) hn.ne'
  have hall := all_covered hn (hcov n A hA hper hlt)
  set δ := min δ₀ (ε / 2) with hδdef
  have hδε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- at or below `δ`, the threshold graph is the graph of entries with marginal exactly `1/2`
  have hthr : ∀ δ', 0 < δ' → δ' ≤ δ →
      thr A δ' = fun a b => A a b ≠ 0 ∧ marg A a b = 1 / 2 := by
    intro δ' hδ' hδ'δ
    funext a b
    apply propext
    constructor
    · rintro ⟨hA0, hab⟩
      refine ⟨hA0, ?_⟩
      by_contra hne
      have := hgap a b hne
      linarith
    · rintro ⟨hA0, hab⟩
      exact ⟨hA0, by rw [hab, sub_self, abs_zero]; exact hδ'.le⟩
  have hnn := marg_nonneg hA
  have hrow := marg_row_sum hT.ne'
  have hcol := marg_col_sum hT.ne'
  have inM_of : ∀ {a b}, thr A δ a b → InM A a b := fun {a b} hab => by
    rw [hthr δ hδ le_rfl] at hab
    exact (marg_pos_iff hA hT).1 (by rw [hab.2]; norm_num)
  have closure : ∀ i i' j j', C4At (thr A δ) i i' j j' →
      ∀ a b, InM A a b → ((a = i ∨ a = i') ↔ (b = j ∨ b = j')) := by
    intro i i' j j' hC a b hab
    rw [hthr δ hδ le_rfl] at hC
    obtain ⟨hii, hjj, ⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, -, -⟩ := hC
    have hpos := (marg_pos_iff hA hT).2 hab
    constructor
    · rintro (rfl | rfl)
      · by_contra hb
        push Not at hb
        have := eq_zero_of_two_half (hnn _) (hrow _) hjj h1 h2 hb
        linarith
      · by_contra hb
        push Not at hb
        have := eq_zero_of_two_half (hnn _) (hrow _) hjj h3 h4 hb
        linarith
    · rintro (rfl | rfl)
      · by_contra ha
        push Not at ha
        have := eq_zero_of_two_half (f := fun r => marg A r b) (fun r => hnn r b) (hcol b) hii
          h1 h3 ha
        linarith
      · by_contra ha
        push Not at ha
        have := eq_zero_of_two_half (f := fun r => marg A r b) (fun r => hnn r b) (hcol b) hii
          h2 h4 ha
        linarith
  have hdet : ∀ i i' j j', C4At (thr A δ) i i' j j' → A i j * A i' j' = A i j' * A i' j := by
    intro i i' j j' hC
    have hU : 0 < A i j * A i' j' :=
      mul_pos (lt_of_le_of_ne (hA _ _) (Ne.symm hC.2.2.1.1))
        (lt_of_le_of_ne (hA _ _) (Ne.symm hC.2.2.2.2.2.1.1))
    have hV : 0 < A i j' * A i' j :=
      mul_pos (lt_of_le_of_ne (hA _ _) (Ne.symm hC.2.2.2.1.1))
        (lt_of_le_of_ne (hA _ _) (Ne.symm hC.2.2.2.2.1.1))
    have hδ1 : 0 < min δ (1 / 12) := lt_min hδ (by norm_num)
    have h1 := one_le_of_forall_angle hδ1 fun δ' hδ' hδ'δ => by
      have hle : δ' ≤ δ := le_trans hδ'δ (min_le_left _ _)
      have h6 : δ' < 1 / 6 := lt_of_le_of_lt (le_trans hδ'δ (min_le_right _ _)) (by norm_num)
      have hC' : C4At (thr A δ') i i' j j' := by
        rw [hthr δ' hδ' hle]
        rw [hthr δ hδ le_rfl] at hC
        exact hC
      exact angle_of_C4 hA hper h6 hC'
    have hmax : 0 < max (A i j * A i' j') (A i j' * A i' j) := lt_max_of_lt_left hU
    rw [le_div_iff₀ hmax, one_mul] at h1
    have a1 := min_le_left (A i j * A i' j') (A i j' * A i' j)
    have a2 := min_le_right (A i j * A i' j') (A i j' * A i' j)
    have a3 := le_max_left (A i j * A i' j') (A i j' * A i' j)
    have a4 := le_max_right (A i j * A i' j') (A i j' * A i' j)
    linarith
  -- the partner row is an involution with no fixed point, so `n` is even
  choose p q r hC using hall
  have hinv : Function.Involutive p := by
    intro i
    have hCi := hC i
    have hb : InM A (p i) (q i) := inM_of hCi.2.2.2.2.1
    have hb' : q i = q (p i) ∨ q i = r (p i) :=
      (closure _ _ _ _ (hC (p i)) (p i) (q i) hb).1 (Or.inl rfl)
    rcases (closure _ _ _ _ (hC (p i)) i (q i) (inM_of hCi.2.2.1)).2 hb' with h | h
    · exact absurd h hCi.1
    · exact h.symm
  have hEven : Even n := by
    let ρ : Perm (Fin n) := Function.Involutive.toPerm p hinv
    have hsq : ρ ^ 2 = 1 := by
      ext i
      simp [ρ, sq, hinv i]
    have hsupp : ρ.support = univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      exact fun h => (hC i).1 h.symm
    have := Equiv.Perm.two_dvd_card_support hsq
    rw [hsupp, Finset.card_univ, Fintype.card_fin] at this
    exact even_iff_two_dvd.2 this
  refine ⟨hEven, fun i => ⟨p i, q i, r i, (hC i).1, (hC i).2.1, inM_of (hC i).2.2.1,
    inM_of (hC i).2.2.2.1, inM_of (hC i).2.2.2.2.1, inM_of (hC i).2.2.2.2.2.1,
    closure _ _ _ _ (hC i), hdet _ _ _ _ (hC i)⟩⟩

end TheoremA

end ObeliskV6.Analysis.Bethe
