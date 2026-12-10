import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm

/-!
# Analysis — the Bethe permanent of 2×2 blocks, and the block angle

Mathlib layer. Sources: Anari–Rezaei, "A tight analysis of Bethe approximation for permanent",
arXiv:1811.02933, Def. 2 (the Bethe objective); Narang–Perkins, "Structural Corrections to the
Bethe Approximation of the Permanent", arXiv:2608.31061 (nearly isolated 2×2 blocks, "4-cycle
obstructions").

Bethe objective: `β(A, X) = Σ_e X_e log(A_e / X_e) + (1 − X_e) log(1 − X_e)`, over doubly stochastic
`X`; the Bethe permanent is the largest `exp β`.

Proved here:
* `beta_eq`, `bethe_two` (T1): for a positive 2×2 matrix the entropy terms cancel, and the Bethe
  permanent is `max(ad, bc)`, the larger matching weight.
* `ratio_le_two`, `ratio_eq_two_iff` (T2): `(U + V) / max(U, V) ≤ 2`, with equality exactly when
  `U = V`. So `per / bethe = 2` on a 2×2 block exactly when `ad = bc` (det = 0).
* `sym_block_gap` (T3): for `D·I + r(cos θ σ_z + sin θ σ_x)` the matching weights differ by
  `D² − r²`; they agree exactly on the cone `r = ±D`. This cone lies in the plane of the matrix's own
  entries; the theorem joining it to the boundary of `Obelisk` is still to be built.
* `wt_swap`, `mass_swap`: swapping the images of rows `i, i'` carries pairing I of a 2×2 block onto
  pairing II, so the two pairing masses satisfy `m_II · U = m_I · V` exactly (`U, V` the matching
  weights of the block).
* `marginal_bound`: the mass of `{σ i = j}` exceeds the pairing-I mass by at most the mass of
  `{σ i' ∉ {j, j'}}`.
* `angle_bound` (Lemma B, arithmetic): if both pairing masses lie in `[1/2 − 3ρ, 1/2 + ρ]`, `ρ < 1/6`,
  then `min(U,V) / max(U,V) ≥ (1 − 6ρ)/(1 + 2ρ)`.
* `cycle_beta` (Lemma C, core): on a cycle, a doubly stochastic matrix that is `x` on one perfect
  matching and `1 − x` on the other has Bethe objective `x Σ log a + (1 − x) Σ log b`.

The `n × n` Bethe permanent, the support lemma, block sums, Theorem A ("if") and the cycle are in
`BetheN`, `BetheBlock` and `BetheCycle`. Theorem A ("only if") and Theorem B are in `BetheCited`,
with Narang–Perkins Lemma 4.5 as a named hypothesis.
-/

open Equiv Finset Real

namespace ObeliskV6.Analysis.Bethe
/-- One entry's contribution to the Bethe objective. -/
noncomputable def term (a x : ℝ) : ℝ := x * log (a / x) + (1 - x) * log (1 - x)

/-- Bethe objective of a 2×2 matrix `A` at `X`. -/
noncomputable def beta (A X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, term (A i j) (X i j)

/-- Doubly stochastic 2×2 matrices. -/
def DS2 (X : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)

lemma mul_log_div (a x : ℝ) (ha : a ≠ 0) : x * log (a / x) = x * log a - x * log x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [log_div ha hx]; ring

lemma ds2_form {X : Matrix (Fin 2) (Fin 2) ℝ} (h : DS2 X) :
    X 0 1 = 1 - X 0 0 ∧ X 1 0 = 1 - X 0 0 ∧ X 1 1 = X 0 0 := by
  obtain ⟨-, hr, hc⟩ := h
  have r0 := hr 0; have r1 := hr 1; have c0 := hc 0
  simp only [Fin.sum_univ_two] at r0 r1 c0
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **T1, core identity.** On a 2×2 doubly stochastic `X` the entropy terms cancel and the
objective is linear in `x = X 0 0`. -/
theorem beta_eq (A X : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 < A i j) (hX : DS2 X) :
    beta A X = X 0 0 * log (A 0 0 * A 1 1) + (1 - X 0 0) * log (A 0 1 * A 1 0) := by
  obtain ⟨h01, h10, h11⟩ := ds2_form hX
  set x := X 0 0 with hx
  have e : (1 : ℝ) - (1 - x) = x := by ring
  simp only [beta, term, Fin.sum_univ_two, h01, h10, h11, e]
  rw [mul_log_div _ _ (hA 0 0).ne', mul_log_div _ _ (hA 0 1).ne', mul_log_div _ _ (hA 1 0).ne',
    mul_log_div _ _ (hA 1 1).ne', log_mul (hA 0 0).ne' (hA 1 1).ne',
    log_mul (hA 0 1).ne' (hA 1 0).ne']
  ring

/-- The two permutation matrices are doubly stochastic. -/
lemma ds2_one : DS2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [Matrix.one_apply]
  · fin_cases j <;> simp [Matrix.one_apply]

/-- The anti-diagonal permutation matrix. -/
def swapM : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

lemma ds2_swap : DS2 swapM := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swapM]
  · fin_cases i <;> simp [swapM, Fin.sum_univ_two]
  · fin_cases j <;> simp [swapM, Fin.sum_univ_two]

/-- **T1.** The Bethe permanent of a positive 2×2 matrix is `max(ad, bc)`. -/
theorem bethe_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i j, 0 < A i j) :
    IsGreatest {y | ∃ X, DS2 X ∧ y = exp (beta A X)} (max (A 0 0 * A 1 1) (A 0 1 * A 1 0)) := by
  have hU : 0 < A 0 0 * A 1 1 := mul_pos (hA 0 0) (hA 1 1)
  have hV : 0 < A 0 1 * A 1 0 := mul_pos (hA 0 1) (hA 1 0)
  constructor
  · rcases le_total (A 0 1 * A 1 0) (A 0 0 * A 1 1) with h | h
    · refine ⟨1, ds2_one, ?_⟩
      rw [beta_eq A 1 hA ds2_one, max_eq_left h]
      simp [exp_log hU]
    · refine ⟨swapM, ds2_swap, ?_⟩
      rw [beta_eq A swapM hA ds2_swap, max_eq_right h]
      simp [swapM, exp_log hV]
  · rintro y ⟨X, hX, rfl⟩
    have hx0 : 0 ≤ X 0 0 := hX.1 0 0
    have hx1 : 0 ≤ 1 - X 0 0 := by rw [← (ds2_form hX).1]; exact hX.1 0 1
    have hM : 0 < max (A 0 0 * A 1 1) (A 0 1 * A 1 0) := lt_max_of_lt_left hU
    rw [beta_eq A X hA hX, ← exp_log hM]
    apply exp_le_exp.mpr
    have h1 : log (A 0 0 * A 1 1) ≤ log (max (A 0 0 * A 1 1) (A 0 1 * A 1 0)) :=
      log_le_log hU (le_max_left _ _)
    have h2 : log (A 0 1 * A 1 0) ≤ log (max (A 0 0 * A 1 1) (A 0 1 * A 1 0)) :=
      log_le_log hV (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hx0, mul_le_mul_of_nonneg_left h2 hx1]

/-- **T2.** `(U + V) / max(U, V) ≤ 2` for positive matching weights. -/
theorem ratio_le_two (U V : ℝ) (hU : 0 < U) (_hV : 0 < V) : (U + V) / max U V ≤ 2 := by
  have hM : 0 < max U V := lt_max_of_lt_left hU
  rw [div_le_iff₀ hM]
  linarith [le_max_left U V, le_max_right U V]

/-- **T2, equality case.** The ratio is 2 exactly when the two matching weights are equal. -/
theorem ratio_eq_two_iff (U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    (U + V) / max U V = 2 ↔ U = V := by
  have hM : 0 < max U V := lt_max_of_lt_left hU
  rw [div_eq_iff hM.ne']
  constructor
  · intro h
    rcases le_total U V with hl | hl
    · rw [max_eq_right hl] at h; linarith
    · rw [max_eq_left hl] at h; linarith
  · rintro rfl; rw [max_self]; ring

/-- **T3.** For the symmetric block `D·I + r(cos θ σ_z + sin θ σ_x)` the two matching weights
differ by `D² - r²`: they are equal exactly on the cone `r = ±D`. -/
theorem sym_block_gap (D r θ : ℝ) :
    (D + r * cos θ) * (D - r * cos θ) - (r * sin θ) * (r * sin θ) = D ^ 2 - r ^ 2 := by
  have := sin_sq_add_cos_sq θ
  nlinarith [this]

variable {n : ℕ}

/-- Weight of a permutation. -/
noncomputable def wt (A : Matrix (Fin n) (Fin n) ℝ) (σ : Perm (Fin n)) : ℝ := ∏ r, A r (σ r)

lemma prod_split (f : Fin n → ℝ) {i i' : Fin n} (h : i ≠ i') :
    ∏ r, f r = f i * (f i' * ∏ r ∈ (univ.erase i).erase i', f r) := by
  rw [Finset.mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨h.symm, mem_univ i'⟩),
    Finset.mul_prod_erase univ f (mem_univ i)]

/-- Swapping the images of rows `i` and `i'` trades the pairing weight `U` for `V`. -/
theorem wt_swap (A : Matrix (Fin n) (Fin n) ℝ) {i i' j j' : Fin n} (h : i ≠ i')
    (σ : Perm (Fin n)) (hi : σ i = j) (hi' : σ i' = j') :
    wt A (σ * swap i i') * (A i j * A i' j') = wt A σ * (A i j' * A i' j) := by
  unfold wt
  rw [prod_split (fun r => A r ((σ * swap i i') r)) h, prod_split (fun r => A r (σ r)) h]
  have hrest : ∏ r ∈ (univ.erase i).erase i', A r ((σ * swap i i') r)
      = ∏ r ∈ (univ.erase i).erase i', A r (σ r) := by
    apply Finset.prod_congr rfl
    intro r hr
    have hr' : r ≠ i' := (mem_erase.mp hr).1
    have hr'' : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hr'' hr']
  rw [hrest]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hi, hi']
  ring

/-- **Exact identity behind Lemma B:** `m_II · U = m_I · V`. -/
theorem mass_swap (A : Matrix (Fin n) (Fin n) ℝ) {i i' j j' : Fin n} (h : i ≠ i') :
    (∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j' ∧ σ i' = j), wt A σ)
        * (A i j * A i' j')
      = (∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'), wt A σ)
        * (A i j' * A i' j) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  symm
  refine Finset.sum_nbij' (fun σ => σ * swap i i') (fun σ => σ * swap i i') ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [Perm.mul_apply, hσ.1, hσ.2]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [Perm.mul_apply, hσ.1, hσ.2]
  · intro σ _; simp [mul_assoc, swap_mul_self]
  · intro σ _; simp [mul_assoc, swap_mul_self]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact (wt_swap A h σ hσ.1 hσ.2).symm

/-- **Marginal bound in Lemma B** (unnormalised): the mass of `{σ i = j}` exceeds the
pairing-I mass by at most the mass of `{σ i' ∉ {j, j'}}`. -/
theorem marginal_bound (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ a b, 0 ≤ A a b)
    {i i' j j' : Fin n} (h : i ≠ i') :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j), wt A σ
      ≤ ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'), wt A σ
        + ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ i' ≠ j ∧ σ i' ≠ j'), wt A σ := by
  have hw : ∀ σ, 0 ≤ wt A σ := fun σ => Finset.prod_nonneg (fun r _ => hA r (σ r))
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun σ : Perm (Fin n) => σ i = j))
    (fun σ => σ i' = j'), Finset.filter_filter]
  gcongr with σ hσ
  · intro σ _ _; exact hw σ
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    refine ⟨?_, hσ.2⟩
    intro hj
    exact h (σ.injective (hj.trans hσ.1.symm)).symm

/-- **Lemma B, arithmetic.** If both pairing masses lie in `[1/2 - 3ρ, 1/2 + ρ]` with `ρ < 1/6`
and `m_II · U = m_I · V`, then `min(U,V) / max(U,V) ≥ (1 - 6ρ) / (1 + 2ρ)`. -/
theorem angle_bound {U V mI mII ρ : ℝ} (hU : 0 < U) (hV : 0 < V) (hρ : ρ < 1 / 6)
    (hI : 1 / 2 - 3 * ρ ≤ mI) (hI' : mI ≤ 1 / 2 + ρ) (hII : 1 / 2 - 3 * ρ ≤ mII)
    (hII' : mII ≤ 1 / 2 + ρ) (hrel : mII * U = mI * V) :
    (1 - 6 * ρ) / (1 + 2 * ρ) ≤ min U V / max U V := by
  have hpos : 0 < 1 - 6 * ρ := by linarith
  have hpos2 : 0 < 1 + 2 * ρ := by linarith
  have hmI : 0 < mI := by linarith
  have hmII : 0 < mII := by linarith
  -- (1-6ρ) m ≤ (1+2ρ) m' for m, m' in the window
  have key1 : (1 - 6 * ρ) * mII ≤ (1 + 2 * ρ) * mI := by nlinarith
  have key2 : (1 - 6 * ρ) * mI ≤ (1 + 2 * ρ) * mII := by nlinarith
  rw [div_le_div_iff₀ hpos2 (lt_max_of_lt_left hU)]
  rcases le_total U V with hl | hl
  · rw [min_eq_left hl, max_eq_right hl]
    -- (1-6ρ) V mII ≤ (1+2ρ) mI V = (1+2ρ) mII U
    have : (1 - 6 * ρ) * V * mII ≤ (1 + 2 * ρ) * U * mII := by
      have := mul_le_mul_of_nonneg_left key1 hV.le
      nlinarith [hrel]
    nlinarith [this, hmII]
  · rw [min_eq_right hl, max_eq_left hl]
    have : (1 - 6 * ρ) * U * mI ≤ (1 + 2 * ρ) * V * mI := by
      have := mul_le_mul_of_nonneg_left key2 hU.le
      nlinarith [hrel]
    nlinarith [this, hmI]

/-- **Lemma C, core identity.** On a cycle with `k` rows, a doubly stochastic matrix takes the
value `x` on one perfect matching (weights `a`) and `1 - x` on the other (weights `b`). The
entropy terms cancel and the Bethe objective is linear in `x`. -/
theorem cycle_beta (k : ℕ) (a b : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (x : ℝ) :
    ∑ i, (term (a i) x + term (b i) (1 - x)) = x * ∑ i, log (a i) + (1 - x) * ∑ i, log (b i) := by
  have e : (1 : ℝ) - (1 - x) = x := by ring
  have hterm : ∀ i, term (a i) x + term (b i) (1 - x) = x * log (a i) + (1 - x) * log (b i) := by
    intro i
    simp only [term, e]
    rw [mul_log_div _ _ (ha i).ne', mul_log_div _ _ (hb i).ne']
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]

end ObeliskV6.Analysis.Bethe
