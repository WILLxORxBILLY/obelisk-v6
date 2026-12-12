import Mathlib
import ObeliskV6.Analysis.Memory.HadamardSix

/-!
# Cross-polytope hull equivalence and automatic primal-dual inner products

Mathlib, over `ℝ`. Connects `HadamardRounding` (`HoldsAt`, `HullBetween`) and `HadamardSix`
(`contrast = 3 − 4√3/3`, `V`, `weight`, `holdsAt`).

1. **Cross-polytope hull equivalence (`holdsAt_iff_hullBetween`).**
   For `n ≥ 1` and `l > 0`, `HoldsAt l V` (every state lies in `[−1, 1]ⁿ` and every signed axis
   endpoint `±l eᵢ` is a mixture of `V`) is equivalent to the set inclusions
   `l B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ` (`HullBetween l V`), completing `HadamardRounding.holdsAt_of_hull`.
2. **Automatic primal-dual cross inner products (`primal_dual_cross_dot`, `primal_dual_diag_dot`).**
   For `n + 1` states in `ℝⁿ` with positive origin weights `p_j > 0` (`∑_j p_j = 1`), centered
   primal and dual vectors `∑_j p_j v_j = ∑_j p_j q_j = 0`, and second moment
   `∑_j p_j v_{ji} q_{jk} = c δ_{ik}` (`c ≠ 0`), augmenting `v_j` and `q_j` by the normalisation
   coordinate yields inverse `(n + 1) × (n + 1)` matrices; `Matrix.mul_eq_one_comm` gives
   `∑_i q_{ji} v_{ki} = −c` for all `j ≠ k` and `p_j (∑_i q_{ji} v_{ji}) = c (1 − p_j)` on the
   diagonal.
3. **Six-state consequences (`hadamardSix_hullBetween`, `hadamardSix_cross_dot`,
   `hadamardSix_diag_dot`).**
   Specialised to `HadamardSix.V` at `c₀ = 3 − 4√3/3`, this establishes
   `c₀ B₁⁵ ⊆ conv(V) ⊆ B_∞⁵` and `∑_i V_{ji} V_{ki} = −c₀` for all `j ≠ k`.
-/

namespace ObeliskV6.Analysis.Memory.HadamardPrimalDual

open Finset Matrix
open ObeliskV6.Analysis.Memory.HadamardRounding

noncomputable section

/-! ## 1. Equivalence between `HoldsAt` and `HullBetween` (`l B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ`) -/

/-- For `n ≥ 1` and `l > 0`, preparing the `2n` cross-polytope vertices `±l eᵢ` inside `[−1, 1]ⁿ`
is equivalent to the two set inclusions `l B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ`. -/
theorem holdsAt_iff_hullBetween {n k : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    (V : Fin k → Fin n → ℝ) :
    HoldsAt l V ↔ HullBetween l V := by
  refine ⟨fun hh => ⟨fun x hx => ?_, ?_⟩, holdsAt_of_hull hl.le⟩
  · have hend_mem : ∀ (i : Fin n) (s : ℝ), (s = 1 ∨ s = -1) →
        (fun m => if m = i then s * l else 0) ∈ convexHull ℝ (Set.range V) := by
      intro i s hs
      obtain ⟨w, hw0, hw1, hwm⟩ := hh.2 i s hs
      refine (mem_hull_iff V _).mpr ⟨w, hw0, hw1, ?_⟩
      funext m; simpa [Finset.sum_apply, smul_eq_mul] using hwm m
    let i0 : Fin n := ⟨0, hn⟩
    have h0_mem : (0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range V) := by
      have hp := hend_mem i0 1 (Or.inl rfl)
      have hm := hend_mem i0 (-1) (Or.inr rfl)
      have hmid := (convex_convexHull ℝ (Set.range V)) hp hm
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have hzero : (1 / 2 : ℝ) • (fun m : Fin n => if m = i0 then (1 : ℝ) * l else 0) +
          (1 / 2 : ℝ) • (fun m : Fin n => if m = i0 then (-1 : ℝ) * l else 0) = 0 := by
        funext m; simp; split_ifs <;> ring
      rwa [hzero] at hmid
    let sgn : Fin n → ℝ := fun i => if 0 ≤ x i then 1 else -1
    have hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => by dsimp [sgn]; split_ifs <;> simp
    have hsgn_mul : ∀ i, |x i| * sgn i = x i := fun i => by
      dsimp [sgn]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    let w_end : Fin n → ℝ := fun i => |x i| / l
    let w0 : ℝ := 1 - ∑ i, w_end i
    have hw_end0 : ∀ i, 0 ≤ w_end i := fun i => div_nonneg (abs_nonneg _) hl.le
    have hw0_0 : 0 ≤ w0 := by
      dsimp [w0, w_end]; rw [← Finset.sum_div]; linarith [(div_le_one hl).mpr hx]
    let pts : Option (Fin n) → Fin n → ℝ
      | none => 0
      | some i => fun m => if m = i then sgn i * l else 0
    let wts : Option (Fin n) → ℝ
      | none => w0
      | some i => w_end i
    have hpts_mem : ∀ o, pts o ∈ convexHull ℝ (Set.range V) := by
      rintro (_ | i)
      · exact h0_mem
      · exact hend_mem i (sgn i) (hsgn i)
    have hwts0 : ∀ o, 0 ≤ wts o := by
      rintro (_ | i)
      · exact hw0_0
      · exact hw_end0 i
    have hwts1 : ∑ o : Option (Fin n), wts o = 1 := by
      simp [Fintype.sum_option, wts, w0]
    have hsum : ∑ o : Option (Fin n), wts o • pts o = x := by
      funext m
      simp only [Fintype.sum_option, wts, pts, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
      rw [Finset.sum_eq_single m (fun i _ him => by simp [him.symm]) (by simp)]
      simp only [↓reduceIte, w_end]
      have : |x m| / l * (sgn m * l) = |x m| * sgn m := by field_simp
      rw [this, hsgn_mul m]
    rw [← hsum]
    exact Convex.sum_mem (convex_convexHull ℝ _) (fun o _ => hwts0 o) hwts1 fun o _ => hpts_mem o
  · apply convexHull_min
    · rintro _ ⟨j, rfl⟩ i
      exact hh.1 j i
    · intro x hx y hy a b ha hb hab i
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
            (mul_le_mul_of_nonneg_left (hy i) hb)
        _ = 1 := by linarith

/-! ## 2. Automatic primal-dual cross inner products for `n + 1` states in `ℝⁿ` -/

/-- Primal-dual moment data for `n + 1` states on `n` response coordinates at contrast `c`. -/
structure PrimalDualMoments (n : ℕ) (c : ℝ) (p : Fin (n + 1) → ℝ)
    (v q : Fin (n + 1) → Fin n → ℝ) : Prop where
  p_pos : ∀ j, 0 < p j
  p_sum : ∑ j, p j = 1
  v_zero : ∀ i, ∑ j, p j * v j i = 0
  q_zero : ∀ i, ∑ j, p j * q j i = 0
  moment : ∀ i k, ∑ j, p j * v j i * q j k = if i = k then c else 0

private def augPrimal {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r j => Fin.cases (1 : ℝ) (fun i => v j i) r

private def augDual {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ) (q : Fin (n + 1) → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j s => Fin.cases (p j) (fun k => (p j / c) * q j k) s

private theorem augDual_mul_augPrimal {n : ℕ} {c : ℝ} (hc : c ≠ 0) {p : Fin (n + 1) → ℝ}
    {v q : Fin (n + 1) → Fin n → ℝ} (h : PrimalDualMoments n c p v q) :
    augDual c p q * augPrimal v = 1 := by
  have hright : augPrimal v * augDual c p q = 1 := by
    ext r s
    simp only [augPrimal, augDual, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun k => ?_) s
    · simp [h.p_sum]
    · simp only [Fin.cases_zero, Fin.cases_succ, one_mul, (Fin.succ_ne_zero k).symm, ↓reduceIte]
      have : ∑ x, p x / c * q x k = (∑ x, p x * q x k) / c := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, h.q_zero k, zero_div]
    · simp only [Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero i, ↓reduceIte]
      have : ∑ x, v x i * p x = ∑ x, p x * v x i :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [this, h.v_zero i]
    · simp only [Fin.cases_succ, Fin.succ_inj]
      have : ∑ x, v x i * (p x / c * q x k) = (∑ x, p x * v x i * q x k) / c := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, h.moment i k]
      split_ifs <;> simp [hc]
  have hu : IsUnit (augPrimal v).det := by
    have hdet : (augPrimal v).det * (augDual c p q).det = 1 := by
      rw [← Matrix.det_mul, hright, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun hz => by rw [hz, zero_mul] at hdet; norm_num at hdet
  calc augDual c p q * augPrimal v
      = (augPrimal v)⁻¹ * (augPrimal v * augDual c p q) * augPrimal v := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = 1 := by rw [hright, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]

/-- **Automatic constant cross inner products (`q_j · v_k = −c` for `j ≠ k`).** -/
theorem primal_dual_cross_dot {n : ℕ} {c : ℝ} (hc : c ≠ 0) {p : Fin (n + 1) → ℝ}
    {v q : Fin (n + 1) → Fin n → ℝ} (h : PrimalDualMoments n c p v q)
    {j k : Fin (n + 1)} (hjk : j ≠ k) :
    ∑ i, q j i * v k i = -c := by
  have hinv := congrFun (congrFun (augDual_mul_augPrimal hc h) j) k
  simp only [augDual, augPrimal, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hjk,
    ↓reduceIte, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_one] at hinv
  have hsum : ∑ i : Fin n, p j / c * q j i * v k i = (p j / c) * ∑ i, q j i * v k i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hinv
  have hp : p j ≠ 0 := (h.p_pos j).ne'
  have hmul : p j * (c + ∑ i, q j i * v k i) = 0 := by
    have : c * (p j + p j / c * ∑ i, q j i * v k i) = 0 := by rw [hinv, mul_zero]
    have heq : c * (p j + p j / c * ∑ i, q j i * v k i) = p j * (c + ∑ i, q j i * v k i) := by
      field_simp
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hp
  · linarith

/-- **Diagonal primal-dual inner product (`p_j (q_j · v_j) = c (1 − p_j)`).** -/
theorem primal_dual_diag_dot {n : ℕ} {c : ℝ} (hc : c ≠ 0) {p : Fin (n + 1) → ℝ}
    {v q : Fin (n + 1) → Fin n → ℝ} (h : PrimalDualMoments n c p v q) (j : Fin (n + 1)) :
    p j * ∑ i, q j i * v j i = c * (1 - p j) := by
  have hinv := congrFun (congrFun (augDual_mul_augPrimal hc h) j) j
  simp only [augDual, augPrimal, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_one] at hinv
  have hsum : ∑ i : Fin n, p j / c * q j i * v j i = (p j / c) * ∑ i, q j i * v j i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hinv
  have : c * (p j + p j / c * ∑ i, q j i * v j i) = c * 1 := congrArg (c * ·) hinv
  have heq : c * (p j + p j / c * ∑ i, q j i * v j i) = c * p j + p j * ∑ i, q j i * v j i := by
    field_simp
  linarith

/-! ## 3. Consequences for the six-state witness `HadamardSix.V` at `c₀ = 3 − 4√3/3` -/

/-- Set-inclusion attainment `c₀ B₁⁵ ⊆ conv(V) ⊆ B_∞⁵` for `HadamardSix.V`. -/
theorem hadamardSix_hullBetween : HullBetween HadamardSix.contrast HadamardSix.V :=
  (holdsAt_iff_hullBetween (by decide) HadamardSix.contrast_pos HadamardSix.V).mp
    HadamardSix.holdsAt

/-- Self-dual primal-dual moments (`q = V`) for `HadamardSix.V`. -/
theorem hadamardSix_primalDual :
    PrimalDualMoments 5 HadamardSix.contrast HadamardSix.weight HadamardSix.V HadamardSix.V := by
  refine ⟨HadamardSix.weight_pos, HadamardSix.weight_sum, HadamardSix.mean_zero,
    HadamardSix.mean_zero, fun i k => ?_⟩
  rw [HadamardSix.covariance i k]
  by_cases hik : i = k
  · subst hik; simp
  · have hki : k ≠ i := Ne.symm hik
    simp [hik, hki]

/-- Every pair of distinct rows of `HadamardSix.V` has inner product `−(3 − 4√3/3)`. -/
theorem hadamardSix_cross_dot {j k : Fin 6} (hjk : j ≠ k) :
    ∑ i, HadamardSix.V j i * HadamardSix.V k i = -HadamardSix.contrast :=
  primal_dual_cross_dot HadamardSix.contrast_pos.ne' hadamardSix_primalDual hjk

/-- Weighted Euclidean squared norm of each row of `HadamardSix.V`. -/
theorem hadamardSix_diag_dot (j : Fin 6) :
    HadamardSix.weight j * ∑ i, HadamardSix.V j i ^ 2 =
      HadamardSix.contrast * (1 - HadamardSix.weight j) := by
  simpa only [sq] using
    primal_dual_diag_dot HadamardSix.contrast_pos.ne' hadamardSix_primalDual j

end

end ObeliskV6.Analysis.Memory.HadamardPrimalDual
