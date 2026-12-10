import Mathlib
import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Analysis.Information.BoundaryEntropy
import ObeliskV6.Analysis.Information.BlochBall

/-!
# One bit as a barrier between leaving the probe and harmonic conjugation; the same bit as the
# fold's; the quantum path that never meets it

Mathlib. On `Bridges.Information.OneBit` (the selection theorem over ℚ).

Proved:
* `barrier`: **every continuous path of response laws from `δ₁` (leave the probe) to `δ₋₁`
  (harmonic conjugation) meets a law with collision probability `≤ ½`**, i.e. collision entropy
  `≥ 1` bit. Laws on a fixed finite set of nonzero atoms, weights continuous in the path parameter.
  The mass on positive multipliers runs continuously from `1` to `0`, so it passes `½`; there every
  atom carries `≤ ½`, and the collision probability is `≤ ½`. `straight_path`: the path
  `(1 − t)δ₁ + tδ₋₁` has collision `(1 − t)² + t² ≥ ½` throughout, equal to `½` only at
  `t = ½`: so one bit is the exact minimax value. `collision_entropy_ge_one`: in bits.
* **The same bit as the fold's.** A response law on `{+1, −1}` with weights `(1 − p, p)` is a binary
  law of magnitude `m = 1 − 2p`, and its collision entropy is `FormEntropy.collision m`, the state's
  spectral collision entropy at the same magnitude (`two_point_collision`). The barrier `C = ½` is
  the centre `m = 0` (`barrier_iff_center`): the even law `½δ₁ + ½δ₋₁`, whose Shannon entropy is
  `log 2`, exactly the fold's cost of a sure law, `foldCost 0 = log 2` (`same_bit`). So the two
  "one bits" are one quantity read from the two ends: the barrier law *has* one bit; folding a sure
  response *produces* it, at cost one bit. They differ in where they sit: the barrier is at
  `h_max = 1` (the centre), the fold's bit is paid at `h_max = 0` (a pure state).
* **The quantum version** (`coherent_path`): the pure states `cos(πt/2)|I⟩ + sin(πt/2)|H⟩` (Bloch
  vector `(sin πt, 0, cos πt)`, radius `1`) have spectral entropy `0` all along the path, while read
  in the `{I, H}` basis they give a fair bit at `t = ½`: the classical barrier does not bound
  coherent states. `purity_dominant`: a state's purity `(1 + r²)/2` exceeds `½` exactly when its two
  eigenvalues `(1 ± r)/2` differ, i.e. it has a unique dominant eigenray.
-/

namespace ObeliskV6.Analysis.Information.OneBitBarrier

open Real Filter Topology Set

noncomputable section

/-! ## The barrier -/

/-- **Every continuous path from `δ₁` to `δ₋₁` meets collision `≤ ½`.** -/
theorem barrier (A : Finset ℝ) (h0 : (0 : ℝ) ∉ A) (h1 : (1 : ℝ) ∈ A) (hm1 : (-1 : ℝ) ∈ A)
    (w : ℝ → ℝ → ℝ) (hnn : ∀ t a, 0 ≤ w t a) (htot : ∀ t, ∑ a ∈ A, w t a = 1)
    (hcont : ∀ a, Continuous (fun t => w t a))
    (hstart : ∀ a ∈ A, w 0 a = if a = 1 then 1 else 0)
    (hend : ∀ a ∈ A, w 1 a = if a = -1 then 1 else 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∑ a ∈ A, w t a ^ 2 ≤ 1 / 2 := by
  classical
  let f : ℝ → ℝ := fun t => ∑ a ∈ A.filter (fun a => 0 < a), w t a
  have hf : Continuous f := continuous_multiset_sum _ fun a _ => hcont a
  have hf0 : f 0 = 1 := by
    simp only [f]
    rw [Finset.sum_congr rfl (fun a ha => hstart a (Finset.mem_filter.mp ha).1)]
    rw [Finset.sum_ite_eq' (A.filter (fun a => 0 < a)) 1 (fun _ => (1 : ℝ))]
    simp [h1]
  have hf1 : f 1 = 0 := by
    simp only [f]
    rw [Finset.sum_congr rfl (fun a ha => hend a (Finset.mem_filter.mp ha).1)]
    rw [Finset.sum_ite_eq' (A.filter (fun a => 0 < a)) (-1) (fun _ => (1 : ℝ))]
    simp
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f t = 1 / 2 := by
    have := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn
    rw [hf0, hf1] at this
    exact this ⟨by norm_num, by norm_num⟩
  refine ⟨t, ht, ?_⟩
  have hneg : ∑ a ∈ A.filter (fun a => ¬ 0 < a), w t a = 1 / 2 := by
    have := Finset.sum_filter_add_sum_filter_not A (fun a => 0 < a) (w t)
    rw [htot t] at this
    simp only [f] at hft
    linarith
  have hle : ∀ a ∈ A, w t a ≤ 1 / 2 := by
    intro a ha
    by_cases hp : 0 < a
    · rw [← hft]
      exact Finset.single_le_sum (f := w t) (fun b _ => hnn t b) (Finset.mem_filter.mpr ⟨ha, hp⟩)
    · rw [← hneg]
      exact Finset.single_le_sum (f := w t) (fun b _ => hnn t b) (Finset.mem_filter.mpr ⟨ha, hp⟩)
  calc ∑ a ∈ A, w t a ^ 2 ≤ ∑ a ∈ A, (1 / 2) * w t a :=
        Finset.sum_le_sum fun a ha => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hle a ha) (hnn t a)
    _ = 1 / 2 := by rw [← Finset.mul_sum, htot t]; ring

/-- The straight path keeps collision `≥ ½`, with equality only at `t = ½`. -/
theorem straight_path (t : ℝ) : 1 / 2 ≤ (1 - t) ^ 2 + t ^ 2 ∧
    ((1 - t) ^ 2 + t ^ 2 = 1 / 2 ↔ t = 1 / 2) := by
  refine ⟨by nlinarith [sq_nonneg (2 * t - 1)], ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩⟩
  have : (2 * t - 1) ^ 2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-- In bits: collision `≤ ½` is collision entropy `≥ 1` bit. -/
theorem collision_entropy_ge_one {C : ℝ} (hC : 0 < C) (h : C ≤ 1 / 2) : 1 ≤ -Real.logb 2 C := by
  have : Real.logb 2 C ≤ Real.logb 2 (1 / 2) := Real.logb_le_logb_of_le (by norm_num) hC h
  rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
  linarith

/-! ## The same bit as the fold's -/

/-- A response law `(1 − p, p)` on `{+1, −1}` has the spectral collision entropy of magnitude
`m = 1 − 2p`. -/
theorem two_point_collision (p : ℝ) :
    -Real.log ((1 - p) ^ 2 + p ^ 2) = FormEntropy.collision (1 - 2 * p) := by
  unfold FormEntropy.collision
  congr 2; ring

theorem barrier_iff_center (p : ℝ) : (1 - p) ^ 2 + p ^ 2 = 1 / 2 ↔ 1 - 2 * p = 0 := by
  constructor
  · intro h; have : (2 * p - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this; linarith
  · intro h; have : p = 1 / 2 := by linarith
    rw [this]; norm_num

/-- **The barrier law has one bit, and the fold of a sure response costs that bit.** -/
theorem same_bit :
    ObeliskV6.Analysis.Information.Shannon.ent ![(1 : ℝ) / 2, 1 / 2] = Real.log 2 ∧
      BoundaryEntropy.foldCost 0 = Real.log 2 := by
  refine ⟨?_, BoundaryEntropy.foldCost_zero⟩
  simp [ObeliskV6.Analysis.Information.Shannon.ent, Fin.sum_univ_two, negMulLog]
  ring

/-! ## The quantum version -/

/-- **A coherent path never meets the barrier in its spectrum, yet its label reading is a fair bit
at the midpoint.** -/
theorem coherent_path (t : ℝ) :
    (Real.sin (π * t)) ^ 2 + 0 ^ 2 + (Real.cos (π * t)) ^ 2 = 1 ^ 2 ∧
      FormEntropy.shannon 1 = 0 ∧
      BlochBall.readEnt (Real.sin (π * (1 / 2)), 0, Real.cos (π * (1 / 2))) (0, 0, 1) =
        Real.log 2 := by
  refine ⟨by simp [Real.sin_sq_add_cos_sq], ?_, ?_⟩
  · simp [FormEntropy.shannon]
  · simp only [BlochBall.readEnt, FormEntropy.shannon]
    rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
    norm_num
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv]

/-- Purity `(1 + r²)/2 > ½` exactly when the eigenvalues `(1 ± r)/2` differ. -/
theorem purity_dominant (r : ℝ) : 1 / 2 < (1 + r ^ 2) / 2 ↔ (1 + r) / 2 ≠ (1 - r) / 2 := by
  constructor
  · intro h e; have : r = 0 := by linarith
    rw [this] at h; norm_num at h
  · intro h; have : r ≠ 0 := by intro e; apply h; rw [e]; norm_num
    have := pow_pos (abs_pos.mpr this) 2
    rw [sq_abs] at this; linarith

end

end ObeliskV6.Analysis.Information.OneBitBarrier
