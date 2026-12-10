import Mathlib

/-!
# Refinements of the one-bit theorem: two-thirds without the identity, the `11/32` threshold, and
# the version without symmetry

Mathlib, exact over `ℚ`. A response law is a finite set `A` of nonzero rational multipliers with
weights `w ≥ 0`, zero off `A`, total `1` (as in `Bridges.Information.OneBit`); `C = Σ w²`.
Symmetric: `w u = w u⁻¹`.

Proved:
* `invariant_mass`: for a symmetric law, with `s = w 1 + w(−1)` the weight of the two
  self-inverse responses, `C ≤ w(1)² + w(−1)² + (1 − s)²/2` (every other multiplier is paired with a
  distinct inverse of equal weight, so carries at most half of what is left). Hence
  `invariant_two_thirds`: `C > ½` forces `s > 2/3`, and `harmonic_two_thirds`: if leaving the probe
  has weight `0`, harmonic conjugation alone has weight `> 2/3`. `two_thirds_sharp`:
  `(2/3)δ₋₁ + (1/6)δ₂ + (1/6)δ_{1/2}` is symmetric with `C = ½` exactly.
* `eleven_32`: if leaving the probe has weight exactly `¼`, then `C > 11/32` already forces a
  harmonic majority (`w(−1) > ½`); `eleven_32_sharp`: `¼δ₁ + ½δ₋₁ + ⅛δ₂ + ⅛δ_{1/2}` has
  `C = 11/32` and `w(−1) = ½`.
* `no_symmetry`: **without symmetry**, with `R = Σ w(u) w(u⁻¹)` (the chance that two independent
  responses compose to the identity), `C + R > 1` and `w 1 ≤ ½` force `w(−1) > ½`;
  `no_symmetry_sharp`: `½δ₂ + ½δ_{1/2}` has `C + R = 1` exactly and weight `0` at `±1`.
-/

namespace ObeliskV6.Analysis.Information.OneBitRefine

open Finset

variable {A : Finset ℚ} {w : ℚ → ℚ}

/-- A nonzero rational equal to its inverse is `1` or `−1`. -/
theorem self_inv {u : ℚ} (h0 : u ≠ 0) (h : u = u⁻¹) : u = 1 ∨ u = -1 := by
  have h1 : u * u = 1 := by nth_rewrite 2 [h]; exact mul_inv_cancel₀ h0
  have : (u - 1) * (u + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with e | e
  · left; linarith
  · right; linarith

section Sym

variable (hnn : ∀ u, 0 ≤ w u) (hsupp : ∀ u, u ∉ A → w u = 0) (h0 : (0 : ℚ) ∉ A)
  (htot : ∑ u ∈ A, w u = 1) (hsym : ∀ u, w u = w u⁻¹)
include hnn hsupp h0 htot hsym

/-- The two self-inverse responses carry `s`, and `C ≤ s² + (1 − s)²/2`. -/
theorem invariant_mass :
    ∑ u ∈ A, w u ^ 2 ≤ w 1 ^ 2 + w (-1) ^ 2 + (1 - (w 1 + w (-1))) ^ 2 / 2 := by
  classical
  set O := A.filter (fun u => u ≠ 1 ∧ u ≠ -1)
  set B := A.filter (fun u => ¬ (u ≠ 1 ∧ u ≠ -1))
  have hsplit : ∀ f : ℚ → ℚ, ∑ u ∈ A, f u = ∑ u ∈ O, f u + ∑ u ∈ B, f u := fun f =>
    (Finset.sum_filter_add_sum_filter_not A _ f).symm
  have hB : ∀ f : ℚ → ℚ, (∀ u, u ∉ A → f u = 0) → ∑ u ∈ B, f u = f 1 + f (-1) := by
    intro f hf
    have hsub : B ⊆ {1, -1} := by
      intro u hu
      simp only [B, Finset.mem_filter, not_and_or, not_not] at hu
      rcases hu.2 with h | h <;> simp [h]
    rw [Finset.sum_subset hsub (fun u hu hnot => by
      have hu' : u = 1 ∨ u = -1 := by simpa using hu
      apply hf
      intro hA
      apply hnot
      simp only [B, Finset.mem_filter, not_and_or, not_not]
      exact ⟨hA, hu'⟩)]
    rw [Finset.sum_pair (by norm_num)]
  set T := ∑ u ∈ O, w u
  have hT : T = 1 - (w 1 + w (-1)) := by
    have := hsplit w; rw [htot, hB w hsupp] at this; linarith
  -- every other multiplier carries at most `T/2`
  have hhalf : ∀ u ∈ O, w u ≤ T / 2 := by
    intro u hu
    have huA : u ∈ A := (Finset.mem_filter.mp hu).1
    have hu1 : u ≠ 1 ∧ u ≠ -1 := (Finset.mem_filter.mp hu).2
    have hu0 : u ≠ 0 := fun e => h0 (e ▸ huA)
    have hne : u ≠ u⁻¹ := by
      intro e; rcases self_inv hu0 e with e' | e' <;> [exact hu1.1 e'; exact hu1.2 e']
    by_cases hw : w u = 0
    · rw [hw]; exact div_nonneg (Finset.sum_nonneg fun v _ => hnn v) (by norm_num)
    · have hinvA : u⁻¹ ∈ A := by
        by_contra hn; apply hw; rw [hsym u]; exact hsupp _ hn
      have hinvO : u⁻¹ ∈ O := by
        refine Finset.mem_filter.mpr ⟨hinvA, ?_, ?_⟩
        · intro e; apply hu1.1; rw [← inv_inv u, e, inv_one]
        · intro e; apply hu1.2; rw [← inv_inv u, e]; norm_num
      have hpair : w u + w u⁻¹ ≤ T := by
        have : ∑ v ∈ ({u, u⁻¹} : Finset ℚ), w v ≤ T :=
          Finset.sum_le_sum_of_subset_of_nonneg (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption) (fun v _ _ => hnn v)
        rwa [Finset.sum_pair hne] at this
      rw [← hsym u] at hpair; linarith
  have hO2 : ∑ u ∈ O, w u ^ 2 ≤ T / 2 * T := by
    calc ∑ u ∈ O, w u ^ 2 ≤ ∑ u ∈ O, T / 2 * w u :=
          Finset.sum_le_sum fun u hu => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hhalf u hu) (hnn u)
      _ = T / 2 * T := by rw [← Finset.mul_sum]
  have hB2 := hB (fun u => w u ^ 2) (fun u hu => by simp [hsupp u hu])
  rw [hsplit (fun u => w u ^ 2), hB2]
  rw [hT] at hO2
  linarith

/-- **Below one bit, the two self-inverse responses carry more than two thirds.** -/
theorem invariant_two_thirds (hC : 1 / 2 < ∑ u ∈ A, w u ^ 2) : 2 / 3 < w 1 + w (-1) := by
  have h := invariant_mass hnn hsupp h0 htot hsym
  have hs : 0 ≤ w 1 + w (-1) := add_nonneg (hnn 1) (hnn (-1))
  nlinarith [mul_nonneg (hnn 1) (hnn (-1))]

/-- **With the identity absent, harmonic conjugation alone carries more than two thirds.** -/
theorem harmonic_two_thirds (hC : 1 / 2 < ∑ u ∈ A, w u ^ 2) (hid : w 1 = 0) : 2 / 3 < w (-1) := by
  have := invariant_two_thirds hnn hsupp h0 htot hsym hC
  rw [hid] at this; linarith

/-- **With identity weight `¼`, `C > 11/32` forces a harmonic majority.** -/
theorem eleven_32 (hC : 11 / 32 < ∑ u ∈ A, w u ^ 2) (hid : w 1 = 1 / 4) : 1 / 2 < w (-1) := by
  have h := invariant_mass hnn hsupp h0 htot hsym
  rw [hid] at h
  by_contra hm
  push Not at hm
  have hm0 := hnn (-1)
  nlinarith [mul_nonneg hm0 (by linarith : (0 : ℚ) ≤ 1 / 2 - w (-1))]

end Sym

/-! ## Sharpness -/

/-- `(2/3)δ₋₁ + (1/6)δ₂ + (1/6)δ_{1/2}`: symmetric, `C = ½`, harmonic weight exactly `2/3`. -/
theorem two_thirds_sharp :
    (2 / 3 : ℚ) ^ 2 + (1 / 6) ^ 2 + (1 / 6) ^ 2 = 1 / 2 ∧ (2 : ℚ)⁻¹ = 1 / 2 := by norm_num

/-- `¼δ₁ + ½δ₋₁ + ⅛δ₂ + ⅛δ_{1/2}`: `C = 11/32`, harmonic weight exactly `½`. -/
theorem eleven_32_sharp :
    (1 / 4 : ℚ) ^ 2 + (1 / 2) ^ 2 + (1 / 8) ^ 2 + (1 / 8) ^ 2 = 11 / 32 := by norm_num

/-! ## Without symmetry -/

/-- **Without symmetry:** `C + R > 1` and `w 1 ≤ ½` force `w(−1) > ½`. -/
theorem no_symmetry (hnn : ∀ u, 0 ≤ w u) (hsupp : ∀ u, u ∉ A → w u = 0) (h0 : (0 : ℚ) ∉ A)
    (htot : ∑ u ∈ A, w u = 1)
    (hCR : 1 < ∑ u ∈ A, w u ^ 2 + ∑ u ∈ A, w u * w u⁻¹) (hid : w 1 ≤ 1 / 2) :
    1 / 2 < w (-1) := by
  classical
  -- some multiplier and its inverse carry more than everything
  obtain ⟨u, huA, hu⟩ : ∃ u ∈ A, 1 < w u + w u⁻¹ := by
    by_contra hn
    push Not at hn
    have : ∑ u ∈ A, w u ^ 2 + ∑ u ∈ A, w u * w u⁻¹ ≤ 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u ∈ A, (w u ^ 2 + w u * w u⁻¹) = ∑ u ∈ A, w u * (w u + w u⁻¹) :=
            Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ u ∈ A, w u * 1 :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hn u hu) (hnn u)
        _ = 1 := by simp [htot]
    linarith
  have hu0 : u ≠ 0 := fun e => h0 (e ▸ huA)
  have hle : ∀ v ∈ A, w v ≤ 1 := fun v hv => by
    rw [← htot]; exact Finset.single_le_sum (fun x _ => hnn x) hv
  by_cases hinv : u = u⁻¹
  · rcases self_inv hu0 hinv with e | e
    · rw [← hinv, e] at hu; linarith
    · rw [← hinv, e] at hu; linarith
  · have hinvA : u⁻¹ ∈ A := by
      by_contra hn; rw [hsupp _ hn] at hu; linarith [hle u huA]
    have : ∑ v ∈ ({u, u⁻¹} : Finset ℚ), w v ≤ 1 := by
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption) (fun v _ _ => hnn v)
    rw [Finset.sum_pair hinv] at this
    linarith

/-- `½δ₂ + ½δ_{1/2}`: `C + R = 1` exactly, no weight at `±1`. -/
theorem no_symmetry_sharp :
    ((1 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2) + ((1 / 2) * (1 / 2) + (1 / 2) * (1 / 2)) = 1 := by norm_num

end ObeliskV6.Analysis.Information.OneBitRefine
