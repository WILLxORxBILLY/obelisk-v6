import ObeliskV6.Analysis.Information.HilbertDisk
import ObeliskV6.Analysis.TunnellingHolonomy

/-!
# Tunnelling rapidity is the Hilbert distance and max-relative entropy of the pulled-back lead form

Mathlib. Joins `Analysis.Information.HilbertDisk` (the Hilbert distance `hilbert A B = log(λ₊/λ₋)`
and max-relative entropy `dmax A B = log λ₊` on the interior of real symmetric `2 × 2` forms) to
`Analysis.TunnellingHolonomy` and `Analysis.Tunnelling` (the tight-binding 1D scattering reading).

**Reading (declared):** this inherits the tight-binding scattering model of `Analysis.Tunnelling`
and `Analysis.TunnellingHolonomy` (leads at energy `E = 2c`, `c = cos k`, `s = sin k ≠ 0`, holonomy
`P ∈ SL(2, ℝ)` acting on `(ψ_n, ψ_{n−1})`, lead form `Q_L = ⟨1, −c, 0⟩` with `det Q_L = s²`). No
further structure is added beyond those modules.

**1. General Lorentz-pairing formula on `HilbertDisk`:**
* `lamHi_mul_lamLo` and `lamHi_add_lamLo`: for interior forms `A`, `B`,
  `λ₊ λ₋ = det A / det B` and `λ₊ + λ₋ = 2 ⟨A, B⟩ / det B`.
* `cosh_half_hilbert`: **`cosh(hilbert A B / 2) = ⟨A, B⟩ / √(det A · det B)`** for all interior
  forms `A`, `B` (the hyperbolic cosine of half the Hilbert distance is the normalized Lorentz
  pairing, matching the `hilbert = 2d` convention).
* `dmax_eq_of_det_eq`: when `det A = det B`, `D_max(A ‖ B) = D_max(B ‖ A)` and
  `hilbert A B = 2 · D_max(A ‖ B)`.

**2. Exact equality `η = D_max(Pᵀ Q_L P ‖ Q_L) = (1/2) hilbert(Pᵀ Q_L P, Q_L)`:**
* `lead_interior`, `pull_lead_interior`: for `c² + s² = 1`, `s ≠ 0`, and `det P = 1`, both `Q_L`
  and its pullback `Pᵀ Q_L P` lie in the interior of `HilbertDisk.F`.
* `lamHi_pull_lead_eq`: `λ₊(Pᵀ Q_L P, Q_L) = (1 + √R)/(1 − √R)` where `R = 1 − T`.
* `dmax_pull_lead_eq_logOdds` and `hilbert_pull_lead_eq_two_logOdds`:
  **`D_max(Pᵀ Q_L P ‖ Q_L) = D_max(Q_L ‖ Pᵀ Q_L P) = logOdds √R = η`** and
  **`hilbert(Pᵀ Q_L P, Q_L) = 2 η`**, closing the `η = d` join on `HilbertDisk.hilbert`.
* `inv_trans_cosh_hilbert` and `refl_ratio_sinh_hilbert`:
  `1/T = (1 + cosh(hilbert(Pᵀ Q_L P, Q_L)/2))/2` and
  `R/T = sinh²(hilbert(Pᵀ Q_L P, Q_L)/4)`.

**3. Barrier gap rate in `HilbertDisk`:**
* `gap_dmax_rate` and `gap_hilbert_rate`: for `N` barrier sites in the gap
  (`(2c − V)/2 = ±cosh κ`, `κ > 0`, `V ≠ 0`),
  `D_max(P_Nᵀ Q_L P_N ‖ Q_L) / N → 2κ` and `hilbert(P_Nᵀ Q_L P_N, Q_L) / (2N) → 2κ`.

**What is known and what is added.** The hyperbolic distance formula on `SL(2, ℝ)/SO(2)` and its
relation to lossless scattering transmission (`1/T = cosh²(d/2)`) are standard (Monzón,
Sánchez-Soto et al., Opt. Commun. 1999; Sánchez-Soto, Monzón, Barriuso, Cariñena, Phys. Rep. 2012;
Abelès 1950; Griffiths and Steinke, Am. J. Phys. 2001). Added here: the direct identification of
the scattering rapidity `η = logOdds √R` with `HilbertDisk.dmax (pull P Q_L) Q_L` and
`(1/2) HilbertDisk.hilbert (pull P Q_L) Q_L` inside the repository's pencil/max-relative-entropy
framework.
-/

namespace ObeliskV6.Analysis.TunnellingHilbert

open Real ObeliskV6.Analysis.Information ObeliskV6.Analysis.Information.HilbertDisk
  ObeliskV6.Analysis.Tunnelling ObeliskV6.Analysis.TunnellingHolonomy

noncomputable section

/-! ## 1. Lorentz pairing and `cosh(hilbert / 2)` on `HilbertDisk` -/

theorem lamHi_mul_lamLo {A B : F} (hB : B.Interior) :
    lamHi A B * lamLo A B = A.det / B.det := by
  unfold lamHi lamLo
  have hs := Real.sq_sqrt (disc_nonneg (A := A) hB)
  have hd : B.det ≠ 0 := hB.2.ne'
  rw [div_mul_div_comm]
  have hnum : (lor A B + Real.sqrt (disc A B)) * (lor A B - Real.sqrt (disc A B)) =
      A.det * B.det := by
    have : (lor A B + Real.sqrt (disc A B)) * (lor A B - Real.sqrt (disc A B)) =
        lor A B ^ 2 - Real.sqrt (disc A B) ^ 2 := by ring
    rw [this, hs]; unfold disc; ring
  rw [hnum]
  field_simp

theorem lamHi_add_lamLo (A B : F) :
    lamHi A B + lamLo A B = 2 * lor A B / B.det := by
  unfold lamHi lamLo
  ring

/-- **Hyperbolic cosine of half the Hilbert distance is the normalized Lorentz pairing:**
`cosh(hilbert A B / 2) = ⟨A, B⟩ / √(det A · det B)`. -/
theorem cosh_half_hilbert {A B : F} (hA : A.Interior) (hB : B.Interior) :
    cosh (hilbert A B / 2) = lor A B / Real.sqrt (A.det * B.det) := by
  have hhi : 0 < lamHi A B := lamHi_pos hA hB
  have hlo : 0 < lamLo A B := lamLo_pos hA hB
  have hratio : 0 < lamHi A B / lamLo A B := div_pos hhi hlo
  have hmul : lamHi A B * lamLo A B = A.det / B.det := lamHi_mul_lamLo hB
  have hadd : lamHi A B + lamLo A B = 2 * lor A B / B.det := lamHi_add_lamLo A B
  have hexp : exp (hilbert A B / 2) = Real.sqrt (lamHi A B / lamLo A B) := by
    unfold hilbert
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hratio]
    congr 1; ring
  have hexp_neg : exp (-(hilbert A B / 2)) = (Real.sqrt (lamHi A B / lamLo A B))⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [Real.cosh_eq, hexp, hexp_neg]
  have hsq_pos : 0 < Real.sqrt (lamHi A B / lamLo A B) := Real.sqrt_pos.mpr hratio
  have hcomb : Real.sqrt (lamHi A B / lamLo A B) + (Real.sqrt (lamHi A B / lamLo A B))⁻¹ =
      (lamHi A B + lamLo A B) / Real.sqrt (lamHi A B * lamLo A B) := by
    rw [Real.sqrt_div hhi.le, Real.sqrt_mul hhi.le]
    have hs1 : 0 < Real.sqrt (lamHi A B) := Real.sqrt_pos.mpr hhi
    have hs2 : 0 < Real.sqrt (lamLo A B) := Real.sqrt_pos.mpr hlo
    field_simp
    rw [Real.sq_sqrt hhi.le, Real.sq_sqrt hlo.le]
  rw [hcomb, hadd, hmul]
  have hdet_eq : Real.sqrt (A.det / B.det) = Real.sqrt (A.det * B.det) / B.det := by
    rw [Real.sqrt_div hA.2.le, Real.sqrt_mul hA.2.le]
    have hsb : 0 < Real.sqrt B.det := Real.sqrt_pos.mpr hB.2
    have hB0 : B.det ≠ 0 := hB.2.ne'
    field_simp
    rw [Real.sq_sqrt hB.2.le]
  rw [hdet_eq]
  have hB0 : B.det ≠ 0 := hB.2.ne'
  have hsqAB : Real.sqrt (A.det * B.det) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA.2 hB.2)).ne'
  field_simp

/-- When two interior forms have equal determinant, their two max-relative entropies coincide and
their Hilbert distance is twice `D_max`. -/
theorem dmax_eq_of_det_eq {A B : F} (hA : A.Interior) (hB : B.Interior) (hdet : A.det = B.det) :
    dmax A B = dmax B A ∧ hilbert A B = 2 * dmax A B := by
  have hlam : lamHi A B = lamHi B A := by
    unfold lamHi
    rw [lor_comm A B, disc_comm A B, hdet]
  have hd : dmax A B = dmax B A := by unfold dmax; rw [hlam]
  refine ⟨hd, ?_⟩
  rw [hilbert_eq_dmax hA hB, ← hd]; ring

/-! ## 2. Exact equality `η = D_max(Pᵀ Q_L P ‖ Q_L) = (1/2) hilbert(Pᵀ Q_L P, Q_L)` -/

theorem lead_interior {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    (⟨1, -c, 0⟩ : F).Interior := by
  refine ⟨by norm_num, ?_⟩
  simp only [F.det]
  have hs2 : 0 < s ^ 2 := by positivity
  have hdet : (1 : ℝ) ^ 2 - (-c) ^ 2 - 0 ^ 2 = s ^ 2 := by linear_combination -hcs
  linarith

/-- For `det P = 1` and `s ≠ 0`, the pulled-back lead form `Pᵀ Q_L P` is interior. -/
theorem pull_lead_interior {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1) :
    (pull p11 p12 p21 p22 ⟨1, -c, 0⟩).Interior := by
  have hpair := lead_pairing hcs hdet
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨?_, by rw [hpair.2.1]; exact hs2⟩
  have ht_id : 2 * (pull p11 p12 p21 p22 ⟨1, -c, 0⟩).t =
      (p11 - c * p21) ^ 2 + s ^ 2 * p21 ^ 2 + (p12 - c * p22) ^ 2 + s ^ 2 * p22 ^ 2 := by
    simp only [pull]
    linear_combination -(p21 ^ 2 + p22 ^ 2) * hcs
  by_contra hle
  push Not at hle
  have h0 : (p11 - c * p21) ^ 2 + s ^ 2 * p21 ^ 2 + (p12 - c * p22) ^ 2 + s ^ 2 * p22 ^ 2 ≤ 0 := by
    linarith
  have hp21 : s ^ 2 * p21 ^ 2 = 0 := by
    nlinarith [sq_nonneg (p11 - c * p21), sq_nonneg (p12 - c * p22),
      mul_nonneg hs2.le (sq_nonneg p21), mul_nonneg hs2.le (sq_nonneg p22)]
  have hp22 : s ^ 2 * p22 ^ 2 = 0 := by
    nlinarith [sq_nonneg (p11 - c * p21), sq_nonneg (p12 - c * p22),
      mul_nonneg hs2.le (sq_nonneg p21), mul_nonneg hs2.le (sq_nonneg p22)]
  have h21 : p21 = 0 := by
    rcases mul_eq_zero.mp hp21 with h | h
    · exact absurd h hs2.ne'
    · exact sq_eq_zero_iff.mp h
  have h22 : p22 = 0 := by
    rcases mul_eq_zero.mp hp22 with h | h
    · exact absurd h hs2.ne'
    · exact sq_eq_zero_iff.mp h
  rw [h21, h22] at hdet; norm_num at hdet

/-- The upper pencil eigenvalue `λ₊(Pᵀ Q_L P, Q_L)` equals `(1 + √R)/(1 − √R)`. -/
theorem lamHi_pull_lead_eq {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    lamHi (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ =
      (1 + Real.sqrt (1 - T)) / (1 - Real.sqrt (1 - T)) := by
  set QL : F := ⟨1, -c, 0⟩
  set Q' : F := pull p11 p12 p21 p22 QL
  set X : ℝ := excess c s p11 p12 p21 p22
  have hs2 : 0 < s ^ 2 := by positivity
  have hX : 0 ≤ X := excess_nonneg c s p11 p12 p21 p22
  have hden : 0 < 4 * s ^ 2 + X := by linarith
  have hT_eq : T = 4 * s ^ 2 / (4 * s ^ 2 + X) := by
    rw [eq_div_iff hden.ne']; exact hT
  have hT_pos : 0 < T := by rw [hT_eq]; positivity
  have hT_le : T ≤ 1 := by
    rw [hT_eq, div_le_one hden]; linarith
  have hR_nonneg : 0 ≤ 1 - T := by linarith
  have hR_eq : 1 - T = X / (4 * s ^ 2 + X) := by
    rw [hT_eq]; field_simp; ring
  have hsqR_lt : Real.sqrt (1 - T) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hpair := lead_pairing hcs hdet
  have hlor : lor Q' QL = s ^ 2 + X / 2 := by
    rw [lor_comm]; exact hpair.1
  have hdetQ' : Q'.det = s ^ 2 := hpair.2.1
  have hdetQL : QL.det = s ^ 2 := hpair.2.2
  have hdisc : disc Q' QL = X * (4 * s ^ 2 + X) / 4 := by
    unfold disc; rw [hlor, hdetQ', hdetQL]; ring
  have hsq_eq : 2 * Real.sqrt (1 - T) / T = Real.sqrt (disc Q' QL) / s ^ 2 := by
    have hlhs_nn : 0 ≤ 2 * Real.sqrt (1 - T) / T := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt (disc Q' QL) / s ^ 2 := by positivity
    have hsq : (2 * Real.sqrt (1 - T) / T) ^ 2 = (Real.sqrt (disc Q' QL) / s ^ 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hR_nonneg,
        Real.sq_sqrt (by rw [hdisc]; positivity), hR_eq, hT_eq, hdisc]
      field_simp; ring
    nlinarith [sq_nonneg (2 * Real.sqrt (1 - T) / T - Real.sqrt (disc Q' QL) / s ^ 2)]
  have h1 : (1 + Real.sqrt (1 - T)) / (1 - Real.sqrt (1 - T)) =
      (1 + (1 - T) + 2 * Real.sqrt (1 - T)) / T := by
    have h1m : 1 - Real.sqrt (1 - T) ≠ 0 := by linarith
    have hmul_conj : (1 - Real.sqrt (1 - T)) * (1 + Real.sqrt (1 - T)) = T := by
      have : (1 - Real.sqrt (1 - T)) * (1 + Real.sqrt (1 - T)) = 1 - Real.sqrt (1 - T) ^ 2 := by
        ring
      rw [this, Real.sq_sqrt hR_nonneg]; ring
    rw [div_eq_div_iff h1m hT_pos.ne']
    have : (1 + Real.sqrt (1 - T)) ^ 2 = 1 + (1 - T) + 2 * Real.sqrt (1 - T) := by
      have : (1 + Real.sqrt (1 - T)) ^ 2 = 1 + Real.sqrt (1 - T) ^ 2 + 2 * Real.sqrt (1 - T) := by
        ring
      rw [this, Real.sq_sqrt hR_nonneg]
    calc (1 + Real.sqrt (1 - T)) * T
        = (1 + Real.sqrt (1 - T)) * ((1 - Real.sqrt (1 - T)) * (1 + Real.sqrt (1 - T))) := by
            rw [hmul_conj]
      _ = (1 + Real.sqrt (1 - T)) ^ 2 * (1 - Real.sqrt (1 - T)) := by ring
      _ = (1 + (1 - T) + 2 * Real.sqrt (1 - T)) * (1 - Real.sqrt (1 - T)) := by rw [this]
  have h2 : (1 + (1 - T)) / T = lor Q' QL / s ^ 2 := by
    rw [hT_eq, hlor]; field_simp; ring
  rw [h1]
  unfold lamHi
  rw [hdetQL, add_div, ← hsq_eq, ← h2]
  ring

/-- **Max-relative entropy equals scattering rapidity:**
`D_max(Pᵀ Q_L P ‖ Q_L) = D_max(Q_L ‖ Pᵀ Q_L P) = logOdds √(1 − T)`. -/
theorem dmax_pull_lead_eq_logOdds {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    dmax (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ = CrossRatioInfo.logOdds (Real.sqrt (1 - T)) ∧
      dmax ⟨1, -c, 0⟩ (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) =
        CrossRatioInfo.logOdds (Real.sqrt (1 - T)) := by
  have h1 : dmax (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ =
      CrossRatioInfo.logOdds (Real.sqrt (1 - T)) := by
    unfold dmax CrossRatioInfo.logOdds
    rw [lamHi_pull_lead_eq hcs hs hdet hT]
  have hpair := lead_pairing hcs hdet
  have hsym := (dmax_eq_of_det_eq (pull_lead_interior hcs hs hdet) (lead_interior hcs hs)
    (by rw [hpair.2.1, hpair.2.2])).1
  exact ⟨h1, by rw [← hsym, h1]⟩

/-- **Hilbert distance equals twice the scattering rapidity:**
`hilbert(Pᵀ Q_L P, Q_L) = 2 · logOdds √(1 − T)` (closing `η = d` with `hilbert = 2d`). -/
theorem hilbert_pull_lead_eq_two_logOdds {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ =
      2 * CrossRatioInfo.logOdds (Real.sqrt (1 - T)) := by
  have hpair := lead_pairing hcs hdet
  have h2 := (dmax_eq_of_det_eq (pull_lead_interior hcs hs hdet) (lead_interior hcs hs)
    (by rw [hpair.2.1, hpair.2.2])).2
  rw [h2, (dmax_pull_lead_eq_logOdds hcs hs hdet hT).1]

/-- **`1/T = (1 + cosh(hilbert(Pᵀ Q_L P, Q_L) / 2)) / 2`** directly in terms of
`HilbertDisk.hilbert`. -/
theorem inv_trans_cosh_hilbert {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    1 / T = (1 + cosh (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 2)) / 2 := by
  have hpair := lead_pairing hcs hdet
  have hcosh := cosh_half_hilbert (pull_lead_interior hcs hs hdet) (lead_interior hcs hs)
  rw [hpair.2.1, hpair.2.2, lor_comm, Real.sqrt_mul_self (sq_nonneg s)] at hcosh
  rw [hcosh]
  exact inv_trans_cosh hcs hs hdet hT

/-- **`R/T = sinh²(hilbert(Pᵀ Q_L P, Q_L) / 4)`** directly in terms of `HilbertDisk.hilbert`. -/
theorem refl_ratio_sinh_hilbert {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    (1 - T) / T = sinh (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 4) ^ 2 := by
  have hinv := inv_trans_cosh_hilbert hcs hs hdet hT
  have hT_ne : T ≠ 0 := by
    intro h; rw [h] at hT
    have : 0 < s ^ 2 := by positivity
    linarith
  have hdouble : cosh (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 2) =
      1 + 2 * sinh (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 4) ^ 2 := by
    have hsplit : hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 2 =
        2 * (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 4) := by ring
    rw [hsplit, Real.cosh_two_mul]
    have hcs2 := Real.cosh_sq_sub_sinh_sq (hilbert (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) ⟨1, -c, 0⟩ / 4)
    linarith
  rw [hdouble] at hinv
  have : (1 - T) / T = 1 / T - 1 := by field_simp
  linarith

/-! ## 3. Barrier gap rate in `HilbertDisk` -/

/-- The pulled-back lead form after `N` barrier sites at energy `2c` and height `V`. -/
def pullBarrier (c V : ℝ) (N : ℕ) : F :=
  let x := (2 * c - V) / 2
  pull (cheb x (N + 1)) (-cheb x N) (cheb x N) (-cheb x (N - 1)) ⟨1, -c, 0⟩

theorem pullBarrier_dmax {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
    dmax (pullBarrier c V (n + 1)) ⟨1, -c, 0⟩ =
      CrossRatioInfo.logOdds (Real.sqrt (1 - trans s V (cheb ((2 * c - V) / 2) (n + 1)))) := by
  set x := (2 * c - V) / 2 with hx
  have hc := cassini x n
  have h2 : cheb x (n + 2) = 2 * x * cheb x (n + 1) - cheb x n := cheb_succ_succ x n
  have hdet : cheb x (n + 2) * (-cheb x n) - (-cheb x (n + 1)) * cheb x (n + 1) = 1 := by
    rw [h2]; linear_combination hc
  have hX : excess c s (cheb x (n + 2)) (-cheb x (n + 1)) (cheb x (n + 1)) (-cheb x n) =
      V ^ 2 * cheb x (n + 1) ^ 2 := by
    unfold excess
    have hx' : 2 * x = 2 * c - V := by rw [hx]; ring
    rw [h2]
    have : (2 * x * cheb x (n + 1) - cheb x n - -cheb x n + c * (-cheb x (n + 1) - cheb x (n + 1))) =
        -V * cheb x (n + 1) := by linear_combination cheb x (n + 1) * hx'
    rw [this]; ring
  have hT : trans s V (cheb x (n + 1)) *
      (4 * s ^ 2 + excess c s (cheb x (n + 2)) (-cheb x (n + 1)) (cheb x (n + 1)) (-cheb x n)) =
      4 * s ^ 2 := by
    rw [hX]; unfold Tunnelling.trans
    have hpos : 0 < 4 * s ^ 2 + V ^ 2 * cheb x (n + 1) ^ 2 := by positivity
    field_simp
  exact (dmax_pull_lead_eq_logOdds hcs hs hdet hT).1

theorem pullBarrier_hilbert {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
    hilbert (pullBarrier c V (n + 1)) ⟨1, -c, 0⟩ =
      2 * CrossRatioInfo.logOdds (Real.sqrt (1 - trans s V (cheb ((2 * c - V) / 2) (n + 1)))) := by
  set x := (2 * c - V) / 2 with hx
  have hc := cassini x n
  have h2 : cheb x (n + 2) = 2 * x * cheb x (n + 1) - cheb x n := cheb_succ_succ x n
  have hdet : cheb x (n + 2) * (-cheb x n) - (-cheb x (n + 1)) * cheb x (n + 1) = 1 := by
    rw [h2]; linear_combination hc
  have hX : excess c s (cheb x (n + 2)) (-cheb x (n + 1)) (cheb x (n + 1)) (-cheb x n) =
      V ^ 2 * cheb x (n + 1) ^ 2 := by
    unfold excess
    have hx' : 2 * x = 2 * c - V := by rw [hx]; ring
    rw [h2]
    have : (2 * x * cheb x (n + 1) - cheb x n - -cheb x n + c * (-cheb x (n + 1) - cheb x (n + 1))) =
        -V * cheb x (n + 1) := by linear_combination cheb x (n + 1) * hx'
    rw [this]; ring
  have hT : trans s V (cheb x (n + 1)) *
      (4 * s ^ 2 + excess c s (cheb x (n + 2)) (-cheb x (n + 1)) (cheb x (n + 1)) (-cheb x n)) =
      4 * s ^ 2 := by
    rw [hX]; unfold Tunnelling.trans
    have hpos : 0 < 4 * s ^ 2 + V ^ 2 * cheb x (n + 1) ^ 2 := by positivity
    field_simp
  exact hilbert_pull_lead_eq_two_logOdds hcs hs hdet hT

/-- **In the gap, `D_max(P_Nᵀ Q_L P_N ‖ Q_L) / N → 2κ` and `hilbert(P_Nᵀ Q_L P_N, Q_L) / (2N) → 2κ`.** -/
theorem gap_hilbert_rate {c s V κ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (hV : V ≠ 0)
    (hκ : 0 < κ) (hx : (2 * c - V) / 2 = cosh κ ∨ (2 * c - V) / 2 = -cosh κ) :
    Filter.Tendsto (fun N : ℕ => dmax (pullBarrier c V N) ⟨1, -c, 0⟩ / (N : ℝ))
        Filter.atTop (nhds (2 * κ)) ∧
      Filter.Tendsto (fun N : ℕ => hilbert (pullBarrier c V N) ⟨1, -c, 0⟩ / (2 * (N : ℝ)))
        Filter.atTop (nhds (2 * κ)) := by
  have hrate := gap_distance_rate hs hV hκ hx
  have h1 : Filter.Tendsto (fun N : ℕ => dmax (pullBarrier c V N) ⟨1, -c, 0⟩ / (N : ℝ))
      Filter.atTop (nhds (2 * κ)) := by
    refine hrate.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    rw [pullBarrier_dmax hcs hs n]
  have h2 : Filter.Tendsto (fun N : ℕ => hilbert (pullBarrier c V N) ⟨1, -c, 0⟩ / (2 * (N : ℝ)))
      Filter.atTop (nhds (2 * κ)) := by
    refine hrate.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    rw [pullBarrier_hilbert hcs hs n]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  exact ⟨h1, h2⟩

end

end ObeliskV6.Analysis.TunnellingHilbert
