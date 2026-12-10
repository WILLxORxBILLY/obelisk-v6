import Mathlib
import ObeliskV6.Bridges.Information.EntropicOrder
import ObeliskV6.Analysis.Information.Shannon
import ObeliskV6.Analysis.FoldBit

/-!
# The entropic order parameter in nats; the fold as its `ℤ/2` case; Plancherel information

Mathlib. Takes the logarithm of the values derived in
`ObeliskV6.Bridges.Information.EntropicOrder` from the cited eq. (4.4) of JHEP06(2026)083
(`ObeliskV6.Cited.ZSMV.Eq_4_4`, always a hypothesis).

Proved:
* `ising_nats`: Ising, `S = (log 4, log 4, log 2)` (eq. 4.18), and the gap between the
  invertible vacua and the `N` vacuum is exactly one bit, `log 2`.
* `repS3_nats`: Rep(S₃), `S = (log 6, log 6, log (3/2))` (eq. 4.9).
* `z2_is_fold`: **the fold is the `ℤ/2` case.** For `Fusion.vec2` (two labels of size one)
  the cited formula gives `S = log 2` on both vacua; this is exactly the loss of the fold
  (`Shannon.fold_loss_point`: averaging a point mass over the swap loses `log 2`), and exactly
  `FoldBit.loss 0 1` (the qubit fold at the pure state with no radial depth). Three descriptions,
  one number: the order parameter of the broken `ℤ/2`, the classical fold of a sure bit, and the
  qubit fold.
* `fold_loss_is_bit_minus_entropy`: on a general law `(p, 1 − p)` the fold loses `log 2 − H(p)`
  (`Shannon.fold_loss_two`): one bit when the law is sure, nothing when it is already even.
* **Plancherel information.** The Plancherel law `π_x = d_x² / dim` of a fusion ring.
  `plancherel_ent_eq_mean`: its Shannon entropy is the `π`-average of the entropic order parameter,
  `H(π) = Σ_x π_x log(dim / d_x²)`. `ising_plancherel`: for Ising, `H(π) = (3/2) log 2` (one and a
  half bits). `pointed_plancherel`: for a pointed ring with `n` labels, `H(π) = log n`: **the
  information is the log of the number of simple objects** exactly in the invertible case.
* `diagonal_shared`: the diagonal law `P(x, x) = π_x` on two copies of the labels (the two rims of
  an annulus, each reading the label of the line that joins them) has shared information `H(π)`;
  so what one rim reads of the other is the Plancherel entropy, `log n` for a pointed ring and
  `(3/2) log 2` for Ising. The identification of the annulus law with the diagonal Plancherel law
  is the high-temperature limit of `p_a ∝ Z_a Z_a` (Cardy: `Z_a → S_{0a}·…`, so `p_a → d_a²/dim`);
  that step is a reading, not a theorem here.
-/

namespace ObeliskV6.Analysis.Information.EntropicOrder

open Real ObeliskV6.Cited.ZSMV ObeliskV6.Bridges.Information.EntropicOrder
open ObeliskV6.Analysis.Information.Shannon

noncomputable section

/-! ## The values in nats -/

theorem ising_nats (e : ℕ → ℚ) (he : Eq_4_4 ObeliskV6.Fusion.ising.size isingDsq e) :
    log (e 0) = log 4 ∧ log (e 1) = log 4 ∧ log (e 2) = log 2 ∧
      log (e 0) - log (e 2) = log 2 := by
  obtain ⟨h1, h2, h3⟩ := ising_values e he
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, ?_⟩
  rw [h1, h3]
  have : (4 : ℝ) = 2 * 2 := by norm_num
  push_cast
  rw [this, Real.log_mul (by norm_num) (by norm_num)]; ring

theorem repS3_nats (e : ℕ → ℚ) (he : Eq_4_4 ObeliskV6.Fusion.repS3.size repS3Dsq e) :
    log (e 0) = log 6 ∧ log (e 1) = log 6 ∧ log (e 2) = log (3 / 2) := by
  obtain ⟨h1, h2, h3⟩ := repS3_values e he
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

/-! ## The fold is the `ℤ/2` case -/

/-- `ℤ/2` (`Fusion.vec2`): two labels, both of size one. -/
theorem z2_is_fold (e : ℕ → ℚ) (he : Eq_4_4 ObeliskV6.Fusion.vec2.size (fun _ => 1) e) :
    log (e 0) = log 2 ∧ log (e 1) = log 2 ∧
      loss forget (fun x : Fin 2 => if x = 0 then 1 else 0) = log 2 ∧
      ObeliskV6.Analysis.FoldBit.loss 0 1 = log 2 := by
  have hv := pointed_values ObeliskV6.Fusion.vec2.size (fun _ => 1) (fun _ _ => rfl) e he
  refine ⟨?_, ?_, fold_loss_point, ObeliskV6.Analysis.FoldBit.loss_zero_one⟩
  · rw [hv 0 (by decide)]; norm_num [ObeliskV6.Fusion.vec2, ObeliskV6.Fusion.FusionRing.ofChecks,
      ObeliskV6.Fusion.vecTable]
  · rw [hv 1 (by decide)]; norm_num [ObeliskV6.Fusion.vec2, ObeliskV6.Fusion.FusionRing.ofChecks,
      ObeliskV6.Fusion.vecTable]

theorem fold_loss_is_bit_minus_entropy {p : Fin 2 → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : p 0 + p 1 = 1) :
    loss forget p = log 2 - ent p :=
  fold_loss_two hp h1

/-! ## Plancherel information -/

/-- The Plancherel law of squared sizes `d2` with total `D`. -/
def plancherel {ι : Type*} (d2 : ι → ℝ) (D : ℝ) : ι → ℝ := fun x => d2 x / D

/-- Shannon entropy of the Plancherel law is its average of `log (D / d²)`. -/
theorem plancherel_ent_eq_mean {ι : Type*} [Fintype ι] (d2 : ι → ℝ) (D : ℝ)
    (_hd : ∀ x, 0 < d2 x) (_hD : 0 < D) :
    ent (plancherel d2 D) = ∑ x, plancherel d2 D x * log (D / d2 x) := by
  unfold ent
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [plancherel, negMulLog]
  rw [show D / d2 x = (d2 x / D)⁻¹ by rw [inv_div], Real.log_inv]; ring

/-- Ising: Plancherel law `(1/4, 1/4, 1/2)`, entropy `(3/2) log 2`. -/
theorem ising_plancherel :
    ent (plancherel (fun x : Fin 3 => ![1, 1, 2] x) 4) = (3 / 2) * log 2 := by
  simp only [ent, plancherel, Fin.sum_univ_three, negMulLog]
  norm_num
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp only [Real.log_inv, one_div, h4]
  ring

/-- A pointed ring with `n` labels: Plancherel law uniform, entropy `log n`. -/
theorem pointed_plancherel (n : ℕ) (hn : 0 < n) :
    ent (plancherel (fun _ : Fin n => (1 : ℝ)) n) = log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [plancherel_ent_eq_mean _ _ (fun _ => one_pos) hn']
  simp only [plancherel, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The diagonal law on two copies of the labels: both rims read the same label. -/
def diagonal {ι : Type*} [DecidableEq ι] (q : ι → ℝ) : ι × ι → ℝ :=
  fun z => if z.1 = z.2 then q z.1 else 0

/-- **What one rim reads of the other is the entropy of the label law.** For a law `q` with
positive entries and total one, the diagonal law has shared information `H(q)`. -/
theorem diagonal_shared {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (hq : ∀ x, 0 < q x)
    (h1 : ∑ x, q x = 1) : sharedInfo (diagonal q) = ent q := by
  have hrow : ∀ i, rowTot (diagonal q) i = q i := by
    intro i; simp [rowTot, diagonal]
  have hcol : ∀ j, colTot (diagonal q) j = q j := by
    intro j; simp [colTot, diagonal, eq_comm]
  have hg : grand (diagonal q) = 1 := by
    simp only [grand, diagonal, Fintype.sum_prod_type]
    simp [h1]
  unfold sharedInfo relEnt ent
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [diagonal, productPart, hrow, hcol, hg, ite_true, div_one, negMulLog]
    rw [show q i / (q i * q i) = (q i)⁻¹ by field_simp [(hq i).ne'], Real.log_inv]; ring
  · intro j _ hj; simp [diagonal, Ne.symm hj]
  · simp

end

end ObeliskV6.Analysis.Information.EntropicOrder
