import Mathlib
import ObeliskV6.Analysis.Information.Shannon

/-!
# Across the boundary: heat splits into the information the boundary creates plus two one-sided
# relative entropies; the static form

Mathlib. Natural logarithms. **Reading:** a mode crossing a weak bond between two baths is read as a
binary law on each side (occupation `f_L` on the left, `f_R` on the right) and a transmission `T`
(`R = 1 − T` reflected). This adds a law and a scattering model, which the invariants do not give.

**Per mode** (`seam_split`). With `a = T f_L + R f_R`, `b = R f_L + T f_R` (the outgoing laws),
`T (f_L − f_R)(logit f_L − logit f_R)
   = [h(a) + h(b) − h(f_L) − h(f_R)] + D(b ‖ f_L) + D(a ‖ f_R)`,
with `h` the binary entropy and `D` the binary relative entropy. The left side is the entropy
production of the mode (transmission times the Jeffreys divergence of the two baths). The bracket is
the mutual information the bond creates between the two sides; the two relative entropies are how
far each outgoing law is from the bath it enters. `seam_split_nonneg`: the left side is `≥ 0`;
`seam_split_equal`: it is `0` when the two baths are equal. This is the per-mode form of
Esposito–Lindenberg–Van den Broeck, New J. Phys. 12, 013013 (2010), as used in
`engine/seam/seam_fermion.py` (residual `1e−15` there; exact here).

**Static form** (`static_seam`). For any law `P` on `I × J` with positive entries, any positive
reference `Λ` on `I × J`:
`I(P) = D(P ‖ Λ) − D(P_I ⊗ P_J ‖ Λ) + Σ (P − P_I ⊗ P_J) log Λ`.
When `Λ ∝ exp(−β (h_I + h_J + h_seam))` the separable parts of `log Λ` give nothing (the product
of margins has the same margins as `P`), and the last term is `β(⟨h_seam⟩_{P_I⊗P_J} − ⟨h_seam⟩_P)`
(`static_seam_gibbs`): the information shared across a cut is the seam-energy shift plus the
difference of the two distances to equilibrium.

Sources: obelisk-v5 era `~/Developer/seam-bridge/seam_fermion.py`, `NOTES.md` (8 Dec); v6 copy
`engine/seam/seam_fermion.py`.
-/

namespace ObeliskV6.Analysis.Information.SeamSplit

open Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

/-- Binary relative entropy `D(b ‖ f)`. -/
def klBin (b f : ℝ) : ℝ := b * log (b / f) + (1 - b) * log ((1 - b) / (1 - f))

/-- `logit f = log f − log (1 − f)`. -/
def logit (f : ℝ) : ℝ := log f - log (1 - f)

theorem binEntropy_eq' (p : ℝ) : binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]; ring

theorem pos_comb {T u v : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 < T * u + (1 - T) * v := by
  rcases hT0.lt_or_eq with h | h
  · have := mul_pos h hu
    have := mul_nonneg (sub_nonneg.2 hT1) hv.le
    linarith
  · rw [← h]; simpa using hv

theorem convex_mem {T x y : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) : 0 < T * x + (1 - T) * y ∧ T * x + (1 - T) * y < 1 := by
  refine ⟨pos_comb hT0 hT1 hx hy, ?_⟩
  have := pos_comb hT0 hT1 (by linarith : 0 < 1 - x) (by linarith : 0 < 1 - y)
  linarith

/-- **Heat across the boundary = information created + two one-sided relative entropies.** -/
theorem seam_split {T fL fR : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hL : 0 < fL) (hL1 : fL < 1)
    (hR : 0 < fR) (hR1 : fR < 1) :
    T * (fL - fR) * (logit fL - logit fR) =
      (binEntropy (T * fL + (1 - T) * fR) + binEntropy ((1 - T) * fL + T * fR)
        - binEntropy fL - binEntropy fR)
      + klBin ((1 - T) * fL + T * fR) fL + klBin (T * fL + (1 - T) * fR) fR := by
  obtain ⟨ha, ha1⟩ := convex_mem hT0 hT1 hL hL1 hR hR1
  obtain ⟨hb, hb1⟩ := convex_mem (T := 1 - T) (by linarith) (by linarith) hL hL1 hR hR1
  simp only [sub_sub_cancel] at hb hb1
  set a := T * fL + (1 - T) * fR with ha_def
  set b := (1 - T) * fL + T * fR with hb_def
  unfold klBin logit
  rw [binEntropy_eq', binEntropy_eq', binEntropy_eq', binEntropy_eq',
    log_div hb.ne' hL.ne', log_div (by linarith) (by linarith),
    log_div ha.ne' hR.ne', log_div (by linarith) (by linarith)]
  have e1 : 1 - b = (1 - T) * (1 - fL) + T * (1 - fR) := by rw [hb_def]; ring
  have e2 : 1 - a = T * (1 - fL) + (1 - T) * (1 - fR) := by rw [ha_def]; ring
  rw [ha_def, hb_def] at *
  ring

/-- The entropy production of a mode is never negative. -/
theorem seam_split_nonneg {T fL fR : ℝ} (hT0 : 0 ≤ T) (hL : 0 < fL) (hL1 : fL < 1)
    (hR : 0 < fR) (hR1 : fR < 1) : 0 ≤ T * (fL - fR) * (logit fL - logit fR) := by
  rw [mul_assoc]
  apply mul_nonneg hT0
  unfold logit
  rcases le_total fR fL with h | h
  · apply mul_nonneg (by linarith)
    have h1 := Real.log_le_log hR h
    have h2 := Real.log_le_log (by linarith : 0 < 1 - fL) (by linarith : 1 - fL ≤ 1 - fR)
    linarith
  · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    have h1 := Real.log_le_log hL h
    have h2 := Real.log_le_log (by linarith : 0 < 1 - fR) (by linarith : 1 - fR ≤ 1 - fL)
    linarith

/-- Equal baths: no heat, no information created. -/
theorem seam_split_equal (T f : ℝ) : T * (f - f) * (logit f - logit f) = 0 := by ring

/-! ## The static form -/

section Static

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The product of the margins of a law of total one. -/
def margProd (P : I × J → ℝ) : I × J → ℝ := fun z => rowTot P z.1 * colTot P z.2

theorem productPart_of_grand_one {P : I × J → ℝ} (h : grand P = 1) : productPart P = margProd P := by
  funext z; simp [productPart, margProd, h]

/-- Summing a separable function against a pattern sees only its margins. -/
theorem sum_separable (f : I × J → ℝ) (g : I → ℝ) (h : J → ℝ) :
    ∑ z, f z * (g z.1 + h z.2) = ∑ i, rowTot f i * g i + ∑ j, colTot f j * h j := by
  simp only [mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type, rowTot, colTot,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

theorem rowTot_margProd {P : I × J → ℝ} (h : grand P = 1) (i : I) :
    rowTot (margProd P) i = rowTot P i := by
  have hc : ∑ j, colTot P j = 1 := by
    rw [← h]; simp only [colTot, grand, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp only [rowTot, margProd]; rw [← Finset.mul_sum]
  change rowTot P i * ∑ j, colTot P j = rowTot P i
  rw [hc, mul_one]

theorem colTot_margProd {P : I × J → ℝ} (h : grand P = 1) (j : J) :
    colTot (margProd P) j = colTot P j := by
  have hr : ∑ i, rowTot P i = 1 := by
    rw [← h]; simp only [rowTot, grand, Fintype.sum_prod_type]
  simp only [colTot, margProd]; rw [← Finset.sum_mul]
  change (∑ i, rowTot P i) * colTot P j = colTot P j
  rw [hr, one_mul]

theorem relEnt_pos_eq {p q : I × J → ℝ} (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z) :
    relEnt p q = ∑ z, p z * log (p z) - ∑ z, p z * log (q z) := by
  unfold relEnt; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [log_div (hp z).ne' (hq z).ne']; ring

theorem margProd_pos {P : I × J → ℝ} (hP : ∀ z, 0 < P z) (z : I × J) : 0 < margProd P z :=
  mul_pos (lt_of_lt_of_le (hP z) (le_rowTot (fun z => (hP z).le) z))
    (lt_of_lt_of_le (hP z) (le_colTot (fun z => (hP z).le) z))

/-- Against `log` of the product of margins, a law and that product cannot be told apart. -/
theorem sum_log_margProd {P : I × J → ℝ} (hP : ∀ z, 0 < P z) (h1 : grand P = 1) :
    ∑ z, P z * log (margProd P z) = ∑ z, margProd P z * log (margProd P z) := by
  have hr : ∀ z : I × J, 0 < rowTot P z.1 := fun z =>
    lt_of_lt_of_le (hP z) (le_rowTot (fun z => (hP z).le) z)
  have hc : ∀ z : I × J, 0 < colTot P z.2 := fun z =>
    lt_of_lt_of_le (hP z) (le_colTot (fun z => (hP z).le) z)
  have hl : ∀ z : I × J, log (margProd P z) = log (rowTot P z.1) + log (colTot P z.2) :=
    fun z => log_mul (hr z).ne' (hc z).ne'
  simp_rw [hl]
  rw [sum_separable P (fun i => log (rowTot P i)) (fun j => log (colTot P j)),
    sum_separable (margProd P) (fun i => log (rowTot P i)) (fun j => log (colTot P j))]
  simp only [rowTot_margProd h1, colTot_margProd h1]

/-- **The static seam identity**, for any positive reference `Λ`:
`I(P) = D(P ‖ Λ) − D(P_I ⊗ P_J ‖ Λ) + Σ (P − P_I ⊗ P_J) log Λ`. -/
theorem static_seam {P Λ : I × J → ℝ} (hP : ∀ z, 0 < P z) (h1 : grand P = 1)
    (hΛ : ∀ z, 0 < Λ z) :
    sharedInfo P = relEnt P Λ - relEnt (margProd P) Λ
      + ∑ z, (P z - margProd P z) * log (Λ z) := by
  unfold sharedInfo
  rw [productPart_of_grand_one h1, relEnt_pos_eq hP (margProd_pos hP), relEnt_pos_eq hP hΛ,
    relEnt_pos_eq (margProd_pos hP) hΛ, sum_log_margProd hP h1]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Gibbs reference.** With `log Λ = −β (h_I + h_J + h_seam) − log Z`, the separable parts and the
normalisation give nothing, and the information shared across the cut is the seam-energy shift
plus the difference of two distances to equilibrium. -/
theorem static_seam_gibbs {P Λ : I × J → ℝ} (hP : ∀ z, 0 < P z) (h1 : grand P = 1)
    (hΛ : ∀ z, 0 < Λ z) (β logZ : ℝ) (hI : I → ℝ) (hJ : J → ℝ) (hS : I × J → ℝ)
    (hlog : ∀ z, log (Λ z) = -β * (hI z.1 + hJ z.2 + hS z) - logZ) :
    sharedInfo P = β * (∑ z, margProd P z * hS z - ∑ z, P z * hS z)
      + relEnt P Λ - relEnt (margProd P) Λ := by
  rw [static_seam hP h1 hΛ]
  have hsep : ∀ f : I × J → ℝ, ∑ z, f z * log (Λ z) =
      -β * (∑ i, rowTot f i * hI i + ∑ j, colTot f j * hJ j) - β * ∑ z, f z * hS z
        - logZ * grand f := by
    intro f
    have e : ∀ z, f z * log (Λ z) = -β * (f z * (hI z.1 + hJ z.2)) - β * (f z * hS z) - logZ * f z := by
      intro z; rw [hlog z]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_separable, grand]
  have hgM : grand (margProd P) = 1 := by
    have : ∑ i, rowTot (margProd P) i = grand (margProd P) := by
      simp only [rowTot, grand, Fintype.sum_prod_type]
    rw [← this]; simp only [rowTot_margProd h1]
    rw [← h1]; simp only [rowTot, grand, Fintype.sum_prod_type]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hsep P, hsep (margProd P), hgM, h1]
  simp only [rowTot_margProd h1, colTot_margProd h1]
  ring

end Static

end

end ObeliskV6.Analysis.Information.SeamSplit
