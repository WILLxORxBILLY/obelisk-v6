import ObeliskV6.Analysis.Substrate.CliffordForgettingDefect

/-!
# The forgetting bounds without fixed frames: singular values, measure and prepare, trace distance

Mathlib (`ObeliskV6.Analysis.Substrate`). Continues `CliffordMultiplierChannel`
(`diagonal_nuclear_iff`, the first-order bound in one fixed pair of frames) and
`CliffordForgettingDefect` (the measured Choi gap `sup_Π tr (Π (J_L − J_{E₁}))`).

**Proved.**
* `measuredGap_eq_pos`, `measuredGap_eq_half_traceNorm`: for Hermitian `A − B`, the measured gap
  `sup_Π tr (Π (A − B))` over orthogonal projections is the positive spectral mass
  `Σ_i (λ_i(A − B))_+`, attained by the positive spectral projection; when `tr A = tr B` it is
  half the trace distance `‖A − B‖₁ / 2` (`traceNorm`: `Σ_i |λ_i|`).
* `forgetting_defect_traceNorm`: the forgetting defect of `E₁` is a trace distance: over all
  CPTP maps `L` on the cube carrier the least `‖J_L − J_{E₁}‖₁ / 2` is
  `E[(−1 − T)_+] = ((2m + 1) C(2m, m) / 4^m − 1) / 2`, attained by the positive-part channel.
* `SVD.nuclearNorm`: `Σ_k σ_k`, `σ_k = √λ_k(MᵀM)`, from the eigenbasis `U` of `MᵀM`
  (`M = (MU) Uᵀ`, the columns of `MU` orthogonal with squared norms `λ_k`).
  `SVD.pairing_le_nuclearNorm` and `SVD.exists_pairing_eq_nuclearNorm` (`isGreatest_pairing`):
  it is the greatest `Tr (Oᵀ M)` over orthogonal `O`; the maximizer completes the left singular
  vectors `M e_k / σ_k` to an orthonormal basis.
* `SVD.pairing_le_one`, `SVD.nuclearNorm_firstMatrix_le`: necessity in any pair of frames, with
  the full (off-diagonal) first-order table `M_ij = (1/N) tr (Γᶠ_i L(Γᴰ_j))`: a CPTP map erasing
  every higher input word has `‖M‖_* ≤ 1`. The output frame rotated by an orthogonal `O`
  (`SVD.rotate`) is again a balanced frame, and the diagonal bound applies there.
* `SVD.mpChannel_cptp`, `SVD.mpChannel_measure_prepare`, `SVD.mpChannel_first`,
  `SVD.mpChannel_erases`: the map `X ↦ (1/N)(tr X · 1 + Σ_k tr (Γᴰ(v_k) X) Γᶠ(w_k))` with
  `‖v_k‖ ≤ 1`, `‖w_k‖ ≤ σ_k`, `Σ σ_k ≤ 1` is CPTP; it measures the binary effects
  `(1 ± Γᴰ(v_k)) / 2` and prepares `(σ_k ± Γᶠ(w_k)) / N`, mixed with the completely depolarizing
  channel at weight `1 − Σ σ_k`; its table is `Σ_k w_k v_kᵀ` and it erases every higher word.
* `SVD.first_order_nuclear_iff`: on a word-traceless input frame and any output frame, `M` is the
  first-order table of a CPTP map erasing every higher input word iff `‖M‖_* ≤ 1`;
  `SVD.measure_prepare_attains`: the measure-and-prepare channel of the SVD of `M`
  (`v_k = e_k`, `w_k = M e_k`, weights `σ_k`) realizes every such `M`.
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

section TraceDistance

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The trace norm `‖H‖₁ = Σ_i |λ_i(H)|` of a Hermitian matrix. -/
def traceNorm {H : Mat κ} (hH : H.IsHermitian) : ℝ := ∑ i, |hH.eigenvalues i|

theorem tr_mul_diagonal (R : Mat κ) (f : κ → ℝ) :
    tr (R * diagonal (fun i => (f i : ℂ))) = ∑ i, (R i i).re * f i := by
  unfold tr
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re]

theorem proj_diag_re_mem {R : Mat κ} (hR : IsProj R) (i : κ) :
    0 ≤ (R i i).re ∧ (R i i).re ≤ 1 := by
  set f : κ → ℝ := fun j => if j = i then 1 else 0
  have hE : (diagonal (fun j => (f j : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro j
    simp only [f]
    split_ifs <;> simp
  have hval : tr (R * diagonal (fun j => (f j : ℂ))) = (R i i).re := by
    rw [tr_mul_diagonal]
    simp [f]
  have htr : tr (diagonal (fun j => (f j : ℂ))) = 1 := by
    unfold tr
    simp [Matrix.trace_diagonal, f]
  have h0 := tr_proj_mul_nonneg hR hE
  have h1 := tr_proj_mul_le hR hE
  rw [hval] at h0 h1
  exact ⟨h0, htr ▸ h1⟩

theorem tr_proj_mul_diagonal_le {R : Mat κ} (hR : IsProj R) (f : κ → ℝ) :
    tr (R * diagonal (fun i => (f i : ℂ))) ≤ ∑ i, max 0 (f i) := by
  rw [tr_mul_diagonal]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h0, h1⟩ := proj_diag_re_mem hR i
  rcases le_total 0 (f i) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

variable {H : Mat κ} (hH : H.IsHermitian)

/-- The eigenvector unitary as a matrix. -/
abbrev eU : Mat κ := (hH.eigenvectorUnitary : Mat κ)

theorem eU_star_mul : star (eU hH) * eU hH = 1 := Unitary.coe_star_mul_self _
theorem eU_mul_star : eU hH * star (eU hH) = 1 := Unitary.coe_mul_star_self _

theorem H_spectral : H = eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (eU hH) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

theorem conj_proj {Q : Mat κ} (hQ : IsProj Q) : IsProj (star (eU hH) * Q * eU hH) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star _), star_star,
      hQ.1, star_eq_conjTranspose, mul_assoc]
  · calc star (eU hH) * Q * eU hH * (star (eU hH) * Q * eU hH)
        = star (eU hH) * Q * (eU hH * star (eU hH)) * Q * eU hH := by simp only [mul_assoc]
      _ = star (eU hH) * Q * eU hH := by rw [eU_mul_star, mul_one, mul_assoc _ Q Q, hQ.2]

/-- Every projection's bias against a Hermitian `H` is at most its positive spectral mass. -/
theorem tr_proj_mul_le_pos {Q : Mat κ} (hQ : IsProj Q) :
    tr (Q * H) ≤ ∑ i, max 0 (hH.eigenvalues i) := by
  have h := tr_proj_mul_diagonal_le (conj_proj hH hQ) hH.eigenvalues
  calc tr (Q * H) = tr (star (eU hH) * Q * eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ))) := by
        rw [show Q * H = Q * (eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (eU hH))
          from congrArg _ (H_spectral hH)]
        rw [show Q * (eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (eU hH)) =
          (Q * eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ))) * star (eU hH) by
            simp only [mul_assoc], tr_mul_comm]
        simp only [mul_assoc]
    _ ≤ _ := h

/-- The positive spectral projection of `H`. -/
def posProj : Mat κ :=
  eU hH * diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0) * star (eU hH)

theorem posProj_proj : IsProj (posProj hH) := by
  have hd : (diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0))ᴴ =
      diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : 0 < hH.eigenvalues i <;> simp [h]
  refine ⟨?_, ?_⟩
  · unfold posProj
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star _), star_star, hd,
      star_eq_conjTranspose, mul_assoc]
  · unfold posProj
    calc _ = eU hH * diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0) *
          (star (eU hH) * eU hH) *
          diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0) * star (eU hH) := by
          simp only [mul_assoc]
      _ = _ := by
        rw [eU_star_mul, mul_one, mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        split_ifs <;> simp

theorem tr_posProj_mul : tr (posProj hH * H) = ∑ i, max 0 (hH.eigenvalues i) := by
  have : posProj hH * H = eU hH * diagonal (fun i => ((max 0 (hH.eigenvalues i) : ℝ) : ℂ)) *
      star (eU hH) := by
    rw [show posProj hH * H = posProj hH *
        (eU hH * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (eU hH))
      from congrArg _ (H_spectral hH)]
    unfold posProj
    calc _ = eU hH * diagonal (fun i => if 0 < hH.eigenvalues i then (1 : ℂ) else 0) *
          (star (eU hH) * eU hH) * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (eU hH) := by
          simp only [mul_assoc]
      _ = _ := by
        rw [eU_star_mul, mul_one, mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        split_ifs with h
        · rw [max_eq_right h.le]; simp
        · rw [max_eq_left (not_lt.mp h)]; simp
  rw [this, tr_mul_comm, ← mul_assoc, eU_star_mul, one_mul]
  unfold tr
  simp [Matrix.trace_diagonal, Complex.re_sum]

/-- **The measured gap is the positive spectral mass.** For Hermitian `A`, `B`,
`sup_Π tr (Π (A − B)) = Σ_i (λ_i(A − B))_+`, attained by the positive spectral projection. -/
theorem measuredGap_eq_pos {A B : Mat κ} (hAB : (A - B).IsHermitian) :
    measuredGap A B = ∑ i, max 0 (hAB.eigenvalues i) := by
  apply le_antisymm
  · exact measuredGap_le fun Q hQ => tr_proj_mul_le_pos hAB hQ
  · rw [← tr_posProj_mul hAB]
    exact le_measuredGap (posProj_proj hAB) fun Q hQ => tr_proj_mul_le_pos hAB hQ

theorem sum_eigenvalues_eq_tr : (∑ i, hH.eigenvalues i) = tr H := by
  unfold tr
  rw [hH.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

/-- **The measured gap is half the trace distance.** For Hermitian `A`, `B` with
`tr A = tr B`, `sup_Π tr (Π (A − B)) = ‖A − B‖₁ / 2`. -/
theorem measuredGap_eq_half_traceNorm {A B : Mat κ} (hAB : (A - B).IsHermitian)
    (htr : tr A = tr B) : measuredGap A B = traceNorm hAB / 2 := by
  rw [measuredGap_eq_pos, traceNorm]
  have h0 : (∑ i, hAB.eigenvalues i) = 0 := by
    rw [sum_eigenvalues_eq_tr, tr_sub, htr, sub_self]
  have hpt : ∀ x : ℝ, max 0 x = (|x| + x) / 2 := by
    intro x
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h0, add_zero]

end TraceDistance

namespace SVD

/-! ## Singular values of a real matrix -/

section Nuclear

variable {d : Nat}

/-- Real `d × d` matrices: first-order transfer tables. -/
abbrev RMat (d : Nat) := Matrix (Fin d) (Fin d) ℝ

/-- The Frobenius pairing `Σ_{i,j} O_ij M_ij`. -/
def pairing (O M : RMat d) : ℝ := ∑ i, ∑ j, O i j * M i j

theorem pairing_eq_trace (O M : RMat d) : pairing O M = (Oᵀ * M).trace := by
  simp only [pairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem gram_psd (M : RMat d) : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M

/-- The eigenvalues of `MᵀM`. -/
abbrev gramEig (M : RMat d) (k : Fin d) : ℝ := (gram_psd M).1.eigenvalues k

theorem gramEig_nonneg (M : RMat d) (k : Fin d) : 0 ≤ gramEig M k :=
  (gram_psd M).eigenvalues_nonneg k

/-- The singular values `σ_k = √λ_k(MᵀM)`. -/
def singular (M : RMat d) (k : Fin d) : ℝ := Real.sqrt (gramEig M k)

/-- The nuclear norm `‖M‖_* = Σ_k σ_k`. -/
def nuclearNorm (M : RMat d) : ℝ := ∑ k, singular M k

theorem singular_sq (M : RMat d) (k : Fin d) : singular M k ^ 2 = gramEig M k :=
  Real.sq_sqrt (gramEig_nonneg M k)

theorem gram_entry (P : RMat d) (k l : Fin d) : (Pᵀ * P) k l = ∑ i, P i k * P i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

theorem col_sq_of_orth (P : RMat d) (hP : Pᵀ * P = 1) (k : Fin d) : (∑ i, P i k ^ 2) = 1 := by
  have h := gram_entry P k k
  rw [hP, Matrix.one_apply_eq] at h
  rw [h]
  simp [sq]

/-- The right singular frame `U` (an orthonormal eigenbasis of `MᵀM`, as columns). -/
def rU (M : RMat d) : RMat d := ((gram_psd M).1.eigenvectorUnitary : RMat d)

set_option maxRecDepth 4000 in
theorem rU_tmul (M : RMat d) : (rU M)ᵀ * rU M = 1 := by
  have h : star (rU M) * rU M = 1 :=
    Unitary.star_mul_self_of_mem (gram_psd M).1.eigenvectorUnitary.2
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

set_option maxRecDepth 4000 in
theorem rU_mult (M : RMat d) : rU M * (rU M)ᵀ = 1 := by
  have h : rU M * star (rU M) = 1 :=
    Unitary.mul_star_self_of_mem (gram_psd M).1.eigenvectorUnitary.2
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- `W = M U`, whose columns `M e_k` are the unnormalized left singular vectors. -/
def rW (M : RMat d) : RMat d := M * rU M

set_option maxRecDepth 4000 in
theorem rW_gram (M : RMat d) : (rW M)ᵀ * rW M = diagonal (gramEig M) := by
  have h := (gram_psd M).1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  change star (rU M) * (Mᴴ * M) * rU M = _ at h
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial (rU M)] at h
  rw [rW, transpose_mul, ← conjTranspose_eq_transpose_of_trivial M,
    show (rU M)ᵀ * Mᴴ * (M * rU M) = (rU M)ᵀ * (Mᴴ * M) * rU M by simp only [mul_assoc], h]
  rfl

theorem rW_col (M : RMat d) (k l : Fin d) :
    (∑ i, rW M i k * rW M i l) = if k = l then gramEig M k else 0 := by
  rw [← gram_entry, rW_gram, Matrix.diagonal_apply]

theorem rW_col_sq (M : RMat d) (k : Fin d) : (∑ i, rW M i k * rW M i k) = gramEig M k := by
  rw [rW_col, ite_eq_left rfl]

theorem M_eq_rW (M : RMat d) : M = rW M * (rU M)ᵀ := by
  rw [rW, mul_assoc, rU_mult, mul_one]

theorem pairing_eq_cols (O M : RMat d) :
    pairing O M = ∑ k, ∑ i, (O * rU M) i k * rW M i k := by
  rw [pairing_eq_trace]
  conv_lhs => rw [M_eq_rW M]
  rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← transpose_mul]
  generalize O * rU M = P
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- **The nuclear norm bounds every orthogonal pairing.** -/
theorem pairing_le_nuclearNorm (M O : RMat d) (hO : Oᵀ * O = 1) :
    pairing O M ≤ nuclearNorm M := by
  rw [pairing_eq_cols, nuclearNorm]
  have hP : (O * rU M)ᵀ * (O * rU M) = 1 := by
    rw [transpose_mul, mul_assoc, ← mul_assoc Oᵀ, hO, one_mul, rU_tmul]
  apply Finset.sum_le_sum
  intro k _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => (O * rU M) i k)
    (fun i => rW M i k)
  have h2 : (∑ i, rW M i k ^ 2) = gramEig M k := by
    rw [← rW_col_sq]; simp [sq]
  rw [col_sq_of_orth _ hP, h2, Real.sqrt_one, one_mul] at hcs
  exact hcs

/-- **The nuclear norm is attained by an orthogonal pairing.** The left singular vectors
`M e_k / σ_k` (`σ_k ≠ 0`) are orthonormal; any orthonormal completion `b` gives `O = B Uᵀ`. -/
theorem exists_pairing_eq_nuclearNorm (M : RMat d) :
    ∃ O : RMat d, Oᵀ * O = 1 ∧ pairing O M = nuclearNorm M := by
  classical
  set σ := singular M
  let s : Set (Fin d) := {k | σ k ≠ 0}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun k => WithLp.toLp 2 (fun i => (σ k)⁻¹ * rW M i k)
  have hinner : ∀ k l, inner ℝ (v k) (v l) = (σ k)⁻¹ * (σ l)⁻¹ * ∑ i, rW M i k * rW M i l := by
    intro k l
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    show inner ℝ (v k) (v l) = _
    rw [hinner, rW_col]
    simp only [Subtype.mk.injEq]
    split_ifs with h
    · subst h
      rw [← singular_sq]
      have : σ k ≠ 0 := hk
      show (σ k)⁻¹ * (σ k)⁻¹ * σ k ^ 2 = 1
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let B : RMat d := Matrix.of fun i k => b k i
  have hB : Bᵀ * B = 1 := by
    ext k l
    have h := orthonormal_iff_ite.mp b.orthonormal k l
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    rw [gram_entry, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [B, Matrix.of_apply]; ring
  refine ⟨B * (rU M)ᵀ, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc Bᵀ, hB, one_mul, rU_mult]
  · rw [pairing_eq_cols, nuclearNorm]
    have hBU : B * (rU M)ᵀ * rU M = B := by rw [mul_assoc, rU_tmul, mul_one]
    rw [hBU]
    apply Finset.sum_congr rfl
    intro k _
    simp only [B, Matrix.of_apply]
    by_cases hk : σ k = 0
    · have h0 : gramEig M k = 0 := by rw [← singular_sq]; rw [show singular M k = 0 from hk]; ring
      have hz : ∀ i, rW M i k = 0 := by
        have h := rW_col_sq M k
        rw [h0] at h
        intro i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_self_nonneg (rW M i k))).mp h i (Finset.mem_univ _))
      simp [hz, show singular M k = 0 from hk]
    · have hbk : b k = v k := hb k hk
      rw [hbk]
      simp only [v]
      have h := rW_col_sq M k
      rw [← singular_sq] at h
      calc (∑ i, (WithLp.toLp 2 (fun i => (σ k)⁻¹ * rW M i k) : EuclideanSpace ℝ (Fin d)) i *
            rW M i k) = (σ k)⁻¹ * ∑ i, rW M i k * rW M i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = σ k := by
          rw [h]
          show (σ k)⁻¹ * σ k ^ 2 = σ k
          field_simp

/-- **Singular values against the dual form.** `Σ_k σ_k` is the greatest orthogonal pairing
`Tr (Oᵀ M)`. -/
theorem isGreatest_pairing (M : RMat d) :
    IsGreatest {x | ∃ O : RMat d, Oᵀ * O = 1 ∧ pairing O M = x} (nuclearNorm M) := by
  obtain ⟨O, hO, h⟩ := exists_pairing_eq_nuclearNorm M
  exact ⟨⟨O, hO, h⟩, by rintro x ⟨O', hO', rfl⟩; exact pairing_le_nuclearNorm M O' hO'⟩

end Nuclear

/-! ## Choi matrices of measure-and-prepare maps -/

section MeasurePrepare

universe u
variable {ι : Type u} [Fintype ι]

theorem fromChoi_add_apply (J₁ J₂ : Mat (ι × ι)) (X : Mat ι) :
    fromChoi (J₁ + J₂) X = fromChoi J₁ X + fromChoi J₂ X := by
  ext k l
  simp [fromChoi, mul_add, Finset.sum_add_distrib]

theorem fromChoi_smul_apply (r : ℝ) (J : Mat (ι × ι)) (X : Mat ι) :
    fromChoi (r • J) X = r • fromChoi J X := by
  ext k l
  simp only [fromChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem fromChoi_sum_apply {K : Type*} (s : Finset K) (J : K → Mat (ι × ι)) (X : Mat ι) :
    fromChoi (∑ k ∈ s, J k) X = ∑ k ∈ s, fromChoi (J k) X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k l
    simp [fromChoi]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fromChoi_add_apply, ih]

/-- The Choi matrix `Eᵀ ⊗ ρ` is the map `X ↦ tr (E X) ρ`: measure `E`, prepare `ρ`. -/
theorem fromChoi_kron_apply (E ρ X : Mat ι) : fromChoi (Eᵀ ⊗ₖ ρ) X = (E * X).trace • ρ := by
  ext k l
  simp only [fromChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end MeasurePrepare

/-! ## First-order transfer tables of channels, in any pair of frames -/

section Channel

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : Nat}
variable (D F : BalancedData d ι)

/-- The full first-order transfer table `M_ij = (1/N) tr (Γᶠ_i L(Γᴰ_j))`, off-diagonal entries
included. -/
def firstMatrix (L : ChannelMap ι) : RMat d :=
  Matrix.of fun i j => (Fintype.card ι : ℝ)⁻¹ * tr (gen F i * L (gen D j))

/-- `L` erases every higher input word of the frame `D`. -/
def ErasesHigher (L : ChannelMap ι) : Prop :=
  ∀ a : Mask d, Higher a → L ((word (gen D) a)ᴴ) = 0

omit [Nonempty ι] in
theorem gamma_expand (x : Contrast d) : D.gamma x = ∑ i, x i • gen D i := by
  conv_lhs => rw [← sum_axes x]
  rw [map_sum]
  simp only [map_smul, gen]

theorem dot_mulVec_orth (O : RMat d) (hO : Oᵀ * O = 1) (x : Contrast d) :
    dot (O *ᵥ x) (O *ᵥ x) = dot x x := by
  change (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hO, vecMul_one]

/-- The output frame rotated by an orthogonal `O`: again a balanced Clifford frame. -/
def rotate (O : RMat d) (hO : Oᵀ * O = 1) : BalancedData d ι where
  gamma := F.gamma ∘ₗ Matrix.toLin' O
  hermitian x := F.hermitian _
  square x := by
    rw [LinearMap.comp_apply, F.square, Matrix.toLin'_apply, dot_mulVec_orth O hO]
  trace_zero x := F.trace_zero _

omit [Nonempty ι] in
theorem gen_rotate (O : RMat d) (hO : Oᵀ * O = 1) (j : Fin d) :
    gen (rotate F O hO) j = ∑ i, O i j • gen F i := by
  change F.gamma (Matrix.toLin' O (axis j)) = _
  rw [Matrix.toLin'_apply, gamma_expand]
  simp only [axis, mulVec_single_one, Matrix.col_apply]

theorem transfer_rotate_single (L : ChannelMap ι) (O : RMat d) (hO : Oᵀ * O = 1) (j : Fin d) :
    transfer D (rotate F O hO) L (singletonMask j) = ∑ i, O i j * firstMatrix D F L i j := by
  rw [transfer_single, gen_rotate, Finset.sum_mul, tr_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, tr_smul, firstMatrix, Matrix.of_apply]
  ring

/-- **Necessity, every orthogonal pairing.** A CPTP map erasing every higher input word has
`Σ_ij O_ij M_ij ≤ 1` for every orthogonal `O`: rotate the output frame by `O` and apply the
diagonal first-order bound in the rotated pair of frames. -/
theorem pairing_le_one (L : ChannelMap ι) (hL : CPTP L) (hE : ErasesHigher D L)
    (O : RMat d) (hO : Oᵀ * O = 1) : pairing O (firstMatrix D F L) ≤ 1 := by
  have hb := channel_first_order_bound D (rotate F O hO) L hL
    (fun j => transfer D (rotate F O hO) L (singletonMask j)) (fun _ => rfl)
    (fun a ha => by rw [transfer, hE a ha, Matrix.mul_zero]; simp [tr])
  calc pairing O (firstMatrix D F L) = ∑ j, transfer D (rotate F O hO) L (singletonMask j) := by
        rw [pairing, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (transfer_rotate_single D F L O hO j).symm
    _ ≤ ∑ j, |transfer D (rotate F O hO) L (singletonMask j)| :=
        Finset.sum_le_sum fun j _ => le_abs_self _
    _ ≤ 1 := hb

/-- **Necessity, nuclear norm.** Every CPTP map erasing every higher input word has a
first-order transfer table of nuclear norm at most `1`, in any pair of frames. -/
theorem nuclearNorm_firstMatrix_le (L : ChannelMap ι) (hL : CPTP L) (hE : ErasesHigher D L) :
    nuclearNorm (firstMatrix D F L) ≤ 1 := by
  obtain ⟨O, hO, h⟩ := exists_pairing_eq_nuclearNorm (firstMatrix D F L)
  rw [← h]
  exact pairing_le_one D F L hL hE O hO

/-! ### The measure-and-prepare channel -/

variable {K : Type} [Fintype K]

/-- Choi matrix of `X ↦ (1/N)(tr X · 1 + Σ_k tr (Γᴰ(v_k) X) Γᶠ(w_k))`. -/
def mpChoi (v w : K → Contrast d) : Mat (ι × ι) :=
  (Fintype.card ι : ℝ)⁻¹ • ((1 : Mat ι) ⊗ₖ (1 : Mat ι) + ∑ k, (D.gamma (v k))ᵀ ⊗ₖ F.gamma (w k))

/-- The first-order measure-and-prepare map with input directions `v_k` and output
directions `w_k`. -/
def mpChannel (v w : K → Contrast d) : ChannelMap ι := fromChoi (mpChoi D F v w)

omit [Nonempty ι] in
theorem mpChannel_apply (v w : K → Contrast d) (X : Mat ι) :
    mpChannel D F v w X = (Fintype.card ι : ℝ)⁻¹ •
      (X.trace • (1 : Mat ι) + ∑ k, (D.gamma (v k) * X).trace • F.gamma (w k)) := by
  rw [mpChannel, mpChoi, fromChoi_smul_apply, fromChoi_add_apply, fromChoi_sum_apply]
  have h1 := fromChoi_kron_apply (1 : Mat ι) 1 X
  rw [transpose_one, one_mul] at h1
  rw [h1]
  simp_rw [fromChoi_kron_apply]

omit [Nonempty ι] in
theorem trace_gamma_mul (x y : Contrast d) :
    (D.gamma x * D.gamma y).trace = (((Fintype.card ι : ℝ) * dot x y : ℝ) : ℂ) := by
  have h := congrArg Matrix.trace (D.anticomm x y)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (D.gamma y), Matrix.trace_smul, Matrix.trace_one,
    Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination h / 2

theorem mpChannel_tp (v w : K → Contrast d) : TracePreserving (mpChannel D F v w) := by
  intro X
  rw [mpChannel_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, F.trace_zero, smul_zero, Finset.sum_const_zero, add_zero,
    Matrix.trace_one, smul_eq_mul, Complex.real_smul]
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero' (ι := ι)
  push_cast
  field_simp

omit [Nonempty ι] in
/-- **The measure-and-prepare decomposition.** With weights `σ_k`,
`1 ⊗ 1 + Σ_k Γ(v_k)ᵀ ⊗ Γ(w_k)` is `(1 − Σσ) 1 ⊗ 1` plus, for each `k`, half the sum over `±` of
`(1 ± Γᴰ(v_k))ᵀ ⊗ (σ_k ± Γᶠ(w_k))`: binary measurements of `Γᴰ(v_k)` followed by preparations. -/
theorem mpChoi_separable (σ : K → ℝ) (v w : K → Contrast d) :
    (1 : Mat ι) ⊗ₖ (1 : Mat ι) + ∑ k, (D.gamma (v k))ᵀ ⊗ₖ F.gamma (w k) =
      (1 - ∑ k, σ k) • ((1 : Mat ι) ⊗ₖ (1 : Mat ι)) +
        ∑ k, (1 / 2 : ℝ) • ((D.unnorm 1 (v k))ᵀ ⊗ₖ F.unnorm (σ k) (w k) +
          (D.unnorm 1 (-v k))ᵀ ⊗ₖ F.unnorm (σ k) (-w k)) := by
  have hk : ∀ k, (1 / 2 : ℝ) • ((D.unnorm 1 (v k))ᵀ ⊗ₖ F.unnorm (σ k) (w k) +
      (D.unnorm 1 (-v k))ᵀ ⊗ₖ F.unnorm (σ k) (-w k)) =
      σ k • ((1 : Mat ι) ⊗ₖ (1 : Mat ι)) + (D.gamma (v k))ᵀ ⊗ₖ F.gamma (w k) := by
    intro k
    simp only [BalancedData.unnorm, map_neg, one_smul]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.neg_apply, Complex.real_smul, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_neg]
    push_cast
    ring
  simp_rw [hk]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

theorem mpChoi_psd (σ : K → ℝ) (v w : K → Contrast d) (hσ : ∀ k, 0 ≤ σ k)
    (hv : ∀ k, dot (v k) (v k) ≤ 1) (hw : ∀ k, dot (w k) (w k) ≤ σ k ^ 2)
    (hsum : (∑ k, σ k) ≤ 1) : (mpChoi D F v w).PosSemidef := by
  rw [mpChoi, mpChoi_separable D F σ]
  refine PosSemidef.smul ?_ (inv_nonneg.mpr (BalancedData.card_pos (ι := ι)).le)
  have h11 : ((1 : Mat ι) ⊗ₖ (1 : Mat ι)).PosSemidef := PosSemidef.one.kronecker PosSemidef.one
  refine (h11.smul (by linarith)).add (posSemidef_sum _ fun k _ => ?_)
  refine PosSemidef.smul ?_ (by norm_num)
  have hDp := (D.unnorm_psd_iff 1 (v k)).mpr ⟨zero_le_one, by simpa using hv k⟩
  have hDm := (D.unnorm_psd_iff 1 (-v k)).mpr ⟨zero_le_one, by rw [dot_neg_neg]; simpa using hv k⟩
  have hFp := (F.unnorm_psd_iff (σ k) (w k)).mpr ⟨hσ k, hw k⟩
  have hFm := (F.unnorm_psd_iff (σ k) (-w k)).mpr ⟨hσ k, by rw [dot_neg_neg]; exact hw k⟩
  exact (hDp.transpose.kronecker hFp).add (hDm.transpose.kronecker hFm)

/-- **The measure-and-prepare channel is CPTP** whenever `‖v_k‖ ≤ 1`, `‖w_k‖ ≤ σ_k` and
`Σ σ_k ≤ 1`. -/
theorem mpChannel_cptp (σ : K → ℝ) (v w : K → Contrast d) (hσ : ∀ k, 0 ≤ σ k)
    (hv : ∀ k, dot (v k) (v k) ≤ 1) (hw : ∀ k, dot (w k) (w k) ≤ σ k ^ 2)
    (hsum : (∑ k, σ k) ≤ 1) : CPTP (mpChannel D F v w) :=
  ⟨cp_fromChoi_of_psd _ (mpChoi_psd D F σ v w hσ hv hw hsum), mpChannel_tp D F v w⟩

omit [Nonempty ι] in
/-- **Measure-and-prepare form.** The channel measures the binary effects `(1 ± Γᴰ(v_k)) / 2`
and prepares `(σ_k ± Γᶠ(w_k)) / N`, mixed with the completely depolarizing channel at weight
`1 − Σσ`. -/
theorem mpChannel_measure_prepare (σ : K → ℝ) (v w : K → Contrast d) (X : Mat ι) :
    mpChannel D F v w X = (Fintype.card ι : ℝ)⁻¹ • ((1 - ∑ k, σ k) • (X.trace • (1 : Mat ι)) +
      ∑ k, (1 / 2 : ℝ) • ((D.unnorm 1 (v k) * X).trace • F.unnorm (σ k) (w k) +
        (D.unnorm 1 (-v k) * X).trace • F.unnorm (σ k) (-w k))) := by
  rw [mpChannel, mpChoi, mpChoi_separable D F σ, fromChoi_smul_apply, fromChoi_add_apply,
    fromChoi_smul_apply, fromChoi_sum_apply]
  have h1 := fromChoi_kron_apply (1 : Mat ι) 1 X
  rw [transpose_one, one_mul] at h1
  rw [h1]
  simp_rw [fromChoi_smul_apply, fromChoi_add_apply, fromChoi_kron_apply]

theorem mpChannel_first (v w : K → Contrast d) :
    firstMatrix D F (mpChannel D F v w) = Matrix.of fun i j => ∑ k, w k i * v k j := by
  ext i j
  rw [firstMatrix, Matrix.of_apply, Matrix.of_apply, mpChannel_apply]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := card_ne_zero' (ι := ι)
  have hgen : ∀ k, (D.gamma (v k) * gen D j).trace = (((Fintype.card ι : ℝ) * v k j : ℝ) : ℂ) := by
    intro k
    rw [gen, trace_gamma_mul, dot_axis_right]
  have htr0 : (gen D j).trace = 0 := D.trace_zero _
  simp_rw [htr0, zero_smul, zero_add, hgen, Complex.coe_smul, mul_smul_comm, Finset.mul_sum,
    tr_smul, tr_sum, mul_smul_comm, tr_smul]
  have hF : ∀ k, tr (gen F i * F.gamma (w k)) = (Fintype.card ι : ℝ) * w k i := by
    intro k
    rw [gen, F.trace_pair, dot_axis_left]
  simp_rw [hF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp

/-- The measure-and-prepare channel erases every higher input word. -/
theorem mpChannel_erases (hD : WordTraceless D) (v w : K → Contrast d) :
    ErasesHigher D (mpChannel D F v w) := by
  intro a ha
  rw [mpChannel_apply]
  have h0 : ((word (gen D) a)ᴴ).trace = 0 := by
    have h := word_orthogonal D hD (zeroMask d) a
    rw [word_zero, one_mul, ite_eq_right (Ne.symm ha.1)] at h
    exact h
  have hk : ∀ k, (D.gamma (v k) * (word (gen D) a)ᴴ).trace = 0 := by
    intro k
    rw [gamma_expand, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [smul_mul_assoc, Matrix.trace_smul, ← word_single (gen D) j, word_orthogonal D hD,
      ite_eq_right (Ne.symm (ha.2 j)), smul_zero]
  simp [h0, hk]

/-- **The first-order nuclear criterion, in any pair of frames.** On a word-traceless input
frame `D` and any output frame `F`, a real `d × d` table `M` is the first-order transfer table of
a CPTP map erasing every higher input word iff `‖M‖_* ≤ 1`. The sufficient channel is the
measure-and-prepare channel built from the singular value decomposition: input directions the
right singular vectors `e_k`, output directions `M e_k`, weights `σ_k`. -/
theorem first_order_nuclear_iff (hD : WordTraceless D) (M : RMat d) :
    (∃ L : ChannelMap ι, CPTP L ∧ ErasesHigher D L ∧ firstMatrix D F L = M) ↔
      nuclearNorm M ≤ 1 := by
  constructor
  · rintro ⟨L, hL, hE, rfl⟩
    exact nuclearNorm_firstMatrix_le D F L hL hE
  · intro h
    refine ⟨mpChannel D F (fun k j => rU M j k) (fun k i => rW M i k),
      mpChannel_cptp D F (singular M) _ _ (fun k => Real.sqrt_nonneg _) (fun k => ?_)
        (fun k => ?_) h, mpChannel_erases D F hD _ _, ?_⟩
    · have := col_sq_of_orth (rU M) (rU_tmul M) k
      simp only [dot, ← sq]
      rw [this]
    · simp only [dot]
      rw [rW_col_sq, singular_sq]
    · rw [mpChannel_first]
      conv_rhs => rw [M_eq_rW M]
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Attainment by measure and prepare.** Every table with `‖M‖_* ≤ 1` is realized by the
explicit measure-and-prepare channel of its singular value decomposition. -/
theorem measure_prepare_attains (hD : WordTraceless D) (M : RMat d) (h : nuclearNorm M ≤ 1) :
    CPTP (mpChannel D F (fun k j => rU M j k) (fun k i => rW M i k)) ∧
      ErasesHigher D (mpChannel D F (fun k j => rU M j k) (fun k i => rW M i k)) ∧
      firstMatrix D F (mpChannel D F (fun k j => rU M j k) (fun k i => rW M i k)) = M := by
  refine ⟨mpChannel_cptp D F (singular M) _ _ (fun k => Real.sqrt_nonneg _) (fun k => ?_)
    (fun k => ?_) h, mpChannel_erases D F hD _ _, ?_⟩
  · have := col_sq_of_orth (rU M) (rU_tmul M) k
    simp only [dot, ← sq]
    rw [this]
  · simp only [dot]
    rw [rW_col_sq, singular_sq]
  · rw [mpChannel_first]
    conv_rhs => rw [M_eq_rW M]
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]

end Channel

end SVD

/-! ## The forgetting defect is half a trace distance -/

section Defect

open Obelisk.Substrate.CliffordCarrier.Cube

variable (d : Nat)

theorem J₁_hermitian : (J₁ d).IsHermitian := by
  rw [J₁_eq]
  exact spec_hermitian d _

theorem tr_J₁ : tr (J₁ d) = 1 :=
  normalizedChoi_trace _ (firstMap_tp _ _ (cube_wordTraceless d))

/-- For every CPTP `L` on the cube carrier, the measured Choi gap from `E₁` is half the trace
distance `‖J_L − J_{E₁}‖₁ / 2`. -/
theorem measuredGap_choi_eq (L : ChannelMap (Index d)) (hL : CPTP L) :
    measuredGap (normalizedChoi L) (J₁ d) =
      traceNorm ((normalizedChoi_psd L hL.1).1.sub (J₁_hermitian d)) / 2 :=
  measuredGap_eq_half_traceNorm _ (by rw [normalizedChoi_trace L hL.2, tr_J₁])

/-- **The forgetting defect of `E₁` is a trace distance.** Over all CPTP maps on the cube
carrier, the least half trace distance `‖J_L − J_{E₁}‖₁ / 2` of normalized Choi matrices is
`E[(−1 − T)_+] = ((2m + 1) C(2m, m) / 4^m − 1) / 2`, `m = ⌊d/2⌋`, attained by the normalized
positive-part sign-mask channel. -/
theorem forgetting_defect_traceNorm :
    IsLeast {δ | ∃ L : ChannelMap (Index d), ∃ hL : CPTP L,
        traceNorm ((normalizedChoi_psd L hL.1).1.sub (J₁_hermitian d)) / 2 = δ} (negMass d) ∧
      traceNorm ((normalizedChoi_psd _ (posChannel_cptp d).1).1.sub (J₁_hermitian d)) / 2 =
        negMass d := by
  obtain ⟨⟨⟨L, hL, hLe⟩, hlow⟩, -, -⟩ := forgetting_defect d
  have hpos : traceNorm ((normalizedChoi_psd _ (posChannel_cptp d).1).1.sub (J₁_hermitian d)) / 2 =
      negMass d := by
    rw [← measuredGap_choi_eq d _ (posChannel_cptp d)]
    exact le_antisymm (defect_upper_gap d) (defect_lower_gap d _ (posChannel_cptp d))
  refine ⟨⟨⟨posChannel d, posChannel_cptp d, hpos⟩, ?_⟩, hpos⟩
  rintro δ ⟨L', hL', rfl⟩
  rw [← measuredGap_choi_eq d L' hL']
  exact hlow ⟨L', hL', rfl⟩

end Defect

end
end Obelisk.Substrate.CliffordSign
