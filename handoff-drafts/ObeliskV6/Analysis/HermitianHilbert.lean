import ObeliskV6.Analysis.Information.HilbertDisk

/-!
# 3+1 Hermitian forms (`ℍ³`), lossless slices (`J^⊥ ≅ ℍ²`), loxodromic screw motion, and 2-channel dilation

Mathlib. Lifts `Analysis.Information.HilbertDisk` (real symmetric `2 × 2` forms, `2 + 1` signature,
`ℍ²`) to all `2 × 2` Hermitian forms `Q = tI + xX + yY + zZ` (`3 + 1` signature, `det Q = t² − x²
− y² − z²`, upper hyperboloid `ℍ³ ≅ SL(2, ℂ)/SU(2)`).

**Reading (declared):** this inherits the scattering reading of `Analysis.TunnellingComplex`
(transfer matrices `W ∈ SL(2, ℂ)` acting on two-component wave amplitudes; current form
`J = diag(1, −1)`). In Section 5, a non-unitary 1-channel contraction `S₁₁ = x⁻¹ I₂` (`|x| ≥ 1`,
corresponding to diagonal loxodromic transfer `diag(x, x⁻¹)`) is dilated to a 2-channel lossless
scattering matrix `S ∈ U(4)`. No metric or Hamiltonian is assumed in `HForm` itself.

**1. Hilbert distance and max-relative entropy on `ℍ³` (`HForm`):**
* `pencil_det`, `disc_nonneg`, `lor_pos`, `lamLo_pos`, `lamHi_pos`, `lamLo_mul_lamHi_swap`.
* `hilbert_eq_dmax`: `hilbert A B = dmax A B + dmax B A`.
* `cosh_half_hilbert`: `cosh(hilbert A B / 2) = ⟨A, B⟩ / √(det A · det B)`.

**2. `SL(2, ℂ)` acts by isometries on `ℍ³`:**
* `toMat_hermitian`, `toMat_det`, `ofMat_toMat`, `toMat_ofMat_herm`.
* `act W Q = ofMat (W Q Wᴴ)` preserves `det` (`act_det`), the `3 + 1` Lorentz pairing (`act_lor`),
  the interior (`act_interior`), and both `hilbert` and `dmax` (`act_hilbert_isometry`).
* `cosh_half_hilbert_act_omega`: for `det W = 1` and `ω = I/2`,
  `cosh(hilbert (act W ω) ω / 2) = Re(tr(W Wᴴ)) / 2`, extending
  `TunnellingComplex.inv_trans_cosh_matrix` to all of `SL(2, ℂ)`.

**3. Totally geodesic lossless plane `J^⊥ ≅ ℍ² ⊂ ℍ³`:**
* `J_form = ⟨0, 0, 0, 1⟩` (`det = −1`, exterior); `inPlane Q ↔ lor Q J_form = 0 ↔ Q.z = 0`.
* `embedSliceZ` (into `J^⊥`) and `embedSliceY` (real symmetric slice `y = 0`) are isometric
  embeddings of `HilbertDisk.F` into `HForm` (`embedSliceZ_hilbert`, `embedSliceY_hilbert`).
* `su11_preserves_J_plane`: any `W ∈ SL(2, ℂ)` fixing `J_form` (`W J Wᴴ = J`, i.e. `SU(1,1)`)
  preserves `J^⊥`.

**4. Loxodromic screw displacement in `ℍ³`:**
* For `W_diag r θ = diag(r e^{iθ}, r⁻¹ e^{-iθ})` (`r > 0`):
  - `W_diag_det`: `det = 1`.
  - `W_diag_boost`: `dmax (act (W_diag r θ) ω) ω = 2 |log r|` and
    `hilbert (act (W_diag r θ) ω) ω = 4 |log r|` (translation along the `Z`-geodesic).
  - `W_diag_twist`: `act (W_diag r θ) X_form = ⟨0, cos(2θ), −sin(2θ), 0⟩` (twist by `2θ` in the
    `(X, Y)`-plane).

**5. 2-channel lossless (`U(4)`) Halmos dilation for loxodromic `diag(x, x⁻¹)`:**
* For any `x ∈ ℂ` with `1 ≤ |x|²`, `halmosDilation x : Matrix (Fin 4) (Fin 4) ℂ` is unitary
  (`halmosDilation_unitary`: `Sᴴ S = 1` and `S Sᴴ = 1`), has top-left block `x⁻¹ I₂`, and satisfies
  the flux balance `T₁ + L₁₂ = |x|⁻² + (1 − |x|⁻²) = 1` (`halmosDilation_flux_balance`).

**What is known and what is added.** The identification `SL(2, ℂ)/SU(2) ≅ ℍ³` via positive-definite
Hermitian matrices, loxodromic screw motions, and the Halmos unitary dilation of a contraction
(Halmos 1950; Sz.-Nagy–Foias) are standard. Added here: their formalization inside Obelisk's
pencil/Lorentz-form framework (`HilbertDisk` lifted to `3 + 1`), joining `TunnellingComplex`
(`SU(1,1)` on `J^⊥`) to open 2-channel lossless scattering for loxodromic holonomies.
-/

namespace ObeliskV6.Analysis.HermitianHilbert

open Real Complex ComplexConjugate ObeliskV6.Analysis.Information
open scoped Matrix

noncomputable section

/-! ## 1. `3 + 1` Hermitian forms (`HForm`) and Hilbert distance on `ℍ³` -/

/-- A `2 × 2` Hermitian form `Q = tI + xX + yY + zZ` with real coordinates `(t, x, y, z)`. -/
@[ext] structure HForm where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace HForm

def det (Q : HForm) : ℝ := Q.t ^ 2 - Q.x ^ 2 - Q.y ^ 2 - Q.z ^ 2

/-- Interior (`ℍ³`): positive definite Hermitian forms. -/
def Interior (Q : HForm) : Prop := 0 < Q.t ∧ 0 < Q.det

/-- `A − λB`. -/
def sub (A : HForm) (l : ℝ) (B : HForm) : HForm :=
  ⟨A.t - l * B.t, A.x - l * B.x, A.y - l * B.y, A.z - l * B.z⟩

/-- The `3 + 1` Lorentz pairing `⟨A, B⟩ = t_A t_B − x_A x_B − y_A y_B − z_A z_B`. -/
def lor (A B : HForm) : ℝ :=
  A.t * B.t - A.x * B.x - A.y * B.y - A.z * B.z

def disc (A B : HForm) : ℝ := lor A B ^ 2 - A.det * B.det

def lamLo (A B : HForm) : ℝ := (lor A B - Real.sqrt (disc A B)) / B.det

def lamHi (A B : HForm) : ℝ := (lor A B + Real.sqrt (disc A B)) / B.det

/-- Max-relative entropy `D_max(A ‖ B) = log λ₊(A, B)`. -/
def dmax (A B : HForm) : ℝ := Real.log (lamHi A B)

/-- Hilbert distance on `ℍ³`: `log(λ₊ / λ₋)`. -/
def hilbert (A B : HForm) : ℝ := Real.log (lamHi A B / lamLo A B)

def omega : HForm := ⟨1 / 2, 0, 0, 0⟩
def J_form : HForm := ⟨0, 0, 0, 1⟩
def X_form : HForm := ⟨0, 1, 0, 0⟩

theorem pencil_det (A B : HForm) (l : ℝ) :
    (A.sub l B).det = B.det * l ^ 2 - 2 * lor A B * l + A.det := by
  simp only [det, sub, lor]; ring

theorem lor_comm (A B : HForm) : lor B A = lor A B := by unfold lor; ring

theorem disc_comm (A B : HForm) : disc B A = disc A B := by unfold disc; rw [lor_comm]; ring

theorem quad_at_ratio (A B : HForm) (hB : 0 < B.t) :
    (A.sub (A.t / B.t) B).det ≤ 0 := by
  simp only [det, sub]
  have : A.t - A.t / B.t * B.t = 0 := by field_simp; ring
  rw [this]
  nlinarith [sq_nonneg (A.x - A.t / B.t * B.x), sq_nonneg (A.y - A.t / B.t * B.y),
    sq_nonneg (A.z - A.t / B.t * B.z)]

theorem disc_nonneg {A B : HForm} (hB : B.Interior) : 0 ≤ disc A B := by
  have h := quad_at_ratio A B hB.1
  rw [pencil_det] at h
  have hq : A.det * B.det ≤ lor A B ^ 2 := by
    nlinarith [sq_nonneg (B.det * (A.t / B.t) - lor A B), hB.2]
  unfold disc; linarith

theorem lor_pos {A B : HForm} (hA : A.Interior) (hB : B.Interior) : 0 < lor A B := by
  obtain ⟨ha, hda⟩ := hA
  obtain ⟨hb, hdb⟩ := hB
  unfold det at hda hdb
  unfold lor
  have hcs : (A.x * B.x + A.y * B.y + A.z * B.z) ^ 2 ≤
      (A.x ^ 2 + A.y ^ 2 + A.z ^ 2) * (B.x ^ 2 + B.y ^ 2 + B.z ^ 2) := by
    nlinarith [sq_nonneg (A.x * B.y - A.y * B.x), sq_nonneg (A.x * B.z - A.z * B.x),
      sq_nonneg (A.y * B.z - A.z * B.y)]
  have hprod : (A.x ^ 2 + A.y ^ 2 + A.z ^ 2) * (B.x ^ 2 + B.y ^ 2 + B.z ^ 2) <
      (A.t * B.t) ^ 2 := by
    have h1 : 0 ≤ A.x ^ 2 + A.y ^ 2 + A.z ^ 2 := by positivity
    have h2 : 0 ≤ B.x ^ 2 + B.y ^ 2 + B.z ^ 2 := by positivity
    have h3 : A.x ^ 2 + A.y ^ 2 + A.z ^ 2 < A.t ^ 2 := by linarith
    have h4 : B.x ^ 2 + B.y ^ 2 + B.z ^ 2 < B.t ^ 2 := by linarith
    nlinarith [mul_pos ha hb]
  nlinarith [mul_pos ha hb, sq_nonneg (A.t * B.t + (A.x * B.x + A.y * B.y + A.z * B.z))]

theorem sqrt_disc_lt_lor {A B : HForm} (hA : A.Interior) (hB : B.Interior) :
    Real.sqrt (disc A B) < lor A B := by
  have hl := lor_pos hA hB
  rw [Real.sqrt_lt' hl]
  unfold disc
  nlinarith [mul_pos hA.2 hB.2]

theorem lamLo_pos {A B : HForm} (hA : A.Interior) (hB : B.Interior) : 0 < lamLo A B :=
  div_pos (by linarith [sqrt_disc_lt_lor hA hB]) hB.2

theorem lamLo_le_lamHi {A B : HForm} (hB : B.Interior) : lamLo A B ≤ lamHi A B := by
  unfold lamLo lamHi
  apply div_le_div_of_nonneg_right _ hB.2.le
  linarith [Real.sqrt_nonneg (disc A B)]

theorem lamHi_pos {A B : HForm} (hA : A.Interior) (hB : B.Interior) : 0 < lamHi A B :=
  lt_of_lt_of_le (lamLo_pos hA hB) (lamLo_le_lamHi hB)

theorem lamLo_mul_lamHi_swap {A B : HForm} (hA : A.Interior) (hB : B.Interior) :
    lamLo A B * lamHi B A = 1 := by
  unfold lamLo lamHi
  rw [lor_comm A B, disc_comm A B]
  have hs := Real.sq_sqrt (disc_nonneg (A := A) hB)
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos hB.2 hA.2).ne']
  have : (lor A B - Real.sqrt (disc A B)) * (lor A B + Real.sqrt (disc A B)) =
      lor A B ^ 2 - Real.sqrt (disc A B) ^ 2 := by ring
  rw [this, hs]; unfold disc; ring

theorem lamHi_mul_lamLo {A B : HForm} (hB : B.Interior) :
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
  rw [hnum]; field_simp

theorem lamHi_add_lamLo (A B : HForm) : lamHi A B + lamLo A B = 2 * lor A B / B.det := by
  unfold lamHi lamLo; ring

theorem hilbert_nonneg {A B : HForm} (hA : A.Interior) (hB : B.Interior) : 0 ≤ hilbert A B := by
  unfold hilbert
  apply Real.log_nonneg
  rw [le_div_iff₀ (lamLo_pos hA hB)]
  simpa using lamLo_le_lamHi (A := A) hB

/-- **`hilbert A B = D_max(A ‖ B) + D_max(B ‖ A)` on `ℍ³`.** -/
theorem hilbert_eq_dmax {A B : HForm} (hA : A.Interior) (hB : B.Interior) :
    hilbert A B = dmax A B + dmax B A := by
  unfold hilbert dmax
  have h := lamLo_mul_lamHi_swap hA hB
  have hlo : lamLo A B = (lamHi B A)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [hlo, div_inv_eq_mul, Real.log_mul (lamHi_pos hA hB).ne' (lamHi_pos hB hA).ne']

/-- **`cosh(hilbert A B / 2) = ⟨A, B⟩ / √(det A · det B)` on `ℍ³`.** -/
theorem cosh_half_hilbert {A B : HForm} (hA : A.Interior) (hB : B.Interior) :
    Real.cosh (hilbert A B / 2) = lor A B / Real.sqrt (A.det * B.det) := by
  have hhi : 0 < lamHi A B := lamHi_pos hA hB
  have hlo : 0 < lamLo A B := lamLo_pos hA hB
  have hratio : 0 < lamHi A B / lamLo A B := div_pos hhi hlo
  have hmul : lamHi A B * lamLo A B = A.det / B.det := lamHi_mul_lamLo hB
  have hadd : lamHi A B + lamLo A B = 2 * lor A B / B.det := lamHi_add_lamLo A B
  have hexp : Real.exp (hilbert A B / 2) = Real.sqrt (lamHi A B / lamLo A B) := by
    unfold hilbert
    rw [Real.sqrt_eq_rpow, ← Real.exp_log hratio, ← Real.exp_mul]
    congr 1; ring
  have hexp_neg : Real.exp (-(hilbert A B / 2)) = (Real.sqrt (lamHi A B / lamLo A B))⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [Real.cosh_eq, hexp, hexp_neg]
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
    field_simp
    rw [Real.sq_sqrt hB.2.le]
  rw [hdet_eq]
  have hB0 : B.det ≠ 0 := hB.2.ne'
  have hsqAB : Real.sqrt (A.det * B.det) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA.2 hB.2)).ne'
  field_simp

theorem omega_interior : omega.Interior := by
  constructor <;> norm_num [omega, det]

theorem J_form_det : J_form.det = -1 := by
  norm_num [J_form, det]

/-! ## 2. Matrix representation and `SL(2, ℂ)` isometries of `ℍ³` -/

/-- `2 × 2` Hermitian matrix `tI + xX + yY + zZ`. -/
def toMat (Q : HForm) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Q.t + Q.z : ℂ), (Q.x : ℂ) - (Q.y : ℂ) * I;
     (Q.x : ℂ) + (Q.y : ℂ) * I, (Q.t - Q.z : ℂ)]

/-- Extract the four real Pauli coordinates of a `2 × 2` matrix. -/
def ofMat (M : Matrix (Fin 2) (Fin 2) ℂ) : HForm :=
  ⟨(M 0 0 + M 1 1).re / 2, (M 0 1 + M 1 0).re / 2,
   (M 1 0 - M 0 1).im / 2, (M 0 0 - M 1 1).re / 2⟩

theorem toMat_hermitian (Q : HForm) : Q.toMatᴴ = Q.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.conjTranspose_apply, ← starRingEnd_apply]

theorem toMat_det (Q : HForm) : Q.toMat.det = (Q.det : ℂ) := by
  simp only [toMat, Matrix.det_fin_two_of, det]
  push_cast
  linear_combination (Q.y : ℂ) ^ 2 * Complex.I_sq

theorem ofMat_toMat (Q : HForm) : ofMat Q.toMat = Q := by
  ext <;> simp [ofMat, toMat] <;> ring

theorem toMat_ofMat_herm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ = M) :
    (ofMat M).toMat = M := by
  have h00 : conj (M 0 0) = M 0 0 := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hM
    simpa [Matrix.conjTranspose_apply, ← starRingEnd_apply] using this
  have h11 : conj (M 1 1) = M 1 1 := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hM
    simpa [Matrix.conjTranspose_apply, ← starRingEnd_apply] using this
  have h01 : conj (M 1 0) = M 0 1 := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hM
    simpa [Matrix.conjTranspose_apply, ← starRingEnd_apply] using this
  have h00i : (M 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  have h11i : (M 1 1).im = 0 := by
    have := congrArg Complex.im h11; simp at this; linarith
  have hre : (M 1 0).re = (M 0 1).re := by
    have := congrArg Complex.re h01; simpa using this
  have him : -(M 1 0).im = (M 0 1).im := by
    have := congrArg Complex.im h01; simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMat, ofMat] <;> linarith

/-- Action of `W : Matrix (Fin 2) (Fin 2) ℂ` on `HForm`: `Q ↦ W Q Wᴴ`. -/
def act (W : Matrix (Fin 2) (Fin 2) ℂ) (Q : HForm) : HForm :=
  ofMat (W * Q.toMat * Wᴴ)

theorem act_herm (W : Matrix (Fin 2) (Fin 2) ℂ) (Q : HForm) :
    (W * Q.toMat * Wᴴ)ᴴ = W * Q.toMat * Wᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    toMat_hermitian, Matrix.mul_assoc]

theorem toMat_act (W : Matrix (Fin 2) (Fin 2) ℂ) (Q : HForm) :
    (act W Q).toMat = W * Q.toMat * Wᴴ :=
  toMat_ofMat_herm (act_herm W Q)

theorem toMat_sub (A B : HForm) (l : ℝ) :
    (A.sub l B).toMat = A.toMat - (l : ℂ) • B.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, sub] <;> ring

theorem act_sub (W : Matrix (Fin 2) (Fin 2) ℂ) (A B : HForm) (l : ℝ) :
    act W (A.sub l B) = (act W A).sub l (act W B) := by
  have hmat : (act W (A.sub l B)).toMat = ((act W A).sub l (act W B)).toMat := by
    rw [toMat_act, toMat_sub, toMat_sub, toMat_act, toMat_act]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  calc act W (A.sub l B) = ofMat (act W (A.sub l B)).toMat := (ofMat_toMat _).symm
    _ = ofMat ((act W A).sub l (act W B)).toMat := by rw [hmat]
    _ = (act W A).sub l (act W B) := ofMat_toMat _

/-- **`SL(2, ℂ)` preserves `det Q`.** -/
theorem act_det {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) (Q : HForm) :
    (act W Q).det = Q.det := by
  have h : ((act W Q).det : ℂ) = (Q.det : ℂ) := by
    rw [← toMat_det, toMat_act, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      hW, star_one, one_mul, mul_one, toMat_det]
  exact Complex.ofReal_injective h

/-- **`SL(2, ℂ)` preserves the `3 + 1` Lorentz pairing `⟨A, B⟩`.** -/
theorem act_lor {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) (A B : HForm) :
    lor (act W A) (act W B) = lor A B := by
  have h1 := act_det hW (A.sub 1 B)
  rw [act_sub, pencil_det, pencil_det, act_det hW A, act_det hW B] at h1
  linarith

/-- Quadratic form evaluation `vᴴ Q v` is positive for `Q.Interior` and `v ≠ 0`. -/
private theorem quad_herm_pos {Q : HForm} (hQ : Q.Interior) (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < (Q.t + Q.z) * normSq u + (Q.t - Q.z) * normSq v +
        2 * Q.x * (u.re * v.re + u.im * v.im) + 2 * Q.y * (u.re * v.im - u.im * v.re) := by
  obtain ⟨ht, hd⟩ := hQ
  unfold det at hd
  have htz : 0 < Q.t + Q.z := by
    nlinarith [sq_nonneg Q.x, sq_nonneg Q.y, sq_nonneg (Q.t + Q.z)]
  have hcomp : (Q.t + Q.z) *
      ((Q.t + Q.z) * normSq u + (Q.t - Q.z) * normSq v +
        2 * Q.x * (u.re * v.re + u.im * v.im) + 2 * Q.y * (u.re * v.im - u.im * v.re)) =
      ((Q.t + Q.z) * u.re + Q.x * v.re + Q.y * v.im) ^ 2 +
      ((Q.t + Q.z) * u.im + Q.x * v.im - Q.y * v.re) ^ 2 +
      (Q.t ^ 2 - Q.x ^ 2 - Q.y ^ 2 - Q.z ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
    simp only [Complex.normSq_apply]; ring
  have hpos : 0 < (Q.t + Q.z) *
      ((Q.t + Q.z) * normSq u + (Q.t - Q.z) * normSq v +
        2 * Q.x * (u.re * v.re + u.im * v.im) + 2 * Q.y * (u.re * v.im - u.im * v.re)) := by
    rw [hcomp]
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
      have hnu : 0 < u.re ^ 2 + u.im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hu
      simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have : ((Q.t + Q.z) * u.re) ^ 2 + ((Q.t + Q.z) * u.im) ^ 2 =
          (Q.t + Q.z) ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
      rw [this]; positivity
    · have hnv : 0 < v.re ^ 2 + v.im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hv
      positivity
  exact pos_of_mul_pos_right hpos htz.le

/-- **`SL(2, ℂ)` preserves the interior `ℍ³`.** -/
theorem act_interior {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) {Q : HForm}
    (hQ : Q.Interior) : (act W Q).Interior := by
  refine ⟨?_, by rw [act_det hW]; exact hQ.2⟩
  have hrow0 : W 0 0 ≠ 0 ∨ W 0 1 ≠ 0 := by
    by_contra h; push_neg at h
    rw [Matrix.det_fin_two, h.1, h.2] at hW; norm_num at hW
  have hrow1 : W 1 0 ≠ 0 ∨ W 1 1 ≠ 0 := by
    by_contra h; push_neg at h
    rw [Matrix.det_fin_two, h.1, h.2] at hW; norm_num at hW
  have h0 := quad_herm_pos hQ (conj (W 0 0)) (conj (W 0 1))
    (hrow0.imp (fun h => by simpa using h) (fun h => by simpa using h))
  have h1 := quad_herm_pos hQ (conj (W 1 0)) (conj (W 1 1))
    (hrow1.imp (fun h => by simpa using h) (fun h => by simpa using h))
  have ht_eq : 2 * (act W Q).t =
      ((Q.t + Q.z) * normSq (conj (W 0 0)) + (Q.t - Q.z) * normSq (conj (W 0 1)) +
        2 * Q.x * ((conj (W 0 0)).re * (conj (W 0 1)).re + (conj (W 0 0)).im * (conj (W 0 1)).im) +
        2 * Q.y * ((conj (W 0 0)).re * (conj (W 0 1)).im - (conj (W 0 0)).im * (conj (W 0 1)).re)) +
      ((Q.t + Q.z) * normSq (conj (W 1 0)) + (Q.t - Q.z) * normSq (conj (W 1 1)) +
        2 * Q.x * ((conj (W 1 0)).re * (conj (W 1 1)).re + (conj (W 1 0)).im * (conj (W 1 1)).im) +
        2 * Q.y * ((conj (W 1 0)).re * (conj (W 1 1)).im - (conj (W 1 0)).im * (conj (W 1 1)).re)) := by
    simp only [act, ofMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      ← starRingEnd_apply, toMat, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    ring
  linarith

/-- **`SL(2, ℂ)` acts by isometries on `ℍ³` for both `hilbert` and `dmax`.** -/
theorem act_hilbert_isometry {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) {A B : HForm} :
    hilbert (act W A) (act W B) = hilbert A B ∧ dmax (act W A) (act W B) = dmax A B := by
  have hdisc : disc (act W A) (act W B) = disc A B := by
    unfold disc; rw [act_lor hW, act_det hW, act_det hW]
  have hhi : lamHi (act W A) (act W B) = lamHi A B := by
    unfold lamHi; rw [act_lor hW, hdisc, act_det hW]
  have hlo : lamLo (act W A) (act W B) = lamLo A B := by
    unfold lamLo; rw [act_lor hW, hdisc, act_det hW]
  constructor
  · unfold hilbert; rw [hhi, hlo]
  · unfold dmax; rw [hhi]

/-- **Distance moved from `ω = I/2` in `ℍ³` is `cosh(d/2) = Re(tr(W Wᴴ))/2`.** -/
theorem cosh_half_hilbert_act_omega {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) :
    Real.cosh (hilbert (act W omega) omega / 2) = (W * Wᴴ).trace.re / 2 := by
  have hcosh := cosh_half_hilbert (act_interior hW omega_interior) omega_interior
  rw [act_det hW, Real.sqrt_mul_self omega_interior.2.le] at hcosh
  rw [hcosh]
  have hlor : lor (act W omega) omega / omega.det = (W * Wᴴ).trace.re / 2 := by
    have hmat : omega.toMat = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [omega, toMat]
    have hact : (act W omega).t = (W * Wᴴ).trace.re / 4 := by
      simp only [act, ofMat, hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [Matrix.trace_fin_two]
      simp [Matrix.smul_apply]
      ring
    simp only [lor, omega, det]
    rw [hact]
    ring
  exact hlor

/-! ## 3. Totally geodesic lossless plane `J^⊥ ≅ ℍ² ⊂ ℍ³` -/

/-- Orthogonality to the exterior current form `J_form = ⟨0, 0, 0, 1⟩`. -/
def inPlane (Q : HForm) : Prop := lor Q J_form = 0

theorem inPlane_iff (Q : HForm) : inPlane Q ↔ Q.z = 0 := by
  unfold inPlane lor J_form; constructor <;> intro h <;> linarith

/-- Isometric embedding of `HilbertDisk.F` into `J^⊥` (`z = 0`). -/
def embedSliceZ (Q : HilbertDisk.F) : HForm := ⟨Q.t, Q.x, Q.z, 0⟩

/-- Isometric embedding of `HilbertDisk.F` into the real symmetric slice (`y = 0`). -/
def embedSliceY (Q : HilbertDisk.F) : HForm := ⟨Q.t, Q.x, 0, Q.z⟩

theorem embedSliceZ_inPlane (Q : HilbertDisk.F) : inPlane (embedSliceZ Q) := by
  rw [inPlane_iff]; rfl

theorem embedSliceZ_hilbert (A B : HilbertDisk.F) :
    hilbert (embedSliceZ A) (embedSliceZ B) = HilbertDisk.hilbert A B ∧
      dmax (embedSliceZ A) (embedSliceZ B) = HilbertDisk.dmax A B := by
  have hdetA : (embedSliceZ A).det = A.det := by simp [embedSliceZ, det, HilbertDisk.F.det]
  have hdetB : (embedSliceZ B).det = B.det := by simp [embedSliceZ, det, HilbertDisk.F.det]
  have hlor : lor (embedSliceZ A) (embedSliceZ B) = HilbertDisk.lor A B := by
    simp [embedSliceZ, lor, HilbertDisk.lor]
  have hdisc : disc (embedSliceZ A) (embedSliceZ B) = HilbertDisk.disc A B := by
    unfold disc HilbertDisk.disc; rw [hlor, hdetA, hdetB]
  have hhi : lamHi (embedSliceZ A) (embedSliceZ B) = HilbertDisk.lamHi A B := by
    unfold lamHi HilbertDisk.lamHi; rw [hlor, hdisc, hdetB]
  have hlo : lamLo (embedSliceZ A) (embedSliceZ B) = HilbertDisk.lamLo A B := by
    unfold lamLo HilbertDisk.lamLo; rw [hlor, hdisc, hdetB]
  exact ⟨by unfold hilbert HilbertDisk.hilbert; rw [hhi, hlo],
    by unfold dmax HilbertDisk.dmax; rw [hhi]⟩

theorem embedSliceY_hilbert (A B : HilbertDisk.F) :
    hilbert (embedSliceY A) (embedSliceY B) = HilbertDisk.hilbert A B ∧
      dmax (embedSliceY A) (embedSliceY B) = HilbertDisk.dmax A B := by
  have hdetA : (embedSliceY A).det = A.det := by simp [embedSliceY, det, HilbertDisk.F.det]
  have hdetB : (embedSliceY B).det = B.det := by simp [embedSliceY, det, HilbertDisk.F.det]
  have hlor : lor (embedSliceY A) (embedSliceY B) = HilbertDisk.lor A B := by
    simp [embedSliceY, lor, HilbertDisk.lor]
  have hdisc : disc (embedSliceY A) (embedSliceY B) = HilbertDisk.disc A B := by
    unfold disc HilbertDisk.disc; rw [hlor, hdetA, hdetB]
  have hhi : lamHi (embedSliceY A) (embedSliceY B) = HilbertDisk.lamHi A B := by
    unfold lamHi HilbertDisk.lamHi; rw [hlor, hdisc, hdetB]
  have hlo : lamLo (embedSliceY A) (embedSliceY B) = HilbertDisk.lamLo A B := by
    unfold lamLo HilbertDisk.lamLo; rw [hlor, hdisc, hdetB]
  exact ⟨by unfold hilbert HilbertDisk.hilbert; rw [hhi, hlo],
    by unfold dmax HilbertDisk.dmax; rw [hhi]⟩

/-- **Lossless transfers (`W J Wᴴ = J`) preserve the totally geodesic plane `J^⊥ ≅ ℍ²`.** -/
theorem su11_preserves_J_plane {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
    (hJ : act W J_form = J_form) {Q : HForm} (hQ : inPlane Q) :
    inPlane (act W Q) := by
  unfold inPlane at hQ ⊢
  rw [← hJ, act_lor hW]
  exact hQ

/-! ## 4. Loxodromic screw displacement in `ℍ³` -/

/-- Diagonal loxodromic element `diag(r e^{iθ}, r⁻¹ e^{−iθ}) ∈ SL(2, ℂ)`. -/
def W_diag (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r : ℂ) * Complex.exp ((θ : ℂ) * I), 0;
     0, (r⁻¹ : ℂ) * Complex.exp (-(θ : ℂ) * I)]

theorem W_diag_det {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : (W_diag r θ).det = 1 := by
  simp only [W_diag, Matrix.det_fin_two_of, mul_zero, sub_zero]
  calc (r : ℂ) * Complex.exp ((θ : ℂ) * I) * ((r⁻¹ : ℂ) * Complex.exp (-(θ : ℂ) * I))
      = ((r : ℂ) * (r⁻¹ : ℂ)) * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by ring
    _ = 1 * Complex.exp ((θ : ℂ) * I + -(θ : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
    _ = 1 := by simp

private theorem exp_mul_I_mul_conj (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) * conj (Complex.exp ((θ : ℂ) * I)) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have : (θ : ℂ) * I + (θ : ℂ) * -I = 0 := by ring
  rw [this, Complex.exp_zero]

/-- **Boost along the `Z`-geodesic:** `W_diag r θ` moves `ω` by `D_max = 2|log r|`,
`hilbert = 4|log r|` (independent of the twist `θ`). -/
theorem W_diag_boost {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    dmax (act (W_diag r θ) omega) omega = 2 * |Real.log r| ∧
      hilbert (act (W_diag r θ) omega) omega = 4 * |Real.log r| := by
  have hW : (W_diag r θ).det = 1 := W_diag_det hr.ne' θ
  have hact : act (W_diag r θ) omega = ⟨(r ^ 2 + r⁻¹ ^ 2) / 4, 0, 0, (r ^ 2 - r⁻¹ ^ 2) / 4⟩ := by
    have hmat : (W_diag r θ) * omega.toMat * (W_diag r θ)ᴴ =
        (⟨(r ^ 2 + r⁻¹ ^ 2) / 4, 0, 0, (r ^ 2 - r⁻¹ ^ 2) / 4⟩ : HForm).toMat := by
      have he1 := exp_mul_I_mul_conj θ
      have he2 := exp_mul_I_mul_conj (-θ)
      simp only [Complex.ofReal_neg, neg_mul] at he2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [W_diag, omega, toMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, ← starRingEnd_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
      · simp only [zero_mul, mul_zero, add_zero, map_mul, Complex.conj_ofReal]
        push_cast
        have : (r : ℂ) * Complex.exp ((θ : ℂ) * I) * (1 / 2) *
            ((r : ℂ) * conj (Complex.exp ((θ : ℂ) * I))) =
            ((r : ℂ) ^ 2 / 2) * (Complex.exp ((θ : ℂ) * I) * conj (Complex.exp ((θ : ℂ) * I))) := by
          ring
        rw [this, he1]; ring
      · simp
      · simp
      · simp only [zero_mul, mul_zero, zero_add, add_zero, map_mul, Complex.conj_ofReal]
        push_cast
        have : (r⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I)) * (1 / 2) *
            ((r⁻¹ : ℂ) * conj (Complex.exp (-((θ : ℂ) * I)))) =
            ((r⁻¹ : ℂ) ^ 2 / 2) *
              (Complex.exp (-((θ : ℂ) * I)) * conj (Complex.exp (-((θ : ℂ) * I)))) := by ring
        rw [this, he2]; ring
    rw [act, hmat, ofMat_toMat]
  have hlor : lor (act (W_diag r θ) omega) omega = (r ^ 2 + r⁻¹ ^ 2) / 8 := by
    rw [hact]; simp [lor, omega]; ring
  have hdetA : (act (W_diag r θ) omega).det = 1 / 4 := by
    rw [act_det hW]; norm_num [omega, det]
  have hdetB : omega.det = 1 / 4 := by norm_num [omega, det]
  have hdisc : disc (act (W_diag r θ) omega) omega = ((r ^ 2 - r⁻¹ ^ 2) / 8) ^ 2 := by
    unfold disc; rw [hlor, hdetA, hdetB]
    have : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
    linear_combination -this / 16
  have hsq : Real.sqrt (disc (act (W_diag r θ) omega) omega) = |r ^ 2 - r⁻¹ ^ 2| / 8 := by
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hlam : lamHi (act (W_diag r θ) omega) omega = Real.exp (2 * |Real.log r|) := by
    unfold lamHi
    rw [hlor, hsq, hdetB]
    rcases le_or_gt 1 r with hge | hlt
    · have hlog : 0 ≤ Real.log r := Real.log_nonneg hge
      have hdiff : 0 ≤ r ^ 2 - r⁻¹ ^ 2 := by
        have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
        nlinarith
      rw [abs_of_nonneg hlog, abs_of_nonneg hdiff]
      rw [show (2 : ℝ) * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
      ring
    · have hlog : Real.log r < 0 := Real.log_neg hr hlt
      have hdiff : r ^ 2 - r⁻¹ ^ 2 ≤ 0 := by
        have hinv : 1 < r⁻¹ := one_lt_inv₀ hr |>.mpr hlt
        nlinarith
      rw [abs_of_neg hlog, abs_of_nonpos hdiff]
      rw [show (2 : ℝ) * -Real.log r = Real.log (r⁻¹ ^ 2) by
        rw [Real.log_pow, Real.log_inv]; push_cast; ring,
        Real.exp_log (by positivity)]
      ring
  have hdmax : dmax (act (W_diag r θ) omega) omega = 2 * |Real.log r| := by
    unfold dmax; rw [hlam, Real.log_exp]
  have hsym : dmax omega (act (W_diag r θ) omega) = dmax (act (W_diag r θ) omega) omega := by
    unfold dmax lamHi
    rw [lor_comm, disc_comm, hdetA, hdetB]
  refine ⟨hdmax, ?_⟩
  rw [hilbert_eq_dmax (act_interior hW omega_interior) omega_interior, hsym, hdmax]; ring

/-- **Twist around the `Z`-geodesic:** `W_diag r θ` rotates `X_form = ⟨0, 1, 0, 0⟩` by angle `2θ`
in the `(X, Y)`-plane. -/
theorem W_diag_twist {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    act (W_diag r θ) X_form = ⟨0, Real.cos (2 * θ), -Real.sin (2 * θ), 0⟩ := by
  have hmat : (W_diag r θ) * X_form.toMat * (W_diag r θ)ᴴ =
      (⟨0, Real.cos (2 * θ), -Real.sin (2 * θ), 0⟩ : HForm).toMat := by
    have hr_mul : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
    have he_plus : Complex.exp ((θ : ℂ) * I) * conj (Complex.exp (-(θ : ℂ) * I)) =
        Complex.cos (2 * θ) + Complex.sin (2 * θ) * I := by
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : (θ : ℂ) * I + -(θ : ℂ) * -I = ((2 * θ : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      push_cast; ring
    have he_minus : Complex.exp (-(θ : ℂ) * I) * conj (Complex.exp ((θ : ℂ) * I)) =
        Complex.cos (2 * θ) - Complex.sin (2 * θ) * I := by
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : -(θ : ℂ) * I + (θ : ℂ) * -I = ((-(2 * θ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W_diag, X_form, toMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, ← starRingEnd_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    · simp
    · simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, map_mul, Complex.conj_ofReal]
      have : (r : ℂ) * Complex.exp ((θ : ℂ) * I) *
          ((r⁻¹ : ℂ) * conj (Complex.exp (-(θ : ℂ) * I))) =
          ((r : ℂ) * (r⁻¹ : ℂ)) *
            (Complex.exp ((θ : ℂ) * I) * conj (Complex.exp (-(θ : ℂ) * I))) := by ring
      rw [this, hr_mul, one_mul, he_plus]
      push_cast; ring
    · simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, map_mul, Complex.conj_ofReal]
      have : (r⁻¹ : ℂ) * Complex.exp (-(θ : ℂ) * I) *
          ((r : ℂ) * conj (Complex.exp ((θ : ℂ) * I))) =
          ((r : ℂ) * (r⁻¹ : ℂ)) *
            (Complex.exp (-(θ : ℂ) * I) * conj (Complex.exp ((θ : ℂ) * I))) := by ring
      rw [this, hr_mul, one_mul, he_minus]
      push_cast; ring
    · simp
  rw [act, hmat, ofMat_toMat]

/-! ## 5. 2-channel lossless (`U(4)`) Halmos dilation for loxodromic `diag(x, x⁻¹)` -/

/-- The `4 × 4` 2-channel unitary Halmos dilation of the channel-1 contraction `S₁₁ = x⁻¹ I₂`
(`|x| ≥ 1`): channel 1 transmits with amplitude `x⁻¹` (carrying loxodromic boost `|x|⁻¹` and twist
phase `arg(x⁻¹)`), while the leaked amplitude `√(1 − |x|⁻²)` enters channel 2. -/
def halmosDilation (x : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℂ := x⁻¹
  let b : ℂ := ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ)
  !![a, 0, b, 0;
     0, a, 0, b;
     b, 0, -conj a, 0;
     0, b, 0, -conj a]

/-- **2-channel unitarity:** for any `x ∈ ℂ` with `1 ≤ |x|²` (including all loxodromic cross-ratios
with `|x| > 1`), `halmosDilation x ∈ U(4)`. -/
theorem halmosDilation_unitary {x : ℂ} (hx : 1 ≤ normSq x) :
    (halmosDilation x)ᴴ * halmosDilation x = 1 ∧
      halmosDilation x * (halmosDilation x)ᴴ = 1 := by
  have hn_pos : 0 < normSq x := by linarith
  have h1m : 0 ≤ 1 - (normSq x)⁻¹ := by
    have : (normSq x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    linarith
  have ha_norm : conj (x⁻¹) * x⁻¹ = (((normSq x)⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, ← mul_inv, mul_comm, Complex.mul_conj]
    simp
  have ha_norm' : x⁻¹ * conj (x⁻¹) = (((normSq x)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm]; exact ha_norm
  have hb_sq : (((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ)) = ((1 - (normSq x)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1m]
  have hsum : conj (x⁻¹) * x⁻¹ + ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ) = 1 := by
    rw [ha_norm, hb_sq, ← Complex.ofReal_add]
    simp
  have hsum' : x⁻¹ * conj (x⁻¹) + ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (1 - (normSq x)⁻¹) : ℝ) : ℂ) = 1 := by
    rw [ha_norm', hb_sq, ← Complex.ofReal_add]
    simp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [halmosDilation, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        ← starRingEnd_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
        Complex.conj_ofReal, map_neg, conj_conj] <;>
      simp [hsum, hsum', mul_comm] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [halmosDilation, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        ← starRingEnd_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
        Complex.conj_ofReal, map_neg, conj_conj] <;>
      simp [hsum, hsum', mul_comm] <;> ring

/-- **Flux balance:** channel-1 transmission `T₁ = |x|⁻²` plus leakage into channel 2
`L₁₂ = 1 − |x|⁻²` equals `1`, with strictly positive leakage whenever `|x| > 1`. -/
theorem halmosDilation_flux_balance {x : ℂ} (hx : 1 ≤ normSq x) :
    normSq (halmosDilation x 0 0) + normSq (halmosDilation x 2 0) = 1 ∧
      (1 < normSq x → 0 < normSq (halmosDilation x 2 0)) := by
  have h1m : 0 ≤ 1 - (normSq x)⁻¹ := by
    have : (normSq x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    linarith
  have h00 : normSq (halmosDilation x 0 0) = (normSq x)⁻¹ := by
    simp [halmosDilation]
  have h20 : normSq (halmosDilation x 2 0) = 1 - (normSq x)⁻¹ := by
    simp [halmosDilation, Complex.normSq_ofReal, Real.mul_self_sqrt h1m]
  refine ⟨by rw [h00, h20]; ring, fun hgt => ?_⟩
  rw [h20]
  have : (normSq x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

end HForm

end

end ObeliskV6.Analysis.HermitianHilbert
