import Mathlib
import ObeliskV6.Analysis.Information.OneBitClifford
import ObeliskV6.Analysis.Information.FaithfulOneBit
import ObeliskV6.Analysis.Information.Shannon

/-!
# Full von Neumann one-bit theorem: `S(N(ρ)) − S(ρ) ≤ log 2`, with equality iff `PVP = 0`

Mathlib (`ObeliskV6.Analysis.Information`). Closes Unified Audit IV.3 and completes the von Neumann
counterpart to `OneBitClifford` and `FaithfulOneBit` (which proved the collision / Rényi-2 case):

Let `ρ : Matrix d d ℝ` be a real symmetric positive semidefinite density matrix (`ρ.PosSemidef`,
`ρ.trace = 1`) supported on a sector projection `P` (`P * P = P`, `Pᵀ = P`, `P * ρ = ρ`,
`ρ * P = ρ`, faithful on `P`: every vector `v` in the image of `P` with `ρ *ᵥ v = 0` is `0`,
equivalently `∃ C, P = ρ * C`), and let `Q` be an orthogonal projection (`Q * Q = Q`, `Qᵀ = Q`)
with port involution `V = 2 Q − 1` and Lüders map `N(ρ) = Q ρ Q + (1 − Q) ρ (1 − Q)`.

**Proof architecture (pure finite-dimensional spectral + Klein's inequality, no external citations):**
1. **Orthogonal additivity of von Neumann entropy (`vnEntropy_add_of_mul_eq_zero`):**
   If `A, B` are Hermitian with `A * B = 0`, then
   `(X • 1 − C A) * (X • 1 − C B) = X • (X • 1 − C (A + B))`, so taking determinants gives
   `A.charpoly * B.charpoly = X^n * (A + B).charpoly`. Since `η(0) = 0`, summing `η(λ) = −λ log λ`
   over eigenvalues gives `S(A + B) = S(A) + S(B)`.
2. **Cyclicity of `Q ρ Q` (`vnEntropy_conj_sqrt`):**
   Writing `B = √ρ` (`Bᵀ = B`, `B² = ρ`), `Q ρ Q = (Q B)(Q B)ᵀ` and `√ρ Q √ρ = (Q B)ᵀ (Q B)` have
   identical characteristic polynomials (`Matrix.charpoly_mul_comm`), hence identical eigenvalues and
   `S(Q ρ Q) = S(√ρ Q √ρ)` (and likewise for `Q' = 1 − Q`).
3. **Exact decomposition (`vnEntropy_luders_sub`):**
   With `Y₁ = √ρ Q √ρ`, `Y₂ = √ρ Q' √ρ` (`Y₁ + Y₂ = ρ`, `Y₁, Y₂ ≥ 0`), and `p₁ = tr Y₁`, `p₂ = tr Y₂`
   (`p₁ + p₂ = 1`),
   `S(N(ρ)) − S(ρ) = S(Y₁) + S(Y₂) − S(ρ) = H(p₁, p₂) − p₁ D(ρ₁ ‖ ρ) − p₂ D(ρ₂ ‖ ρ)`
   where `ρᵢ = Yᵢ / pᵢ` (for `pᵢ > 0`) and `D(A ‖ B)` is the quantum relative entropy.
4. **Klein's inequality with exact equality characterization (`klein_nonneg`, `klein_eq_zero_iff`):**
   For PSD `A, B` with `tr A = tr B = 1` and `supp(A) ⊆ supp(B)`, `D(A ‖ B) ≥ 0` with equality
   iff `A = B` (proved directly in the two spectral eigenbases from `log x ≤ x − 1`, equality iff
   `x = 1`).
5. **Main theorem (`vonNeumann_one_bit_le`, `vonNeumann_one_bit_iff`):**
   * `vnEntropy (luders Q ρ) − vnEntropy ρ ≤ log 2` for every density matrix `ρ` and orthogonal
     projection `Q`.
   * When `ρ` is faithful on the sector `P`, equality `S(N(ρ)) − S(ρ) = log 2` holds **if and only
     if** `P Q P = ½ P`, equivalently `P V P = 0` (`V = 2 Q − 1`).
   Combined with `OneBitClifford.anticomm_of_sectors`, one bit of von Neumann entropy gain on any
   faithful state of both sectors of `U` forces the Clifford anticommutation `U V + V U = 0`.
-/

namespace ObeliskV6.Analysis.Information.VonNeumannOneBit

open Matrix Real Polynomial
open ObeliskV6.Analysis.Information.OneBitClifford

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Scalar entropy summand `η(x) = − x log x` (with `η(0) = 0`). -/
def eta (x : ℝ) : ℝ := -(x * Real.log x)

@[simp] theorem eta_zero : eta 0 = 0 := by simp [eta]

theorem eta_mul {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    eta (c * x) = c * eta x - c * Real.log c * x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [eta]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    unfold eta
    rw [Real.log_mul hc.ne' hxp.ne']
    ring

/-- Von Neumann entropy `S(A) = ∑ i, η(λᵢ(A))` of a real symmetric matrix `A`. -/
def vnEntropy {A : Matrix d d ℝ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : d, eta (hA.eigenvalues i)

/-- Matrix square root `√A = U diag(√λᵢ) Uᵀ` of a real symmetric PSD matrix. -/
def sqrtMat {A : Matrix d d ℝ} (hA : A.PosSemidef) : Matrix d d ℝ :=
  (hA.1.eigenvectorUnitary : Matrix d d ℝ) *
    diagonal (fun i => Real.sqrt (hA.1.eigenvalues i)) *
    star (hA.1.eigenvectorUnitary : Matrix d d ℝ)

theorem sqrtMat_isHermitian {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    (sqrtMat hA).IsHermitian := by
  unfold sqrtMat IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, Ne.symm]

theorem sqrtMat_mul_self {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    sqrtMat hA * sqrtMat hA = A := by
  let U : Matrix d d ℝ := hA.1.eigenvectorUnitary
  let D : Matrix d d ℝ := diagonal (fun i => Real.sqrt (hA.1.eigenvalues i))
  have hsq : sqrtMat hA = U * D * star U := by simp only [sqrtMat, U, D]
  have hu : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hD2 : D * D = diagonal (fun i => hA.1.eigenvalues i) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hspec : U * diagonal (fun i => hA.1.eigenvalues i) * star U = A := by
    have hs := hA.1.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs.symm
  rw [hsq]
  calc
    U * D * star U * (U * D * star U)
      = U * (D * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hu, mul_one]
    _ = U * diagonal (fun i => hA.1.eigenvalues i) * star U := by rw [hD2]
    _ = A := hspec

/-- Equal characteristic polynomials imply equal von Neumann entropies. -/
theorem vnEntropy_eq_of_charpoly_eq {A B : Matrix d d ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    vnEntropy hA = vnEntropy hB := by
  have he : hA.eigenvalues = hB.eigenvalues := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
  unfold vnEntropy
  rw [he]

/-- **Cyclicity (`B Bᵀ` vs `Bᵀ B`):** for any matrix `B`, `S(B Bᵀ) = S(Bᵀ B)`. -/
theorem vnEntropy_mul_transpose_comm (B : Matrix d d ℝ) :
    vnEntropy (Matrix.isHermitian_mul_conjTranspose_self B) =
      vnEntropy (Matrix.isHermitian_conjTranspose_mul_self B) :=
  vnEntropy_eq_of_charpoly_eq _ _ (Matrix.charpoly_mul_comm B Bᴴ)

/-- **Orthogonal additivity of von Neumann entropy:** if `A, B` are real symmetric with `A * B = 0`,
then `S(A + B) = S(A) + S(B)`. -/
theorem vnEntropy_add_of_mul_eq_zero {A B : Matrix d d ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0) :
    vnEntropy (hA.add hB) = vnEntropy hA + vnEntropy hB := by
  have hmul : charmatrix A * charmatrix B =
      (X : ℝ[X]) • charmatrix (A + B) := by
    refine Matrix.ext fun i j => ?_
    simp only [charmatrix, Matrix.mul_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, smul_eq_mul]
    have h0 : ∑ k : d, A i k * B k j = 0 := by
      have := congrFun (congrFun hAB i) j
      simpa [Matrix.mul_apply] using this
    calc
      ∑ k : d, ((if i = k then (X : ℝ[X]) else 0) - C (A i k)) *
          ((if k = j then (X : ℝ[X]) else 0) - C (B k j))
        = ∑ k : d, ((if i = k then X else 0) * (if k = j then X else 0)
            - (if i = k then X else 0) * C (B k j)
            - C (A i k) * (if k = j then X else 0)
            + C (A i k) * C (B k j)) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (if i = j then X * X else 0) - X * C (B i j) - C (A i j) * X
            + C (∑ k : d, A i k * B k j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ite_mul, zero_mul, mul_ite, mul_zero,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← map_mul, ← map_sum]
      _ = X * ((if i = j then X else 0) - C (A i j + B i j)) := by
            rw [h0, map_zero, add_zero, map_add]
            split_ifs <;> ring
  have hcp : A.charpoly * B.charpoly = X ^ Fintype.card d * (A + B).charpoly := by
    unfold Matrix.charpoly
    rw [← Matrix.det_mul, hmul, Matrix.det_smul]
  have hroots : A.charpoly.roots + B.charpoly.roots =
      Fintype.card d • ({0} : Multiset ℝ) + (A + B).charpoly.roots := by
    have hnz1 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
    have hnz2 : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
    have hnz3 : (X : ℝ[X]) ^ Fintype.card d ≠ 0 := pow_ne_zero _ X_ne_zero
    have hnz4 : (A + B).charpoly ≠ 0 := (A + B).charpoly_monic.ne_zero
    have h1 := Polynomial.roots_mul (mul_ne_zero hnz1 hnz2)
    have h2 := Polynomial.roots_mul (mul_ne_zero hnz3 hnz4)
    rw [← h1, hcp, h2, Polynomial.roots_X_pow]
  have hsum := congrArg (fun s : Multiset ℝ => (s.map eta).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, eta_zero, smul_zero, zero_add] at hsum
  have hRA : (A.charpoly.roots.map eta).sum = vnEntropy hA := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [vnEntropy]
  have hRB : (B.charpoly.roots.map eta).sum = vnEntropy hB := by
    rw [hB.roots_charpoly_eq_eigenvalues]
    simp [vnEntropy]
  have hRAB : ((A + B).charpoly.roots.map eta).sum = vnEntropy (hA.add hB) := by
    rw [(hA.add hB).roots_charpoly_eq_eigenvalues]
    simp [vnEntropy]
  rw [hRA, hRB, hRAB] at hsum
  exact hsum.symm

omit [Fintype d] [DecidableEq d] in
/-- Real scalar multiple of a real symmetric matrix is real symmetric. -/
theorem isHermitian_smul_real {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Scaling a PSD matrix by `c > 0` scales its eigenvalues by `c` and shifts its entropy by
`c S(A) − c log(c) tr(A)`. -/
theorem vnEntropy_smul {A : Matrix d d ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    vnEntropy (isHermitian_smul_real hA.1 c) = c * vnEntropy hA.1 - c * Real.log c * A.trace := by
  have htr : A.trace = ∑ i : d, hA.1.eigenvalues i := hA.1.trace_eq_sum_eigenvalues
  let U : Matrix d d ℝ := hA.1.eigenvectorUnitary
  have hcp : (c • A).charpoly = ∏ i : d, (X - C (c * hA.1.eigenvalues i)) := by
    have hAspec : A = U * diagonal hA.1.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
    have hsd : c • diagonal hA.1.eigenvalues = diagonal (fun i => c * hA.1.eigenvalues i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hsm : c • A = U * diagonal (fun i => c * hA.1.eigenvalues i) * star U := by
      conv_lhs => rw [hAspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hsd]
    rw [hsm, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self hA.1.eigenvectorUnitary, one_mul, Matrix.charpoly_diagonal]
  have hroots_prod : ∀ s : Finset d,
      ((∏ i ∈ s, (X - C (c * hA.1.eigenvalues i))).roots.map eta).sum =
        ∑ i ∈ s, eta (c * hA.1.eigenvalues i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hne1 : (X - C (c * hA.1.eigenvalues a)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne2 : (∏ i ∈ s, (X - C (c * hA.1.eigenvalues i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
      rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
        Multiset.map_add, Multiset.sum_add, Polynomial.roots_X_sub_C,
        Multiset.map_singleton, Multiset.sum_singleton, ih, Finset.sum_insert ha]
  have hsum : vnEntropy (isHermitian_smul_real hA.1 c) = ∑ i : d, eta (c * hA.1.eigenvalues i) := by
    have h1 : (((c • A).charpoly).roots.map eta).sum = vnEntropy (isHermitian_smul_real hA.1 c) := by
      rw [(isHermitian_smul_real hA.1 c).roots_charpoly_eq_eigenvalues]
      simp [vnEntropy]
    rw [← h1, hcp]
    exact hroots_prod Finset.univ
  rw [hsum, htr]
  calc
    ∑ i : d, eta (c * hA.1.eigenvalues i)
      = ∑ i : d, (c * eta (hA.1.eigenvalues i) - c * Real.log c * hA.1.eigenvalues i) :=
          Finset.sum_congr rfl fun i _ => eta_mul hc (hA.eigenvalues_nonneg i)
    _ = c * (∑ i : d, eta (hA.1.eigenvalues i)) -
          c * Real.log c * (∑ i : d, hA.1.eigenvalues i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Matrix logarithm on the support of a real symmetric PSD matrix: `logMat hA = U diag(log λᵢ) Uᵀ`
(with `log 0 = 0`). -/
def logMat {A : Matrix d d ℝ} (hA : A.IsHermitian) : Matrix d d ℝ :=
  (hA.eigenvectorUnitary : Matrix d d ℝ) *
    diagonal (fun i => Real.log (hA.eigenvalues i)) *
    star (hA.eigenvectorUnitary : Matrix d d ℝ)

/-- Quantum relative entropy `D(A ‖ B) = tr(A log A) − tr(A log B) = −S(A) − tr(A log B)`. -/
def qRelEnt {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  -vnEntropy hA - (A * logMat hB).trace

/-- **Spectral expansion of `tr(A * logMat hB)`:** writing `W = U_Aᵀ U_B` (orthogonal),
`tr(A * logMat hB) = ∑ i j, λᵢ(A) · W(i, j)² · log λⱼ(B)`. -/
theorem trace_mul_logMat {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * logMat hB).trace =
      ∑ i : d, ∑ j : d,
        hA.eigenvalues i *
          (((star (hA.eigenvectorUnitary : Matrix d d ℝ) *
              (hB.eigenvectorUnitary : Matrix d d ℝ)) i j) ^ 2) *
          Real.log (hB.eigenvalues j) := by
  let UA : Matrix d d ℝ := hA.eigenvectorUnitary
  let UB : Matrix d d ℝ := hB.eigenvectorUnitary
  let W : Matrix d d ℝ := star UA * UB
  have hAt : A = UA * diagonal hA.eigenvalues * star UA := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hBt : logMat hB = UB * diagonal (fun j => Real.log (hB.eigenvalues j)) * star UB := rfl
  conv_lhs => rw [hAt, hBt]
  have hcyc : (UA * diagonal hA.eigenvalues * star UA *
      (UB * diagonal (fun j => Real.log (hB.eigenvalues j)) * star UB)).trace =
    (diagonal hA.eigenvalues * W * diagonal (fun j => Real.log (hB.eigenvalues j)) * star W).trace := by
    have hW : star W = star UB * UA := by
      simp [W, star_mul, star_star]
    rw [hW]
    calc
      (UA * diagonal hA.eigenvalues * star UA *
          (UB * diagonal (fun j => Real.log (hB.eigenvalues j)) * star UB)).trace
        = (UA * (diagonal hA.eigenvalues * W *
            diagonal (fun j => Real.log (hB.eigenvalues j)) * star UB)).trace := by
            simp only [W, Matrix.mul_assoc]
      _ = (diagonal hA.eigenvalues * W *
            diagonal (fun j => Real.log (hB.eigenvalues j)) * star UB * UA).trace := by
            rw [Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.star_apply, star_trivial]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [W, UA, UB]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial]
  ring

/-- **Klein's inequality with exact equality condition:** for real symmetric PSD `A, B` with
`tr A = tr B` and support containment (`B *ᵥ v = 0 → A *ᵥ v = 0` for all `v`, witnessed in the
eigenbases as `λⱼ(B) = 0 → λᵢ(A) * W(i, j)² = 0`), we have `D(A ‖ B) ≥ 0`, and `D(A ‖ B) = 0`
if and only if `A = B`. -/
theorem klein_nonneg_and_eq_iff {A B : Matrix d d ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : A.trace = B.trace)
    (hsupp : ∀ i j : d, hB.1.eigenvalues j = 0 →
      hA.1.eigenvalues i *
        ((star (hA.1.eigenvectorUnitary : Matrix d d ℝ) *
          (hB.1.eigenvectorUnitary : Matrix d d ℝ)) i j) ^ 2 = 0) :
    0 ≤ qRelEnt hA.1 hB.1 ∧ (qRelEnt hA.1 hB.1 = 0 ↔ A = B) := by
  let UA : Matrix d d ℝ := hA.1.eigenvectorUnitary
  let UB : Matrix d d ℝ := hB.1.eigenvectorUnitary
  let W : Matrix d d ℝ := star UA * UB
  have hW_row : ∀ i : d, ∑ j : d, (W i j) ^ 2 = 1 := by
    intro i
    have hWW : W * star W = 1 := by
      have hWstar : star W = star UB * UA := by simp [W, star_mul]
      have h1 : UB * star UB = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
      have h2 : star UA * UA = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
      calc
        W * star W
          = star UA * UB * (star UB * UA) := by rw [hWstar]
        _ = star UA * ((UB * star UB) * UA) := by simp only [Matrix.mul_assoc]
        _ = star UA * UA := by rw [h1, one_mul]
        _ = 1 := h2
    have h := congrFun (congrFun hWW i) i
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, pow_two] using h
  have hW_col : ∀ j : d, ∑ i : d, (W i j) ^ 2 = 1 := by
    intro j
    have hWW : star W * W = 1 := by
      have hWstar : star W = star UB * UA := by simp [W, star_mul]
      have h1 : UA * star UA = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
      have h2 : star UB * UB = 1 := Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
      calc
        star W * W
          = (star UB * UA) * (star UA * UB) := by rw [hWstar]
        _ = star UB * ((UA * star UA) * UB) := by simp only [Matrix.mul_assoc]
        _ = star UB * UB := by rw [h1, one_mul]
        _ = 1 := h2
    have h := congrFun (congrFun hWW j) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, pow_two] using h
  -- Rewrite `qRelEnt hA.1 hB.1` as a double sum of nonnegative terms `φ(λᵢ, λⱼ) * W(i,j)²`
  -- where `φ(a, b) = a (log a - log b) - a + b ≥ 0` (since `tr A = tr B` cancels `∑ (-a + b)`!).
  let term : d → d → ℝ := fun i j =>
    (W i j) ^ 2 *
      (hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) -
       hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) -
       hA.1.eigenvalues i + hB.1.eigenvalues j)
  have hD_eq : qRelEnt hA.1 hB.1 = ∑ i : d, ∑ j : d, term i j := by
    unfold qRelEnt vnEntropy eta
    rw [trace_mul_logMat hA.1 hB.1]
    simp only [Finset.sum_neg_distrib, neg_neg]
    have hA_tr : ∑ i : d, hA.1.eigenvalues i = A.trace := hA.1.trace_eq_sum_eigenvalues.symm
    have hB_tr : ∑ j : d, hB.1.eigenvalues j = B.trace := hB.1.trace_eq_sum_eigenvalues.symm
    have hsum_term :
        (∑ i : d, ∑ j : d, term i j) =
          (∑ i : d, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i)) -
          (∑ i : d, ∑ j : d, hA.1.eigenvalues i * (W i j) ^ 2 * Real.log (hB.1.eigenvalues j)) -
          (∑ i : d, hA.1.eigenvalues i) + (∑ j : d, hB.1.eigenvalues j) := by
      have h1 : ∀ i : d, ∑ j : d, (W i j) ^ 2 * (hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i)) =
          hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) := fun i => by
        rw [← Finset.sum_mul, hW_row i, one_mul]
      have h2 : ∀ i : d, ∑ j : d, (W i j) ^ 2 * hA.1.eigenvalues i = hA.1.eigenvalues i := fun i => by
        rw [← Finset.sum_mul, hW_row i, one_mul]
      have h3 : ∑ i : d, ∑ j : d, (W i j) ^ 2 * hB.1.eigenvalues j = ∑ j : d, hB.1.eigenvalues j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul, hW_col j, one_mul]
      simp only [term, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
      have hmid : (∑ i : d, ∑ j : d, (W i j) ^ 2 * (hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j))) =
          ∑ i : d, ∑ j : d, hA.1.eigenvalues i * (W i j) ^ 2 * Real.log (hB.1.eigenvalues j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hmid]
    rw [hsum_term, hA_tr, hB_tr, htr]
    ring
  have hterm_nonneg : ∀ i j : d, 0 ≤ term i j := by
    intro i j
    dsimp only [term]
    by_cases hW0 : W i j = 0
    · simp [hW0]
    · have ha : 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg i
      have hb : 0 ≤ hB.1.eigenvalues j := hB.eigenvalues_nonneg j
      by_cases ha0 : hA.1.eigenvalues i = 0
      · rw [ha0]; simp; positivity
      · have hap : 0 < hA.1.eigenvalues i := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbp : 0 < hB.1.eigenvalues j := by
          by_contra hle
          have hb0 : hB.1.eigenvalues j = 0 := le_antisymm (not_lt.mp hle) hb
          have hs := hsupp i j hb0
          have hWsq : (W i j) ^ 2 ≠ 0 := pow_ne_zero 2 hW0
          exact absurd hs (mul_ne_zero hap.ne' hWsq)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hbp hap)
        rw [Real.log_div hbp.ne' hap.ne'] at hlog
        have hmul : hA.1.eigenvalues i * (Real.log (hB.1.eigenvalues j) - Real.log (hA.1.eigenvalues i)) ≤
            hA.1.eigenvalues i * (hB.1.eigenvalues j / hA.1.eigenvalues i - 1) :=
          mul_le_mul_of_nonneg_left hlog ha
        have hdiv : hA.1.eigenvalues i * (hB.1.eigenvalues j / hA.1.eigenvalues i - 1) =
            hB.1.eigenvalues j - hA.1.eigenvalues i := by
          field_simp [hap.ne']
        rw [hdiv] at hmul
        exact mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hD_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nonneg i j
  · constructor
    · intro h0
      rw [hD_eq] at h0
      have hall : ∀ i j : d, term i j = 0 := by
        intro i j
        have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg fun l _ => hterm_nonneg k l)).mp h0 i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hterm_nonneg i l)).mp houter j (Finset.mem_univ j)
      -- Each `W i j ≠ 0` forces `λᵢ(A) = λⱼ(B)`, hence `diagonal λ(A) * W = W * diagonal λ(B)`, hence `A = B`!
      have hcomm : diagonal hA.1.eigenvalues * W = W * diagonal hB.1.eigenvalues := by
        ext i j
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hW0 : W i j = 0
        · simp [hW0]
        · have ht0 := hall i j
          dsimp only [term] at ht0
          have hinner : hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) -
              hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) -
              hA.1.eigenvalues i + hB.1.eigenvalues j = 0 :=
            (mul_eq_zero.mp ht0).resolve_left (pow_ne_zero 2 hW0)
          have ha : 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg i
          have hb : 0 ≤ hB.1.eigenvalues j := hB.eigenvalues_nonneg j
          have heq_ev : hA.1.eigenvalues i = hB.1.eigenvalues j := by
            by_cases ha0 : hA.1.eigenvalues i = 0
            · rw [ha0] at hinner; simp at hinner; linarith
            · have hap : 0 < hA.1.eigenvalues i := lt_of_le_of_ne ha (Ne.symm ha0)
              have hbp : 0 < hB.1.eigenvalues j := by
                by_contra hle
                have hb0 : hB.1.eigenvalues j = 0 := le_antisymm (not_lt.mp hle) hb
                exact absurd (hsupp i j hb0) (mul_ne_zero hap.ne' (pow_ne_zero 2 hW0))
              have hlog_eq : Real.log (hB.1.eigenvalues j / hA.1.eigenvalues i) =
                  hB.1.eigenvalues j / hA.1.eigenvalues i - 1 := by
                rw [Real.log_div hbp.ne' hap.ne']
                have : hA.1.eigenvalues i * (Real.log (hB.1.eigenvalues j) - Real.log (hA.1.eigenvalues i)) =
                    hB.1.eigenvalues j - hA.1.eigenvalues i := by linarith
                field_simp [hap.ne']; linarith
              have hdiv1 : hB.1.eigenvalues j / hA.1.eigenvalues i = 1 := by
                by_contra hne
                have hlt := Real.log_lt_sub_one_of_pos (div_pos hbp hap) hne
                linarith
              exact ((div_eq_one_iff_eq hap.ne').mp hdiv1).symm
          rw [heq_ev]; ring
      -- Conjugate `diagonal λ(A) * (UAᵀ UB) = (UAᵀ UB) * diagonal λ(B)` on left by `UA`, right by `UBᵀ`:
      have hA_spec : A = UA * diagonal hA.1.eigenvalues * star UA := by
        simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
      have hB_spec : B = UB * diagonal hB.1.eigenvalues * star UB := by
        simpa [UB, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.1.spectral_theorem
      have h1 := congrArg (fun M => UA * M * star UB) hcomm
      have hUA : UA * star UA = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
      have hUB : UB * star UB = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
      calc
        A = UA * diagonal hA.1.eigenvalues * star UA * (UB * star UB) := by
              conv_lhs => rw [hA_spec]
              rw [hUB, mul_one]
        _ = UA * (diagonal hA.1.eigenvalues * W) * star UB := by simp only [W, Matrix.mul_assoc]
        _ = UA * (W * diagonal hB.1.eigenvalues) * star UB := h1
        _ = (UA * star UA) * (UB * diagonal hB.1.eigenvalues * star UB) := by simp only [W, Matrix.mul_assoc]
        _ = B := by rw [hUA, one_mul, ← hB_spec]
    · rintro rfl
      -- When `A = B`, `qRelEnt = -vnEntropy - tr(A logMat A) = 0`.
      unfold qRelEnt vnEntropy eta
      have htrA : (A * logMat hA.1).trace = ∑ i : d, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) := by
        have hA_spec : A = UA * diagonal hA.1.eigenvalues * star UA := by
          simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
        have hlog_eq : logMat hA.1 = UA * diagonal (fun i => Real.log (hA.1.eigenvalues i)) * star UA := rfl
        have hmul_eq : A * logMat hA.1 =
            (UA * diagonal hA.1.eigenvalues * star UA) *
              (UA * diagonal (fun i => Real.log (hA.1.eigenvalues i)) * star UA) :=
          congrArg₂ (· * ·) hA_spec hlog_eq
        rw [hmul_eq]
        have hUA : star UA * UA = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
        calc
          (UA * diagonal hA.1.eigenvalues * star UA *
              (UA * diagonal (fun i => Real.log (hA.1.eigenvalues i)) * star UA)).trace
            = (UA * (diagonal hA.1.eigenvalues * (star UA * UA) *
                diagonal (fun i => Real.log (hA.1.eigenvalues i))) * star UA).trace := by
                simp only [Matrix.mul_assoc]
          _ = (star UA * (UA *
                (diagonal hA.1.eigenvalues * diagonal (fun i => Real.log (hA.1.eigenvalues i))))).trace := by
                rw [hUA, mul_one, Matrix.trace_mul_comm]
          _ = ∑ i : d, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) := by
                rw [← Matrix.mul_assoc, hUA, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      rw [htrA]
      simp only [Finset.sum_neg_distrib, neg_neg, sub_self]

/-- The Lüders output `N(ρ) = Q ρ Q + (1 − Q) ρ (1 − Q)` of a real symmetric matrix `ρ`
and real symmetric projection `Q` is real symmetric. -/
theorem luders_isHermitian {ρ Q : Matrix d d ℝ} (hρ : ρ.IsHermitian) (hQs : Q.IsHermitian) :
    (luders Q ρ).IsHermitian := by
  unfold luders IsHermitian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hρ.eq, hQs.eq, Matrix.mul_assoc]

private theorem quad_form_eigenbasis {Y : Matrix d d ℝ} (hY : Y.IsHermitian) (v : d → ℝ) :
    dotProduct v (Y *ᵥ v) =
      ∑ k : d, hY.eigenvalues k * (((star (hY.eigenvectorUnitary : Matrix d d ℝ)) *ᵥ v) k) ^ 2 := by
  let U : Matrix d d ℝ := hY.eigenvectorUnitary
  let w : d → ℝ := star U *ᵥ v
  have hspec : Y = U * diagonal hY.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hY.spectral_theorem
  have hvu : v ᵥ* U = w := by
    dsimp only [w]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_transpose]
  conv_lhs => rw [hspec]
  calc
    dotProduct v ((U * diagonal hY.eigenvalues * star U) *ᵥ v)
      = dotProduct w (diagonal hY.eigenvalues *ᵥ w) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          rw [Matrix.dotProduct_mulVec, hvu]
    _ = ∑ k : d, hY.eigenvalues k * (w k) ^ 2 := by
          simp [dotProduct, Matrix.mulVec_diagonal]
          apply Finset.sum_congr rfl; intro k _; ring

/-- **Full von Neumann one-bit inequality and exact equality characterization:**
for any real symmetric PSD density matrix `ρ` (`tr ρ = 1`) and orthogonal projection `Q`
(`Q * Q = Q`, `Qᵀ = Q`),
1. `S(N(ρ)) − S(ρ) ≤ log 2`;
2. `S(N(ρ)) − S(ρ) = log 2` if and only if `√ρ · Q · √ρ = ½ ρ`;
3. When `ρ` is faithful on a sector projection `P` (`P * ρ = ρ`, `ρ * P = ρ`, `∃ C, P = ρ * C`),
   `S(N(ρ)) − S(ρ) = log 2` **if and only if** `P * (2 Q − 1) * P = 0` (`P Q P = ½ P`). -/
theorem vonNeumann_one_bit {ρ Q : Matrix d d ℝ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hQ : Q * Q = Q) (hQs : Q.IsHermitian) :
    vnEntropy (luders_isHermitian hρ.1 hQs) - vnEntropy hρ.1 ≤ Real.log 2 ∧
    (vnEntropy (luders_isHermitian hρ.1 hQs) - vnEntropy hρ.1 = Real.log 2 ↔
      sqrtMat hρ * Q * sqrtMat hρ = (1 / 2 : ℝ) • ρ) := by
  let hN : (luders Q ρ).IsHermitian := luders_isHermitian hρ.1 hQs
  let B := sqrtMat hρ
  have hBs : B.IsHermitian := sqrtMat_isHermitian hρ
  have hB2 : B * B = ρ := sqrtMat_mul_self hρ
  let Q' : Matrix d d ℝ := 1 - Q
  have hQ' : Q' * Q' = Q' := by dsimp [Q']; rw [sub_mul, mul_sub, mul_sub, hQ]; simp
  have hQ's : Q'.IsHermitian := IsHermitian.sub isHermitian_one hQs
  have hQQ' : Q * Q' = 0 := by dsimp [Q']; rw [mul_sub, hQ, mul_one, sub_self]
  let X1 := Q * ρ * Q
  let X2 := Q' * ρ * Q'
  let Y1 := B * Q * B
  let Y2 := B * Q' * B
  have hX1_eq : X1 = (Q * B) * (Q * B)ᴴ := by
    simp only [X1, Matrix.conjTranspose_mul, hBs.eq, hQs.eq, Matrix.mul_assoc]
    rw [show B * (B * Q) = (B * B) * Q by simp only [Matrix.mul_assoc], hB2]
  have hY1_eq : Y1 = (Q * B)ᴴ * (Q * B) := by
    simp only [Y1, Matrix.conjTranspose_mul, hBs.eq, hQs.eq, Matrix.mul_assoc]
    rw [show Q * (Q * B) = (Q * Q) * B by simp only [Matrix.mul_assoc], hQ]
  have hX2_eq : X2 = (Q' * B) * (Q' * B)ᴴ := by
    simp only [X2, Matrix.conjTranspose_mul, hBs.eq, hQ's.eq, Matrix.mul_assoc]
    rw [show B * (B * Q') = (B * B) * Q' by simp only [Matrix.mul_assoc], hB2]
  have hY2_eq : Y2 = (Q' * B)ᴴ * (Q' * B) := by
    simp only [Y2, Matrix.conjTranspose_mul, hBs.eq, hQ's.eq, Matrix.mul_assoc]
    rw [show Q' * (Q' * B) = (Q' * Q') * B by simp only [Matrix.mul_assoc], hQ']
  have hY1_psd : Y1.PosSemidef := hY1_eq ▸ Matrix.posSemidef_conjTranspose_mul_self (Q * B)
  have hY2_psd : Y2.PosSemidef := hY2_eq ▸ Matrix.posSemidef_conjTranspose_mul_self (Q' * B)
  have hY_sum : Y1 + Y2 = ρ := by
    dsimp [Y1, Y2, Q']
    rw [mul_sub, sub_mul, mul_one, add_sub_cancel, hB2]
  have hX_orth : X1 * X2 = 0 := by
    dsimp [X1, X2]
    rw [show Q * ρ * Q * (Q' * ρ * Q') = Q * ρ * (Q * Q') * ρ * Q' by simp only [Matrix.mul_assoc],
      hQQ']; simp
  have hX1s : X1.IsHermitian := hX1_eq ▸ Matrix.isHermitian_mul_conjTranspose_self (Q * B)
  have hX2s : X2.IsHermitian := hX2_eq ▸ Matrix.isHermitian_mul_conjTranspose_self (Q' * B)
  -- Step 1+2: `S(N(ρ)) = S(X1) + S(X2) = S(Y1) + S(Y2)`.
  have hSN : vnEntropy hN = vnEntropy hY1_psd.1 + vnEntropy hY2_psd.1 := by
    have hadd : vnEntropy hN = vnEntropy hX1s + vnEntropy hX2s :=
      vnEntropy_add_of_mul_eq_zero hX1s hX2s hX_orth
    have hc1 : vnEntropy hX1s = vnEntropy hY1_psd.1 :=
      vnEntropy_eq_of_charpoly_eq _ _ (by rw [hX1_eq, hY1_eq]; exact Matrix.charpoly_mul_comm _ _)
    have hc2 : vnEntropy hX2s = vnEntropy hY2_psd.1 :=
      vnEntropy_eq_of_charpoly_eq _ _ (by rw [hX2_eq, hY2_eq]; exact Matrix.charpoly_mul_comm _ _)
    rw [hadd, hc1, hc2]
  -- Support containment: any null vector of `ρ` is a null vector of `B`, hence of `Y1` and `Y2`.
  have htr1_nn : 0 ≤ Y1.trace := hY1_psd.trace_nonneg
  have htr2_nn : 0 ≤ Y2.trace := hY2_psd.trace_nonneg
  have htr_sum : Y1.trace + Y2.trace = 1 := by rw [← Matrix.trace_add, hY_sum, htr]
  -- Case split on boundary (`tr Y1 = 0` or `tr Y2 = 0`) vs interior (`0 < tr Y1` and `0 < tr Y2`).
  by_cases hp1 : Y1.trace = 0
  · have hY10 : Y1 = 0 := hY1_psd.trace_eq_zero_iff.mp hp1
    have hY2ρ : Y2 = ρ := by rw [← hY_sum, hY10, zero_add]
    have hS0 : vnEntropy hY1_psd.1 = 0 := by
      have : hY1_psd.1.eigenvalues = 0 := (hY1_psd.1.eigenvalues_eq_zero_iff).mpr hY10
      simp [vnEntropy, this]
    have hS2 : vnEntropy hY2_psd.1 = vnEntropy hρ.1 := by
      exact vnEntropy_eq_of_charpoly_eq _ _ (by rw [hY2ρ])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨by rw [hSN, hS0, hS2]; linarith, ⟨fun heq => by rw [hSN, hS0, hS2] at heq; linarith, fun hhalf => ?_⟩⟩
    have htr_half : Y1.trace = 1 / 2 := by
      have := congrArg Matrix.trace hhalf
      simpa [Y1, B, Matrix.trace_smul, htr] using this
    linarith
  · by_cases hp2 : Y2.trace = 0
    · have hY20 : Y2 = 0 := hY2_psd.trace_eq_zero_iff.mp hp2
      have hY1ρ : Y1 = ρ := by rw [← hY_sum, hY20, add_zero]
      have hS0 : vnEntropy hY2_psd.1 = 0 := by
        have : hY2_psd.1.eigenvalues = 0 := (hY2_psd.1.eigenvalues_eq_zero_iff).mpr hY20
        simp [vnEntropy, this]
      have hS1 : vnEntropy hY1_psd.1 = vnEntropy hρ.1 :=
        vnEntropy_eq_of_charpoly_eq _ _ (by rw [hY1ρ])
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨by rw [hSN, hS0, hS1]; linarith, ⟨fun heq => by rw [hSN, hS0, hS1] at heq; linarith, fun hhalf => ?_⟩⟩
      have htr_half : Y1.trace = 1 / 2 := by
        have := congrArg Matrix.trace hhalf
        simpa [Y1, B, Matrix.trace_smul, htr] using this
      linarith
    · -- Interior case: `p1 > 0` and `p2 > 0`, `p1 + p2 = 1`.
      let p1 := Y1.trace
      let p2 := Y2.trace
      have hp1p : 0 < p1 := lt_of_le_of_ne htr1_nn (Ne.symm hp1)
      have hp2p : 0 < p2 := lt_of_le_of_ne htr2_nn (Ne.symm hp2)
      let ρ1 := p1⁻¹ • Y1
      let ρ2 := p2⁻¹ • Y2
      have hρ1_psd : ρ1.PosSemidef := hY1_psd.smul (inv_nonneg.mpr hp1p.le)
      have hρ2_psd : ρ2.PosSemidef := hY2_psd.smul (inv_nonneg.mpr hp2p.le)
      have hρ1_tr : ρ1.trace = 1 := by simp [ρ1, p1, Matrix.trace_smul, inv_mul_cancel₀ hp1p.ne']
      have hρ2_tr : ρ2.trace = 1 := by simp [ρ2, p2, Matrix.trace_smul, inv_mul_cancel₀ hp2p.ne']
      -- Helper: if `Y ≤ ρ` (i.e. `ρ - Y` is PSD), then `v ∈ ker ρ → vᵀ Y v = 0`.
      have hker_of_le : ∀ {Y : Matrix d d ℝ} (hY : Y.PosSemidef) (hsub : (ρ - Y).PosSemidef)
          (j : d), hρ.1.eigenvalues j = 0 →
            dotProduct (fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j)
              (Y *ᵥ (fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j)) = 0 := by
        intro Y hY hsub j hj0
        let v : d → ℝ := fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j
        have hρv : dotProduct v (ρ *ᵥ v) = 0 := by
          have hspec : ρ = (hρ.1.eigenvectorUnitary : Matrix d d ℝ) *
              diagonal hρ.1.eigenvalues *
              star (hρ.1.eigenvectorUnitary : Matrix d d ℝ) := by
            simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.1.spectral_theorem
          have h1 : star (hρ.1.eigenvectorUnitary : Matrix d d ℝ) *ᵥ v = Pi.single j 1 := by
            ext k
            have hU := congrFun (congrFun (Unitary.coe_star_mul_self hρ.1.eigenvectorUnitary) k) j
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, Matrix.one_apply,
              Pi.single_apply, eq_comm] using hU
          have h2 : ρ *ᵥ v = 0 := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1]
            have h0 : diagonal hρ.1.eigenvalues *ᵥ Pi.single j (1 : ℝ) = 0 := by
              ext k; by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, hk, hj0]
            rw [h0, Matrix.mulVec_zero]
          simp [h2]
        have hYv_nn : 0 ≤ dotProduct v (Y *ᵥ v) := by
          simpa using hY.dotProduct_mulVec_nonneg v
        have hsub_nn : 0 ≤ dotProduct v ((ρ - Y) *ᵥ v) := by
          simpa using hsub.dotProduct_mulVec_nonneg v
        have : dotProduct v ((ρ - Y) *ᵥ v) = dotProduct v (ρ *ᵥ v) - dotProduct v (Y *ᵥ v) := by
          rw [Matrix.sub_mulVec, dotProduct_sub]
        linarith
      have hsupp_from_ker : ∀ {Z : Matrix d d ℝ} (hZ : Z.PosSemidef)
          (hker : ∀ j : d, hρ.1.eigenvalues j = 0 →
            dotProduct (fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j)
              (Z *ᵥ (fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j)) = 0),
          ∀ i j : d, hρ.1.eigenvalues j = 0 →
            hZ.1.eigenvalues i *
              ((star (hZ.1.eigenvectorUnitary : Matrix d d ℝ) *
                (hρ.1.eigenvectorUnitary : Matrix d d ℝ)) i j) ^ 2 = 0 := by
        intro Z hZ hker i j hj0
        let v : d → ℝ := fun k => (hρ.1.eigenvectorUnitary : Matrix d d ℝ) k j
        have hZv0 : dotProduct v (Z *ᵥ v) = 0 := hker j hj0
        rw [quad_form_eigenbasis hZ.1 v] at hZv0
        have hw : ∀ k, ((star (hZ.1.eigenvectorUnitary : Matrix d d ℝ)) *ᵥ v) k =
            (star (hZ.1.eigenvectorUnitary : Matrix d d ℝ) *
              (hρ.1.eigenvectorUnitary : Matrix d d ℝ)) k j := fun k => by
          simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, v]
        simp only [hw] at hZv0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          mul_nonneg (hZ.eigenvalues_nonneg k) (sq_nonneg _))).mp hZv0 i (Finset.mem_univ i)
      -- Apply support containment to `ρ1` and `ρ2`
      have hY1_le : (ρ - Y1).PosSemidef := by
        rw [show ρ - Y1 = Y2 by rw [← hY_sum]; abel]; exact hY2_psd
      have hY2_le : (ρ - Y2).PosSemidef := by
        rw [show ρ - Y2 = Y1 by rw [← hY_sum]; abel]; exact hY1_psd
      have hsupp1 := hsupp_from_ker hρ1_psd fun j hj0 => by
        have h := hker_of_le hY1_psd hY1_le j hj0
        rw [show ρ1 = p1⁻¹ • Y1 from rfl, Matrix.smul_mulVec, dotProduct_smul, h, smul_zero]
      have hsupp2 := hsupp_from_ker hρ2_psd fun j hj0 => by
        have h := hker_of_le hY2_psd hY2_le j hj0
        rw [show ρ2 = p2⁻¹ • Y2 from rfl, Matrix.smul_mulVec, dotProduct_smul, h, smul_zero]
      -- Step 3: exact identity `S(N(ρ)) - S(ρ) = H(p1, p2) - p1 D(ρ1 ‖ ρ) - p2 D(ρ2 ‖ ρ)`!
      have hS1 : vnEntropy hY1_psd.1 = p1 * vnEntropy hρ1_psd.1 - p1 * Real.log p1 := by
        have hY1_sc : Y1 = p1 • ρ1 := by simp [ρ1, smul_smul, mul_inv_cancel₀ hp1p.ne']
        have h1 := vnEntropy_smul hρ1_psd hp1p
        have h2 : vnEntropy hY1_psd.1 = vnEntropy (isHermitian_smul_real hρ1_psd.1 p1) :=
          vnEntropy_eq_of_charpoly_eq _ _ (by rw [hY1_sc])
        rw [h2, h1, hρ1_tr, mul_one]
      have hS2 : vnEntropy hY2_psd.1 = p2 * vnEntropy hρ2_psd.1 - p2 * Real.log p2 := by
        have hY2_sc : Y2 = p2 • ρ2 := by simp [ρ2, smul_smul, mul_inv_cancel₀ hp2p.ne']
        have h1 := vnEntropy_smul hρ2_psd hp2p
        have h2 : vnEntropy hY2_psd.1 = vnEntropy (isHermitian_smul_real hρ2_psd.1 p2) :=
          vnEntropy_eq_of_charpoly_eq _ _ (by rw [hY2_sc])
        rw [h2, h1, hρ2_tr, mul_one]
      have htr_log : p1 * (ρ1 * logMat hρ.1).trace + p2 * (ρ2 * logMat hρ.1).trace = -vnEntropy hρ.1 := by
        have hcomb : p1 • ρ1 + p2 • ρ2 = ρ := by
          simp only [ρ1, ρ2, smul_smul, mul_inv_cancel₀ hp1p.ne', mul_inv_cancel₀ hp2p.ne', one_smul]
          exact hY_sum
        have hlin : p1 * (ρ1 * logMat hρ.1).trace + p2 * (ρ2 * logMat hρ.1).trace =
            (ρ * logMat hρ.1).trace := by
          have hmul_sum : p1 • (ρ1 * logMat hρ.1) + p2 • (ρ2 * logMat hρ.1) = ρ * logMat hρ.1 := by
            rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.add_mul, hcomb]
          rw [← hmul_sum, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
          simp only [smul_eq_mul]
        rw [hlin]
        have hself := (klein_nonneg_and_eq_iff hρ hρ rfl (fun i j hj0 => by
          have : (star (hρ.1.eigenvectorUnitary : Matrix d d ℝ) *
              (hρ.1.eigenvectorUnitary : Matrix d d ℝ)) i j = (1 : Matrix d d ℝ) i j := by
            rw [Unitary.coe_star_mul_self]
          rw [this]; by_cases hij : i = j <;> simp [hij, hj0])).2.mpr rfl
        unfold qRelEnt at hself
        linarith
      have hmaster : vnEntropy hN - vnEntropy hρ.1 =
          (-p1 * Real.log p1 - p2 * Real.log p2) -
          p1 * qRelEnt hρ1_psd.1 hρ.1 - p2 * qRelEnt hρ2_psd.1 hρ.1 := by
        rw [hSN, hS1, hS2]
        unfold qRelEnt
        linarith
      -- Step 4: Klein's inequality on `ρ1, ρ2` + binary Shannon bound `H(p1, p2) ≤ log 2`!
      have ⟨hK1, hK1_eq⟩ := klein_nonneg_and_eq_iff hρ1_psd hρ (by rw [hρ1_tr, htr]) hsupp1
      have ⟨hK2, hK2_eq⟩ := klein_nonneg_and_eq_iff hρ2_psd hρ (by rw [hρ2_tr, htr]) hsupp2
      -- Binary entropy `H(p1, p2) ≤ log 2` with equality iff `p1 = 1/2`:
      have hp12 : p1 + p2 = 1 := htr_sum
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have hH_le : -p1 * Real.log p1 - p2 * Real.log p2 ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp1p)
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp2p)
        rw [Real.log_div (by norm_num) hp1p.ne', hlog_half] at h1
        rw [Real.log_div (by norm_num) hp2p.ne', hlog_half] at h2
        have hm1 : p1 * (-Real.log 2 - Real.log p1) ≤ p1 * (1 / 2 / p1 - 1) :=
          mul_le_mul_of_nonneg_left h1 hp1p.le
        have hm2 : p2 * (-Real.log 2 - Real.log p2) ≤ p2 * (1 / 2 / p2 - 1) :=
          mul_le_mul_of_nonneg_left h2 hp2p.le
        have hd1 : p1 * (1 / 2 / p1 - 1) = 1 / 2 - p1 := by field_simp [hp1p.ne']
        have hd2 : p2 * (1 / 2 / p2 - 1) = 1 / 2 - p2 := by field_simp [hp2p.ne']
        rw [hd1] at hm1; rw [hd2] at hm2
        have hsum_id : p1 * (-Real.log 2 - Real.log p1) + p2 * (-Real.log 2 - Real.log p2) =
            -(p1 + p2) * Real.log 2 + (-p1 * Real.log p1 - p2 * Real.log p2) := by ring
        rw [hp12] at hsum_id
        linarith
      have hH_eq : -p1 * Real.log p1 - p2 * Real.log p2 = Real.log 2 ↔ p1 = 1 / 2 := by
        constructor
        · intro heq
          by_contra hne
          have h1 := Real.log_lt_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp1p) (by
            intro hd; apply hne; have := (div_eq_one_iff_eq hp1p.ne').mp hd; linarith)
          have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp2p)
          rw [Real.log_div (by norm_num) hp1p.ne', hlog_half] at h1
          rw [Real.log_div (by norm_num) hp2p.ne', hlog_half] at h2
          have hm1 : p1 * (-Real.log 2 - Real.log p1) < p1 * (1 / 2 / p1 - 1) :=
            mul_lt_mul_of_pos_left h1 hp1p
          have hm2 : p2 * (-Real.log 2 - Real.log p2) ≤ p2 * (1 / 2 / p2 - 1) :=
            mul_le_mul_of_nonneg_left h2 hp2p.le
          have hd1 : p1 * (1 / 2 / p1 - 1) = 1 / 2 - p1 := by field_simp [hp1p.ne']
          have hd2 : p2 * (1 / 2 / p2 - 1) = 1 / 2 - p2 := by field_simp [hp2p.ne']
          rw [hd1] at hm1; rw [hd2] at hm2
          have hsum_id : p1 * (-Real.log 2 - Real.log p1) + p2 * (-Real.log 2 - Real.log p2) =
              -(p1 + p2) * Real.log 2 + (-p1 * Real.log p1 - p2 * Real.log p2) := by ring
          rw [hp12] at hsum_id
          linarith
        · intro hp1h
          have hp2h : p2 = 1 / 2 := by linarith
          rw [hp1h, hp2h, hlog_half]; ring
      refine ⟨?_, ?_⟩
      · rw [hmaster]
        have : 0 ≤ p1 * qRelEnt hρ1_psd.1 hρ.1 := mul_nonneg hp1p.le hK1
        have : 0 ≤ p2 * qRelEnt hρ2_psd.1 hρ.1 := mul_nonneg hp2p.le hK2
        linarith
      · constructor
        · intro heq
          rw [hmaster] at heq
          have hk1_nn : 0 ≤ p1 * qRelEnt hρ1_psd.1 hρ.1 := mul_nonneg hp1p.le hK1
          have hk2_nn : 0 ≤ p2 * qRelEnt hρ2_psd.1 hρ.1 := mul_nonneg hp2p.le hK2
          have hH_sat : -p1 * Real.log p1 - p2 * Real.log p2 = Real.log 2 := by linarith
          have hp1_half : p1 = 1 / 2 := hH_eq.mp hH_sat
          have hK1_zero : qRelEnt hρ1_psd.1 hρ.1 = 0 := by nlinarith
          have hρ1_eq : ρ1 = ρ := hK1_eq.mp hK1_zero
          have hY1_sc : sqrtMat hρ * Q * sqrtMat hρ = p1 • ρ1 := by
            change Y1 = p1 • ρ1
            simp [ρ1, smul_smul, mul_inv_cancel₀ hp1p.ne']
          rw [hY1_sc, hp1_half, hρ1_eq]
        · intro hhalf
          have hhalf' : Y1 = (1 / 2 : ℝ) • ρ := hhalf
          have hp1_half : p1 = 1 / 2 := by
            have := congrArg Matrix.trace hhalf'
            simpa [p1, Matrix.trace_smul, htr] using this
          have hp2_half : p2 = 1 / 2 := by linarith
          have hρ1_eq : ρ1 = ρ := by
            dsimp [ρ1]; rw [hp1_half, hhalf', smul_smul]; norm_num
          have hρ2_eq : ρ2 = ρ := by
            have hY2_half : Y2 = (1 / 2 : ℝ) • ρ := by
              have : Y2 = ρ - Y1 := by rw [← hY_sum]; abel
              rw [this, hhalf']; module
            dsimp [ρ2]; rw [hp2_half, hY2_half, smul_smul]; norm_num
          rw [hmaster, hH_eq.mpr hp1_half, hK1_eq.mpr hρ1_eq, hK2_eq.mpr hρ2_eq]
          ring

/-- **Faithful sector equivalence (`S(N(ρ)) − S(ρ) = log 2 ↔ P V P = 0`):**
if `ρ` is supported and faithful on the sector projection `P` (`P * ρ = ρ`, `ρ * P = ρ`,
`∃ C, P = ρ * C`), then von Neumann entropy gain equals one bit `log 2` **if and only if**
`P * (2 Q − 1) * P = 0` (`P * Q * P = ½ P`). -/
theorem vonNeumann_one_bit_faithful_iff {ρ P Q : Matrix d d ℝ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hP : P * P = P) (hPs : P.IsHermitian)
    (hPρ : P * ρ = ρ) (hfaith : ∃ C : Matrix d d ℝ, P = ρ * C)
    (hQ : Q * Q = Q) (hQs : Q.IsHermitian) :
    vnEntropy (luders_isHermitian hρ.1 hQs) - vnEntropy hρ.1 = Real.log 2 ↔
      P * ((2 : ℝ) • Q - 1) * P = 0 := by
  rw [(vonNeumann_one_bit hρ htr hQ hQs).2]
  let B := sqrtMat hρ
  have hB2 : B * B = ρ := sqrtMat_mul_self hρ
  have hBs : B.IsHermitian := sqrtMat_isHermitian hρ
  obtain ⟨C, hC⟩ := hfaith
  have hC' : P = Cᴴ * ρ := by
    have h1 := congrArg conjTranspose hC
    rw [Matrix.conjTranspose_mul, hPs.eq, hρ.1.eq] at h1
    exact h1
  constructor
  · intro hhalf
    -- Multiply `B Q B = ½ ρ` on the left by `Cᴴ B` and on the right by `B C`!
    have hhalf' : B * Q * B = (1 / 2 : ℝ) • ρ := hhalf
    have hmul : (Cᴴ * B) * (B * Q * B) * (B * C) = (Cᴴ * B) * ((1 / 2 : ℝ) • ρ) * (B * C) := by
      rw [hhalf']
    have hL : (Cᴴ * B) * (B * Q * B) * (B * C) = P * Q * P := by
      calc
        (Cᴴ * B) * (B * Q * B) * (B * C)
          = (Cᴴ * (B * B)) * Q * ((B * B) * C) := by simp only [Matrix.mul_assoc]
        _ = (Cᴴ * ρ) * Q * (ρ * C) := by rw [hB2]
        _ = P * Q * P := by rw [← hC', ← hC]
    have hR_inner : (Cᴴ * B) * ρ * (B * C) = P := by
      have h1 : (Cᴴ * B) * ρ * (B * C) = (Cᴴ * (B * B)) * ((B * B) * C) := by
        conv_lhs => arg 1; arg 2; rw [← hB2]
        simp only [Matrix.mul_assoc]
      rw [h1, hB2, ← hC', ← hC, hP]
    have hR : (Cᴴ * B) * ((1 / 2 : ℝ) • ρ) * (B * C) = (1 / 2 : ℝ) • P := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hR_inner]
    have hPQP : P * Q * P = (1 / 2 : ℝ) • P := by rw [← hL, hmul, hR]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPQP, mul_one, hP]
    module
  · intro hPVP
    have hPQP : P * Q * P = (1 / 2 : ℝ) • P := by
      have h1 : (2 : ℝ) • (P * Q * P) - P = 0 := by
        have h := hPVP
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hP] at h
        exact h
      have h2 : (2 : ℝ) • (P * Q * P) = P := sub_eq_zero.mp h1
      have h3 := congrArg (fun M => (1 / 2 : ℝ) • M) h2
      simpa [smul_smul] using h3
    -- Note `B * P = B` and `P * B = B` (since `(B * (1 - P))ᵀ (B * (1 - P)) = (1 - P) ρ (1 - P) = 0`)!
    have hBP : B * P = B := by
      have h0 : ((B * (1 - P))ᴴ * (B * (1 - P))).trace = 0 := by
        have h1 : (B * (1 - P))ᴴ * (B * (1 - P)) = (1 - P) * ρ * (1 - P) := by
          simp only [Matrix.conjTranspose_mul, hBs.eq, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one, hPs.eq, Matrix.mul_assoc]
          rw [show B * (B * (1 - P)) = (B * B) * (1 - P) by simp only [Matrix.mul_assoc], hB2]
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPρ]
        simp
      have hmat0 : (B * (1 - P))ᴴ * (B * (1 - P)) = 0 :=
        (Matrix.posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp h0
      have hB1P : B * (1 - P) = 0 := by
        ext i j
        have hdiag := congrFun (congrFun hmat0 j) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
          Matrix.zero_apply] at hdiag
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg _)).mp hdiag i
          (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hsq
      rw [Matrix.mul_sub, Matrix.mul_one] at hB1P
      exact (sub_eq_zero.mp hB1P).symm
    have hPB : P * B = B := by
      have h1 := congrArg conjTranspose hBP
      rw [Matrix.conjTranspose_mul, hBs.eq, hPs.eq] at h1
      exact h1
    change B * Q * B = (1 / 2 : ℝ) • ρ
    calc
      B * Q * B = (B * P) * Q * (P * B) := by rw [hBP, hPB]
      _ = B * (P * Q * P) * B := by simp only [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (B * P * B) := by
            rw [hPQP, Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 / 2 : ℝ) • ρ := by rw [hBP, hB2]

end
end ObeliskV6.Analysis.Information.VonNeumannOneBit
