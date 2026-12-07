/-
The two by two Hermitian block behind the qubit chart, and its cone.

Source. Two places. (1) The canon-side file `math/lean/Obelisk/QubitChart.lean`, which states
the qubit chart of a cell in Bloch-vector form only and says in its header that the matrix
identities behind its readings are taken from the note, not proved; this file proves them.
(2) The old repository's module `theory/proofs/lean/Obelisk/StokesCone.lean` (repository
`/Users/will/Developer/obelisk`, `main` at commit `3a067ad6`), from which the results that are
plain mathematics of the two by two block and its cone are restated here on the definitions
below. Nothing here is canon.

How the objects are represented.

* `stokesJ S0 S1 S2 S3` is the complex matrix `½[[S0 + S3, S1 − S2·i], [S1 + S2·i, S0 − S3]]`
  with real total `S0` and real arrow `(S1, S2, S3)`. Every Hermitian two by two matrix is one
  of these (`hermitian_eq_stokesJ`). `rad S1 S2 S3 = √(S1² + S2² + S3²)` is the arrow's length.
* `pauliX`, `pauliY`, `pauliZ` are the three Pauli matrices.
* For a canon Bloch vector `v : ObeliskV3.Bloch ℝ`, `rho v = ½(1 + x·σx + y·σy + z·σz)`, a
  `Matrix (Fin 2) (Fin 2) ℂ`; it is `stokesJ 1 x y z` (`rho_eq_stokesJ`). The canon definitions
  `Bloch.sqNorm`, `transverseSq`, `purityTwice`, `dephase`, `partialDephase`, `zRot`, `scale`,
  `diagonal` and `Represents` are used unchanged.
* `zPhase α` is `diag(e^{−iα/2}, e^{iα/2})`.
* "No negative value" is Mathlib's `Matrix.PosSemidef`.

What is proved.

* The block: `rho v` is Hermitian with trace one and determinant `(1 − |v|²)/4`. It has no
  negative value exactly when `|v|² ≤ 1`, and is positive definite exactly when `|v|² < 1`. For
  the general block, no negative value exactly when `S0 ≥ 0` and `S0² ≥ S1² + S2² + S3²` (the
  closed forward cone). Its only eigenvalues are `(S0 ± r)/2`; both are attained, and they are
  the least and greatest values of its form on unit vectors. Cayley–Hamilton. The map from the
  four numbers to the block is one to one, and every Hermitian matrix, and every Hermitian
  matrix of trace one, is reached (state reconstruction).
* The boundary of the cone: no negative value, zero determinant and not zero holds exactly
  when `r = S0 > 0`, and exactly when the block is `w w*` for a non-zero `w`. For `rho v`:
  `|v|² = 1` exactly when `rho v` is `w w*` for some non-zero `w`, and exactly when
  `rho v * rho v = rho v`. Every pair `(a, b)` gives a block whose four numbers satisfy
  `S1² + S2² + S3² = S0²`; it is on the boundary when the pair is not `(0, 0)`, which gives the
  zero block.
* The readings of the canon file: the Pauli expectations `tr(ρ σi)` are `x, y, z`;
  `2 tr ρ² = Bloch.purityTwice v`; `4|ρ₀₁|² = Bloch.transverseSq v`.
* The operations of the canon file as matrices: `(ρ + σz ρ σz)/2 = ρ(dephase v)`;
  `((1+η)/2)ρ + ((1−η)/2)σz ρ σz = ρ(partialDephase η v)`; `zPhase α` is unitary and
  `zPhase α · ρ · zPhase αᴴ = ρ(zRot (cos α) (sin α) v)`; `c·ρ + (1−c)·I/2 = ρ(scale c v)`;
  `diag((1+t)/2, (1−t)/2) = ρ(diagonal t)`. Reading along any unit axis `n`: the projection
  `stokesJ 1 n` is idempotent, its trace against the block is `(S0 + S·n)/2`, and the two-outcome
  dephasing along `n` keeps the total and replaces the arrow by its component along `n`.
* The canon chart read as matrices: the chart state of a cell has no negative value, trace one,
  determinant `(1 − r²)/4` and eigenvalues `(1 ± r)/2`.
* The shadow entropy: with `H(c)` the binary entropy in bits of `(1 ± c)/2`, for a Bloch vector
  of length at most one and a unit axis `n`, `0 ≤ H(|v|) ≤ H(n·v) ≤ 1`; the gap is zero exactly
  when `v` lies along `n`, and one exactly when `|v| = 1` and `n·v = 0`.

What is not covered.

* That any matrix here is a state of the theory; any reading of the total, the arrow, the
  entropy or the gap. The quantum reading of `rho` is declared by the canon note, not derived.
* From the old module, left out: everything stated on the old repository's `Place`,
  `coneRadius`, `Place.departure`, `ConeStateSpace.blockM` and `blockQ` (old encodings: the
  departure least-value results A10 and the real slice A11, and `departure_eq_trace_diff`);
  Part B's 45° statements (`jones_linear`, `jones_diag`, `jones_circular`, `two_angles`), whose
  content is a reading of two angles rather than a fact about the block; Part E's arms and mirror
  (`down_eq`, `across_eq`, `mirror_*`, `half_arms_eq`, `mirror_eq_abs`), which are built on the
  old encoding of the two arms; Part E's `step_posSemidef` and `tangent_inward`, which are about
  a change of the block (rule 2); the five-region case analysis `regions_real` /
  `regions_exhaustive`, which is arithmetic on two reals with no matrix content; the scalar
  monotonicity facts C6 (`gap_strictMono_transverse`, `gap_at_zero_shadow`) and the example C5.
* The von Neumann entropy as a function of a matrix is not defined; `H(|v|)` is read as the
  entropy of the spectrum only through the eigenvalue theorem.
-/

import Mathlib
import ObeliskV6.Analysis.V3.Lenses.QubitChart

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/StokesMatrix.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3M.StokesMatrix

open ObeliskV3 Matrix Complex
open scoped ComplexOrder

noncomputable section

local notation "cj" => starRingEnd ℂ

/-! ## The block, the Pauli matrices and `rho` -/

/-- The Hermitian two by two block with total `S0` and arrow `(S1, S2, S3)`. -/
def stokesJ (S0 S1 S2 S3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((S0 : ℂ) + S3) / 2, ((S1 : ℂ) - S2 * I) / 2;
     ((S1 : ℂ) + S2 * I) / 2, ((S0 : ℂ) - S3) / 2]

/-- The length of the arrow, `√(S1² + S2² + S3²)`. -/
def rad (S1 S2 S3 : ℝ) : ℝ := Real.sqrt (S1 ^ 2 + S2 ^ 2 + S3 ^ 2)

/-- The Pauli matrix `σx`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The Pauli matrix `σz`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix of a real Bloch vector, `ρ(v) = (1 + x·σx + y·σy + z·σz)/2`. -/
def rho (v : Bloch ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (v.x : ℂ) • pauliX + (v.y : ℂ) • pauliY + (v.z : ℂ) • pauliZ)

/-- `ρ(v)` is the block with total one and arrow `v`. -/
theorem rho_eq_stokesJ (v : Bloch ℝ) : rho v = stokesJ 1 v.x v.y v.z := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rho, stokesJ, pauliX, pauliY, pauliZ] <;> ring

private theorem rad_nonneg (S1 S2 S3 : ℝ) : 0 ≤ rad S1 S2 S3 := Real.sqrt_nonneg _

private theorem rad_sq (S1 S2 S3 : ℝ) : rad S1 S2 S3 ^ 2 = S1 ^ 2 + S2 ^ 2 + S3 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem rad_bloch (v : Bloch ℝ) : rad v.x v.y v.z ^ 2 = Bloch.sqNorm v := by
  rw [rad_sq]; rfl

/-- The block is Hermitian. -/
theorem stokesJ_isHermitian (S0 S1 S2 S3 : ℝ) : (stokesJ S0 S1 S2 S3).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ]

/-- The block has trace `S0`. -/
theorem stokesJ_trace (S0 S1 S2 S3 : ℝ) : (stokesJ S0 S1 S2 S3).trace = S0 := by
  rw [stokesJ, Matrix.trace_fin_two_of]; ring

/-- The block has determinant `(S0² − (S1² + S2² + S3²))/4`, a quarter of the cone's form. -/
theorem stokesJ_det (S0 S1 S2 S3 : ℝ) :
    (stokesJ S0 S1 S2 S3).det = (((S0 ^ 2 - (S1 ^ 2 + S2 ^ 2 + S3 ^ 2)) / 4 : ℝ) : ℂ) := by
  rw [stokesJ, Matrix.det_fin_two_of]
  apply Complex.ext <;> simp [pow_two] <;> ring

/-- `ρ(v)` is Hermitian, has trace one and determinant `(1 − |v|²)/4`. -/
theorem rho_hermitian_trace_det (v : Bloch ℝ) :
    (rho v).IsHermitian ∧ (rho v).trace = 1 ∧
      (rho v).det = (((1 - Bloch.sqNorm v) / 4 : ℝ) : ℂ) := by
  rw [rho_eq_stokesJ]
  refine ⟨stokesJ_isHermitian _ _ _ _, by rw [stokesJ_trace]; simp, ?_⟩
  rw [stokesJ_det]; simp [Bloch.sqNorm]

/-! ## The quadratic form and the eigenvalues -/

/-- The quadratic form of the block at `(u0, u1)`. -/
def stokesQ (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) : ℝ :=
  (S0 * (normSq u0 + normSq u1) + S1 * (2 * (cj u0 * u1).re)
    + S2 * (2 * (cj u0 * u1).im) + S3 * (normSq u0 - normSq u1)) / 2

private theorem hopf_sq (u0 u1 : ℂ) :
    (2 * (cj u0 * u1).re) ^ 2 + (2 * (cj u0 * u1).im) ^ 2 + (normSq u0 - normSq u1) ^ 2
      = (normSq u0 + normSq u1) ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- The form `u* J u` of the block is `stokesQ`. -/
theorem stokesJ_quad (S0 S1 S2 S3 : ℝ) (u : Fin 2 → ℂ) :
    star u ⬝ᵥ (stokesJ S0 S1 S2 S3 *ᵥ u) = (stokesQ S0 S1 S2 S3 (u 0) (u 1) : ℂ) := by
  apply Complex.ext <;>
    simp [stokesJ, stokesQ, dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

private theorem cs3 (x1 x2 x3 y1 y2 y3 : ℝ) :
    |x1 * y1 + x2 * y2 + x3 * y3|
      ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
    sq_nonneg (x2 * y3 - x3 * y2)]

private theorem arrow_abs_le (S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    |S1 * (2 * (cj u0 * u1).re) + S2 * (2 * (cj u0 * u1).im) + S3 * (normSq u0 - normSq u1)|
      ≤ rad S1 S2 S3 * (normSq u0 + normSq u1) := by
  have h := cs3 S1 S2 S3 (2 * (cj u0 * u1).re) (2 * (cj u0 * u1).im) (normSq u0 - normSq u1)
  rwa [hopf_sq, Real.sqrt_sq (by positivity [Complex.normSq_nonneg u0, Complex.normSq_nonneg u1])]
    at h

private theorem stokesQ_ge_hom (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    (S0 - rad S1 S2 S3) / 2 * (normSq u0 + normSq u1) ≤ stokesQ S0 S1 S2 S3 u0 u1 := by
  have h := (abs_le.1 (arrow_abs_le S1 S2 S3 u0 u1)).1
  unfold stokesQ; nlinarith

private theorem stokesQ_le_hom (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    stokesQ S0 S1 S2 S3 u0 u1 ≤ (S0 + rad S1 S2 S3) / 2 * (normSq u0 + normSq u1) := by
  have h := (abs_le.1 (arrow_abs_le S1 S2 S3 u0 u1)).2
  unfold stokesQ; nlinarith

private theorem rad_add_S3_nonneg (S1 S2 S3 : ℝ) : 0 ≤ S3 + rad S1 S2 S3 := by
  have h : |S3| ≤ rad S1 S2 S3 := by
    unfold rad; apply Real.abs_le_sqrt; nlinarith [sq_nonneg S1, sq_nonneg S2]
  have := neg_abs_le S3
  linarith

private theorem S12_zero_of {S1 S2 S3 : ℝ} (h : S3 + rad S1 S2 S3 = 0) : S1 = 0 ∧ S2 = 0 := by
  have hr := rad_sq S1 S2 S3
  have e : rad S1 S2 S3 = -S3 := by linarith
  rw [e] at hr
  constructor <;> nlinarith [sq_nonneg S1, sq_nonneg S2]

/-- The smaller value `(S0 − r)/2` is an eigenvalue of the block, with a non-zero eigenvector. -/
theorem stokesJ_eigen_min (S0 S1 S2 S3 : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      stokesJ S0 S1 S2 S3 *ᵥ v = (((S0 - rad S1 S2 S3) / 2 : ℝ) : ℂ) • v := by
  have hr2 := rad_sq S1 S2 S3
  set r := rad S1 S2 S3
  rcases (rad_add_S3_nonneg S1 S2 S3).lt_or_eq with hpos | hzero
  · refine ⟨![-((S1 : ℂ) - S2 * I), (S3 : ℂ) + r], ?_, ?_⟩
    · intro h
      have := congrArg Complex.re (congrFun h 1)
      simp at this; linarith
    · ext i; fin_cases i <;> apply Complex.ext <;>
        simp [stokesJ, mulVec, dotProduct, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (1/2 : ℝ) * hr2
  · obtain ⟨h1, h2⟩ := S12_zero_of hzero.symm
    have h3 : r = -S3 := by linarith
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have := congrArg Complex.re (congrFun h 0)
      simp at this
    · ext i; fin_cases i <;> apply Complex.ext <;>
        simp [stokesJ, mulVec, dotProduct, Fin.sum_univ_two, h1, h2, h3]

/-- The larger value `(S0 + r)/2` is an eigenvalue of the block, with a non-zero eigenvector. -/
theorem stokesJ_eigen_max (S0 S1 S2 S3 : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      stokesJ S0 S1 S2 S3 *ᵥ v = (((S0 + rad S1 S2 S3) / 2 : ℝ) : ℂ) • v := by
  have hr2 := rad_sq S1 S2 S3
  set r := rad S1 S2 S3
  rcases (rad_add_S3_nonneg S1 S2 S3).lt_or_eq with hpos | hzero
  · refine ⟨![(S3 : ℂ) + r, (S1 : ℂ) + S2 * I], ?_, ?_⟩
    · intro h
      have := congrArg Complex.re (congrFun h 0)
      simp at this; linarith
    · ext i; fin_cases i <;> apply Complex.ext <;>
        simp [stokesJ, mulVec, dotProduct, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (1/2 : ℝ) * hr2 | linear_combination (-1/2 : ℝ) * hr2
  · obtain ⟨h1, h2⟩ := S12_zero_of hzero.symm
    have h3 : r = -S3 := by linarith
    refine ⟨![0, 1], ?_, ?_⟩
    · intro h
      have := congrArg Complex.re (congrFun h 1)
      simp at this
    · ext i; fin_cases i <;> apply Complex.ext <;>
        simp [stokesJ, mulVec, dotProduct, Fin.sum_univ_two, h1, h2, h3]
      all_goals ring

private theorem stokesQ_smul (S0 S1 S2 S3 c : ℝ) (u0 u1 : ℂ) :
    stokesQ S0 S1 S2 S3 ((c : ℂ) * u0) ((c : ℂ) * u1) = c ^ 2 * stokesQ S0 S1 S2 S3 u0 u1 := by
  simp [stokesQ, Complex.normSq_apply]; ring

private theorem normSq_sum_pos {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < normSq (x 0) + normSq (x 1) := by
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h0 : normSq (x 0) = 0 := by
    linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1)]
  have h1 : normSq (x 1) = 0 := by
    linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1)]
  apply hx
  ext i; fin_cases i
  · exact Complex.normSq_eq_zero.1 h0
  · exact Complex.normSq_eq_zero.1 h1

private theorem attain_of_eigen {S0 S1 S2 S3 μ : ℝ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (he : stokesJ S0 S1 S2 S3 *ᵥ v = (μ : ℂ) • v) :
    ∃ u0 u1 : ℂ, normSq u0 + normSq u1 = 1 ∧ stokesQ S0 S1 S2 S3 u0 u1 = μ := by
  set s := normSq (v 0) + normSq (v 1) with hs
  have hspos : 0 < s := normSq_sum_pos hv
  have hval : stokesQ S0 S1 S2 S3 (v 0) (v 1) = μ * s := by
    have h := stokesJ_quad S0 S1 S2 S3 v
    rw [he] at h
    have h' : star v ⬝ᵥ ((μ : ℂ) • v) = ((μ * s : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [dotProduct, Fin.sum_univ_two, hs, Complex.normSq_apply] <;> ring
    rw [h'] at h
    exact_mod_cast h.symm
  set c := (Real.sqrt s)⁻¹
  have hc2 : c ^ 2 = s⁻¹ := by simp only [c, inv_pow, Real.sq_sqrt hspos.le]
  refine ⟨(c : ℂ) * v 0, (c : ℂ) * v 1, ?_, ?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    have : c * c * normSq (v 0) + c * c * normSq (v 1) = c ^ 2 * s := by
      rw [hs]; ring
    rw [this, hc2, inv_mul_cancel₀ hspos.ne']
  · rw [stokesQ_smul, hval, hc2]; field_simp

/-- On unit vectors the form of the block has least value `(S0 − r)/2`. -/
theorem stokesQ_isLeast (S0 S1 S2 S3 : ℝ) :
    IsLeast {q | ∃ u0 u1 : ℂ, normSq u0 + normSq u1 = 1 ∧ q = stokesQ S0 S1 S2 S3 u0 u1}
      ((S0 - rad S1 S2 S3) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := stokesJ_eigen_min S0 S1 S2 S3
    obtain ⟨u0, u1, hu, hq⟩ := attain_of_eigen hv he
    exact ⟨u0, u1, hu, hq.symm⟩
  · rintro q ⟨u0, u1, hu, rfl⟩
    have := stokesQ_ge_hom S0 S1 S2 S3 u0 u1
    rwa [hu, mul_one] at this

/-- On unit vectors the form of the block has greatest value `(S0 + r)/2`. -/
theorem stokesQ_isGreatest (S0 S1 S2 S3 : ℝ) :
    IsGreatest {q | ∃ u0 u1 : ℂ, normSq u0 + normSq u1 = 1 ∧ q = stokesQ S0 S1 S2 S3 u0 u1}
      ((S0 + rad S1 S2 S3) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := stokesJ_eigen_max S0 S1 S2 S3
    obtain ⟨u0, u1, hu, hq⟩ := attain_of_eigen hv he
    exact ⟨u0, u1, hu, hq.symm⟩
  · rintro q ⟨u0, u1, hu, rfl⟩
    have := stokesQ_le_hom S0 S1 S2 S3 u0 u1
    rwa [hu, mul_one] at this

/-- Cayley–Hamilton for the block: `J * J = S0 • J − ((S0² − r²)/4) • 1`. -/
theorem stokesJ_sq (S0 S1 S2 S3 : ℝ) :
    stokesJ S0 S1 S2 S3 * stokesJ S0 S1 S2 S3
      = (S0 : ℂ) • stokesJ S0 S1 S2 S3 - (((S0 ^ 2 - rad S1 S2 S3 ^ 2) / 4 : ℝ) : ℂ) • 1 := by
  rw [rad_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring

/-- Every complex eigenvalue of the block is `(S0 + r)/2` or `(S0 − r)/2`. -/
theorem stokesJ_eigenvalue {S0 S1 S2 S3 : ℝ} {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (he : stokesJ S0 S1 S2 S3 *ᵥ v = μ • v) :
    μ = (((S0 + rad S1 S2 S3) / 2 : ℝ) : ℂ) ∨ μ = (((S0 - rad S1 S2 S3) / 2 : ℝ) : ℂ) := by
  set d : ℂ := (((S0 ^ 2 - rad S1 S2 S3 ^ 2) / 4 : ℝ) : ℂ) with hd
  have h2 : (stokesJ S0 S1 S2 S3 * stokesJ S0 S1 S2 S3) *ᵥ v = (μ * μ) • v := by
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul]
  rw [stokesJ_sq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    he, smul_smul] at h2
  have h3 : (μ * μ - S0 * μ + d) • v = 0 := by
    rw [add_smul, sub_smul, ← h2]; abel
  rcases smul_eq_zero.1 h3 with h | h
  · have hf : (μ - (((S0 + rad S1 S2 S3) / 2 : ℝ) : ℂ)) * (μ - (((S0 - rad S1 S2 S3) / 2 : ℝ) : ℂ))
        = 0 := by
      rw [← h, hd]; push_cast; ring
    rcases mul_eq_zero.1 hf with h' | h'
    · left; exact sub_eq_zero.1 h'
    · right; exact sub_eq_zero.1 h'
  · exact absurd h hv

/-! ## The cone: no negative value -/

/-- The block has no negative value exactly when the arrow is no longer than the total. -/
theorem stokesJ_posSemidef_iff (S0 S1 S2 S3 : ℝ) :
    (stokesJ S0 S1 S2 S3).PosSemidef ↔ rad S1 S2 S3 ≤ S0 := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨u0, u1, hu, hq⟩ := (stokesQ_isLeast S0 S1 S2 S3).1
    have := h ![u0, u1]
    rw [stokesJ_quad] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.zero_le_real] at this
    linarith
  · intro h
    refine ⟨stokesJ_isHermitian _ _ _ _, fun x => ?_⟩
    rw [stokesJ_quad, Complex.zero_le_real]
    have := stokesQ_ge_hom S0 S1 S2 S3 (x 0) (x 1)
    have : 0 ≤ (S0 - rad S1 S2 S3) / 2 * (normSq (x 0) + normSq (x 1)) :=
      mul_nonneg (by linarith) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    linarith

/-- The cone condition: the block has no negative value exactly when `S0 ≥ 0` and
`S0² ≥ S1² + S2² + S3²` (the closed forward cone; the second inequality alone also admits the
backward cone `S0 ≤ −r`). -/
theorem stokesJ_posSemidef_iff_cone (S0 S1 S2 S3 : ℝ) :
    (stokesJ S0 S1 S2 S3).PosSemidef ↔ 0 ≤ S0 ∧ S1 ^ 2 + S2 ^ 2 + S3 ^ 2 ≤ S0 ^ 2 := by
  rw [stokesJ_posSemidef_iff, rad, Real.sqrt_le_iff]

/-- The block is positive definite exactly when the arrow is shorter than the total. -/
theorem stokesJ_posDef_iff (S0 S1 S2 S3 : ℝ) :
    (stokesJ S0 S1 S2 S3).PosDef ↔ rad S1 S2 S3 < S0 := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨v, hv, he⟩ := stokesJ_eigen_min S0 S1 S2 S3
    obtain ⟨u0, u1, hu, hq⟩ := attain_of_eigen hv he
    have hne : (![u0, u1] : Fin 2 → ℂ) ≠ 0 := by
      intro h0
      have a := congrFun h0 0
      have b := congrFun h0 1
      simp at a b
      rw [a, b] at hu; simp at hu
    have := h hne
    rw [stokesJ_quad] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.zero_lt_real] at this
    linarith
  · intro h
    refine ⟨stokesJ_isHermitian _ _ _ _, fun x hx => ?_⟩
    rw [stokesJ_quad, Complex.zero_lt_real]
    have := stokesQ_ge_hom S0 S1 S2 S3 (x 0) (x 1)
    have : 0 < (S0 - rad S1 S2 S3) / 2 * (normSq (x 0) + normSq (x 1)) :=
      mul_pos (by linarith) (normSq_sum_pos hx)
    linarith

/-- `ρ(v)` has no negative value exactly when `|v|² ≤ 1`. -/
theorem rho_posSemidef_iff (v : Bloch ℝ) : (rho v).PosSemidef ↔ Bloch.sqNorm v ≤ 1 := by
  rw [rho_eq_stokesJ, stokesJ_posSemidef_iff_cone]
  simp [Bloch.sqNorm]

/-- `ρ(v)` is positive definite exactly when `|v|² < 1`. -/
theorem rho_posDef_iff (v : Bloch ℝ) : (rho v).PosDef ↔ Bloch.sqNorm v < 1 := by
  rw [rho_eq_stokesJ, stokesJ_posDef_iff, rad, Real.sqrt_lt' one_pos]
  simp [Bloch.sqNorm]

/-! ## One to one, onto, and the boundary -/

private theorem stokesJ_entries {S0 S1 S2 S3 : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : stokesJ S0 S1 S2 S3 = M) :
    S0 = (M 0 0 + M 1 1).re ∧ S1 = 2 * (M 1 0).re ∧ S2 = 2 * (M 1 0).im ∧
      S3 = (M 0 0 - M 1 1).re := by
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stokesJ] <;> ring

/-- The block is one to one in its four numbers. -/
theorem stokesJ_inj {S0 S1 S2 S3 T0 T1 T2 T3 : ℝ}
    (h : stokesJ S0 S1 S2 S3 = stokesJ T0 T1 T2 T3) :
    S0 = T0 ∧ S1 = T1 ∧ S2 = T2 ∧ S3 = T3 := by
  obtain ⟨a, b, c, d⟩ := stokesJ_entries h
  obtain ⟨a', b', c', d'⟩ := stokesJ_entries (rfl : stokesJ T0 T1 T2 T3 = _)
  exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm, d.trans d'.symm⟩

/-- Every Hermitian two by two matrix is the block of its four numbers. -/
theorem hermitian_eq_stokesJ {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M = stokesJ (M 0 0 + M 1 1).re (2 * (M 1 0).re) (2 * (M 1 0).im) (M 0 0 - M 1 1).re := by
  have h00 : (M 0 0).im = 0 := by
    have := congrArg Complex.im (hM.apply 0 0); simp at this; linarith
  have h11 : (M 1 1).im = 0 := by
    have := congrArg Complex.im (hM.apply 1 1); simp at this; linarith
  have h01 : M 0 1 = star (M 1 0) := (hM.apply 0 1).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ, h00, h11, h01]
  all_goals ring

/-- Reconstruction: a Hermitian matrix of trace one is `ρ` of exactly one Bloch vector, the one
whose components are its Pauli expectations `2 re M₁₀`, `2 im M₁₀`, `re (M₀₀ − M₁₁)`. -/
theorem hermitian_trace_one_eq_rho {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (ht : M.trace = 1) :
    M = rho ⟨2 * (M 1 0).re, 2 * (M 1 0).im, (M 0 0 - M 1 1).re⟩ ∧
    ∀ v : Bloch ℝ, M = rho v → v = ⟨2 * (M 1 0).re, 2 * (M 1 0).im, (M 0 0 - M 1 1).re⟩ := by
  have h0 : (M 0 0 + M 1 1).re = 1 := by rw [← Matrix.trace_fin_two, ht]; simp
  refine ⟨?_, ?_⟩
  · rw [rho_eq_stokesJ]
    have := hermitian_eq_stokesJ hM
    rwa [h0] at this
  · intro v hv
    rw [rho_eq_stokesJ] at hv
    obtain ⟨-, b, c, d⟩ := stokesJ_entries hv.symm
    cases v
    simp only [Bloch.mk.injEq]
    exact ⟨b, c, d⟩

/-- `ρ` is one to one. -/
theorem rho_inj {v w : Bloch ℝ} (h : rho v = rho w) : v = w := by
  rw [rho_eq_stokesJ, rho_eq_stokesJ] at h
  obtain ⟨-, b, c, d⟩ := stokesJ_inj h
  cases v; cases w
  simp only [Bloch.mk.injEq] at *
  exact ⟨b, c, d⟩

private theorem r_eq_zero_iff (S1 S2 S3 : ℝ) : rad S1 S2 S3 = 0 ↔ S1 = 0 ∧ S2 = 0 ∧ S3 = 0 := by
  constructor
  · intro h
    have h2 := rad_sq S1 S2 S3
    rw [h] at h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg S1, sq_nonneg S2, sq_nonneg S3]
  · rintro ⟨rfl, rfl, rfl⟩; simp [rad]

private theorem apex_iff (S0 S1 S2 S3 : ℝ) :
    stokesJ S0 S1 S2 S3 = 0 ↔ S0 = 0 ∧ (S1 = 0 ∧ S2 = 0 ∧ S3 = 0) := by
  constructor
  · intro h
    have h' : stokesJ S0 S1 S2 S3 = stokesJ 0 0 0 0 := by
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]
    exact stokesJ_inj h'
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]

/-- The boundary of the cone: no negative value, zero determinant and not the zero matrix holds
exactly when the arrow's length equals a positive total. -/
theorem boundary_iff (S0 S1 S2 S3 : ℝ) :
    (rad S1 S2 S3 = S0 ∧ 0 < S0) ↔
      ((stokesJ S0 S1 S2 S3).PosSemidef ∧ (stokesJ S0 S1 S2 S3).det = 0 ∧
        stokesJ S0 S1 S2 S3 ≠ 0) := by
  rw [stokesJ_posSemidef_iff, stokesJ_det, Ne, apex_iff, ← rad_sq, Complex.ofReal_eq_zero]
  have hr := rad_nonneg S1 S2 S3
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.le, by rw [h1]; ring, ?_⟩
    rintro ⟨h0, -⟩; linarith
  · rintro ⟨h1, h2, h3⟩
    have hS : rad S1 S2 S3 = S0 := by nlinarith
    refine ⟨hS, lt_of_le_of_ne (by linarith) ?_⟩
    intro h0
    apply h3
    refine ⟨h0.symm, (r_eq_zero_iff S1 S2 S3).1 (by linarith)⟩

/-- The four numbers of a pair `(a, b)`: total, twice the real and imaginary parts of
`conj a * b`, and the difference of the two weights. -/
def pairStokes (a b : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (normSq a + normSq b, 2 * (cj a * b).re, 2 * (cj a * b).im, normSq a - normSq b)

/-- The outer product `w w*` of a pair `w = (a, b)` is the block of its four numbers, and these
satisfy `S1² + S2² + S3² = S0²`. For the pair `(0, 0)` the block is zero, which is the cone's
tip and not a boundary state in the sense of `boundary_iff`. -/
theorem pair_outer_on_cone (a b : ℂ) :
    vecMulVec ![a, b] (star ![a, b]) =
      stokesJ (pairStokes a b).1 (pairStokes a b).2.1 (pairStokes a b).2.2.1
        (pairStokes a b).2.2.2 ∧
    (pairStokes a b).2.1 ^ 2 + (pairStokes a b).2.2.1 ^ 2 + (pairStokes a b).2.2.2 ^ 2
      = (pairStokes a b).1 ^ 2 := by
  refine ⟨?_, by simp only [pairStokes]; exact hopf_sq a b⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pairStokes, stokesJ, vecMulVec_apply, Complex.normSq_apply] <;> ring

/-- The boundary as the rank-one matrices: the total is positive and equals the arrow's length
exactly when the block is `w w*` for a non-zero `w`. -/
theorem boundary_iff_rankOne (S0 S1 S2 S3 : ℝ) :
    (rad S1 S2 S3 = S0 ∧ 0 < S0) ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ stokesJ S0 S1 S2 S3 = vecMulVec v (star v) := by
  constructor
  · rintro ⟨hr, h0⟩
    have hr2 : S1 ^ 2 + S2 ^ 2 + S3 ^ 2 = S0 ^ 2 := by rw [← rad_sq, hr]
    rcases (show 0 ≤ S0 + S3 by have := rad_add_S3_nonneg S1 S2 S3; linarith).lt_or_eq
      with hpos | hzero
    · set c := (Real.sqrt (2 * (S0 + S3)))⁻¹ with hcdef
      have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
      have hc : c ^ 2 * (2 * (S0 + S3)) = 1 := by
        rw [hcdef, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
      refine ⟨![(c : ℂ) * ((S0 : ℂ) + S3), (c : ℂ) * ((S1 : ℂ) + S2 * I)], ?_, ?_⟩
      · intro h
        have := congrArg Complex.re (congrFun h 0)
        simp at this
        rcases this with h1 | h1
        · linarith
        · linarith
      · ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [stokesJ, vecMulVec_apply] <;>
          first
            | ring1
            | linear_combination ((S0 + S3) / 2) * hc
            | linear_combination (-(S0 + S3) / 2) * hc
            | linear_combination (S1 / 2) * hc
            | linear_combination (-S1 / 2) * hc
            | linear_combination (S2 / 2) * hc
            | linear_combination (-S2 / 2) * hc
            | linear_combination (-(S0 - S3) / 2) * hc - c ^ 2 * hr2
    · have h3 : S3 = -S0 := by linarith
      have hz : S3 + rad S1 S2 S3 = 0 := by rw [hr]; linarith
      obtain ⟨h1, h2⟩ := S12_zero_of hz
      refine ⟨![0, (Real.sqrt S0 : ℂ)], ?_, ?_⟩
      · intro h
        have := congrArg Complex.re (congrFun h 1)
        simp at this
        linarith [Real.sqrt_pos.2 h0]
      · have hs := Real.mul_self_sqrt h0.le
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [stokesJ, vecMulVec_apply, h1, h2, h3]
        all_goals linarith
  · rintro ⟨v, hv, h⟩
    have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv', (pair_outer_on_cone _ _).1] at h
    obtain ⟨a, b, c, d⟩ := stokesJ_inj h
    have hon := (pair_outer_on_cone (v 0) (v 1)).2
    have hS0 : 0 ≤ (pairStokes (v 0) (v 1)).1 := by
      simp only [pairStokes]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [b, c, d, a, rad, hon, Real.sqrt_sq hS0]
    · rw [a]; exact normSq_sum_pos hv

/-- Pure states: `|v|² = 1` exactly when `ρ(v) = w w*` for a non-zero `w`, and exactly when
`ρ(v)` is idempotent. -/
theorem rho_pure_iff (v : Bloch ℝ) :
    (Bloch.sqNorm v = 1 ↔ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ rho v = vecMulVec w (star w)) ∧
    (Bloch.sqNorm v = 1 ↔ rho v * rho v = rho v) := by
  have hr := rad_bloch v
  have hr0 := rad_nonneg v.x v.y v.z
  have key : Bloch.sqNorm v = 1 ↔ rad v.x v.y v.z = 1 := by
    constructor
    · intro h; nlinarith
    · intro h; rw [← hr, h]; norm_num
  refine ⟨?_, ?_⟩
  · rw [key, rho_eq_stokesJ, ← boundary_iff_rankOne]
    simp
  · rw [rho_eq_stokesJ, stokesJ_sq, hr]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have h' : (((1 - Bloch.sqNorm v) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        have := congrArg (fun M => stokesJ 1 v.x v.y v.z - M) h
        simp only [one_pow, Complex.ofReal_one, one_smul, sub_sub_cancel, sub_self] at this
        simpa using this
      have h00 := congrFun (congrFun h' 0) 0
      simp at h00
      have h00' : (1 : ℝ) - Bloch.sqNorm v = 0 := by exact_mod_cast h00
      linarith

/-! ## The readings of the canon chart -/

/-- The Pauli expectations of `ρ(v)` are its Bloch components: `tr(ρ σx) = x`,
`tr(ρ σy) = y`, `tr(ρ σz) = z`. -/
theorem pauli_expectations (v : Bloch ℝ) :
    (rho v * pauliX).trace = v.x ∧ (rho v * pauliY).trace = v.y ∧
      (rho v * pauliZ).trace = v.z := by
  rw [rho_eq_stokesJ]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Matrix.trace_fin_two] <;> apply Complex.ext <;>
    simp [stokesJ, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Purity: `tr ρ² = (1 + |v|²)/2`, so `2 tr ρ² = Bloch.purityTwice v`. -/
theorem two_trace_sq (v : Bloch ℝ) :
    2 * (rho v * rho v).trace = ((Bloch.purityTwice v : ℝ) : ℂ) := by
  rw [rho_eq_stokesJ, Matrix.trace_fin_two]
  apply Complex.ext <;>
    simp [stokesJ, Bloch.purityTwice, Bloch.sqNorm, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;>
    ring

/-- Coherence: `4|ρ₀₁|² = x² + y² = Bloch.transverseSq v`. -/
theorem four_normSq_offDiag (v : Bloch ℝ) : 4 * normSq (rho v 0 1) = Bloch.transverseSq v := by
  rw [rho_eq_stokesJ]
  simp [stokesJ, Bloch.transverseSq, Complex.normSq_apply]; ring

/-! ## The operations of the canon chart, as matrices -/

/-- Full dephasing in the `z` basis: `(ρ + σz ρ σz)/2 = ρ(dephase v)`. -/
theorem dephase_matrix (v : Bloch ℝ) :
    (1 / 2 : ℂ) • (rho v + pauliZ * rho v * pauliZ) = rho (Bloch.dephase v) := by
  rw [rho_eq_stokesJ, rho_eq_stokesJ]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, pauliZ, Bloch.dephase] <;> ring

/-- Partial dephasing: `((1+η)/2)ρ + ((1−η)/2)σz ρ σz = ρ(partialDephase η v)`. -/
theorem partialDephase_matrix (η : ℝ) (v : Bloch ℝ) :
    (((1 + η) / 2 : ℝ) : ℂ) • rho v + (((1 - η) / 2 : ℝ) : ℂ) • (pauliZ * rho v * pauliZ)
      = rho (Bloch.partialDephase η v) := by
  rw [rho_eq_stokesJ, rho_eq_stokesJ]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, pauliZ, Bloch.partialDephase] <;> ring

/-- The phase matrix `diag(e^{−iα/2}, e^{iα/2})`. -/
def zPhase (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (((-(α / 2) : ℝ) : ℂ) * I), 0; 0, Complex.exp (((α / 2 : ℝ) : ℂ) * I)]

private theorem zPhase_eq (α : ℝ) :
    zPhase α = !![(Real.cos (α / 2) : ℂ) - Real.sin (α / 2) * I, 0;
      0, (Real.cos (α / 2) : ℂ) + Real.sin (α / 2) * I] := by
  simp only [zPhase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- `zPhase α` is unitary: `zPhase α * (zPhase α)ᴴ = 1`. -/
theorem zPhase_unitary (α : ℝ) : zPhase α * (zPhase α)ᴴ = 1 := by
  have h := Real.sin_sq_add_cos_sq (α / 2)
  rw [zPhase_eq]
  generalize Real.cos (α / 2) = c at h
  generalize Real.sin (α / 2) = s at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

/-- Rotation about `z`: conjugating `ρ(v)` by `diag(e^{−iα/2}, e^{iα/2})` gives
`ρ(zRot (cos α) (sin α) v)`. -/
theorem zRot_matrix (α : ℝ) (v : Bloch ℝ) :
    zPhase α * rho v * (zPhase α)ᴴ = rho (Bloch.zRot (Real.cos α) (Real.sin α) v) := by
  have h := Real.sin_sq_add_cos_sq (α / 2)
  have hc : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    rw [this]; linarith
  have hs : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have := Real.sin_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at this
  rw [rho_eq_stokesJ, rho_eq_stokesJ, zPhase_eq, hc, hs]
  generalize Real.cos (α / 2) = c at h
  generalize Real.sin (α / 2) = s at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, Bloch.zRot, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;>
    first
      | ring1
      | linear_combination ((1 + v.z) / 2) * h
      | linear_combination (-(1 + v.z) / 2) * h
      | linear_combination ((1 - v.z) / 2) * h

/-- Depolarizing: `c·ρ(v) + (1 − c)·I/2 = ρ(scale c v)`. -/
theorem scale_matrix (c : ℝ) (v : Bloch ℝ) :
    (c : ℂ) • rho v + ((1 - c : ℝ) : ℂ) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = rho (Bloch.scale c v) := by
  rw [rho_eq_stokesJ, rho_eq_stokesJ]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, Bloch.scale] <;> ring

/-- The diagonal state: `diag((1+t)/2, (1−t)/2) = ρ(diagonal t)`. -/
theorem diagonal_matrix (t : ℝ) :
    !![(((1 + t) / 2 : ℝ) : ℂ), 0; 0, (((1 - t) / 2 : ℝ) : ℂ)] = rho (Bloch.diagonal t) := by
  rw [rho_eq_stokesJ]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ, Bloch.diagonal]

/-! ## Reading along any axis -/

/-- The block `stokesJ 1 n1 n2 n3` of an axis `n`. -/
def projN (n1 n2 n3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := stokesJ 1 n1 n2 n3

/-- For a unit `n`, `projN n` is idempotent, and `tr(J · projN n) = (S0 + S·n)/2` (the latter for
any `n`). -/
theorem projN_idem_trace {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (S0 S1 S2 S3 : ℝ) :
    projN n1 n2 n3 * projN n1 n2 n3 = projN n1 n2 n3 ∧
    (stokesJ S0 S1 S2 S3 * projN n1 n2 n3).trace
      = (((S0 + (S1 * n1 + S2 * n2 + S3 * n3)) / 2 : ℝ) : ℂ) := by
  refine ⟨by rw [projN, stokesJ_sq, rad_sq, h]; simp, ?_⟩
  rw [Matrix.trace_fin_two]
  apply Complex.ext <;> simp [projN, stokesJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Two-outcome dephasing along a unit axis `n`: with `c = S·n`,
`P(n) J P(n) + P(−n) J P(−n) = stokesJ S0 (c n1) (c n2) (c n3)`; the total is kept and the arrow
is replaced by its component along `n`. -/
theorem dephaseAxis {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (S0 S1 S2 S3 : ℝ) :
    projN n1 n2 n3 * stokesJ S0 S1 S2 S3 * projN n1 n2 n3
      + projN (-n1) (-n2) (-n3) * stokesJ S0 S1 S2 S3 * projN (-n1) (-n2) (-n3)
      = stokesJ S0 ((S1 * n1 + S2 * n2 + S3 * n3) * n1) ((S1 * n1 + S2 * n2 + S3 * n3) * n2)
          ((S1 * n1 + S2 * n2 + S3 * n3) * n3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [projN, stokesJ] <;>
    first
      | ring1
      | linear_combination ((S0 - S3) / 4) * h
      | linear_combination (-(S0 - S3) / 4) * h
      | linear_combination ((S0 + S3) / 4) * h
      | linear_combination (-(S0 + S3) / 4) * h
      | linear_combination (S1 / 4) * h
      | linear_combination (-S1 / 4) * h
      | linear_combination (S2 / 4) * h
      | linear_combination (-S2 / 4) * h

/-! ## The canon chart read as matrices -/

/-- The chart state of a cell is a density matrix: if `v` represents the cell `p`, then `ρ(v)`
has no negative value, trace one, determinant `(1 − r²)/4`, and its eigenvalues are exactly
`(1 + r)/2` and `(1 − r)/2`, both attained. -/
theorem represents_cell_density (v : Bloch ℝ) (p : Pt ℝ ℝ) (hp : IsCell p) (hv : Represents v p) :
    (rho v).PosSemidef ∧ (rho v).trace = 1 ∧ (rho v).det = (((1 - p.r ^ 2) / 4 : ℝ) : ℂ) ∧
    (∀ μ : ℂ, ∀ w : Fin 2 → ℂ, w ≠ 0 → rho v *ᵥ w = μ • w →
      μ = (((1 + p.r) / 2 : ℝ) : ℂ) ∨ μ = (((1 - p.r) / 2 : ℝ) : ℂ)) ∧
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ rho v *ᵥ w = (((1 + p.r) / 2 : ℝ) : ℂ) • w) ∧
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ rho v *ᵥ w = (((1 - p.r) / 2 : ℝ) : ℂ) • w) := by
  have hball := (represents_cell_in_upper_half_ball v p hp hv).2.1
  have hr0 : 0 ≤ p.r := by
    rw [isCell_iff_inCellDomain] at hp; simp only [InCellDomain] at hp; linarith
  have hrad : rad v.x v.y v.z = p.r := by
    rw [rad, show v.x ^ 2 + v.y ^ 2 + v.z ^ 2 = Bloch.sqNorm v from rfl, hv.2, Real.sqrt_sq hr0]
  obtain ⟨-, htr, hdet⟩ := rho_hermitian_trace_det v
  refine ⟨(rho_posSemidef_iff v).2 hball, htr, by rw [hdet, hv.2], ?_, ?_, ?_⟩
  · intro μ w hw he
    rw [rho_eq_stokesJ] at he
    have := stokesJ_eigenvalue hw he
    rwa [hrad] at this
  · have := stokesJ_eigen_max 1 v.x v.y v.z
    rwa [hrad, ← rho_eq_stokesJ] at this
  · have := stokesJ_eigen_min 1 v.x v.y v.z
    rwa [hrad, ← rho_eq_stokesJ] at this

/-! ## The shadow entropy -/

/-- Binary entropy in bits. -/
def h2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- The entropy, in bits, of the two weights `(1 + c)/2` and `(1 − c)/2`. -/
def shadowH (c : ℝ) : ℝ := h2 ((1 + c) / 2)

/-- The length of a Bloch vector, `√|v|²`. -/
def blochNorm (v : Bloch ℝ) : ℝ := Real.sqrt (Bloch.sqNorm v)

private theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem shadowH_abs (c : ℝ) : shadowH |c| = shadowH c := by
  rcases abs_choice c with h | h <;> rw [h]
  unfold shadowH h2
  have : (1 + -c) / 2 = 1 - (1 + c) / 2 := by ring
  rw [this, Real.binEntropy_one_sub]

private theorem shadowH_zero : shadowH 0 = 1 := by
  have : (1 + (0 : ℝ)) / 2 = 2⁻¹ := by norm_num
  rw [shadowH, h2, this, Real.binEntropy_two_inv, div_self log_two_pos'.ne']

private theorem shadowH_one : shadowH 1 = 0 := by
  have : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  rw [shadowH, h2, this, Real.binEntropy_one, zero_div]

private theorem shadowH_le_one (c : ℝ) : shadowH c ≤ 1 :=
  (div_le_one log_two_pos').2 Real.binEntropy_le_log_two

private theorem shadowH_nonneg {c : ℝ} (h : |c| ≤ 1) : 0 ≤ shadowH c := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith)) log_two_pos'.le

private theorem shadowH_eq_one_iff (c : ℝ) : shadowH c = 1 ↔ c = 0 := by
  rw [shadowH, h2, div_eq_one_iff_eq log_two_pos'.ne', Real.binEntropy_eq_log_two]
  constructor <;> intro h <;> linarith

private theorem shadowH_eq_zero_iff (c : ℝ) : shadowH c = 0 ↔ c = -1 ∨ c = 1 := by
  rw [shadowH, h2, div_eq_zero_iff, Real.binEntropy_eq_zero]
  have hl := log_two_pos'.ne'
  constructor
  · rintro ((h | h) | h)
    · left; linarith
    · right; linarith
    · exact absurd h hl
  · rintro (h | h)
    · left; left; rw [h]; norm_num
    · left; right; rw [h]; norm_num

private theorem shadowH_strictAntiOn : StrictAntiOn shadowH (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold shadowH h2
  apply div_lt_div_of_pos_right _ log_two_pos'
  apply Real.binEntropy_strictAntiOn
  · constructor <;> linarith [ha.1, ha.2]
  · constructor <;> linarith [hb.1, hb.2]
  · linarith

private theorem shadow_entropy_scalar {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
    0 ≤ shadowH m ∧ shadowH m ≤ shadowH c ∧ shadowH c ≤ 1 := by
  refine ⟨shadowH_nonneg (by rw [abs_of_nonneg hm0]; exact hm1), ?_, shadowH_le_one c⟩
  rw [← shadowH_abs c]
  exact shadowH_strictAntiOn.antitoneOn ⟨abs_nonneg c, hc.trans hm1⟩ ⟨hm0, hm1⟩ hc

private theorem gap_eq_zero_iff {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
    shadowH c - shadowH m = 0 ↔ |c| = m := by
  rw [sub_eq_zero, ← shadowH_abs c]
  constructor
  · intro h
    exact shadowH_strictAntiOn.injOn ⟨abs_nonneg c, hc.trans hm1⟩ ⟨hm0, hm1⟩ h
  · intro h; rw [h]

private theorem gap_eq_one_iff {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
    shadowH c - shadowH m = 1 ↔ c = 0 ∧ m = 1 := by
  obtain ⟨h0, -, h1⟩ := shadow_entropy_scalar hm0 hm1 hc
  constructor
  · intro h
    have ec : shadowH c = 1 := by linarith
    have em : shadowH m = 0 := by linarith
    refine ⟨(shadowH_eq_one_iff c).1 ec, ?_⟩
    rcases (shadowH_eq_zero_iff m).1 em with h' | h'
    · linarith
    · exact h'
  · rintro ⟨rfl, rfl⟩
    rw [shadowH_zero, shadowH_one]; norm_num

private theorem sqNorm_nonneg (v : Bloch ℝ) : 0 ≤ Bloch.sqNorm v := by
  simp only [Bloch.sqNorm]; positivity

private theorem abs_dot_le {n v : Bloch ℝ} (hn : Bloch.sqNorm n = 1) :
    |Bloch.dot n v| ≤ blochNorm v := by
  apply Real.abs_le_sqrt
  have := dot_sq_le n v
  rw [hn, one_mul] at this
  exact this

private theorem abs_dot_eq_iff {n v : Bloch ℝ} (hn : Bloch.sqNorm n = 1) :
    |Bloch.dot n v| = blochNorm v ↔ v = Bloch.scale (Bloch.dot n v) n := by
  set c := Bloch.dot n v with hc
  clear_value c
  have key : (v.x - c * n.x) ^ 2 + (v.y - c * n.y) ^ 2 + (v.z - c * n.z) ^ 2
      = Bloch.sqNorm v - c ^ 2 := by
    simp only [Bloch.sqNorm, Bloch.dot] at hn hc ⊢
    linear_combination c ^ 2 * hn + 2 * c * hc
  have hsq : |c| = blochNorm v ↔ c ^ 2 = Bloch.sqNorm v := by
    unfold blochNorm
    constructor
    · intro h; rw [← sq_abs, h, Real.sq_sqrt (sqNorm_nonneg v)]
    · intro h; rw [← h, Real.sqrt_sq_eq_abs]
  rw [hsq]
  have q1 := sq_nonneg (v.x - c * n.x)
  have q2 := sq_nonneg (v.y - c * n.y)
  have q3 := sq_nonneg (v.z - c * n.z)
  constructor
  · intro h
    rw [h, sub_self] at key
    have ex : (v.x - c * n.x) ^ 2 = 0 := by linarith
    have ey : (v.y - c * n.y) ^ 2 = 0 := by linarith
    have ez : (v.z - c * n.z) ^ 2 = 0 := by linarith
    rw [sq_eq_zero_iff, sub_eq_zero] at ex ey ez
    obtain ⟨vx, vy, vz⟩ := v
    simp only [Bloch.scale, Bloch.mk.injEq] at *
    exact ⟨ex, ey, ez⟩
  · intro h
    have e : (v.x - c * n.x) = 0 ∧ (v.y - c * n.y) = 0 ∧ (v.z - c * n.z) = 0 := by
      rw [h]; simp [Bloch.scale]
    rw [e.1, e.2.1, e.2.2] at key
    linarith

/-- The shadow entropy: for a Bloch vector of length at most one and a unit axis `n`,
`0 ≤ H(|v|) ≤ H(n·v) ≤ 1`, where `H(c)` is the entropy in bits of `(1 ± c)/2`. -/
theorem shadow_entropy {n v : Bloch ℝ} (hn : Bloch.sqNorm n = 1) (hv : Bloch.sqNorm v ≤ 1) :
    0 ≤ shadowH (blochNorm v) ∧ shadowH (blochNorm v) ≤ shadowH (Bloch.dot n v) ∧
      shadowH (Bloch.dot n v) ≤ 1 := by
  have h1 : blochNorm v ≤ 1 := by
    unfold blochNorm; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv
  exact shadow_entropy_scalar (Real.sqrt_nonneg _) h1 (abs_dot_le hn)

/-- The gap `H(n·v) − H(|v|)` is zero exactly when `v` lies along the axis `n`. -/
theorem shadow_gap_zero_iff {n v : Bloch ℝ} (hn : Bloch.sqNorm n = 1)
    (hv : Bloch.sqNorm v ≤ 1) :
    shadowH (Bloch.dot n v) - shadowH (blochNorm v) = 0 ↔
      v = Bloch.scale (Bloch.dot n v) n := by
  have h1 : blochNorm v ≤ 1 := by
    unfold blochNorm; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv
  exact (gap_eq_zero_iff (m := blochNorm v) (Real.sqrt_nonneg _) h1 (abs_dot_le hn)).trans (abs_dot_eq_iff hn)

/-- The gap `H(n·v) − H(|v|)` is one exactly when `|v|² = 1` and `v` is at right angles to `n`. -/
theorem shadow_gap_one_iff {n v : Bloch ℝ} (hn : Bloch.sqNorm n = 1)
    (hv : Bloch.sqNorm v ≤ 1) :
    shadowH (Bloch.dot n v) - shadowH (blochNorm v) = 1 ↔
      Bloch.sqNorm v = 1 ∧ Bloch.dot n v = 0 := by
  have h1 : blochNorm v ≤ 1 := by
    unfold blochNorm; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv
  rw [gap_eq_one_iff (m := blochNorm v) (Real.sqrt_nonneg _) h1 (abs_dot_le hn), and_comm]
  have : blochNorm v = 1 ↔ Bloch.sqNorm v = 1 := by
    unfold blochNorm
    constructor
    · intro h; rw [← Real.sq_sqrt (sqNorm_nonneg v), h]; norm_num
    · intro h; rw [h, Real.sqrt_one]
  rw [this]

end

end ObeliskV3M.StokesMatrix

#print axioms ObeliskV3M.StokesMatrix.rho_hermitian_trace_det
#print axioms ObeliskV3M.StokesMatrix.rho_posSemidef_iff
#print axioms ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff_cone
#print axioms ObeliskV3M.StokesMatrix.pauli_expectations
#print axioms ObeliskV3M.StokesMatrix.two_trace_sq
#print axioms ObeliskV3M.StokesMatrix.four_normSq_offDiag
#print axioms ObeliskV3M.StokesMatrix.zRot_matrix
#print axioms ObeliskV3M.StokesMatrix.partialDephase_matrix
#print axioms ObeliskV3M.StokesMatrix.hermitian_trace_one_eq_rho
#print axioms ObeliskV3M.StokesMatrix.rho_pure_iff
#print axioms ObeliskV3M.StokesMatrix.represents_cell_density
#print axioms ObeliskV3M.StokesMatrix.shadow_entropy
#print axioms ObeliskV3M.StokesMatrix.rho_eq_stokesJ
#print axioms ObeliskV3M.StokesMatrix.rho_posDef_iff
#print axioms ObeliskV3M.StokesMatrix.stokesJ_eigenvalue
#print axioms ObeliskV3M.StokesMatrix.stokesQ_isLeast
#print axioms ObeliskV3M.StokesMatrix.boundary_iff
#print axioms ObeliskV3M.StokesMatrix.boundary_iff_rankOne
#print axioms ObeliskV3M.StokesMatrix.pair_outer_on_cone
#print axioms ObeliskV3M.StokesMatrix.dephase_matrix
#print axioms ObeliskV3M.StokesMatrix.zPhase_unitary
#print axioms ObeliskV3M.StokesMatrix.scale_matrix
#print axioms ObeliskV3M.StokesMatrix.diagonal_matrix
#print axioms ObeliskV3M.StokesMatrix.projN_idem_trace
#print axioms ObeliskV3M.StokesMatrix.dephaseAxis
#print axioms ObeliskV3M.StokesMatrix.shadow_gap_zero_iff
#print axioms ObeliskV3M.StokesMatrix.shadow_gap_one_iff
