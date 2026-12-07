import Mathlib
import ObeliskV6.Analysis.V1.Geometry
import ObeliskV6.Analysis.V1.ConeStateSpace

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/StokesCone.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #225).

# The complex two by two block, its cone, and the shadow entropy

Agent-written (Claude Code subagent alpha-trion for the worker session on branch
`claude/stokes-hermitian-cone-c382c2`), 2026-11-14 UTC, **tracker #225**. Brief:
`records/runs/20261114-stokes-fold-breakthrough/LEAN-BRIEF.md`; notes:
`records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md`. Outside the build root (not
imported by `Obelisk.lean`); checked standalone against the main checkout's existing build. It
uses `Obelisk.Geometry` (`Place`, `coneRadius`, `Place.Outside`, `Place.departure`,
`Place.departure_nonneg`) and `Obelisk.ConeStateSpace` (`blockM`, `blockQ`), and changes neither.

**What is encoded, and what is not.** Every definition below is an agent's encoding of the
brief's statements. `stokesJ S0 S1 S2 S3` is the complex two by two matrix
`½[[S0 + S3, S1 − S2·i], [S1 + S2·i, S0 − S3]]`, with total `S0` and arrow `(S1, S2, S3)` of
length `rad S1 S2 S3 = √(S1² + S2² + S3²)`; `S0² − (S1² + S2² + S3²)` is the cone's quadratic form
(four times the determinant). Nothing below gives a meaning to A, to either 45° angle, to
departure, to activation, to L3 or to V, and nothing says that any matrix here is a state of the
theory. The real slice `S2 = 0` is tied to `ConeStateSpace` (A11) and nowhere else. No
definition is motivated by Canonicle or any other application. No law of motion is chosen: Part
E is algebra about given matrices.

## What is proved (plain words)

* **A, the matrix and the cone.** The matrix is Hermitian, with trace `S0` and determinant
  `(S0² − r²)/4`. Its form at `(u0, u1)` is `stokesQ`, and on unit vectors it ranges exactly over
  `[(S0 − r)/2, (S0 + r)/2]`, both ends attained at eigenvectors; these are its only eigenvalues
  (Cayley–Hamilton, `stokesJ_sq`). It has no negative value exactly when `r ≤ S0`, and is
  positive definite exactly when `r < S0`. The five regions (apex, axis, interior, boundary,
  outside) are characterised, the boundary both by "no negative value, zero determinant, not
  zero" and as the rank-one matrices `v v*`; for `S0 ≥ 0` exactly one region holds. With
  `S0 = 1 − height` and `r` the distance from the axis, the least value is `−departure/2`, as in
  `ConeStateSpace.place_isLeast`. At `S2 = 0` and real vectors the matrix and form are
  `ConeStateSpace.blockM` and `blockQ`.
* **B, two different 45° angles.** The outer product of any pair `(a, b)` is `stokesJ` of its
  four numbers, and every pair satisfies `r = S0` (slope one). A real pair at angle `θ` has
  arrow at angle `2θ` from the third axis, so the pair at 45° has arrow at 90° to the third axis;
  the circular pair also has `r = S0` but is no real pair. The orthogonal pair has the opposite
  arrow.
* **C, the shadow entropy.** With `H(c)` the binary entropy in bits of `(1 ± c)/2`: for an arrow
  `s` with `‖s‖ ≤ 1` and a unit axis `n`, `0 ≤ H(‖s‖) ≤ H(⟪s, n⟫) ≤ 1`; the gap is zero exactly
  when `s` lies along `n`, and one exactly when `‖s‖ = 1` and `s ⟂ n`; the gap grows strictly
  with the part of `s` across `n`.
* **D, reading along an axis.** `trace (J · projN n) = (S0 + S·n)/2`; `projN n` is idempotent for
  a unit `n`; reading along `n` and `−n` and adding keeps the total and replaces the arrow by its
  component along `n` (`dephase`).
* **E, algebra of the two arms.** For an arrow along a unit `n` with total `D` and length `r`
  (`Jm`): the arm down, the arm across and the mirror `stokesJ r (D n)` are given in closed form;
  the mirror and `Jm` have the same square, and for `0 ≤ D ≤ r` the mirror has no negative value,
  so it is the absolute value of `Jm` (`mirror_eq_abs`, Mathlib's `CFC.abs`); traces differ by
  departure; least values are `(r − D)/2` and `(D − r)/2`. Congruence multiplies the determinant
  by `|det T|²`; every Hermitian matrix is a `stokesJ`; `T C Tᴴ + K J Kᴴ` keeps "no negative value";
  on a direction where `J` is zero the change `T C Tᴴ − (K J + J Kᴴ)` is not negative.

## What is not established

That any matrix here is a state, an expression or a place of the theory; any reading of the
total, the arrow, either 45° angle, departure, entropy or the gap; any law of motion (Part E
shows only which given changes keep "no negative value"; it chooses none); anything about the
theory's geometric state space; any space-and-time reading of the cone's quadratic form.
-/

namespace ObeliskV1.StokesCone

open ObeliskV1 Matrix
open scoped ComplexOrder

noncomputable section

local notation "cj" => starRingEnd ℂ

/-! ## Part A: the matrix and the cone -/

/-- ADDED candidate encoding, adopts nothing. The complex two by two matrix with total `S0` and
arrow `(S1, S2, S3)`. -/
def stokesJ (S0 S1 S2 S3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((S0 : ℂ) + S3) / 2, ((S1 : ℂ) - S2 * Complex.I) / 2;
     ((S1 : ℂ) + S2 * Complex.I) / 2, ((S0 : ℂ) - S3) / 2]

/-- ADDED candidate encoding, adopts nothing. The length of the arrow,
`√(S1² + S2² + S3²)`. -/
def rad (S1 S2 S3 : ℝ) : ℝ := Real.sqrt (S1 ^ 2 + S2 ^ 2 + S3 ^ 2)

theorem rad_nonneg (S1 S2 S3 : ℝ) : 0 ≤ rad S1 S2 S3 := Real.sqrt_nonneg _

theorem rad_sq (S1 S2 S3 : ℝ) : rad S1 S2 S3 ^ 2 = S1 ^ 2 + S2 ^ 2 + S3 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem stokesJ_isHermitian (S0 S1 S2 S3 : ℝ) : (stokesJ S0 S1 S2 S3).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ]

theorem stokesJ_trace (S0 S1 S2 S3 : ℝ) : (stokesJ S0 S1 S2 S3).trace = S0 := by
  rw [stokesJ, Matrix.trace_fin_two_of]; ring

theorem stokesJ_det (S0 S1 S2 S3 : ℝ) :
    (stokesJ S0 S1 S2 S3).det = (((S0 ^ 2 - (S1 ^ 2 + S2 ^ 2 + S3 ^ 2)) / 4 : ℝ) : ℂ) := by
  rw [stokesJ, Matrix.det_fin_two_of]
  apply Complex.ext <;> simp [pow_two] <;> ring

/-- ADDED candidate encoding, adopts nothing. The quadratic form of `stokesJ` at `(u0, u1)`,
written with `p = conj u0 * u1`, `a = |u0|² − |u1|²`, `b = 2 re p`, `c = 2 im p`. -/
def stokesQ (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) : ℝ :=
  (S0 * (Complex.normSq u0 + Complex.normSq u1) + S1 * (2 * (cj u0 * u1).re)
    + S2 * (2 * (cj u0 * u1).im) + S3 * (Complex.normSq u0 - Complex.normSq u1)) / 2

/-- **A5.** `b² + c² + a² = (|u0|² + |u1|²)²`. -/
theorem hopf_sq (u0 u1 : ℂ) :
    (2 * (cj u0 * u1).re) ^ 2 + (2 * (cj u0 * u1).im) ^ 2
      + (Complex.normSq u0 - Complex.normSq u1) ^ 2
      = (Complex.normSq u0 + Complex.normSq u1) ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- **A6.** The quadratic form of the matrix is `stokesQ`. -/
theorem stokesJ_quad (S0 S1 S2 S3 : ℝ) (u : Fin 2 → ℂ) :
    star u ⬝ᵥ (stokesJ S0 S1 S2 S3 *ᵥ u) = (stokesQ S0 S1 S2 S3 (u 0) (u 1) : ℂ) := by
  apply Complex.ext <;>
    simp [stokesJ, stokesQ, dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

/-- Cauchy–Schwarz in three real dimensions. -/
theorem cs3 (x1 x2 x3 y1 y2 y3 : ℝ) :
    |x1 * y1 + x2 * y2 + x3 * y3|
      ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
    sq_nonneg (x2 * y3 - x3 * y2)]

theorem arrow_abs_le (S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    |S1 * (2 * (cj u0 * u1).re) + S2 * (2 * (cj u0 * u1).im)
        + S3 * (Complex.normSq u0 - Complex.normSq u1)|
      ≤ rad S1 S2 S3 * (Complex.normSq u0 + Complex.normSq u1) := by
  have h := cs3 S1 S2 S3 (2 * (cj u0 * u1).re) (2 * (cj u0 * u1).im)
    (Complex.normSq u0 - Complex.normSq u1)
  rwa [hopf_sq, Real.sqrt_sq (by positivity [Complex.normSq_nonneg u0, Complex.normSq_nonneg u1])]
    at h

/-- **A7, lower bound.** -/
theorem stokesQ_ge_hom (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    (S0 - rad S1 S2 S3) / 2 * (Complex.normSq u0 + Complex.normSq u1)
      ≤ stokesQ S0 S1 S2 S3 u0 u1 := by
  have h := (abs_le.1 (arrow_abs_le S1 S2 S3 u0 u1)).1
  unfold stokesQ; nlinarith

/-- **A7, upper bound.** -/
theorem stokesQ_le_hom (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) :
    stokesQ S0 S1 S2 S3 u0 u1
      ≤ (S0 + rad S1 S2 S3) / 2 * (Complex.normSq u0 + Complex.normSq u1) := by
  have h := (abs_le.1 (arrow_abs_le S1 S2 S3 u0 u1)).2
  unfold stokesQ; nlinarith

theorem rad_add_S3_nonneg (S1 S2 S3 : ℝ) : 0 ≤ S3 + rad S1 S2 S3 := by
  have h : |S3| ≤ rad S1 S2 S3 := by
    unfold rad; apply Real.abs_le_sqrt; nlinarith [sq_nonneg S1, sq_nonneg S2]
  have := neg_abs_le S3
  linarith

theorem S12_zero_of {S1 S2 S3 : ℝ} (h : S3 + rad S1 S2 S3 = 0) : S1 = 0 ∧ S2 = 0 := by
  have hr := rad_sq S1 S2 S3
  have e : rad S1 S2 S3 = -S3 := by linarith
  rw [e] at hr
  constructor <;> nlinarith [sq_nonneg S1, sq_nonneg S2]

/-- **A8, eigenvector of the smaller eigenvalue.** -/
theorem stokesJ_eigen_min (S0 S1 S2 S3 : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      stokesJ S0 S1 S2 S3 *ᵥ v = (((S0 - rad S1 S2 S3) / 2 : ℝ) : ℂ) • v := by
  have hr2 := rad_sq S1 S2 S3
  set r := rad S1 S2 S3
  rcases (rad_add_S3_nonneg S1 S2 S3).lt_or_eq with hpos | hzero
  · refine ⟨![-((S1 : ℂ) - S2 * Complex.I), (S3 : ℂ) + r], ?_, ?_⟩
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

/-- **A8, eigenvector of the larger eigenvalue.** -/
theorem stokesJ_eigen_max (S0 S1 S2 S3 : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      stokesJ S0 S1 S2 S3 *ᵥ v = (((S0 + rad S1 S2 S3) / 2 : ℝ) : ℂ) • v := by
  have hr2 := rad_sq S1 S2 S3
  set r := rad S1 S2 S3
  rcases (rad_add_S3_nonneg S1 S2 S3).lt_or_eq with hpos | hzero
  · refine ⟨![(S3 : ℂ) + r, (S1 : ℂ) + S2 * Complex.I], ?_, ?_⟩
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

theorem stokesQ_smul (S0 S1 S2 S3 c : ℝ) (u0 u1 : ℂ) :
    stokesQ S0 S1 S2 S3 ((c : ℂ) * u0) ((c : ℂ) * u1) = c ^ 2 * stokesQ S0 S1 S2 S3 u0 u1 := by
  simp [stokesQ, Complex.normSq_apply]; ring

/-- An eigenvector of `stokesJ` gives a unit vector at which the form takes the eigenvalue. -/
theorem attain_of_eigen {S0 S1 S2 S3 μ : ℝ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (he : stokesJ S0 S1 S2 S3 *ᵥ v = (μ : ℂ) • v) :
    ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧ stokesQ S0 S1 S2 S3 u0 u1 = μ := by
  set s := Complex.normSq (v 0) + Complex.normSq (v 1) with hs
  have hspos : 0 < s := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have h0 : Complex.normSq (v 0) = 0 := by
      linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]
    have h1 : Complex.normSq (v 1) = 0 := by
      linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]
    apply hv
    ext i; fin_cases i
    · exact Complex.normSq_eq_zero.1 h0
    · exact Complex.normSq_eq_zero.1 h1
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
    have : c * c * Complex.normSq (v 0) + c * c * Complex.normSq (v 1) = c ^ 2 * s := by
      rw [hs]; ring
    rw [this, hc2, inv_mul_cancel₀ hspos.ne']
  · rw [stokesQ_smul, hval, hc2]; field_simp

/-- **A8, least value.** -/
theorem stokesQ_isLeast (S0 S1 S2 S3 : ℝ) :
    IsLeast {q | ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧
        q = stokesQ S0 S1 S2 S3 u0 u1} ((S0 - rad S1 S2 S3) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := stokesJ_eigen_min S0 S1 S2 S3
    obtain ⟨u0, u1, hu, hq⟩ := attain_of_eigen hv he
    exact ⟨u0, u1, hu, hq.symm⟩
  · rintro q ⟨u0, u1, hu, rfl⟩
    have := stokesQ_ge_hom S0 S1 S2 S3 u0 u1
    rwa [hu, mul_one] at this

/-- **A8, greatest value.** -/
theorem stokesQ_isGreatest (S0 S1 S2 S3 : ℝ) :
    IsGreatest {q | ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧
        q = stokesQ S0 S1 S2 S3 u0 u1} ((S0 + rad S1 S2 S3) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := stokesJ_eigen_max S0 S1 S2 S3
    obtain ⟨u0, u1, hu, hq⟩ := attain_of_eigen hv he
    exact ⟨u0, u1, hu, hq.symm⟩
  · rintro q ⟨u0, u1, hu, rfl⟩
    have := stokesQ_le_hom S0 S1 S2 S3 u0 u1
    rwa [hu, mul_one] at this

/-- **A8, Cayley–Hamilton.** `J * J = S0 • J − ((S0² − r²)/4) • 1`. -/
theorem stokesJ_sq (S0 S1 S2 S3 : ℝ) :
    stokesJ S0 S1 S2 S3 * stokesJ S0 S1 S2 S3
      = (S0 : ℂ) • stokesJ S0 S1 S2 S3 - (((S0 ^ 2 - rad S1 S2 S3 ^ 2) / 4 : ℝ) : ℂ) • 1 := by
  rw [rad_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesJ, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring

/-- **A8, the only eigenvalues.** Every complex eigenvalue of `stokesJ` is `(S0 ± r)/2`. -/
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

/-- **A9.** No negative value exactly when the arrow is no longer than the total. -/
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
    have : 0 ≤ (S0 - rad S1 S2 S3) / 2 * (Complex.normSq (x 0) + Complex.normSq (x 1)) :=
      mul_nonneg (by linarith)
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    linarith

theorem normSq_sum_pos {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h0 : Complex.normSq (x 0) = 0 := by
    linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1)]
  have h1 : Complex.normSq (x 1) = 0 := by
    linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1)]
  apply hx
  ext i; fin_cases i
  · exact Complex.normSq_eq_zero.1 h0
  · exact Complex.normSq_eq_zero.1 h1

/-- **A9.** Positive definite exactly when the arrow is shorter than the total. -/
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
    have : 0 < (S0 - rad S1 S2 S3) / 2 * (Complex.normSq (x 0) + Complex.normSq (x 1)) :=
      mul_pos (by linarith) (normSq_sum_pos hx)
    linarith

/-! ### A10: the five regions -/

/-- The arrow has length zero exactly when all three of its components are zero. -/
theorem r_eq_zero_iff (S1 S2 S3 : ℝ) : rad S1 S2 S3 = 0 ↔ S1 = 0 ∧ S2 = 0 ∧ S3 = 0 := by
  constructor
  · intro h
    have h2 := rad_sq S1 S2 S3
    rw [h] at h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg S1, sq_nonneg S2, sq_nonneg S3]
  · rintro ⟨rfl, rfl, rfl⟩; simp [rad]

theorem stokesJ_entries {S0 S1 S2 S3 : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : stokesJ S0 S1 S2 S3 = M) :
    S0 = (M 0 0 + M 1 1).re ∧ S1 = 2 * (M 1 0).re ∧ S2 = 2 * (M 1 0).im ∧
      S3 = (M 0 0 - M 1 1).re := by
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stokesJ] <;> ring

/-- `stokesJ` is one to one. -/
theorem stokesJ_inj {S0 S1 S2 S3 T0 T1 T2 T3 : ℝ}
    (h : stokesJ S0 S1 S2 S3 = stokesJ T0 T1 T2 T3) :
    S0 = T0 ∧ S1 = T1 ∧ S2 = T2 ∧ S3 = T3 := by
  obtain ⟨a, b, c, d⟩ := stokesJ_entries h
  obtain ⟨a', b', c', d'⟩ := stokesJ_entries (rfl : stokesJ T0 T1 T2 T3 = _)
  exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm, d.trans d'.symm⟩

/-- **A10, the apex.** -/
theorem apex_iff (S0 S1 S2 S3 : ℝ) :
    stokesJ S0 S1 S2 S3 = 0 ↔ S0 = 0 ∧ (S1 = 0 ∧ S2 = 0 ∧ S3 = 0) := by
  constructor
  · intro h
    have h' : stokesJ S0 S1 S2 S3 = stokesJ 0 0 0 0 := by
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]
    obtain ⟨a, b, c, d⟩ := stokesJ_inj h'
    exact ⟨a, b, c, d⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]

theorem stokesJ_axis (S0 : ℝ) : stokesJ S0 0 0 0 = (((S0 / 2 : ℝ)) : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]

/-- **A10, the axis.** -/
theorem axis_iff (S0 S1 S2 S3 : ℝ) :
    (S1 = 0 ∧ S2 = 0 ∧ S3 = 0) ↔ stokesJ S0 S1 S2 S3 = (((S0 / 2 : ℝ)) : ℂ) • 1 := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact stokesJ_axis S0
  · intro h
    rw [← stokesJ_axis] at h
    obtain ⟨-, b, c, d⟩ := stokesJ_inj h
    exact ⟨b, c, d⟩

/-- **A10, the interior.** -/
theorem interior_iff (S0 S1 S2 S3 : ℝ) :
    (0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0) ↔
      ((stokesJ S0 S1 S2 S3).PosDef ∧ ¬ (S1 = 0 ∧ S2 = 0 ∧ S3 = 0)) := by
  rw [stokesJ_posDef_iff, ← r_eq_zero_iff]
  have := rad_nonneg S1 S2 S3
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.ne'⟩
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne this (Ne.symm h2), h1⟩

/-- **A10, the boundary.** -/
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

/-- **A10, the outside.** -/
theorem exterior_iff (S0 S1 S2 S3 : ℝ) :
    S0 < rad S1 S2 S3 ↔ ¬ (stokesJ S0 S1 S2 S3).PosSemidef := by
  rw [stokesJ_posSemidef_iff, not_le]

/-- **A10, the five regions** for a total `S0 ≥ 0` and an arrow length `r ≥ 0`: at least one
holds, and no two hold together. -/
theorem regions_real {S0 r : ℝ} (h0 : 0 ≤ S0) (hr : 0 ≤ r) :
    ((S0 = 0 ∧ r = 0) ∨ (0 < S0 ∧ r = 0) ∨ (0 < r ∧ r < S0) ∨ (r = S0 ∧ 0 < S0) ∨ S0 < r) ∧
    ¬ ((S0 = 0 ∧ r = 0) ∧ (0 < S0 ∧ r = 0)) ∧
    ¬ ((S0 = 0 ∧ r = 0) ∧ (0 < r ∧ r < S0)) ∧
    ¬ ((S0 = 0 ∧ r = 0) ∧ (r = S0 ∧ 0 < S0)) ∧
    ¬ ((S0 = 0 ∧ r = 0) ∧ S0 < r) ∧
    ¬ ((0 < S0 ∧ r = 0) ∧ (0 < r ∧ r < S0)) ∧
    ¬ ((0 < S0 ∧ r = 0) ∧ (r = S0 ∧ 0 < S0)) ∧
    ¬ ((0 < S0 ∧ r = 0) ∧ S0 < r) ∧
    ¬ ((0 < r ∧ r < S0) ∧ (r = S0 ∧ 0 < S0)) ∧
    ¬ ((0 < r ∧ r < S0) ∧ S0 < r) ∧
    ¬ ((r = S0 ∧ 0 < S0) ∧ S0 < r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy r S0 with h | h | h
    · rcases hr.eq_or_lt with h' | h'
      · right; left; exact ⟨by linarith, h'.symm⟩
      · right; right; left; exact ⟨h', h⟩
    · rcases h0.eq_or_lt with h' | h'
      · left; exact ⟨h'.symm, by linarith⟩
      · right; right; right; left; exact ⟨h, h'⟩
    · right; right; right; right; exact h
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c⟩; linarith
  · rintro ⟨⟨a, b⟩, c⟩; linarith

/-- **A10, the five regions of the matrix.** For `S0 ≥ 0`, exactly one of: the apex
(`S0 = 0`, `r = 0`), the axis above the apex, the interior, the boundary, the outside. -/
theorem regions_exhaustive {S0 : ℝ} (S1 S2 S3 : ℝ) (h0 : 0 ≤ S0) :
    ((S0 = 0 ∧ rad S1 S2 S3 = 0) ∨ (0 < S0 ∧ rad S1 S2 S3 = 0) ∨
      (0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0) ∨ (rad S1 S2 S3 = S0 ∧ 0 < S0) ∨
      S0 < rad S1 S2 S3) ∧
    ¬ ((S0 = 0 ∧ rad S1 S2 S3 = 0) ∧ (0 < S0 ∧ rad S1 S2 S3 = 0)) ∧
    ¬ ((S0 = 0 ∧ rad S1 S2 S3 = 0) ∧ (0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0)) ∧
    ¬ ((S0 = 0 ∧ rad S1 S2 S3 = 0) ∧ (rad S1 S2 S3 = S0 ∧ 0 < S0)) ∧
    ¬ ((S0 = 0 ∧ rad S1 S2 S3 = 0) ∧ S0 < rad S1 S2 S3) ∧
    ¬ ((0 < S0 ∧ rad S1 S2 S3 = 0) ∧ (0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0)) ∧
    ¬ ((0 < S0 ∧ rad S1 S2 S3 = 0) ∧ (rad S1 S2 S3 = S0 ∧ 0 < S0)) ∧
    ¬ ((0 < S0 ∧ rad S1 S2 S3 = 0) ∧ S0 < rad S1 S2 S3) ∧
    ¬ ((0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0) ∧ (rad S1 S2 S3 = S0 ∧ 0 < S0)) ∧
    ¬ ((0 < rad S1 S2 S3 ∧ rad S1 S2 S3 < S0) ∧ S0 < rad S1 S2 S3) ∧
    ¬ ((rad S1 S2 S3 = S0 ∧ 0 < S0) ∧ S0 < rad S1 S2 S3) :=
  regions_real h0 (rad_nonneg S1 S2 S3)

/-- **A10, departure.** With `S0 = 1 − height` and the arrow's length the place's distance from
the axis, the least value of the form over unit vectors is minus half the departure. -/
theorem place_isLeast_complex (P : Place) {S1 S2 S3 : ℝ} (h : rad S1 S2 S3 = P.axisDist) :
    IsLeast {q | ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧
        q = stokesQ (1 - P.height) S1 S2 S3 u0 u1} (-P.departure / 2) := by
  have := stokesQ_isLeast (1 - P.height) S1 S2 S3
  rw [h] at this
  have e : (1 - P.height - P.axisDist) / 2 = -P.departure / 2 := by
    unfold Place.departure coneRadius; ring
  rwa [e] at this

/-- **A10.** For a place on or beyond the reference surface the least value is at most zero,
and it is negative exactly when the place is strictly beyond the surface. -/
theorem place_outside_least_nonpos (P : Place) (hP : P.Outside) :
    -P.departure / 2 ≤ 0 ∧ (-P.departure / 2 < 0 ↔ coneRadius P.height < P.axisDist) := by
  have := P.departure_nonneg hP
  refine ⟨by linarith, ?_⟩
  unfold Place.departure
  constructor <;> intro h <;> linarith

/-! ### A11: the real slice -/

/-- **A11.** At `S2 = 0` the matrix is `ConeStateSpace.blockM` with real entries. -/
theorem stokesJ_real_slice (t x z : ℝ) :
    stokesJ t x 0 z = (ConeStateSpace.blockM t z x).map (algebraMap ℝ ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ, ConeStateSpace.blockM]

/-- **A11.** At real `u0, u1` and `S2 = 0` the form is `ConeStateSpace.blockQ`. -/
theorem stokesQ_real_slice (t x z u0 u1 : ℝ) :
    stokesQ t x 0 z u0 u1 = ConeStateSpace.blockQ t z x u0 u1 := by
  simp [stokesQ, ConeStateSpace.blockQ, Complex.normSq_apply]; ring

/-! ## Part B: the two different 45° angles -/

/-- ADDED candidate encoding, adopts nothing. The four numbers `(S0, S1, S2, S3)` of a pair of
complex numbers `(a, b)`: total, twice the real and imaginary parts of `conj a * b`, and the
difference of the two weights. -/
def jonesStokes (a b : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (Complex.normSq a + Complex.normSq b, 2 * (cj a * b).re, 2 * (cj a * b).im,
    Complex.normSq a - Complex.normSq b)

/-- **B1.** The outer product of `(a, b)` with itself is `stokesJ` of its four numbers. -/
theorem jones_outer (a b : ℂ) :
    vecMulVec ![a, b] (star ![a, b]) =
      stokesJ (jonesStokes a b).1 (jonesStokes a b).2.1 (jonesStokes a b).2.2.1
        (jonesStokes a b).2.2.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [jonesStokes, stokesJ, vecMulVec_apply, Complex.normSq_apply] <;> ring

/-- **B1.** Every pair lands on the slope-one surface: `S1² + S2² + S3² = S0²`. -/
theorem jones_on_cone (a b : ℂ) :
    (jonesStokes a b).2.1 ^ 2 + (jonesStokes a b).2.2.1 ^ 2 + (jonesStokes a b).2.2.2 ^ 2
      = (jonesStokes a b).1 ^ 2 := by
  simp only [jonesStokes]; exact hopf_sq a b

theorem jones_rad (a b : ℂ) :
    rad (jonesStokes a b).2.1 (jonesStokes a b).2.2.1 (jonesStokes a b).2.2.2
      = (jonesStokes a b).1 := by
  rw [rad, jones_on_cone, Real.sqrt_sq]
  simp only [jonesStokes]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- **B2.** A real pair at angle `θ` has arrow at angle `2θ` from the third axis. -/
theorem jones_linear (θ : ℝ) :
    jonesStokes (Real.cos θ : ℂ) (Real.sin θ : ℂ) = (1, Real.sin (2 * θ), 0, Real.cos (2 * θ)) := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [jonesStokes, Complex.normSq_ofReal, Prod.mk.injEq]
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · rw [Real.sin_two_mul]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  · simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im, mul_zero]
  · rw [Real.cos_two_mul]; nlinarith

theorem jones_horizontal : jonesStokes 1 0 = (1, 0, 0, 1) := by
  simp [jonesStokes]

theorem sqrt2_half_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

theorem jones_diag :
    jonesStokes ((Real.sqrt 2 / 2 : ℝ) : ℂ) ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1, 1, 0, 0) := by
  have := sqrt2_half_sq
  generalize Real.sqrt 2 / 2 = x at this ⊢
  simp only [jonesStokes, Complex.normSq_ofReal, Prod.mk.injEq, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨by linarith, by linarith, by ring, by ring⟩

theorem jones_circular :
    jonesStokes ((Real.sqrt 2 / 2 : ℝ) : ℂ) (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
      = (1, 0, 1, 0) := by
  have := sqrt2_half_sq
  generalize Real.sqrt 2 / 2 = x at this ⊢
  simp only [jonesStokes, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.normSq_apply] <;> linarith

/-- **B2, the two angles.** All three pairs (horizontal, the equal real superposition, the
circular one) have `r = S0`, the cone's slope-one relation. Only the equal real superposition is
the pair at 45° (it is the pair `(cos 45°, sin 45°)`); its arrow `(1, 0, 0)` has zero inner product
with the third axis `(0, 0, 1)`, so the 45° between the two components becomes 90° between the
arrow and the third axis. The circular pair is not `(cos θ, sin θ)` for any real `θ`: every such
pair has `S2 = 0`, and the circular one has `S2 = 1`. The inner-product clause below is plain
arithmetic on the numbers `(1, 0, 0)` and `(0, 0, 1)`; that `(1, 0, 0)` is the arrow of the 45°
pair is `jones_diag`, so the 90° statement rests on the two together. -/
theorem two_angles :
    (rad 0 0 1 = 1 ∧ rad 1 0 0 = 1 ∧ rad 0 1 0 = 1) ∧
    jonesStokes (Real.cos (Real.pi / 4) : ℂ) (Real.sin (Real.pi / 4) : ℂ)
      = jonesStokes ((Real.sqrt 2 / 2 : ℝ) : ℂ) ((Real.sqrt 2 / 2 : ℝ) : ℂ) ∧
    jonesStokes (Real.cos 0 : ℂ) (Real.sin 0 : ℂ) = jonesStokes 1 0 ∧
    (1 : ℝ) * 0 + 0 * 0 + 0 * 1 = 0 ∧
    (∀ θ : ℝ, (jonesStokes (Real.cos θ : ℂ) (Real.sin θ : ℂ)).2.2.1 = 0) ∧
    (jonesStokes ((Real.sqrt 2 / 2 : ℝ) : ℂ) (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)).2.2.1
      = 1 := by
  refine ⟨⟨by simp [rad], by simp [rad], by simp [rad]⟩, ?_, ?_, by ring, ?_, ?_⟩
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  · simp
  · intro θ; rw [jones_linear]
  · rw [jones_circular]

/-- **B3.** The orthogonal pair `(−conj b, conj a)` has the same total and the opposite arrow,
and its inner product with `(a, b)` is zero. -/
theorem jones_perp (a b : ℂ) :
    jonesStokes (-cj b) (cj a) =
      ((jonesStokes a b).1, -(jonesStokes a b).2.1, -(jonesStokes a b).2.2.1,
        -(jonesStokes a b).2.2.2) ∧
    cj a * (-cj b) + cj b * cj a = 0 := by
  refine ⟨?_, by ring⟩
  simp only [jonesStokes, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.normSq_apply] <;> ring

/-- **A10, the boundary as the rank-one matrices.** The total is positive and equals the
arrow's length exactly when the matrix is `v v*` for a non-zero `v`. -/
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
      refine ⟨![(c : ℂ) * ((S0 : ℂ) + S3), (c : ℂ) * ((S1 : ℂ) + S2 * Complex.I)], ?_, ?_⟩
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
    rw [hv', jones_outer] at h
    obtain ⟨a, b, c, d⟩ := stokesJ_inj h
    refine ⟨?_, ?_⟩
    · rw [b, c, d, jones_rad, a]
    · rw [a]; exact normSq_sum_pos hv

/-! ## Part C: the shadow entropy -/

/-- ADDED candidate encoding, adopts nothing. Binary entropy in bits. -/
def h2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- ADDED candidate encoding, adopts nothing. The entropy, in bits, of the two outcome weights
`(1 + c)/2`, `(1 − c)/2` read along one axis when the arrow's component along it is `c`. -/
def shadowH (c : ℝ) : ℝ := h2 ((1 + c) / 2)

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem shadowH_neg (c : ℝ) : shadowH (-c) = shadowH c := by
  unfold shadowH h2
  have : (1 + -c) / 2 = 1 - (1 + c) / 2 := by ring
  rw [this, Real.binEntropy_one_sub]

theorem shadowH_abs (c : ℝ) : shadowH |c| = shadowH c := by
  rcases abs_choice c with h | h <;> rw [h]
  exact shadowH_neg c

theorem shadowH_zero : shadowH 0 = 1 := by
  have : (1 + (0 : ℝ)) / 2 = 2⁻¹ := by norm_num
  rw [shadowH, h2, this, Real.binEntropy_two_inv, div_self log_two_pos'.ne']

theorem shadowH_one : shadowH 1 = 0 := by
  have : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  rw [shadowH, h2, this, Real.binEntropy_one, zero_div]

theorem shadowH_le_one (c : ℝ) : shadowH c ≤ 1 :=
  (div_le_one log_two_pos').2 Real.binEntropy_le_log_two

theorem shadowH_nonneg {c : ℝ} (h : |c| ≤ 1) : 0 ≤ shadowH c := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith)) log_two_pos'.le

theorem shadowH_eq_one_iff (c : ℝ) : shadowH c = 1 ↔ c = 0 := by
  rw [shadowH, h2, div_eq_one_iff_eq log_two_pos'.ne', Real.binEntropy_eq_log_two]
  constructor <;> intro h <;> linarith

theorem shadowH_eq_zero_iff (c : ℝ) : shadowH c = 0 ↔ c = -1 ∨ c = 1 := by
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

theorem shadowH_strictAntiOn : StrictAntiOn shadowH (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold shadowH h2
  apply div_lt_div_of_pos_right _ log_two_pos'
  apply Real.binEntropy_strictAntiOn
  · constructor <;> linarith [ha.1, ha.2]
  · constructor <;> linarith [hb.1, hb.2]
  · linarith

/-- **C3.** For `0 ≤ m ≤ 1` and `|c| ≤ m`: `0 ≤ H(m) ≤ H(c) ≤ 1`. -/
theorem shadow_entropy_scalar {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
    0 ≤ shadowH m ∧ shadowH m ≤ shadowH c ∧ shadowH c ≤ 1 := by
  refine ⟨shadowH_nonneg (by rw [abs_of_nonneg hm0]; exact hm1), ?_, shadowH_le_one c⟩
  rw [← shadowH_abs c]
  exact shadowH_strictAntiOn.antitoneOn ⟨abs_nonneg c, hc.trans hm1⟩ ⟨hm0, hm1⟩ hc

/-- **C3.** The gap is zero exactly when `|c| = m`. -/
theorem gap_eq_zero_iff {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
    shadowH c - shadowH m = 0 ↔ |c| = m := by
  rw [sub_eq_zero, ← shadowH_abs c]
  constructor
  · intro h
    exact shadowH_strictAntiOn.injOn ⟨abs_nonneg c, hc.trans hm1⟩ ⟨hm0, hm1⟩ h
  · intro h; rw [h]

/-- **C3.** The gap is one exactly when `c = 0` and `m = 1`. -/
theorem gap_eq_one_iff {m c : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : |c| ≤ m) :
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

/-- **C4.** The component along a unit axis is at most the arrow's length. -/
theorem abs_inner_le {s n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    |inner ℝ s n| ≤ ‖s‖ := by
  have := abs_real_inner_le_norm s n
  rwa [hn, mul_one] at this

/-- **C4.** Equality exactly when the arrow lies along the axis. -/
theorem abs_inner_eq_iff {s n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    |inner ℝ s n| = ‖s‖ ↔ s = (inner ℝ s n) • n := by
  set c := inner ℝ s n with hc
  have key : ‖s - c • n‖ ^ 2 = ‖s‖ ^ 2 - c ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, Real.norm_eq_abs, mul_one,
      sq_abs, ← hc]
    ring
  constructor
  · intro h
    have h0 : ‖s - c • n‖ ^ 2 = 0 := by rw [key, ← h, sq_abs]; ring
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h0
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · intro h
    rw [sub_eq_zero.2 h, norm_zero] at key
    have e : |c| ^ 2 = ‖s‖ ^ 2 := by rw [sq_abs]; linarith
    exact (pow_left_inj₀ (abs_nonneg c) (norm_nonneg s) (by norm_num)).1 e

/-- **C4, the shadow-entropy theorem.** For an arrow `s` of length at most one and a unit axis
`n`: `0 ≤ H(‖s‖) ≤ H(⟪s, n⟫) ≤ 1`. -/
theorem shadow_entropy {s n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hs : ‖s‖ ≤ 1) :
    0 ≤ shadowH ‖s‖ ∧ shadowH ‖s‖ ≤ shadowH (inner ℝ s n) ∧ shadowH (inner ℝ s n) ≤ 1 :=
  shadow_entropy_scalar (norm_nonneg s) hs (abs_inner_le hn)

/-- **C4.** The gap is zero exactly when the arrow lies along the reading axis. -/
theorem shadow_gap_zero_iff {s n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hs : ‖s‖ ≤ 1) :
    shadowH (inner ℝ s n) - shadowH ‖s‖ = 0 ↔ s = (inner ℝ s n) • n :=
  (gap_eq_zero_iff (norm_nonneg s) hs (abs_inner_le hn)).trans (abs_inner_eq_iff hn)

/-- **C4.** The gap is one exactly when the arrow has length one and is at right angles to the
reading axis. -/
theorem shadow_gap_one_iff {s n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hs : ‖s‖ ≤ 1) :
    shadowH (inner ℝ s n) - shadowH ‖s‖ = 1 ↔ ‖s‖ = 1 ∧ inner ℝ s n = 0 :=
  (gap_eq_one_iff (norm_nonneg s) hs (abs_inner_le hn)).trans and_comm

/-- **C5.** The equal real superposition and the half-and-half mixture: both have third
component `0`, so the same reading along the third axis, `H(0) = 1`; their own entropies (at
their arrows' lengths `1` and `0`) are `0` and `1`; the gaps are `1` and `0`. -/
theorem pure_mixed_example :
    stokesJ 1 1 0 0 = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] ∧
    stokesJ 1 0 0 0 = !![1 / 2, 0; 0, 1 / 2] ∧
    shadowH 0 = 1 ∧ shadowH (rad 1 0 0) = 0 ∧ shadowH (rad 0 0 0) = 1 ∧
    shadowH 0 - shadowH (rad 1 0 0) = 1 ∧ shadowH 0 - shadowH (rad 0 0 0) = 0 := by
  have r1 : rad 1 0 0 = 1 := by simp [rad]
  have r0 : rad 0 0 0 = 0 := by simp [rad]
  refine ⟨?_, ?_, shadowH_zero, by rw [r1, shadowH_one], by rw [r0, shadowH_zero], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [stokesJ]
  · rw [r1, shadowH_zero, shadowH_one]; norm_num
  · rw [r0]; ring

/-- **C6.** For `|c| < 1`, the gap grows strictly as the arrow's part across the reading axis
grows from `0` to `√(1 − c²)`. -/
theorem gap_strictMono_transverse {c : ℝ} (hc : |c| < 1) :
    StrictMonoOn (fun t => shadowH c - shadowH (Real.sqrt (c ^ 2 + t ^ 2)))
      (Set.Icc 0 (Real.sqrt (1 - c ^ 2))) := by
  have hc2 : c ^ 2 < 1 := by
    have h := sq_abs c
    nlinarith [abs_nonneg c]
  have hq := Real.mul_self_sqrt (show 0 ≤ 1 - c ^ 2 by linarith)
  have mem : ∀ t ∈ Set.Icc 0 (Real.sqrt (1 - c ^ 2)), Real.sqrt (c ^ 2 + t ^ 2) ∈ Set.Icc 0 1 := by
    intro t ht
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have : t * t ≤ Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) := mul_self_le_mul_self ht.1 ht.2
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  intro a ha b hb hab
  have hlt : Real.sqrt (c ^ 2 + a ^ 2) < Real.sqrt (c ^ 2 + b ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [ha.1])
  have := shadowH_strictAntiOn (mem a ha) (mem b hb) hlt
  simp only
  linarith

/-- **C6, the case `c = 0`.** `t ↦ 1 − H(t)` is strictly increasing on `[0, 1]`; it is `0`
exactly at `t = 0` and `1` exactly at `t = 1`. -/
theorem gap_at_zero_shadow :
    StrictMonoOn (fun t => 1 - shadowH t) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - shadowH t = 0 ↔ t = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - shadowH t = 1 ↔ t = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    have := shadowH_strictAntiOn ha hb hab
    simp only; linarith
  · intro t _
    rw [sub_eq_zero, eq_comm, shadowH_eq_one_iff]
  · intro t ht
    constructor
    · intro h
      rcases (shadowH_eq_zero_iff t).1 (by linarith) with h' | h'
      · linarith [ht.1]
      · exact h'
    · rintro rfl; rw [shadowH_one]; norm_num

/-! ## Part D: reading along an axis -/

/-- ADDED candidate encoding, adopts nothing. The matrix `stokesJ 1 n1 n2 n3` of an axis
`n`; for a unit `n` it is the projection onto the reading along `n`. -/
def projN (n1 n2 n3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := stokesJ 1 n1 n2 n3

/-- **D1.** The trace of `J · projN n` is `(S0 + S·n)/2`, for any `n`. -/
theorem trace_mul_projN (S0 S1 S2 S3 n1 n2 n3 : ℝ) :
    (stokesJ S0 S1 S2 S3 * projN n1 n2 n3).trace
      = (((S0 + (S1 * n1 + S2 * n2 + S3 * n3)) / 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext <;> simp [projN, stokesJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **D1.** For a unit `n`, `projN n` is idempotent. -/
theorem projN_idem {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) :
    projN n1 n2 n3 * projN n1 n2 n3 = projN n1 n2 n3 := by
  rw [projN, stokesJ_sq, rad_sq, h]; simp

/-! ## Part E: the two arms, the mirror and the absolute value (algebra only) -/

/-- **E1, the arm down.** No condition on `n`. -/
theorem down_eq (D r n1 n2 n3 : ℝ) :
    stokesJ r (r * n1) (r * n2) (r * n3)
      = stokesJ D (r * n1) (r * n2) (r * n3) + (((r - D) / 2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ] <;> ring

/-- **E1, the arm across.** -/
theorem across_eq (D r n1 n2 n3 : ℝ) :
    stokesJ D (D * n1) (D * n2) (D * n3)
      = stokesJ D (r * n1) (r * n2) (r * n3)
        - (((r - D) / 2 : ℝ) : ℂ) • stokesJ 0 (2 * n1) (2 * n2) (2 * n3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ] <;> ring

/-- **E1, the mirror** is the arm down plus the arm across less `Jm`. -/
theorem mirror_eq (D r n1 n2 n3 : ℝ) :
    stokesJ r (D * n1) (D * n2) (D * n3)
      = stokesJ r (r * n1) (r * n2) (r * n3) + stokesJ D (D * n1) (D * n2) (D * n3)
        - stokesJ D (r * n1) (r * n2) (r * n3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ] <;> ring

/-- **E1.** Half the sum of the two arms is `((r + D)/2) · projN n`. -/
theorem half_arms_eq (D r n1 n2 n3 : ℝ) :
    (1 / 2 : ℂ) • (stokesJ r (r * n1) (r * n2) (r * n3) + stokesJ D (D * n1) (D * n2) (D * n3))
      = (((r + D) / 2 : ℝ) : ℂ) • projN n1 n2 n3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ, projN] <;> ring

theorem unit_scale {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (t : ℝ) :
    (t * n1) ^ 2 + (t * n2) ^ 2 + (t * n3) ^ 2 = t ^ 2 := by
  linear_combination t ^ 2 * h

theorem rad_unit_scale {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    rad (t * n1) (t * n2) (t * n3) = t := by
  rw [rad, unit_scale h, Real.sqrt_sq ht]

/-- **E1.** For a unit `n`, the mirror and `Jm` have the same square. -/
theorem mirror_sq_eq {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (D r : ℝ) :
    stokesJ r (D * n1) (D * n2) (D * n3) * stokesJ r (D * n1) (D * n2) (D * n3)
      = stokesJ D (r * n1) (r * n2) (r * n3) * stokesJ D (r * n1) (r * n2) (r * n3) := by
  rw [stokesJ_sq, stokesJ_sq, rad_sq, rad_sq, unit_scale h, unit_scale h]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stokesJ, pow_two] <;> ring

/-- **E1.** For a unit `n` and `0 ≤ D ≤ r`, the mirror has no negative value. With
`mirror_sq_eq` this says the mirror is a square root of `Jm * Jm` with no negative value, the
role the absolute value of `Jm` plays; that it is the absolute value, the only such root, is
`mirror_eq_abs` below. -/
theorem mirror_posSemidef {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) {D r : ℝ}
    (hD : 0 ≤ D) (hDr : D ≤ r) : (stokesJ r (D * n1) (D * n2) (D * n3)).PosSemidef := by
  rw [stokesJ_posSemidef_iff, rad_unit_scale h hD]; exact hDr

/-- **E1.** The mirror has trace `r`, and `Jm` has trace `D`. -/
theorem mirror_trace (D r n1 n2 n3 : ℝ) :
    (stokesJ r (D * n1) (D * n2) (D * n3)).trace = r ∧
      (stokesJ D (r * n1) (r * n2) (r * n3)).trace = D :=
  ⟨stokesJ_trace _ _ _ _, stokesJ_trace _ _ _ _⟩

/-- **E1.** With `D = 1 − height` and `r` the distance from the axis, departure is the
mirror's trace less `Jm`'s. -/
theorem departure_eq_trace_diff (P : Place) (n1 n2 n3 : ℝ) :
    (stokesJ P.axisDist ((1 - P.height) * n1) ((1 - P.height) * n2) ((1 - P.height) * n3)).trace
      - (stokesJ (1 - P.height) (P.axisDist * n1) (P.axisDist * n2) (P.axisDist * n3)).trace
      = (P.departure : ℂ) := by
  rw [stokesJ_trace, stokesJ_trace]
  unfold Place.departure coneRadius; push_cast; ring

/-- **E1.** For a unit `n` and `0 ≤ D ≤ r`: the least value of the mirror's form over unit
vectors is `(r − D)/2`, the least value of `Jm`'s is `(D − r)/2`, and the first is minus the
second. -/
theorem mirror_least {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) {D r : ℝ}
    (hD : 0 ≤ D) (hDr : D ≤ r) :
    IsLeast {q | ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧
        q = stokesQ r (D * n1) (D * n2) (D * n3) u0 u1} ((r - D) / 2) ∧
    IsLeast {q | ∃ u0 u1 : ℂ, Complex.normSq u0 + Complex.normSq u1 = 1 ∧
        q = stokesQ D (r * n1) (r * n2) (r * n3) u0 u1} ((D - r) / 2) ∧
    (r - D) / 2 = -((D - r) / 2) := by
  refine ⟨?_, ?_, by ring⟩
  · have := stokesQ_isLeast r (D * n1) (D * n2) (D * n3)
    rwa [rad_unit_scale h hD] at this
  · have := stokesQ_isLeast D (r * n1) (r * n2) (r * n3)
    rwa [rad_unit_scale h (hD.trans hDr)] at this

/-- **D2.** For a unit `n`, reading along `n` and along `−n` and adding the two pieces keeps the
total and replaces the arrow by its component along `n`: with `c = S·n`,
`P(n) J P(n) + P(−n) J P(−n) = stokesJ S0 (c n1) (c n2) (c n3)`. -/
theorem dephase {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (S0 S1 S2 S3 : ℝ) :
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

open scoped MatrixOrder in
/-- **E1, the absolute value.** For a unit `n` and `0 ≤ D ≤ r`, the mirror is the absolute
value of `Jm` in Mathlib's sense (`CFC.abs`, the square root with no negative value of
`star Jm * Jm`), by uniqueness of that square root. -/
theorem mirror_eq_abs {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) {D r : ℝ}
    (hD : 0 ≤ D) (hDr : D ≤ r) :
    CFC.abs (stokesJ D (r * n1) (r * n2) (r * n3)) = stokesJ r (D * n1) (D * n2) (D * n3) := by
  rw [CFC.abs, Matrix.star_eq_conjTranspose, (stokesJ_isHermitian _ _ _ _).eq,
    ← mirror_sq_eq h D r]
  exact CFC.sqrt_mul_self _ (Matrix.nonneg_iff_posSemidef.2 (mirror_posSemidef h hD hDr))

/-! ### E2: congruence, every Hermitian matrix, and a step with no negative value -/

/-- **E2.** `det (T J Tᴴ) = |det T|² · det J`. -/
theorem congr_det (T J : Matrix (Fin 2) (Fin 2) ℂ) :
    (T * J * Tᴴ).det = (Complex.normSq T.det : ℂ) * J.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]
  ring

/-- **E2.** Every Hermitian two by two matrix is `stokesJ` of its four numbers. -/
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

/-- **E2.** If `J` and `C` have no negative value then neither has `T C Tᴴ + K J Kᴴ`, for any
`T` and `K`. -/
theorem step_posSemidef {J C : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) (hC : C.PosSemidef)
    (T K : Matrix (Fin 2) (Fin 2) ℂ) : (T * C * Tᴴ + K * J * Kᴴ).PosSemidef :=
  (hC.mul_mul_conjTranspose_same T).add (hJ.mul_mul_conjTranspose_same K)

/-- **E3.** If `J` and `C` have no negative value and `J v = 0`, then the change
`T C Tᴴ − (K J + J Kᴴ)` has non-negative real value at `v`, for any `T` and `K`: on a direction
where `J` is zero, this change never points to a negative value. -/
theorem tangent_inward {J C : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) (hC : C.PosSemidef)
    (T K : Matrix (Fin 2) (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : J *ᵥ v = 0) :
    0 ≤ (star v ⬝ᵥ ((T * C * Tᴴ - (K * J + J * Kᴴ)) *ᵥ v)).re := by
  have h1 : star v ⬝ᵥ ((K * J) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]
  have h2 : star v ⬝ᵥ ((J * Kᴴ) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have : star v ᵥ* J = 0 := by
      rw [← hJ.1.eq, Matrix.vecMul_conjTranspose, star_star, hv, star_zero]
    rw [this, zero_dotProduct]
  have h3 := (hC.mul_mul_conjTranspose_same T).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h1, h2, add_zero,
    sub_zero]
  have := (Complex.le_def.1 h3).1
  simpa using this

end

end ObeliskV1.StokesCone

#print axioms ObeliskV1.StokesCone.rad_nonneg
#print axioms ObeliskV1.StokesCone.rad_sq
#print axioms ObeliskV1.StokesCone.stokesJ_isHermitian
#print axioms ObeliskV1.StokesCone.stokesJ_trace
#print axioms ObeliskV1.StokesCone.stokesJ_det
#print axioms ObeliskV1.StokesCone.hopf_sq
#print axioms ObeliskV1.StokesCone.stokesJ_quad
#print axioms ObeliskV1.StokesCone.cs3
#print axioms ObeliskV1.StokesCone.arrow_abs_le
#print axioms ObeliskV1.StokesCone.stokesQ_ge_hom
#print axioms ObeliskV1.StokesCone.stokesQ_le_hom
#print axioms ObeliskV1.StokesCone.rad_add_S3_nonneg
#print axioms ObeliskV1.StokesCone.S12_zero_of
#print axioms ObeliskV1.StokesCone.stokesJ_eigen_min
#print axioms ObeliskV1.StokesCone.stokesJ_eigen_max
#print axioms ObeliskV1.StokesCone.stokesQ_smul
#print axioms ObeliskV1.StokesCone.attain_of_eigen
#print axioms ObeliskV1.StokesCone.stokesQ_isLeast
#print axioms ObeliskV1.StokesCone.stokesQ_isGreatest
#print axioms ObeliskV1.StokesCone.stokesJ_sq
#print axioms ObeliskV1.StokesCone.stokesJ_eigenvalue
#print axioms ObeliskV1.StokesCone.stokesJ_posSemidef_iff
#print axioms ObeliskV1.StokesCone.normSq_sum_pos
#print axioms ObeliskV1.StokesCone.stokesJ_posDef_iff
#print axioms ObeliskV1.StokesCone.r_eq_zero_iff
#print axioms ObeliskV1.StokesCone.stokesJ_entries
#print axioms ObeliskV1.StokesCone.stokesJ_inj
#print axioms ObeliskV1.StokesCone.apex_iff
#print axioms ObeliskV1.StokesCone.stokesJ_axis
#print axioms ObeliskV1.StokesCone.axis_iff
#print axioms ObeliskV1.StokesCone.interior_iff
#print axioms ObeliskV1.StokesCone.boundary_iff
#print axioms ObeliskV1.StokesCone.exterior_iff
#print axioms ObeliskV1.StokesCone.regions_real
#print axioms ObeliskV1.StokesCone.regions_exhaustive
#print axioms ObeliskV1.StokesCone.place_isLeast_complex
#print axioms ObeliskV1.StokesCone.place_outside_least_nonpos
#print axioms ObeliskV1.StokesCone.stokesJ_real_slice
#print axioms ObeliskV1.StokesCone.stokesQ_real_slice
#print axioms ObeliskV1.StokesCone.jones_outer
#print axioms ObeliskV1.StokesCone.jones_on_cone
#print axioms ObeliskV1.StokesCone.jones_rad
#print axioms ObeliskV1.StokesCone.jones_linear
#print axioms ObeliskV1.StokesCone.jones_horizontal
#print axioms ObeliskV1.StokesCone.sqrt2_half_sq
#print axioms ObeliskV1.StokesCone.jones_diag
#print axioms ObeliskV1.StokesCone.jones_circular
#print axioms ObeliskV1.StokesCone.two_angles
#print axioms ObeliskV1.StokesCone.jones_perp
#print axioms ObeliskV1.StokesCone.boundary_iff_rankOne
#print axioms ObeliskV1.StokesCone.log_two_pos'
#print axioms ObeliskV1.StokesCone.shadowH_neg
#print axioms ObeliskV1.StokesCone.shadowH_abs
#print axioms ObeliskV1.StokesCone.shadowH_zero
#print axioms ObeliskV1.StokesCone.shadowH_one
#print axioms ObeliskV1.StokesCone.shadowH_le_one
#print axioms ObeliskV1.StokesCone.shadowH_nonneg
#print axioms ObeliskV1.StokesCone.shadowH_eq_one_iff
#print axioms ObeliskV1.StokesCone.shadowH_eq_zero_iff
#print axioms ObeliskV1.StokesCone.shadowH_strictAntiOn
#print axioms ObeliskV1.StokesCone.shadow_entropy_scalar
#print axioms ObeliskV1.StokesCone.gap_eq_zero_iff
#print axioms ObeliskV1.StokesCone.gap_eq_one_iff
#print axioms ObeliskV1.StokesCone.abs_inner_le
#print axioms ObeliskV1.StokesCone.abs_inner_eq_iff
#print axioms ObeliskV1.StokesCone.shadow_entropy
#print axioms ObeliskV1.StokesCone.shadow_gap_zero_iff
#print axioms ObeliskV1.StokesCone.shadow_gap_one_iff
#print axioms ObeliskV1.StokesCone.pure_mixed_example
#print axioms ObeliskV1.StokesCone.gap_strictMono_transverse
#print axioms ObeliskV1.StokesCone.gap_at_zero_shadow
#print axioms ObeliskV1.StokesCone.trace_mul_projN
#print axioms ObeliskV1.StokesCone.projN_idem
#print axioms ObeliskV1.StokesCone.down_eq
#print axioms ObeliskV1.StokesCone.across_eq
#print axioms ObeliskV1.StokesCone.mirror_eq
#print axioms ObeliskV1.StokesCone.half_arms_eq
#print axioms ObeliskV1.StokesCone.unit_scale
#print axioms ObeliskV1.StokesCone.rad_unit_scale
#print axioms ObeliskV1.StokesCone.mirror_sq_eq
#print axioms ObeliskV1.StokesCone.mirror_posSemidef
#print axioms ObeliskV1.StokesCone.mirror_trace
#print axioms ObeliskV1.StokesCone.departure_eq_trace_diff
#print axioms ObeliskV1.StokesCone.mirror_least
#print axioms ObeliskV1.StokesCone.dephase
#print axioms ObeliskV1.StokesCone.mirror_eq_abs
#print axioms ObeliskV1.StokesCone.congr_det
#print axioms ObeliskV1.StokesCone.hermitian_eq_stokesJ
#print axioms ObeliskV1.StokesCone.step_posSemidef
#print axioms ObeliskV1.StokesCone.tangent_inward
