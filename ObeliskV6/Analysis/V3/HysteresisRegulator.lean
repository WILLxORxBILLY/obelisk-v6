import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/HysteresisRegulator.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Pairwise integral regulator: equilibrium and the quadratic

Algebraic content of `theory/dynamics/hysteresis-and-adaptation-tests.md` §2.
The vector field is `ẏ = -a y + b z + d`, `ż = k (r - y)`.
Lean covers the unique equilibrium and the fact that every complex root of
`λ² + a λ + bk` has negative real part. It also covers `det` of the Jacobian.
Mayergoyz, the nonzero coupled-patch roots, and Poincaré–Hopf are not formalized here.
-/

namespace ObeliskV3M.HysteresisRegulator

def jac (a b k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ -a, b; -k, 0 ]

theorem equilibrium_unique (a b k d r y z : ℝ) (hb : b ≠ 0) (hk : k ≠ 0) :
    (-a * y + b * z + d = 0 ∧ k * (r - y) = 0) ↔
      y = r ∧ z = (a * r - d) / b := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = r := by
      have h0 : k * (r - y) = k * 0 := by simpa using h2
      have : r - y = 0 := mul_left_cancel₀ hk h0
      linarith
    refine ⟨hy, ?_⟩
    have hbz : b * z = a * r - d := by
      rw [hy] at h1
      linarith
    exact (eq_div_iff hb).mpr (by simpa [mul_comm] using hbz)
  · rintro ⟨hy, hz⟩
    refine ⟨?_, ?_⟩
    · rw [hy, hz]
      field_simp [hb]
      ring
    · rw [hy]
      ring

theorem charpoly (a b k lam : ℝ) :
    ((lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - jac a b k).det
      = lam ^ 2 + a * lam + b * k := by
  simp [jac, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Every complex root of `λ² + aλ + q` with `a > 0` and `q > 0` has negative real part.
For the regulator, `q = b k`. -/
theorem quad_root_neg_re (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (z : ℂ)
    (hz : z ^ 2 + (a : ℂ) * z + (q : ℂ) = 0) : z.re < 0 := by
  rw [pow_two] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
  have him' : z.im * (2 * z.re + a) = 0 := by
    have : 2 * z.re * z.im + a * z.im = 0 := by linarith
    linarith
  rcases mul_eq_zero.mp him' with hβ | hα
  · have hr : z.re * (z.re + a) = -q := by
      have : z.re * z.re + a * z.re + q = 0 := by simpa [hβ] using hre
      linarith
    have hneg : z.re * (z.re + a) < 0 := by linarith
    rcases lt_or_ge z.re 0 with hlt | hge
    · exact hlt
    · have hpos : 0 ≤ z.re + a := by linarith
      have : 0 ≤ z.re * (z.re + a) := mul_nonneg hge hpos
      linarith
  · linarith

/-- At the origin the coupled-patch Jacobian `[-1, w; w, -1]` has determinant `1 - w²`.
For `w > 1` that determinant is negative, so this critical point is not a source of index `+1`. -/
theorem origin_patch_det (w : ℝ) :
    (!![ (-1 : ℝ), w; w, -1 ] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 - w ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

theorem origin_patch_det_neg (w : ℝ) (hw : 1 < w) :
    (!![ (-1 : ℝ), w; w, -1 ] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
  rw [origin_patch_det]
  nlinarith

end ObeliskV3M.HysteresisRegulator
