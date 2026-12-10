import ObeliskV6.Forms.PortCrossRatio

/-!
# The test ladder for comparing two representations: what three points, the fourth, and composition
# can and cannot certify

Lean core only. Rationals, on the projective line of `Forms.HarmonicQuadruple` (directions
`P = (P₁, P₂)`, `[P, Q] = P₁Q₂ − P₂Q₁`, points `zero = [0:1]`, `infty = [1:0]`, `one = [1:1]`,
`pt x = [x:1]`).

When two independent descriptions are compared through points of a projective line, the rungs
are:
* **Three points carry no evidence** (`three_points_no_evidence`): any three distinct directions
  `P, Q, R` are the image of `0, ∞, 1` under an invertible matrix, given explicitly
  (columns `λQ` and `μP` with `λ = [P,R]/[P,Q]`, `μ = [R,Q]/[P,Q]`). So agreement on three points
  is always available and tests nothing.
* **The fourth point is the first test** (`fourth_point_cross_ratio`): after the normalisation, a
  fourth point `[x : 1]` has cross-ratio `1/x` with `0, ∞, 1`, so its cross-ratio fixes it, and
  the cross-ratio is unchanged by every invertible matrix (`Forms.PortCrossRatio.crossRatio_map`):
  the fourth point's cross-ratio is the first number two descriptions can disagree on.
* **Composition** (`composition_S`, `composition_ST`): the generators `S = [[0, −1], [1, 0]]` and
  `T = [[1, 1], [0, 1]]` satisfy `S² = −I` and `(ST)³ = −I`, the identity on the projective line:
  the relations of the modular group, which a representation must reproduce to pass this rung.
-/
namespace ObeliskV6.Bridges.Information.TestLadder

open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket det zero infty one pt)
open ObeliskV6.Forms.PortCrossRatio (crossRatio gapp)

/-- The matrix with columns `λQ`, `μP`. -/
def frame (P Q R : Rat × Rat) : M2 Rat :=
  ⟨bracket P R / bracket P Q * Q.1, bracket R Q / bracket P Q * P.1,
    bracket P R / bracket P Q * Q.2, bracket R Q / bracket P Q * P.2⟩

/-- **Three points carry no evidence.** -/
theorem three_points_no_evidence (P Q R : Rat × Rat) (hPQ : bracket P Q ≠ 0)
    (hPR : bracket P R ≠ 0) (hRQ : bracket R Q ≠ 0) :
    det (frame P Q R) ≠ 0 ∧
      gapp (frame P Q R) infty = (bracket P R / bracket P Q * Q.1, bracket P R / bracket P Q * Q.2) ∧
      gapp (frame P Q R) zero = (bracket R Q / bracket P Q * P.1, bracket R Q / bracket P Q * P.2) ∧
      gapp (frame P Q R) one = R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [det, frame]
    generalize hk : bracket P Q = k at *
    have hk' : k = P.1 * Q.2 - P.2 * Q.1 := by rw [← hk]; rfl
    have e : bracket P R / k * Q.1 * (bracket R Q / k * P.2) -
        bracket R Q / k * P.1 * (bracket P R / k * Q.2) =
        -(bracket P R * bracket R Q / k) := by
      rw [hk']; rw [hk'] at hPQ; grind
    rw [e]
    intro h
    have h1 : bracket P R * bracket R Q = 0 := by grind
    rcases Rat.mul_eq_zero.mp h1 with h2 | h2
    · exact hPR h2
    · exact hRQ h2
  · simp only [gapp, frame, infty, Prod.mk.injEq]; constructor <;> grind
  · simp only [gapp, frame, zero, Prod.mk.injEq]; constructor <;> grind
  · simp only [gapp, frame, one, bracket] at *
    obtain ⟨r1, r2⟩ := R
    simp only [Prod.mk.injEq]
    constructor <;> grind

/-- **The fourth point is fixed by its cross-ratio with `0, ∞, 1`.** -/
theorem fourth_point_cross_ratio (x : Rat) (hx : x ≠ 0) : crossRatio zero infty one (pt x) = 1 / x := by
  simp only [crossRatio, bracket, zero, infty, one, pt]
  grind

theorem fourth_point_determines (x y : Rat) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : crossRatio zero infty one (pt x) = crossRatio zero infty one (pt y)) : x = y := by
  rw [fourth_point_cross_ratio x hx, fourth_point_cross_ratio y hy] at h
  grind

def Sg : M2 Rat := ⟨0, -1, 1, 0⟩
def Tg : M2 Rat := ⟨1, 1, 0, 1⟩
def negI : M2 Rat := ⟨-1, 0, 0, -1⟩

theorem composition_S : Sg.mul Sg = negI := by decide +kernel

theorem composition_ST : ((Sg.mul Tg).mul (Sg.mul Tg)).mul (Sg.mul Tg) = negI := by decide +kernel

end ObeliskV6.Bridges.Information.TestLadder
