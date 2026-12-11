import Obelisk.Geometry
import ObeliskV6.Bridges.FormBoundary
import ObeliskV6.Forms.Traceless
import ObeliskV6.Forms.QuaternionSplit

/-!
# Join: a cell's traceless remainder has square class `(r + d)/(r − d)`, with native `(2, 7)` vs `(2, 3)` pairs

Lean core only, over `ℚ`. Completes items 1–3 of the native joint-ports join (`Bridges.FormBoundary`,
`Forms.Traceless`, `Forms.JointPorts`, `Forms.QuaternionSplit`).

**The stated choice:** a point `p` is read under `FormBoundary.Reads p x z` as `op p x z = J D(p)`;
§3 adds the reading operations of operator multiplication, trace normalisation, and folding by
`N = uX + vZ` along a meridian `u² + v² = 1`.

**1. Setpoint square class (`op_sq`, `setpoint_class`).**
For a point `p` read with `(x, z)` (`FormBoundary.Reads p x z`), `op p x z = ofForm (remainderAt p x z)`
has `(op p x z).sq = (r² − (1 − h)²)/4`. Off the boundary (`r ≠ 1 − h`), `(op p x z).sq` lies in the
square class (`SameClass`) of the setpoint ratio `(r + (1 − h)) / (r − (1 − h))`.

**2. Native cylinder witnesses at `r = 1` (`native_2_7_anticomm`, `native_2_3_impossible`).**
* Depth `7/9` (`h = 2/9`, read `(0, 1)`) has square `8/81 = 2 (2/9)²` (class `2`).
* Depth `27/29` (`h = 2/29`, read `(20/29, 21/29)`) has square `28/841 = 7 (2/29)²` (class `7`), and
  anticommutes with the depth-`7/9` operation (`A₁ A₂ = −A₂ A₁`).
* Depth `1/2` (`h = 1/2`, read `(0, 1)`) has square `3/16 = 3 (1/4)²` (class `3`). No rational `2 × 2`
  matrix `B` with `B²` in class `3` (`B² = 3 s² I`, `s ≠ 0`) anticommutes with the depth-`7/9`
  operation (`QuaternionSplit.split_iff_norm` + `JointPorts.no_norm_2_3`).

**3. Meridian fold composition (`fold_compose`, `ratio_mul`).**
*Reading addition (operator multiplication, trace normalisation, and folding by `N = uX + vZ` on a
fixed meridian `u² + v² = 1`).* With `remMat u v d = ½(dI + uX + vZ)` (`d = 1 − h`), folding gives
`N · remMat u v d = ½(I + d N)`; multiplying at depths `x, y`, normalising to trace `1` (`1 + x y ≠ 0`),
and unfolding by `N` produces `remMat u v ((x + y)/(1 + x y))`, and the cylinder ratio
`cylRatio d = (1 + d)/(1 − d)` multiplies (`cylRatio ((x + y)/(1 + x y)) = cylRatio x · cylRatio y`).
-/

namespace ObeliskV6.Bridges.SetpointRatio

open Obelisk
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.BinaryForm
open ObeliskV6.Forms.Traceless
open ObeliskV6.Bridges.FormBoundary
open ObeliskV6.Forms.JointPorts
open ObeliskV6.Forms.JointPorts.Mat
open ObeliskV6.Forms.QuaternionSplit

variable {Θ : Type}

/-! ## 1. The setpoint square class -/

/-- The traceless operation `J D(p)` of a point read with `(x, z)`. -/
def op (p : Pt Rat Θ) (x z : Rat) : Traceless := ofForm (remainderAt p x z)

theorem op_sq (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    (op p x z).sq = (p.r * p.r - (1 - p.h) * (1 - p.h)) / 4 := by
  have h := det_at p x z hv
  rw [op, sq_ofForm]
  grind

/-- `a` and `b` lie in the same nonzero rational square class: `a = b s²` with `s ≠ 0`. -/
def SameClass (a b : Rat) : Prop := ∃ s : Rat, s ≠ 0 ∧ a = b * (s * s)

/-- The setpoint ratio `(r + (1 − h)) / (r − (1 − h))`. -/
def setpointRatio (p : Pt Rat Θ) : Rat :=
  (p.r + (1 - p.h)) / (p.r - (1 - p.h))

/-- **Off the boundary (`r ≠ 1 − h`), `(op p x z).sq` has the square class of `setpointRatio p`.** -/
theorem setpoint_class (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z)
    (hne : p.r - (1 - p.h) ≠ 0) :
    SameClass (op p x z).sq (setpointRatio p) := by
  refine ⟨(p.r - (1 - p.h)) / 2, by grind, ?_⟩
  rw [op_sq p x z hv]
  simp only [setpointRatio]
  grind

/-! ## 2. Native witnesses on the cylinder `r = 1` -/

/-- Convert `Forms.Traceless` to `JointPorts.Mat Rat`. -/
def toMat (A : Traceless) : Mat Rat := ⟨A.a, A.b, A.c, -A.a⟩

/-- Cylinder cell at depth `7/9` (`h = 2/9`). -/
def cell2 (θ : Θ) : Pt Rat Θ := ⟨1, θ, 2 / 9⟩

/-- Cylinder cell at depth `27/29` (`h = 2/29`). -/
def cell7 (θ : Θ) : Pt Rat Θ := ⟨1, θ, 2 / 29⟩

/-- Cylinder cell at depth `1/2` (`h = 1/2`). -/
def cell3 (θ : Θ) : Pt Rat Θ := ⟨1, θ, 1 / 2⟩

/-- **The native cylinder cells at depths `7/9` (class `2`) and `27/29` (class `7`) are valid `IsCell`
points whose operations anticommute.** -/
theorem native_2_7_anticomm (θ₁ θ₂ : Θ) :
    Reads (cell2 θ₁) 0 1 ∧ IsCell (cell2 θ₁) ∧
      Reads (cell7 θ₂) (20 / 29) (21 / 29) ∧ IsCell (cell7 θ₂) ∧
      (op (cell2 θ₁) 0 1).sq = 2 * ((2 / 9) * (2 / 9)) ∧
      (op (cell7 θ₂) (20 / 29) (21 / 29)).sq = 7 * ((2 / 29) * (2 / 29)) ∧
      (toMat (op (cell2 θ₁) 0 1)).mul (toMat (op (cell7 θ₂) (20 / 29) (21 / 29))) =
        ((toMat (op (cell7 θ₂) (20 / 29) (21 / 29))).mul (toMat (op (cell2 θ₁) 0 1))).neg := by
  simp only [Reads, IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, verticalSetpoint,
    radialSetpoint, cell2, cell7, op, remainderAt, remainder, ofForm, Traceless.sq, toMat, Mat.mul,
    Mat.neg, Mat.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- Depth `1/2` on `r = 1` is a valid `IsCell` point of square `3/16 = 3 (1/4)²` (class `3`). -/
theorem cell3_class (θ : Θ) :
    Reads (cell3 θ) 0 1 ∧ IsCell (cell3 θ) ∧
      (op (cell3 θ) 0 1).sq = 3 * ((1 / 4) * (1 / 4)) ∧
      SameClass (op (cell3 θ) 0 1).sq 3 := by
  refine ⟨?_, ?_, ?_, ⟨1 / 4, by decide +kernel, ?_⟩⟩
  · simp only [Reads, cell3]; grind
  · simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, verticalSetpoint,
      radialSetpoint, cell3]; grind
  · simp only [op, remainderAt, remainder, ofForm, Traceless.sq, cell3]; grind
  · simp only [op, remainderAt, remainder, ofForm, Traceless.sq, cell3]; grind

/-- **No rational operation whose square is in class `3` (`B² = 3 s² I`, `s ≠ 0`) anticommutes with
the native depth-`7/9` operation.** -/
theorem native_2_3_impossible (θ : Θ) (B : Mat Rat) (s : Rat) (hs : s ≠ 0)
    (hanti : (toMat (op (cell2 θ) 0 1)).mul B = (B.mul (toMat (op (cell2 θ) 0 1))).neg)
    (hsq : B.mul B = scal (3 * (s * s))) : False := by
  -- Rescale `A' = (9/2) A` (`A'² = 2`) and `B' = s⁻¹ B` (`B'² = 3`)
  let A' : Mat Rat :=
    ⟨(9 / 2) * (toMat (op (cell2 θ) 0 1)).p, (9 / 2) * (toMat (op (cell2 θ) 0 1)).q,
     (9 / 2) * (toMat (op (cell2 θ) 0 1)).r, (9 / 2) * (toMat (op (cell2 θ) 0 1)).s⟩
  let B' : Mat Rat := ⟨s⁻¹ * B.p, s⁻¹ * B.q, s⁻¹ * B.r, s⁻¹ * B.s⟩
  have hsinv : s * s⁻¹ = 1 := Rat.mul_inv_cancel s hs
  have htr : A'.s = -A'.p := by
    simp only [A', toMat, op, remainderAt, remainder, ofForm, cell2]; grind
  have hAsq : A'.mul A' = scal 2 := by
    simp only [A', toMat, op, remainderAt, remainder, ofForm, cell2, Mat.mul, scal,
      Mat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have hJ : Joint A' 3 := by
    refine ⟨B', ?_, ?_⟩
    · have hp := congrArg Mat.p hanti; have hq := congrArg Mat.q hanti
      have hr := congrArg Mat.r hanti; have hs' := congrArg Mat.s hanti
      simp only [Mat.mul, Mat.neg] at hp hq hr hs'
      simp only [A', B', Mat.mul, Mat.neg, Mat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
    · have hp := congrArg Mat.p hsq; have hq := congrArg Mat.q hsq
      have hr := congrArg Mat.r hsq; have hs' := congrArg Mat.s hsq
      simp only [Mat.mul, scal] at hp hq hr hs'
      simp only [B', Mat.mul, scal, Mat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  obtain ⟨u, v, huv⟩ := (split_iff_norm (by decide) A' htr 2 hAsq (by decide) 3).mp hJ
  exact no_norm_2_3 u v huv.symm

/-! ## 3. Meridian fold composition (reading: operator product & trace normalisation) -/

/-- Meridian direction reflection `N = u X + v Z` (`N² = I` when `u² + v² = 1`). -/
def dirMat (u v : Rat) : M2 Rat := ⟨v, u, u, -v⟩

/-- Remainder matrix `½(d I + u X + v Z)` on meridian `(u, v)` at depth `d = 1 − h`. -/
def remMat (u v d : Rat) : M2 Rat := ⟨(d + v) / 2, u / 2, u / 2, (d - v) / 2⟩

/-- Fold `D ↦ N D`. -/
def fold (u v : Rat) (D : M2 Rat) : M2 Rat := (dirMat u v).mul D

/-- Scale a `2 × 2` matrix by `k`. -/
def scaleM (k : Rat) (M : M2 Rat) : M2 Rat := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

/-- Trace of `M2 Rat`. -/
def trM (M : M2 Rat) : Rat := M.a + M.d

/-- Unfold a trace-normalised operator by `N`: `S ↦ N (S / tr S)`. -/
def unfoldNorm (u v : Rat) (S : M2 Rat) : M2 Rat :=
  (dirMat u v).mul (scaleM (1 / trM S) S)

/-- **Fold–multiply–normalise–unfold along meridian `(u, v)` (`u² + v² = 1`) maps depths `(x, y)` to
`(x + y)/(1 + x y)`.** -/
theorem fold_compose (u v x y : Rat) (huv : u * u + v * v = 1) (hxy : 1 + x * y ≠ 0) :
    trM ((fold u v (remMat u v x)).mul (fold u v (remMat u v y))) = (1 + x * y) / 2 ∧
      unfoldNorm u v ((fold u v (remMat u v x)).mul (fold u v (remMat u v y))) =
        remMat u v ((x + y) / (1 + x * y)) := by
  have hinv : (1 + x * y) * (1 + x * y)⁻¹ = 1 := Rat.mul_inv_cancel _ hxy
  simp only [unfoldNorm, fold, dirMat, remMat, scaleM, trM, M2.mul, M2.mk.injEq]
  refine ⟨by grind, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Cylinder setpoint ratio `(1 + d) / (1 − d)` (`r = 1`, `d = 1 − h`). -/
def cylRatio (d : Rat) : Rat := (1 + d) / (1 - d)

/-- **Under meridian fold composition, the cylinder setpoint ratio multiplies.** -/
theorem ratio_mul (x y : Rat) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hxy : 1 + x * y ≠ 0) :
    1 - (x + y) / (1 + x * y) ≠ 0 ∧
      cylRatio ((x + y) / (1 + x * y)) = cylRatio x * cylRatio y := by
  have hx' : (1 - x) * (1 - x)⁻¹ = 1 := Rat.mul_inv_cancel _ hx
  have hy' : (1 - y) * (1 - y)⁻¹ = 1 := Rat.mul_inv_cancel _ hy
  have hxy' : (1 + x * y) * (1 + x * y)⁻¹ = 1 := Rat.mul_inv_cancel _ hxy
  have hden : (1 - x) * (1 - y) ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with e | e
    · exact hx e
    · exact hy e
  have h1 : 1 - (x + y) / (1 + x * y) = (1 - x) * (1 - y) / (1 + x * y) := by grind
  have hne : 1 - (x + y) / (1 + x * y) ≠ 0 := by rw [h1]; grind
  refine ⟨hne, ?_⟩
  simp only [cylRatio]
  grind

end ObeliskV6.Bridges.SetpointRatio
