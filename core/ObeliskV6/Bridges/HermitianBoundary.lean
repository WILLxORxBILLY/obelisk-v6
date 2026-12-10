import ObeliskV6.Forms.Hermitian
import ObeliskV6.Bridges.FormBoundary

/-!
# Join: the invariants read by Hermitian forms, a cone over a sphere

Lean core only, over `ℚ` and `ℚ(i)`. The 3 + 1 version of `Bridges.FormBoundary`.

**Stated choice** (as in `FormBoundary`, one coordinate more): a point `p = (r, θ, h)` is read
with `(x, y, z)`, `r ≥ 0`, `r² = x² + y² + z²` (`Reads3`); its form is the remainder
`D = ρ − hω`, `ρ = ½(I + xX + yY + zZ)`, `ω = ½I` (`remainderH`). The meridian label `θ` now
stands for a point of a sphere of directions, not of a circle.

**Proved.**
* `four_det`: `4 det D = (1 − h)² − x² − y² − z²`; `four_det_eq_detAt`: it is
  `MatrixChart.detAt p = (1 − h)² − r²`. So the locked invariants, with `r² = x² + y² + z²`, are
  the cone over a sphere: `interior_iff`, `boundary_iff`, `exterior_iff` (the sign of `det D`,
  through `MatrixChart`), `inCone_iff` (positive semidefinite `D`, through
  `Hermitian.psd_iff`), `pointA_iff` (the zero form), `isCell_iff` (an exterior site whose state
  `ρ` is positive semidefinite: `r ≤ 1`, the Bloch ball).
* The three fields as conditions on the Hermitian form itself (positive definite, rank one,
  indefinite) are `Bridges.HermitianStrata`; `interior_iff`, `boundary_iff` and `exterior_iff` here
  are about the sign of the number `(1 − h)² − r²`.
* `slice`: at `y = 0` the remainder is `BinaryForm.remainder x z h`, read in `ℚ(i)`: every
  statement of `FormBoundary` is the `y = 0` case.

**Which statements of `FormBoundary` survive.** Unchanged with `r² = x² + y² + z²`: the point
`A`, `Γ₀`, the two fields, `C`, the cells, `h_max = 1 − r` (the vertical setpoint), the radial
setpoint (the boundary at the cell's level, now along the cell's ray in the sphere), and the
rescaling ray `φ(d) = d`. Changed: the contacts. A contact of an exterior point `v` at level
`t` solves `|p|² = t²` and `p·v = t²`, the intersection of a sphere with a plane: in the real
slice two points, here a circle of contacts, around the cell's ray (`contact_tangent`: each is
tangent, `(v − p)·p = 0`). The two contacts of the real derivation are the two points of that
circle in the slice `y = 0`.
-/
namespace ObeliskV6.Bridges.HermitianBoundary

open Obelisk
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Forms.Gauss

variable {Θ : Type}

def Reads3 (p : Pt Rat Θ) (x y z : Rat) : Prop := 0 ≤ p.r ∧ p.r * p.r = x * x + y * y + z * z

/-- `ρ − hω` for `ρ = ½(I + xX + yY + zZ)`. -/
def remainderH (x y z h : Rat) : MC := herm ((1 - h) / 2) (x / 2) (y / 2) (z / 2)

theorem four_det (x y z h : Rat) :
    detM (remainderH x y z h) = rq (((1 - h) * (1 - h) - x * x - y * y - z * z) / 4) := by
  rw [remainderH, det_herm]; simp only [rq, GQ.mk.injEq]; constructor <;> grind

theorem four_det_eq_detAt (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    ((1 - p.h) * (1 - p.h) - x * x - y * y - z * z) = Obelisk.Readings.MatrixChart.detAt p := by
  simp only [Obelisk.Readings.MatrixChart.detAt]; have := hv.2; grind

theorem interior_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) (hh : p.h ≤ 1) :
    0 < (1 - p.h) * (1 - p.h) - x * x - y * y - z * z ↔ p.r < 1 - p.h := by
  rw [four_det_eq_detAt p x y z hv]
  exact Obelisk.Readings.MatrixChart.det_interior p hv.1 hh

theorem boundary_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) (hh : p.h ≤ 1) :
    (1 - p.h) * (1 - p.h) - x * x - y * y - z * z = 0 ↔ p.r = 1 - p.h := by
  rw [four_det_eq_detAt p x y z hv]
  exact Obelisk.Readings.MatrixChart.det_boundary p hv.1 hh

theorem exterior_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) (hh : p.h ≤ 1) :
    (1 - p.h) * (1 - p.h) - x * x - y * y - z * z < 0 ↔ 1 - p.h < p.r := by
  rw [four_det_eq_detAt p x y z hv]
  exact Obelisk.Readings.MatrixChart.det_exterior p hv.1 hh

/-- The remainder is positive semidefinite exactly when `h ≤ 1 − r`. -/
theorem psd_iff_hmax (x y z h r : Rat) (hr : 0 ≤ r) (hrr : r * r = x * x + y * y + z * z) :
    PSD ((1 - h) / 2) (x / 2) (y / 2) (z / 2) ↔ h ≤ 1 - r := by
  rw [psd_iff]
  have hb := ObeliskV6.Bridges.FormBoundary.lt_iff_sq
  constructor
  · rintro ⟨ht, hd⟩
    refine Classical.byContradiction fun hn => ?_
    have := (hb (1 - h) r (by grind) hr).mp (by grind)
    grind
  · intro hh
    refine ⟨by grind, ?_⟩
    have k1 := Rat.mul_nonneg (show 0 ≤ (1 - h) - r by grind) (show 0 ≤ 1 - h by grind)
    have k2 := Rat.mul_nonneg (show 0 ≤ (1 - h) - r by grind) hr
    grind

theorem inCone_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ PSD ((1 - p.h) / 2) (x / 2) (y / 2) (z / 2) := by
  rw [psd_iff_hmax x y z p.h p.r hv.1 hv.2]
  simp only [InCone]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by grind⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, hv.1, by grind⟩

theorem pointA_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    (p.r = 0 ∧ p.h = 1) ↔ (1 - p.h = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
  obtain ⟨hr, hrr⟩ := hv
  have := ObeliskV6.Forms.BinaryForm.sq_nn x; have := ObeliskV6.Forms.BinaryForm.sq_nn y
  have := ObeliskV6.Forms.BinaryForm.sq_nn z
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0] at hrr
    have hx := ObeliskV6.Bridges.FormBoundary.sq_zero x (by grind)
    have hy := ObeliskV6.Bridges.FormBoundary.sq_zero y (by grind)
    have hz := ObeliskV6.Bridges.FormBoundary.sq_zero z (by grind)
    exact ⟨by grind, hx, hy, hz⟩
  · rintro ⟨h1, rfl, rfl, rfl⟩
    exact ⟨ObeliskV6.Bridges.FormBoundary.sq_zero _ (by grind), by grind⟩

/-- **Cells: an exterior site whose state is in the Bloch ball.** -/
theorem isCell_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    IsCell p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (1 - p.h) * (1 - p.h) - x * x - y * y - z * z ≤ 0 ∧
      PSD (1 / 2) (x / 2) (y / 2) (z / 2) := by
  have st : PSD (1 / 2) (x / 2) (y / 2) (z / 2) ↔ p.r ≤ 1 := by
    have := psd_iff_hmax x y z 0 p.r hv.1 hv.2
    rw [show (1 - (0 : Rat)) / 2 = 1 / 2 by grind] at this
    rw [this]; grind
  rw [st]
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint]
  have hr := hv.1
  constructor
  · rintro ⟨⟨a, b, c⟩, _, ⟨_, _, _, d⟩⟩
    refine ⟨a, b, ?_, by grind⟩
    refine Classical.byContradiction fun hn => ?_
    have := (interior_iff p x y z hv (by grind)).mp (by grind)
    grind
  · rintro ⟨a, b, c, d⟩
    have e : 1 - p.h ≤ p.r := by
      refine Classical.byContradiction fun hn => ?_
      have := (interior_iff p x y z hv (by grind)).mpr (by grind)
      grind
    exact ⟨⟨a, b, e⟩, ⟨a, by grind, by grind, by grind⟩, ⟨by grind, by grind, hr, by grind⟩⟩

/-- **The real slice is `FormBoundary`.** -/
theorem slice (x z h : Rat) :
    remainderH x 0 z h = herm ((1 - h) / 2) (x / 2) 0 (z / 2) ∧
      (ObeliskV6.Forms.BinaryForm.remainder x z h) = ⟨(1 - h) / 2, x / 2, z / 2⟩ := by
  refine ⟨by simp only [remainderH]; grind, rfl⟩

/-- Every contact is tangent: `|p|² = t²` and `p·v = t²` give `(v − p)·p = 0`. -/
theorem contact_tangent (x y z px py pz t : Rat)
    (h1 : px * px + py * py + pz * pz = t * t) (h2 : x * px + y * py + z * pz = t * t) :
    (x - px) * px + (y - py) * py + (z - pz) * pz = 0 := by grind

end ObeliskV6.Bridges.HermitianBoundary
