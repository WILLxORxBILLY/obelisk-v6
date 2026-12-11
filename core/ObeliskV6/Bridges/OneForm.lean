import ObeliskV6.Forms.SquareOrder
import Obelisk.Primitives
import ObeliskV6.Forms.GodelBridge
import ObeliskV6.Forms.DiagonalDepth

/-!
# Bridges — Obelisk from one form: what the form gives, and the three data it does not

Lean core only. Built alongside `Obelisk/Primitives.lean` (which is not edited).

**The input.** One symmetric form `M = [[t + x, z], [z, t − x]]` over a field `F` with `2 ≠ 0`
(equivalently `t·I + P` with `P` traceless: the trace part is canonical, so the reference form `ω`
is not a separate input). On a meridian the locked remainder is `t = (1 − h)/2`, `x = r/2`, `z = 0`
(`BinaryForm.remainder`).

**What the form gives, over any field.**
* `det M = t² − x² − z²`, and **`isotropic_iff`: `M` has a nonzero isotropic direction exactly when
  `−det M = x² + z² − t²` is a square** (it is the port problem of the traceless element
  `[[−z, x − t], [t + x, z]]`, `SquareClass.port_iff_square`). So the three strata are the square
  class of `−det`: anisotropic (no port), degenerate (`det = 0`, the cone), isotropic with two ports.
* `apex_zero`: the point `A` (`r = 0`, `h = 1`) is the zero form.

**Order is an output where squares decide it.** `euclid_interior_iff`: under the three square rules
of `SquareOrder` (a Euclidean field: `ℝ`, the real algebraic or constructible numbers), "no isotropic
direction" is exactly `0 < det` in the order the squares define, and "isotropic" is `det ≤ 0`.

**The locked primitives are the sign of `det`** (`rat_interior_iff`, `rat_interface_iff`,
`rat_exterior_iff`, over `ℚ`): `InInterior`, `OnLateralInterface`, `IsExteriorSite` are
`0 ≤ h < 1`, `0 ≤ r` together with `det > 0`, `det = 0`, `det ≤ 0` for the meridian remainder. The
setpoints are form operations: the radial setpoint moves to the cone keeping `t` (`x := t`), the
vertical one keeps `x` (`t := x`) (`radial_form`, `vertical_form`), and **`rat_isCell_iff`: a cell
is an exterior site whose two components `t` and `x` both lie in `[0, ½]`.**

**The three data the form does not give.**
1. *The nappe* (`h < 1`, i.e. `t > 0`): `nappe_invisible`: `M` and `−M` have the same determinant
   and the same isotropic directions, but opposite `t`. One orientation bit.
2. *The unit* (`h ≥ 0`, i.e. `t ≤ ½`, and the `½` of the cell rule): `scale_invisible`: `k M` has the
   same isotropic directions for every `k ≠ 0`. The base of the cone is a choice of scale.
3. *Over `ℚ`, the order itself*: `rat_sample_cell`: the README cell `(r, h) = (3/4, 1/2)` is a cell
   (exterior, `det < 0`), yet its remainder has no rational isotropic direction (`−det = 5/64` is not
   a square). Over `ℚ` the sign of `det` is not the square class; the order is a datum
   (`SquareOrder.rat_disagree`). Over a Euclidean field it is the squares.

So: over a Euclidean field, the locked invariants are one form, one orientation bit and one unit,
with order derived; over `ℚ`, order is a further datum.
-/
namespace ObeliskV6.Bridges.OneForm

open Lean.Grind
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.SquareOrder

section General
variable {F : Type} [Field F]

/-- `M = [[t + x, z], [z, t − x]]` evaluated at `(u, v)`. -/
def val (t x z u v : F) : F := (t + x) * (u * u) + 2 * z * (u * v) + (t - x) * (v * v)

def det (t x z : F) : F := t * t - x * x - z * z

def Isotropic (t x z : F) : Prop := ∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ val t x z u v = 0

/-- The traceless element whose port problem is the isotropy of `M`. -/
def assoc (t x z : F) : T F := ⟨-z, x - t, t + x⟩

theorem assoc_fix (t x z u v : F) : (assoc t x z).fixPoly u v = val t x z u v := by
  simp only [assoc, T.fixPoly, val]; grind

theorem assoc_sq (t x z : F) : (assoc t x z).sq = -det t x z := by
  simp only [assoc, T.sq, det]; grind

/-- **`M` is isotropic exactly when `−det M` is a square.** -/
theorem isotropic_iff (h2 : (2 : F) ≠ 0) (t x z : F) :
    Isotropic t x z ↔ IsSquare (-det t x z) := by
  rw [← assoc_sq, ← port_iff_square _ h2]
  simp only [Isotropic, IsPort, assoc_fix]

/-- **The nappe is invisible to the form**: `−M` has the same determinant and isotropic directions. -/
theorem nappe_invisible (t x z : F) :
    det (-t) (-x) (-z) = det t x z ∧ (Isotropic (-t) (-x) (-z) ↔ Isotropic t x z) := by
  refine ⟨by simp only [det]; grind, ?_⟩
  simp only [Isotropic, val]
  constructor <;> rintro ⟨u, v, h, e⟩ <;> exact ⟨u, v, h, by grind⟩

/-- **The unit is invisible to the form**: `k M` has the same isotropic directions, `k ≠ 0`. -/
theorem scale_invisible (k t x z : F) (hk : k ≠ 0) :
    Isotropic (k * t) (k * x) (k * z) ↔ Isotropic t x z := by
  simp only [Isotropic]
  constructor
  · rintro ⟨u, v, h, e⟩
    refine ⟨u, v, h, ?_⟩
    have : k * val t x z u v = 0 := by simp only [val] at e ⊢; grind
    rcases mul_eq_zero' this with z' | z'
    · exact absurd z' hk
    · exact z'
  · rintro ⟨u, v, h, e⟩
    refine ⟨u, v, h, ?_⟩
    have : k * val t x z u v = 0 := by rw [e]; grind
    simp only [val] at this ⊢; grind

end General

/-! ## Euclidean fields: order is the squares -/

section Euclid
variable {F : Type} [Field F] (R : SquareRules F)
include R

/-- **Anisotropic exactly when `0 < det` in the order of the squares.** -/
theorem euclid_interior_iff (t x z : F) : (¬ Isotropic t x z) ↔ Lt 0 (det t x z) := by
  rw [isotropic_iff (two_ne_zero R)]
  have e : det t x z - 0 = det t x z := by grind
  simp only [Lt, Le, e]
  constructor
  · intro h
    have hs : IsSquare (det t x z) := by
      rcases R.total (det t x z) with hs | hs
      · exact hs
      · exact absurd hs h
    refine ⟨hs, fun e0 => h ?_⟩
    rw [← e0]; exact ⟨0, by grind⟩
  · rintro ⟨h1, h2⟩ h3
    exact h2 (square_antisymm R _ h1 h3).symm

end Euclid

/-! ## The locked primitives over `ℚ` are the sign of `det` -/

/-- The meridian remainder of `(r, h)`: `t = (1 − h)/2`, `x = r/2`, `z = 0`. -/
def mdet (r h : Rat) : Rat := det ((1 - h) / 2) (r / 2) 0

theorem mdet_eq (r h : Rat) : 4 * mdet r h = (1 - h) * (1 - h) - r * r := by
  simp only [mdet, det]; grind

theorem sq_lt_iff (r s : Rat) (hr : 0 ≤ r) (hs : 0 < s) : r < s ↔ r * r < s * s := by
  constructor
  · intro h
    have h1 : 0 < s - r := by grind
    have h2 : 0 < s + r := by grind
    have := Rat.mul_pos h1 h2
    grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have h1 : 0 ≤ r - s := by grind
    have h2 : 0 ≤ r + s := by grind
    have := Rat.mul_nonneg h1 h2
    grind

theorem sq_eq_iff (r s : Rat) (hr : 0 ≤ r) (hs : 0 < s) : r = s ↔ r * r = s * s := by
  constructor
  · intro h; rw [h]
  · intro h
    have : (r - s) * (r + s) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · grind
    · grind

variable {Θ : Type}

/-- **`InInterior` is `det > 0`.** -/
theorem rat_interior_iff (r h : Rat) (θ : Θ) :
    Obelisk.InInterior (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ) ↔ 0 ≤ h ∧ h < 1 ∧ 0 ≤ r ∧ 0 < mdet r h := by
  simp only [Obelisk.InInterior]
  constructor
  · rintro ⟨a, b, c, d⟩
    have := (sq_lt_iff r (1 - h) c (by grind)).mp d
    have e := mdet_eq r h
    exact ⟨a, b, c, by grind⟩
  · rintro ⟨a, b, c, d⟩
    have e := mdet_eq r h
    exact ⟨a, b, c, (sq_lt_iff r (1 - h) c (by grind)).mpr (by grind)⟩

/-- **`OnLateralInterface` is `det = 0`.** -/
theorem rat_interface_iff (r h : Rat) (θ : Θ) (hr : 0 ≤ r) :
    Obelisk.OnLateralInterface (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ) ↔ 0 ≤ h ∧ h < 1 ∧ mdet r h = 0 := by
  simp only [Obelisk.OnLateralInterface]
  constructor
  · rintro ⟨a, b, c⟩
    have := (sq_eq_iff r (1 - h) hr (by grind)).mp c
    have e := mdet_eq r h
    exact ⟨a, b, by grind⟩
  · rintro ⟨a, b, c⟩
    have e := mdet_eq r h
    exact ⟨a, b, (sq_eq_iff r (1 - h) hr (by grind)).mpr (by grind)⟩

/-- **`IsExteriorSite` is `det ≤ 0`** (for `r ≥ 0`). -/
theorem rat_exterior_iff (r h : Rat) (θ : Θ) (hr : 0 ≤ r) :
    Obelisk.IsExteriorSite (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ) ↔ 0 ≤ h ∧ h < 1 ∧ mdet r h ≤ 0 := by
  simp only [Obelisk.IsExteriorSite]
  have e := mdet_eq r h
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, ?_⟩
    have : ¬ (r < 1 - h) := by grind
    have : ¬ (r * r < (1 - h) * (1 - h)) := fun k => this ((sq_lt_iff r (1 - h) hr (by grind)).mpr k)
    grind
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, ?_⟩
    have : ¬ (r * r < (1 - h) * (1 - h)) := by grind
    have : ¬ (r < 1 - h) := fun k => this ((sq_lt_iff r (1 - h) hr (by grind)).mp k)
    grind

/-- The radial setpoint keeps `t` and moves to the cone: its `x` becomes `t`. -/
theorem radial_form (r h : Rat) (θ : Θ) :
    (Obelisk.radialSetpoint (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ)).r / 2 = (1 - h) / 2 ∧
      (Obelisk.radialSetpoint (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ)).h = h := by
  constructor <;> simp [Obelisk.radialSetpoint]

/-- The vertical setpoint keeps `x` and moves to the cone: its `t` becomes `x`. -/
theorem vertical_form (r h : Rat) (θ : Θ) :
    (1 - (Obelisk.verticalSetpoint (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ)).h) / 2 = r / 2 ∧
      (Obelisk.verticalSetpoint (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ)).r = r := by
  constructor
  · simp only [Obelisk.verticalSetpoint]; grind
  · simp [Obelisk.verticalSetpoint]

/-- **A cell is an exterior site whose two components `t = (1 − h)/2` and `x = r/2` lie in
`[0, ½]`.** -/
theorem rat_isCell_iff (r h : Rat) (θ : Θ) :
    Obelisk.IsCell (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ) ↔
      Obelisk.IsExteriorSite (⟨r, θ, h⟩ : Obelisk.Pt Rat Θ) ∧
        (0 ≤ (1 - h) / 2 ∧ (1 - h) / 2 ≤ 1 / 2) ∧ (0 ≤ r / 2 ∧ r / 2 ≤ 1 / 2) := by
  simp only [Obelisk.IsCell, Obelisk.TwoSetpointAdmissible, Obelisk.InCone, Obelisk.radialSetpoint,
    Obelisk.verticalSetpoint, Obelisk.IsExteriorSite]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨d, e, f, g⟩, ⟨i, j, k, l⟩⟩
    exact ⟨⟨a, b, c⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  · rintro ⟨⟨a, b, c⟩, ⟨d, e⟩, ⟨f, g⟩⟩
    exact ⟨⟨a, b, c⟩, ⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

/-- **The point `A` is the zero form.** -/
theorem apex_zero : ((1 - (1 : Rat)) / 2 = 0) ∧ ((0 : Rat) / 2 = 0) := by
  constructor <;> grind

/-- **Over `ℚ` the order is a datum**: the README cell `(3/4, 1/2)` is a cell with `det < 0`, yet its
remainder has no rational isotropic direction. -/
theorem rat_sample_cell :
    Obelisk.IsCell (⟨3 / 4, (), 1 / 2⟩ : Obelisk.Pt Rat Unit) ∧ mdet (3 / 4) (1 / 2) < 0 ∧
      ¬ Isotropic ((1 - 1 / 2) / 2 : Rat) ((3 / 4) / 2) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Obelisk.IsCell, Obelisk.IsExteriorSite, Obelisk.TwoSetpointAdmissible, Obelisk.InCone,
      Obelisk.radialSetpoint, Obelisk.verticalSetpoint]
    grind
  · simp only [mdet, det]; grind
  · rw [isotropic_iff (by decide)]
    have : -det ((1 - 1 / 2) / 2 : Rat) ((3 / 4) / 2) 0 = 5 / 64 := by simp only [det]; grind
    rw [this]
    rintro ⟨q, hq⟩
    -- `q² = 5/64` would make `(8q)² = 5`
    have : (8 * q) * (8 * q) = 5 := by grind
    exact ObeliskV6.Forms.GodelBridge.rat_not_square_of_int (m := 5)
      ObeliskV6.Forms.DiagonalDepth.no_sqrt5_int ⟨8 * q, by rw [this]; rfl⟩

end ObeliskV6.Bridges.OneForm
