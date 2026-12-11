import Obelisk.SquareFoundation
import ObeliskV6.Bridges.NappeChoice
import ObeliskV6.Bridges.OneForm
import ObeliskV6.Bridges.SetpointRatio
import ObeliskV6.Forms.Incompleteness

/-!
# Join: Rung-0 squares on points equal the traceless form, setpoint ratio, and `ℤ/2` nappe factor

Lean core only. Connects the two-rung stratification of `Obelisk.SquareFoundation` directly to
`Forms.SquareClass`, `Forms.Incompleteness`, `Bridges.OneForm`, `Bridges.SetpointRatio`, and
`Bridges.NappeChoice`.

**Forced (no new choice):**
1. **Traceless meridian form (`meridianTraceless`, `meridianTraceless_port_iff`,
   `meridianTraceless_escape_iff`).** Every point `p : Pt F Θ` over any field `F` maps without
   division by `2` to `meridianTraceless p = ⟨0, y p − x p, y p + x p⟩ : SquareClass.T F`, whose
   invariant square `(meridianTraceless p).sq` is identically `disc p` and whose port polynomial
   `(meridianTraceless p).fixPoly w.u w.v` is identically `meridianForm p w`. Hence
   `(∃ u v, SquareClass.IsPort (meridianTraceless p) u v) ↔ HasMeridianPort p` holds in every
   characteristic, and for `2 ≠ 0` Lawvere's diagonal escape holds on `meridianTraceless p`
   precisely when `¬ HasMeridianPort p`.
2. **Unordered field instantiation on `ℚ(i)` (`gauss_axis_and_incomplete_pts`).** Over `GQ = ℚ(i)`
   (where `−1 = i²` rules out any order), `gaussAxisPt = (0, (), 0)` (`disc = −1`) acquires a
   meridian port, whereas `gaussIncompletePt = ((1 + i)/2, (), (1 + i)/2)` has `disc = i` (not a
   square in `ℚ(i)`), has no meridian port, and defeats every self-description of directions.
3. **Remainder determinant and setpoint ratio (`oneForm_isotropic_iff_meridianPort`,
   `disc_sameClass_setpointRatio`, `meridianPort_iff_setpointRatio_square`).** Over `ℚ`,
   `4 · OneForm.mdet r h = −disc ⟨r, θ, h⟩` and `4 · (SetpointRatio.op p x₀ z₀).sq = disc p` under
   `FormBoundary.Reads p x₀ z₀`. Off `Γ₀` (`r ≠ 1 − h`), `disc p` lies in the rational square class
   of `SetpointRatio.setpointRatio p = (r + (1 − h))/(r − (1 − h))`, so `HasMeridianPort p` holds
   precisely when `setpointRatio p` is a rational square.
4. **Explicit `ℤ/2` nappe bit and `G = Q₈ × ⟨nappe⟩` (`nappe_grading_matches_factor`).** Because
   `flipNappe` preserves `disc` and `HasMeridianPort` on `Pt α Θ`, Rung 0 carries the nappe as an
   explicit `Bool` bit on `GradedPt α Θ` toggled by `flipGraded`. On the sandwich side
   (`Bridges.NappeChoice`), that `ℤ/2` nappe bit is the homomorphism `aa : G → Fin 2` separating the
   nappe generator `tt` (`aa tt = 1`, pairing `ω` to `−3/2` on `C4`) from `Q₈`'s spin `−1`
   (`aa gMinus = 0`, pairing `ω` to `0`).
-/
namespace ObeliskV6.Bridges.SquareFoundationJoin

open Obelisk Obelisk.ExteriorField Obelisk.ThreeOrders Obelisk.SquareFoundation
open ObeliskV6.Forms ObeliskV6.Forms.Gauss
open ObeliskV6.Bridges
open Lean.Grind

/-! ## 1. Exact join to `Forms.SquareClass` and `Forms.Incompleteness` -/

section AnyField

variable {F Θ : Type} [Field F]

/-- Division-free traceless `2 × 2` element `[[0, y − x], [y + x, 0]]` attached to `p : Pt F Θ`. -/
def meridianTraceless (p : Pt F Θ) : SquareClass.T F :=
  ⟨0, y p - x p, y p + x p⟩

theorem squareClass_isSquare_iff (a : F) :
    SquareClass.IsSquare a ↔ SquareFoundation.IsSquare a := Iff.rfl

/-- `(meridianTraceless p).sq` is identically `disc p`, with no division by `2`. -/
theorem meridianTraceless_sq (p : Pt F Θ) :
    (meridianTraceless p).sq = disc p := by
  simp only [meridianTraceless, SquareClass.T.sq, disc]; grind

/-- `(meridianTraceless p).fixPoly w.u w.v` is identically `meridianForm p w`. -/
theorem meridianTraceless_fixPoly (p : Pt F Θ) (w : Port F) :
    (meridianTraceless p).fixPoly w.u w.v = meridianForm p w := by
  simp only [meridianTraceless, SquareClass.T.fixPoly, meridianForm]; grind

/-- **Characteristic-free port identification:** `SquareClass.IsPort` on `meridianTraceless p` is
identical to `HasMeridianPort p` over every field `F` (including characteristic `2`). -/
theorem meridianTraceless_port_iff (p : Pt F Θ) :
    (∃ u v : F, SquareClass.IsPort (meridianTraceless p) u v) ↔ HasMeridianPort p := by
  constructor
  · rintro ⟨u, v, hne, hfix⟩
    refine ⟨⟨u, v⟩, hne, ?_⟩
    rw [← meridianTraceless_fixPoly]; exact hfix
  · rintro ⟨w, hdir, hform⟩
    refine ⟨w.u, w.v, hdir, ?_⟩
    rw [meridianTraceless_fixPoly]; exact hform

/-- **Lawvere diagonal escape on points:** for `2 ≠ 0`, `meridianTraceless p` defeats every
self-description of directions precisely when `p` has no meridian port. -/
theorem meridianTraceless_escape_iff (h2 : (2 : F) ≠ 0) (p : Pt F Θ) :
    Diagonal.Escape SquareClass.SameDir (SquareClass.act (meridianTraceless p)) ↔
      ¬ HasMeridianPort p := by
  rw [SquareClass.escape_iff_not_square _ h2, meridianTraceless_sq,
    squareClass_isSquare_iff, ← hasMeridianPort_iff_isSquare]

end AnyField

/-! ## 2. Unordered field points over `GQ = ℚ(i)`: settled axis vs surviving diagonal obstruction -/

/-- Axis point `(0, (), 0)` over `ℚ(i)`, where `x = 1, y = 0` and `disc = −1 = i²`. -/
def gaussAxisPt : Pt GQ Unit := ⟨0, (), 0⟩

/-- Point `((1 + i)/2, (), (1 + i)/2)` over `ℚ(i)`, where `y = (1 + i)/2`, `x = (1 − i)/2`,
and `disc = y² − x² = i`. -/
def gaussIncompletePt : Pt GQ Unit := ⟨(1 + GQ.I) / 2, (), (1 + GQ.I) / 2⟩

/-- **Over `ℚ(i)`, the axis point `(0, (), 0)` (`disc = −1`) acquires a meridian port, while
`gaussIncompletePt` (`disc = i`) remains port-free and defeats every self-description.** -/
theorem gauss_axis_and_incomplete_pts :
    disc gaussAxisPt = -1 ∧
      HasMeridianPort gaussAxisPt ∧
      disc gaussIncompletePt = GQ.I ∧
      ¬ HasMeridianPort gaussIncompletePt ∧
      Diagonal.Escape SquareClass.SameDir
        (SquareClass.act (meridianTraceless gaussIncompletePt)) := by
  have h2 : (2 : GQ) ≠ 0 := Incompleteness.gauss_two_ne_zero
  have hd_axis : disc gaussAxisPt = -1 := by
    simp only [disc, gaussAxisPt, x, y, radialSetpoint, verticalSetpoint]; grind
  have hport_axis : HasMeridianPort gaussAxisPt := by
    rw [hasMeridianPort_iff_isSquare, hd_axis]
    exact ⟨GQ.I, Incompleteness.I_mul_I.symm⟩
  have hd_inc : disc gaussIncompletePt = GQ.I := by
    simp only [disc, gaussIncompletePt, x, y, radialSetpoint, verticalSetpoint]
    have := Incompleteness.I_mul_I
    grind
  have hnport_inc : ¬ HasMeridianPort gaussIncompletePt := by
    rw [hasMeridianPort_iff_isSquare, hd_inc]
    exact Incompleteness.i_not_square
  exact ⟨hd_axis, hport_axis, hd_inc, hnport_inc,
    (meridianTraceless_escape_iff h2 gaussIncompletePt).mpr hnport_inc⟩

/-! ## 3. Exact join to `Bridges.OneForm` and `Bridges.SetpointRatio` over `ℚ` -/

section RationalJoins

variable {Θ : Type}

/-- `OneForm.mdet r h` is `−(1/4) · disc ⟨r, θ, h⟩`. -/
theorem oneForm_mdet_eq_neg_quarter_disc (r h : Rat) (θ : Θ) :
    4 * OneForm.mdet r h = -disc (⟨r, θ, h⟩ : Pt Rat Θ) := by
  rw [OneForm.mdet_eq]
  simp only [disc, x, y, radialSetpoint, verticalSetpoint]; grind

/-- `OneForm.Isotropic` on the meridian remainder `((1 − h)/2, r/2, 0)` is equivalent to Rung 0's
`HasMeridianPort` on `⟨r, θ, h⟩`. -/
theorem oneForm_isotropic_iff_meridianPort (r h : Rat) (θ : Θ) :
    OneForm.Isotropic ((1 - h) / 2) (r / 2) 0 ↔
      HasMeridianPort (⟨r, θ, h⟩ : Pt Rat Θ) := by
  rw [OneForm.isotropic_iff (by decide), hasMeridianPort_iff_isSquare]
  have hrel := oneForm_mdet_eq_neg_quarter_disc r h θ
  simp only [OneForm.mdet] at hrel
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨2 * s, ?_⟩
    grind
  · rintro ⟨s, hs⟩
    refine ⟨s / 2, ?_⟩
    grind

/-- Under `FormBoundary.Reads p x₀ z₀`, `4 · (SetpointRatio.op p x₀ z₀).sq = disc p`. -/
theorem op_sq_eq_quarter_disc (p : Pt Rat Θ) (x₀ z₀ : Rat)
    (hv : FormBoundary.Reads p x₀ z₀) :
    4 * (SetpointRatio.op p x₀ z₀).sq = disc p := by
  rw [SetpointRatio.op_sq p x₀ z₀ hv]
  simp only [disc, x, y, radialSetpoint, verticalSetpoint]; grind

/-- Off `Γ₀` (`r ≠ 1 − h`), `disc p` lies in the nonzero rational square class of
`SetpointRatio.setpointRatio p = (r + (1 − h))/(r − (1 − h))`. -/
theorem disc_sameClass_setpointRatio (p : Pt Rat Θ) (hne : p.r - (1 - p.h) ≠ 0) :
    SetpointRatio.SameClass (disc p) (SetpointRatio.setpointRatio p) := by
  refine ⟨p.r - (1 - p.h), hne, ?_⟩
  simp only [disc, x, y, radialSetpoint, verticalSetpoint, SetpointRatio.setpointRatio]
  have hinv : (p.r - (1 - p.h)) * (p.r - (1 - p.h))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
  grind

/-- **Setpoint-ratio port criterion:** off `Γ₀`, `p` has a rational meridian port if and only if
its setpoint ratio `(r + (1 − h))/(r − (1 − h))` is a square in `ℚ`. -/
theorem meridianPort_iff_setpointRatio_square (p : Pt Rat Θ) (hne : p.r - (1 - p.h) ≠ 0) :
    HasMeridianPort p ↔ SquareFoundation.IsSquare (SetpointRatio.setpointRatio p) := by
  rw [hasMeridianPort_iff_isSquare]
  obtain ⟨s, hs0, hcls⟩ := disc_sameClass_setpointRatio p hne
  have hsinv : s * s⁻¹ = 1 := Rat.mul_inv_cancel s hs0
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t * s⁻¹, ?_⟩
    grind
  · rintro ⟨t, ht⟩
    refine ⟨t * s, ?_⟩
    grind

end RationalJoins

/-! ## 4. Exact join to `Bridges.NappeChoice`: explicit `ℤ/2` nappe bit vs `G = Q₈ × ⟨nappe⟩` -/

/-- `ℤ/2` action generated by `flipGraded` on `GradedPt α Θ`. -/
def gradedAction {α Θ : Type} [CommRing α] (e : Bool) (q : GradedPt α Θ) : GradedPt α Θ :=
  if e then flipGraded q else q

/-- **Rung-0 nappe grading matches the independent `⟨nappe⟩` factor of `G = Q₈ × ℤ/2`:**
1. On bare points `Pt α Θ`, `flipNappe` preserves `disc` and `HasMeridianPort` (nappe invisibility
   to squares alone).
2. On `GradedPt α Θ`, `gradedAction` is a free `ℤ/2` involution toggling the explicit nappe bit.
3. In `G = Q₈ × ℤ/2` (`Bridges.NappeChoice`), the nappe generator `QuaternionFourClass.tt` carries
   nappe bit `aa tt = 1` and pairs `ω` to `−3/2` on `C4`, whereas `Q₈`'s spin `−1` (`gMinus`) has
   `aa gMinus = 0` and pairs `ω` to `0`. -/
theorem nappe_grading_matches_factor {α Θ : Type} [CommRing α] (p : Pt α Θ) (b : Bool) :
    disc (flipNappe p) = disc p ∧
      (HasMeridianPort (flipNappe p) ↔ HasMeridianPort p) ∧
      gradedAction true (gradedAction true (p, b)) = (p, b) ∧
      (gradedAction true (p, b)).2 = !b ∧
      gradedAction true (p, b) ≠ (p, b) ∧
      QuaternionFourClass.aa QuaternionFourClass.tt = 1 ∧
      QuaternionFourClass.aa NappeChoice.gMinus = 0 ∧
      QuaternionFourClass.pair4 (QuaternionFourClass.half4 QuaternionFourClass.om)
        QuaternionFourClass.C4 = -3 / 2 ∧
      QuaternionFourClass.pair4 (QuaternionFourClass.half4 QuaternionFourClass.om)
        (NappeChoice.crossAt NappeChoice.gMinus QuaternionClass.cyc) = 0 := by
  have hinv := nappe_invisible_rung0 p
  have hflip2 : flipNappe (flipNappe p) = p := (flipNappe_arms p).2.2
  refine ⟨hinv.1, hinv.2.2.1, ?_, rfl, hinv.2.2.2 b, by decide, NappeChoice.aa_gMinus,
    NappeChoice.theories_differ.1, NappeChoice.theories_differ.2⟩
  simp [gradedAction, flipGraded, hflip2]

end ObeliskV6.Bridges.SquareFoundationJoin
