import ObeliskV6.Bridges.FormBoundary
import ObeliskV6.Forms.LagrangianPorts

/-!
# Join: `TwoSetpointAdmissible` in sandwich terms, and why it is not a Lagrangian condition

Lean core only. Continues `Bridges.FormBoundary` (`Reads`, `remainderAt`, `StateOK`) and compares
`Obelisk.TwoSetpointAdmissible` (`Obelisk/Primitives.lean`) with `Forms.LagrangianPorts.Lagrangian`.

**Stated choice:** the linear chart `FormBoundary.Reads p x z` (`0 ≤ p.r` and `p.r² = x² + z²`,
forced up to positive scale by `ChartForced.chart_forced`).

**Proved: what `TwoSetpointAdmissible` is on the form.**
* `radialAdmissible_iff`: `InCone (radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1`, equivalently
  `0 ≤ (remainderAt p x z).t ∧ (remainderAt p x z).t ≤ 1 / 2`.
* `verticalAdmissible_iff`: under `Reads p x z`, `InCone (verticalSetpoint p) ↔ StateOK x z`
  (the base state form `ρ = remainder x z 0` at `h = 0` is positive semidefinite).
* `twoSetpointAdmissible_iff`: under `Reads p x z`,
  `TwoSetpointAdmissible p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ StateOK x z`.
* `vertical_setpoint_det_zero`: under `Reads p x z`, the vertical setpoint's own remainder form
  `remainderAt (verticalSetpoint p) x z` always has determinant `0` (degenerate boundary form).

**Proved: `TwoSetpointAdmissible` is not a Lagrangian condition on `D(p)`.**
`HasLagrangianLine Q` asks `Q.val` (`(t + z)u² + 2xuv + (t − z)v²`) to admit a nonzero line satisfying
`LagrangianPorts.Lagrangian`. Neither condition implies the other:
* `admissible_not_lagrangian`: `sampleInteriorPt = ⟨1/2, (), 1/4⟩` (read at `(1/2, 0)`) satisfies
  `TwoSetpointAdmissible`, yet `D(p)` is positive definite (`4 det D = 5/16 > 0`) and admits no
  Lagrangian line.
* `lagrangian_not_admissible`: `farPt = ⟨5/4, (), 1/4⟩` (read at `(5/4, 0)`) has `4 det D = −1`
  (`−det D = (1/2)²`) and admits a rational Lagrangian line, yet fails `TwoSetpointAdmissible`
  (`r = 5/4 > 1`, so `StateOK` fails).
-/

namespace ObeliskV6.Bridges.TwoSetpointForm

open Obelisk
open ObeliskV6.Forms
open ObeliskV6.Forms.BinaryForm
open ObeliskV6.Forms.BinaryForm.Form
open ObeliskV6.Bridges.FormBoundary

variable {Θ : Type}

/-- The radial setpoint lies in `C` iff the level `h` lies in `[0, 1]`. -/
theorem radialAdmissible_iff (p : Pt Rat Θ) :
    InCone (radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1 := by
  simp only [InCone, radialSetpoint]
  grind

/-- In trace terms, `InCone (radialSetpoint p)` is `0 ≤ t ≤ 1/2` on `D(p)`. -/
theorem radialAdmissible_trace_iff (p : Pt Rat Θ) (x z : Rat) :
    InCone (radialSetpoint p) ↔
      0 ≤ (remainderAt p x z).t ∧ (remainderAt p x z).t ≤ 1 / 2 := by
  have ht : (remainderAt p x z).t = (1 - p.h) / 2 := rfl
  rw [radialAdmissible_iff, ht]
  grind

/-- Under `Reads p x z`, the vertical setpoint lies in `C` iff `ρ` is a positive semidefinite state. -/
theorem verticalAdmissible_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    InCone (verticalSetpoint p) ↔ StateOK x z := by
  rw [stateOK_iff p x z hv]
  simp only [InCone, verticalSetpoint]
  have := hv.1
  grind

/-- **`TwoSetpointAdmissible` in sandwich terms:** level `h ∈ [0, 1]` and `StateOK x z` (`ρ ≥ 0`). -/
theorem twoSetpointAdmissible_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    TwoSetpointAdmissible p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ StateOK x z := by
  simp only [TwoSetpointAdmissible, radialAdmissible_iff, verticalAdmissible_iff p x z hv]
  grind

/-- Under `Reads p x z`, the vertical setpoint's remainder form has determinant `0`. -/
theorem vertical_setpoint_det_zero (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    (remainderAt (verticalSetpoint p) x z).det = 0 := by
  have hv' : Reads (verticalSetpoint p) x z := hv
  have hd := det_at (verticalSetpoint p) x z hv'
  have hrhs : (1 - (verticalSetpoint p).h) * (1 - (verticalSetpoint p).h) -
      (verticalSetpoint p).r * (verticalSetpoint p).r = 0 := by
    simp only [verticalSetpoint]; grind
  rw [hrhs] at hd
  grind

/-! ## Separation from Lagrangian existence on `D(p)` -/

/-- `Q` admits a nonzero rational line satisfying `LagrangianPorts.Lagrangian`. -/
def HasLagrangianLine (Q : BinaryForm.Form) : Prop :=
  ∃ u v : Rat, (u ≠ 0 ∨ v ≠ 0) ∧ LagrangianPorts.Lagrangian (Q.t + Q.z) Q.x (Q.t - Q.z) u v

/-- A form with `det Q > 0` admits no Lagrangian line over `ℚ`. -/
theorem not_hasLagrangianLine_of_det_pos (Q : BinaryForm.Form) (hdet : 0 < Q.det) :
    ¬ HasLagrangianLine Q := by
  have h2 : (2 : Rat) ≠ 0 := by decide
  have hnd : (Q.t + Q.z) * (Q.t - Q.z) - Q.x * Q.x ≠ 0 := by
    simp only [Form.det] at hdet; grind
  rw [HasLagrangianLine, LagrangianPorts.lagrangian_iff_square _ _ _ h2 hnd]
  rintro ⟨s, hs⟩
  have hnn : 0 ≤ s * s := sq_nn s
  have hdisc : Q.x * Q.x - (Q.t + Q.z) * (Q.t - Q.z) = -Q.det := by
    simp only [Form.det]; grind
  grind

/-- **Admissible, not Lagrangian:** `sampleInteriorPt = (1/2, 1/4)` is two-setpoint admissible,
yet its remainder form is positive definite (`4 det = 5/16`) and has no Lagrangian line. -/
theorem admissible_not_lagrangian :
    Reads sampleInteriorPt (1 / 2) 0 ∧
      TwoSetpointAdmissible sampleInteriorPt ∧
      ¬ HasLagrangianLine (remainderAt sampleInteriorPt (1 / 2) 0) := by
  have hreads : Reads sampleInteriorPt (1 / 2) 0 := by
    simp only [Reads, sampleInteriorPt]; grind
  refine ⟨hreads, ?_, ?_⟩
  · simp only [TwoSetpointAdmissible, InCone, radialSetpoint, verticalSetpoint, sampleInteriorPt]
    grind
  · apply not_hasLagrangianLine_of_det_pos
    have hd := det_at sampleInteriorPt (1 / 2) 0 hreads
    have hval : (1 - sampleInteriorPt.h) * (1 - sampleInteriorPt.h) -
        sampleInteriorPt.r * sampleInteriorPt.r = 5 / 16 := by
      simp only [sampleInteriorPt]; grind
    rw [hval] at hd
    grind

/-- An exterior point beyond the unit cylinder (`r = 5/4 > 1`, `h = 1/4`). -/
def farPt : Pt Rat Unit := ⟨5 / 4, (), 1 / 4⟩

/-- **Lagrangian, not admissible:** `farPt = (5/4, 1/4)` has `4 det D = −1` (`−det D = (1/2)²`) and
admits a rational Lagrangian line, yet fails `TwoSetpointAdmissible` (`r > 1`). -/
theorem lagrangian_not_admissible :
    Reads farPt (5 / 4) 0 ∧
      HasLagrangianLine (remainderAt farPt (5 / 4) 0) ∧
      ¬ TwoSetpointAdmissible farPt := by
  have hreads : Reads farPt (5 / 4) 0 := by
    simp only [Reads, farPt]; grind
  refine ⟨hreads, ?_, ?_⟩
  · have h2 : (2 : Rat) ≠ 0 := by decide +kernel
    let Q := remainderAt farPt (5 / 4) 0
    have hd : 4 * Q.det = -1 := by
      have h0 := det_at farPt (5 / 4) 0 hreads
      have hval : (1 - farPt.h) * (1 - farPt.h) - farPt.r * farPt.r = -1 := by
        simp only [farPt]; grind
      rw [hval] at h0
      exact h0
    have hnd : (Q.t + Q.z) * (Q.t - Q.z) - Q.x * Q.x ≠ 0 := by
      have : (Q.t + Q.z) * (Q.t - Q.z) - Q.x * Q.x = Q.det := by simp only [Form.det]; grind
      grind
    rw [HasLagrangianLine, LagrangianPorts.lagrangian_iff_square _ _ _ h2 hnd]
    refine ⟨1 / 2, ?_⟩
    have : Q.x * Q.x - (Q.t + Q.z) * (Q.t - Q.z) = -Q.det := by simp only [Form.det]; grind
    have hq : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := by grind
    grind
  · simp only [TwoSetpointAdmissible, InCone, radialSetpoint, verticalSetpoint, farPt]
    grind

end ObeliskV6.Bridges.TwoSetpointForm
