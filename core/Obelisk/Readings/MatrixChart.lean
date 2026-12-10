import Obelisk.Readings.PermanentCone

/-!
# Reading: the matrix chart, where the closed region `C` is `det M ≥ 0` and the swap negates `det M`

Lean core only. **This file adds two things the invariants do not give:** a symmetric 2 × 2
matrix `M = [[t + x, y], [y, t − x]]`, and, as in `Obelisk/Readings/PermanentCone.lean`, a length
`r` for a pair `(x, y)` through `x² + y² = r²`. The chart is the one of the 5 Dec v5 frame.

**The dictionary.** A point `(r, θ, h)` of a meridian is read as `t = 1 − h` with `x² + y² = r²`.
`t` is the axis direction; `(x, y)` is the off-axis part. The trace of `M` is `2t`.

**Proved, in any commutative ring:**
1. `det_chart`: `det M = t² − x² − y²`. `det M` is the even pairing `(t + x)(t − x)` minus the
   odd pairing `y · y`.
2. `perm_chart`: `perm M = t² − x² + y²`. On this chart the permanent is not the law of the boundary; on the
   table `J + t` of `PermanentCone` it is. Both charts carry the same quadratic form, in two places.
3. `det_eq_detAt`: with the dictionary, `det M` is the field `detAt = (1 − h)² − r²` on points.
4. `permAt_eq_detAt`: `permAt = 2 + 2 · detAt`. So `detAt` is `(permAt − 2)/2`, written without
   division.
5. `detAt_swap`: `detAt (Φ P) = − detAt P`. The swap `Φ` of `Obelisk/Geometry.lean` exchanges the
   two signs of `det M`. `detAt_odd` states it as an odd field in the sense of `Obelisk.SwapFields`.

**Read on the half-space** (`r ≥ 0`, `h ≤ 1`), any ordered ring:
6. `det_interior`, `det_boundary`, `det_exterior`: `det M > 0` exactly in the interior
   `r < 1 − h`, `det M = 0` exactly on the boundary `r = 1 − h`, `det M < 0` exactly outside.
7. `chart_zero_iff`: `M = 0` exactly when `t = x = y = 0`; with the dictionary that is the point
   `A` (`h = 1`, `r = 0`).

*Scope.* This settles, for two levels, the question left open by the geometry formalization
session: whether the swap exchanges the two field domains read as the sign of the pairing. At two
levels it does (item 5). For three or more levels the swap does not act on the preparations
directly (it sends cells out of the cell field), and nothing here reaches that case.

*Reading (not proved):* the closed region `C` is the positive semidefinite cone of `M` (`det M ≥ 0`,
`trace M ≥ 0`), the boundary is rank 1, `A` is `M = 0`, and a point outside has one negative
eigenvalue. No slope is fixed by the chart: `Obelisk.ScaleGauge` shows every slope is the same
boundary in another unit.
-/
namespace Obelisk.Readings.MatrixChart

open Obelisk Lean.Grind
open Obelisk.Readings.PermanentCone (perm2 permAt)

section Chart
variable {α : Type} [CommRing α]

/-- Determinant of a 2 × 2 matrix `[[a, b], [c, d]]`. -/
def det2 (a b c d : α) : α := a * d - b * c

/-- The chart `M = [[t + x, y], [y, t − x]]`, as `(a, b, c, d)`. -/
def chart (t x y : α) : α × α × α × α := (t + x, y, y, t - x)

/-- **`det M = t² − x² − y²`.** -/
theorem det_chart (t x y : α) :
    det2 (chart t x y).1 (chart t x y).2.1 (chart t x y).2.2.1 (chart t x y).2.2.2 =
      t ^ 2 - x ^ 2 - y ^ 2 := by
  simp only [det2, chart]; grind

/-- **`perm M = t² − x² + y²`**: on this chart the permanent is not the law of the boundary. -/
theorem perm_chart (t x y : α) :
    perm2 (chart t x y).1 (chart t x y).2.1 (chart t x y).2.2.1 (chart t x y).2.2.2 =
      t ^ 2 - x ^ 2 + y ^ 2 := by
  simp only [perm2, chart]; grind

/-- The trace of `M` is `2t`. -/
theorem trace_chart (t x y : α) : (chart t x y).1 + (chart t x y).2.2.2 = 2 * t := by
  simp only [chart]; grind

end Chart

section Point
variable {α Θ : Type} [CommRing α]

/-- `det M` as a field on points: `t = 1 − h`, `x² + y² = r²`. -/
def detAt (pt : Pt α Θ) : α := (1 - pt.h) ^ 2 - pt.r ^ 2

/-- The dictionary: with `t = 1 − h` and `x² + y² = r²`, `det M` is `detAt`. -/
theorem det_eq_detAt (pt : Pt α Θ) (x y : α) (hr : x ^ 2 + y ^ 2 = pt.r ^ 2) :
    det2 (chart (1 - pt.h) x y).1 (chart (1 - pt.h) x y).2.1 (chart (1 - pt.h) x y).2.2.1
      (chart (1 - pt.h) x y).2.2.2 = detAt pt := by
  rw [det_chart]; simp only [detAt]; grind

/-- **`permAt = 2 + 2 · detAt`**: the permanent of `J + t` and the determinant of `M` are the same
field up to the constant 2 and the factor 2. -/
theorem permAt_eq_detAt (pt : Pt α Θ) : permAt pt = 2 + 2 * detAt pt := by
  simp only [permAt, detAt]

/-- **The swap negates `det M`.** -/
theorem detAt_swap (pt : Pt α Θ) : detAt (swap pt) = -detAt pt := by
  simp only [detAt, swap]; grind

/-- `detAt` as an odd field in the sense of `Obelisk.SwapFields`. -/
theorem detAt_odd : SwapFields.Odd (fun pt : Pt α Θ => detAt pt) := by
  intro pt; exact detAt_swap pt

end Point

section Order
variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **Interior: `det M > 0` exactly where `r < 1 − h`.** -/
theorem det_interior (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    0 < detAt pt ↔ pt.r < 1 - pt.h := by
  rw [← PermanentCone.perm_interior pt hr hh, permAt_eq_detAt]
  constructor
  · intro h; grind
  · intro h; grind

/-- **Exterior: `det M < 0` exactly where `r > 1 − h`.** -/
theorem det_exterior (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    detAt pt < 0 ↔ 1 - pt.h < pt.r := by
  rw [← PermanentCone.perm_exterior pt hr hh, permAt_eq_detAt]
  constructor
  · intro h; grind
  · intro h; grind

/-- **Boundary: `det M = 0` exactly where `r = 1 − h`.** -/
theorem det_boundary (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    detAt pt = 0 ↔ pt.r = 1 - pt.h := by
  rw [← PermanentCone.perm_boundary pt hr hh, permAt_eq_detAt]
  constructor
  · intro h; grind
  · intro h; grind

/-- **`M = 0` exactly when `t = x = y = 0`.** -/
theorem chart_zero_iff (t x y : α) : chart t x y = (0, 0, 0, 0) ↔ t = 0 ∧ x = 0 ∧ y = 0 := by
  simp only [chart, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2, _, h4⟩; grind
  · intro ⟨h1, h2, h3⟩; grind

end Order

end Obelisk.Readings.MatrixChart
