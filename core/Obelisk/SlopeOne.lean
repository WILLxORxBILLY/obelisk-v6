import Obelisk.SlopeFamily

/-!
# Slope 1 is a choice of unit, not a property of the geometry

Lean core only. Uses plus, minus, times and order; no distance or angle.

Setup from `Obelisk/SlopeFamily.lean`: a boundary of slope `m > 0` from the same point `A`,
`r = m * (1 - h)`, and `k` with `m * k = 1`. `swap` is `Φ(r, h) = (1 - h, 1 - r)` of
`Obelisk/Geometry.lean`, which treats radius and depth in the same units.

No angle is imposed (`Obelisk.ScaleGauge`, `Obelisk.BaseNorm`). The five statements below compare a
horizontal amount with a vertical one in one shared unit. Each holds exactly when radius and depth
are measured in the boundary's own unit, `m = 1`. They are statements about the unit, not about the
boundary: in its own unit the boundary of every slope satisfies all five (`ScaleGauge.unitChange_cell`,
`unitChange_slopeSwap`), and in its own norm its arms are equal at every slope
(`BaseNorm.arms_equal_baseNorm`). For every ordered ring and every `m > 0`:

1. `swap_exchanges_setpoints_iff`: `Φ` exchanges the two setpoints of every point ⇔ `m = 1`.
2. `swap_fixes_surface_iff`: `Φ` fixes every point of the boundary ⇔ `m = 1`.
3. `swap_exchanges_domains_iff`: `Φ` exchanges the strict exterior and strict interior ⇔ `m = 1`.
4. `equal_arms_iff` (SlopeFamily): the two arms of every cell are equal ⇔ `m = 1`.
5. `slope_one_cells`: at `m = 1` the cells are those of the locked file.

What holds at every slope, in any unit (`slopeSwap_exchanges`, SlopeFamily): the swap of the two
setpoint depths, `slopeSwap m k (r, h) = (m * (1 - h), 1 - k * r)`, exchanges the strict domains.
The exchange of the two fields does not depend on any angle.

Source: obelisk-v6 branch `claude/project-thread-o5s02g`, `ObeliskV6/Bridge/Slope.lean`; proofs
unchanged, `partner` renamed `slopeSwap`.
-/

namespace Obelisk.Slope

open Obelisk
open Lean.Grind

variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The slope-`m` boundary below `A`. -/
def surface (m : α) (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ p.r = m * (1 - p.h)

/-- The swap exchanges the two setpoints of every point exactly when `m = 1`. -/
theorem swap_exchanges_setpoints_iff (m k : α) (inv : m * k = 1) (θ : Θ) :
    (∀ p : Pt α Θ, radial m (swap p) = vertical k p ∧ vertical k (swap p) = radial m p) ↔
      m = 1 := by
  constructor
  · intro all
    have e := (all ⟨1, θ, 0⟩).1
    simp only [radial, vertical, swap, Pt.mk.injEq] at e
    grind
  · intro hm p
    have hk : k = 1 := by grind
    subst hm; subst hk
    simp only [radial, vertical, swap, Pt.mk.injEq]
    grind

/-- The swap fixes every point of the slope-`m` boundary exactly when `m = 1`. -/
theorem swap_fixes_surface_iff (m : α) (θ : Θ) :
    (∀ p : Pt α Θ, surface m p → swap p = p) ↔ m = 1 := by
  constructor
  · intro all
    have hp : surface m (⟨m, θ, 0⟩ : Pt α Θ) := by
      simp only [surface]; grind
    have e := all _ hp
    simp only [swap, Pt.mk.injEq] at e
    grind
  · intro hm p hp
    subst hm
    cases p
    simp only [surface, swap, Pt.mk.injEq] at *
    grind

/-- The swap exchanges the strict exterior and the strict interior exactly when `m = 1`. -/
theorem swap_exchanges_domains_iff (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
    (θ : Θ) :
    (∀ p : Pt α Θ, strictOuter m k p ↔ strictInner m (swap p)) ↔ m = 1 := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro hne
    by_cases big : 1 < m
    · -- k < 1: the point (r, h) = (1, 0) has its swap in the strict interior but is not an outer cell.
      have kl : k < 1 := by
        apply Classical.byContradiction; intro hk1
        have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ k by grind) (Std.le_of_lt hm)
        grind
      have inner : strictInner m (swap (⟨1, θ, 0⟩ : Pt α Θ)) := by
        simp only [strictInner, swap]; grind
      have outer := (all ⟨1, θ, 0⟩).2 inner
      have := (cell_depths m k hm hk inv _).1 outer.1
      grind
    · -- m < 1: the point (r, h) = (m, 1 − m) is an outer cell whose swap is not inner.
      have ml : m < 1 := by grind
      have mm : m * m < m := by
        have := OrderedRing.mul_lt_mul_of_pos_left ml hm; grind
      have outer : strictOuter m k (⟨m, θ, 1 - m⟩ : Pt α Θ) := by
        refine ⟨(cell_depths m k hm hk inv _).2 ?_, ?_⟩
        · grind
        · have : 1 - (1 - m) = m := by grind
          simp only [this]
          grind
      have inner := (all _).1 outer
      simp only [strictInner, swap] at inner
      grind
  · intro h1 p
    have hk1 : k = 1 := by grind
    have := slopeSwap_exchanges m k hm hk inv p
    have e : slopeSwap m k p = swap p := by
      subst h1; subst hk1; cases p; simp only [slopeSwap, swap, Pt.mk.injEq]; grind
    rw [← e]; exact this.1

/-- At `m = 1` the slope family has the cells of the locked file. -/
theorem slope_one_cells (θ : Θ) :
    ∀ p : Pt α Θ, cell 1 1 p ↔ IsCell p :=
  (canonical_cells_iff (1 : α) 1 (by grind) (by grind) (by grind) θ).2 rfl

end Obelisk.Slope
