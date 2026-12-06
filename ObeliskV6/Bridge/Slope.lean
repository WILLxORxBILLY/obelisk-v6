import Obelisk.SlopeFamily

/-!
# Bridge 2 — the 45° comes from the swap between the fields

Lean 4 core only. No `sorry`, no `native_decide`, no new axiom.
Imports `Obelisk.SlopeFamily` (copied byte-identical from obelisk-v5, SHA-256 `cfd0d5c3…`), which
imports Will's primitives through `Obelisk.Geometry`. `Obelisk/Primitives.lean` is not changed.

**Setup (from SlopeFamily).** A cone of slope `m > 0` with the same apex `(r = 0, h = 1)`:
surface `r = m·(1 − h)`. `k` is `1/m`, written `m·k = 1` so no division is needed.
`radial m p` is the horizontal cast onto that surface, `vertical k p` the vertical cast,
`cell m k p` the two-setpoint rule for slope `m`. Only `+`, `−`, `·` and order are used.

`swap` is Geometry's swap `Φ(r, h) = (1 − h, 1 − r)`: it exchanges the horizontal and the
vertical direction, with the **same units on both**.

**Proved here (every ordered ring `α`, every `m > 0`):**
1. `swap_exchanges_setpoints_iff`: `Φ` exchanges the two setpoints of every point
   (`radial m (Φ p) = vertical k p` and `vertical k (Φ p) = radial m p`) ⇔ `m = 1`.
2. `swap_fixes_surface_iff`: `Φ` fixes every point of the slope-`m` surface ⇔ `m = 1`.
3. `swap_exchanges_domains_iff`: `Φ` sends the strict exterior cells exactly onto the strict
   interior (`strictOuter m k p ↔ strictInner m (Φ p)` for all `p`) ⇔ `m = 1`.
4. `slope_one_is_primitive_cone`: at `m = 1` the slope family is the primitive cone, and the
   cell rule is `IsCell` (`canonical_cells_iff` from SlopeFamily).

So, with the same units on the two arms, the swap between the two fields forces the 45° cone.
The number 45° is then a result of the swap, not a typed-in value.

**What this does not say (proved in SlopeFamily, `partner_exchanges`):** the *rescaled* swap
`partner m k (r, h) = (m(1 − h), 1 − k·r)` exchanges the strict domains for **every** slope `m`.
So the swap alone, if one arm may be rescaled, does not fix the angle. What fixes it is "the
swap uses the same units on both arms" (equivalently: it is an isometry, `isometry_iff`; it is
the mirror in the surface, `reflection_iff`; or equal arms, `equal_arms_iff`; all in SlopeFamily).
-/

namespace Obelisk.Bridge

open Obelisk Obelisk.Slope
open Lean.Grind

variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The slope-`m` surface below the apex. -/
def surface (m : α) (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ p.r = m * (1 - p.h)

/-- **Swap exchanges the two setpoints ⇔ 45°.** -/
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

/-- **Swap fixes the surface ⇔ 45°.** -/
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

/-- **Swap exchanges strict exterior and strict interior ⇔ 45°.** -/
theorem swap_exchanges_domains_iff (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
    (θ : Θ) :
    (∀ p : Pt α Θ, strictOuter m k p ↔ strictInner m (swap p)) ↔ m = 1 := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro hne
    by_cases big : 1 < m
    · -- k < 1: the point (r, h) = (1, 0) is a strict interior partner but not an outer cell.
      have kl : k < 1 := by
        apply Classical.byContradiction; intro hk1
        have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ k by grind) (Std.le_of_lt hm)
        grind
      have inner : strictInner m (swap (⟨1, θ, 0⟩ : Pt α Θ)) := by
        simp only [strictInner, swap]; grind
      have outer := (all ⟨1, θ, 0⟩).2 inner
      have := (cell_depths m k hm hk inv _).1 outer.1
      grind
    · -- m < 1: the point (r, h) = (m, 1 − m) is an outer cell whose partner is not inner.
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
    have := partner_exchanges m k hm hk inv p
    have e : partner m k p = swap p := by
      subst h1; subst hk1; cases p; simp only [partner, swap, Pt.mk.injEq]; grind
    rw [← e]; exact this.1

/-- At `m = 1` the slope family is the primitive cone: same cells as `IsCell`. -/
theorem slope_one_is_primitive_cone (θ : Θ) :
    ∀ p : Pt α Θ, cell 1 1 p ↔ IsCell p :=
  (canonical_cells_iff (1 : α) 1 (by grind) (by grind) (by grind) θ).2 rfl

end Obelisk.Bridge
