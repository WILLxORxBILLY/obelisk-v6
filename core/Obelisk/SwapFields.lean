import Obelisk.ThreeOrders
import Obelisk.Geometry

/-!
# Fields under the swap of the two setpoints

Lean core only. Uses plus, minus and order; no distance, angle or measure.

The swap `Φ` of `Obelisk/Geometry.lean` exchanges the two setpoint depths (`x_swap`, `y_swap`),
so it exchanges the strict exterior and the strict interior and fixes exactly the points with
`x = y` (`swap_fixed_iff`). A *field* here is any function on points with values in a
commutative ring `β`.

* `split`: twice any field is its even part plus its odd part.
* `odd_vanishes_on_boundary`: an odd field is zero wherever `x = y`.
* `two_fields_free`: any field on `x ≤ y` and any field on `y < x` glue to one field. With no
  symmetry asked, the two sides are independent.
* `foldExt_even`, `foldExt_agrees`, `even_determined`: every field on `x ≤ y` extends to exactly
  one even field. An even field is one field on the exterior side and the boundary.
* `oddExt_odd`, `oddExt_agrees`, `odd_determined`, `odd_needs_zero_on_boundary`: a field on
  `x ≤ y` extends to an odd field exactly when it is zero where `x = y`, and then to one only.

`β` needs `2 * a = 0 → a = 0` for the odd statements (`NoNatZeroDivisors`); the integers and the
rationals qualify.
-/
namespace Obelisk.SwapFields
open Obelisk Obelisk.ThreeOrders Lean.Grind

/-- A field: a value at every point. -/
abbrev Field (α Θ β : Type) := Pt α Θ → β

section Swap
variable {α Θ : Type} [CommRing α]

theorem x_swap (p : Pt α Θ) : x (swap p) = y p := by
  simp only [x, y, swap, radialSetpoint, verticalSetpoint]; grind

theorem y_swap (p : Pt α Θ) : y (swap p) = x p := by
  simp only [x, y, swap, radialSetpoint, verticalSetpoint]

/-- The swap fixes a point exactly when its two setpoints coincide. -/
theorem swap_fixed_iff (p : Pt α Θ) : swap p = p ↔ x p = y p := by
  cases p with
  | mk r θ h =>
    simp only [swap, x, y, radialSetpoint, verticalSetpoint, Pt.mk.injEq]
    grind

end Swap

section Parity
variable {α Θ β : Type} [CommRing α] [CommRing β]

def Even (F : Field α Θ β) : Prop := ∀ p, F (swap p) = F p
def Odd (F : Field α Θ β) : Prop := ∀ p, F (swap p) = - F p

def evenPart (F : Field α Θ β) : Field α Θ β := fun p => F p + F (swap p)
def oddPart (F : Field α Θ β) : Field α Θ β := fun p => F p - F (swap p)

theorem evenPart_even (F : Field α Θ β) : Even (evenPart F) := by
  intro p; simp only [evenPart, swap_involutive]; grind

theorem oddPart_odd (F : Field α Θ β) : Odd (oddPart F) := by
  intro p; simp only [oddPart, swap_involutive]; grind

theorem split (F : Field α Θ β) (p : Pt α Θ) : 2 * F p = evenPart F p + oddPart F p := by
  simp only [evenPart, oddPart]; grind

variable [NoNatZeroDivisors β]

theorem odd_vanishes_on_boundary (F : Field α Θ β) (ho : Odd F) (p : Pt α Θ)
    (hp : x p = y p) : F p = 0 := by
  have h := ho p
  rw [(swap_fixed_iff p).mpr hp] at h
  grind

theorem even_and_odd_zero (F : Field α Θ β) (he : Even F) (ho : Odd F) (p : Pt α Θ) :
    F p = 0 := by
  have h1 := he p
  have h2 := ho p
  grind

end Parity

section Glue
variable {α Θ β : Type} [CommRing α] [CommRing β]
variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

open Classical in
/-- One field from a field `g` used where `x ≤ y` and a field `k` used where `y < x`. -/
noncomputable def join (g k : Field α Θ β) : Field α Θ β :=
  fun p => if x p ≤ y p then g p else k p

omit [CommRing β] in
theorem two_fields_free (g k : Field α Θ β) :
    (∀ p, x p ≤ y p → join g k p = g p) ∧ (∀ p, y p < x p → join g k p = k p) := by
  constructor
  · intro p hp; simp only [join, hp, ↓reduceIte]
  · intro p hp
    have : ¬ x p ≤ y p := by grind
    simp only [join, this, ↓reduceIte]

open Classical in
/-- The even extension of a field given where `x ≤ y`. -/
noncomputable def foldExt (g : Field α Θ β) : Field α Θ β :=
  fun p => if x p ≤ y p then g p else g (swap p)

omit [CommRing β] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem foldExt_agrees (g : Field α Θ β) (p : Pt α Θ) (hp : x p ≤ y p) : foldExt g p = g p := by
  simp only [foldExt, hp, ↓reduceIte]

omit [CommRing β] in
open Classical in
theorem foldExt_even (g : Field α Θ β) : Even (foldExt g) := by
  intro p
  show (if x (swap p) ≤ y (swap p) then g (swap p) else g (swap (swap p)))
      = (if x p ≤ y p then g p else g (swap p))
  rw [x_swap, y_swap, swap_involutive]
  by_cases h1 : x p ≤ y p
  · by_cases h2 : y p ≤ x p
    · have he : x p = y p := by grind
      rw [(swap_fixed_iff p).mpr he]
      simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
  · have h2 : y p ≤ x p := by grind
    simp only [h1, h2, ↓reduceIte]

omit [CommRing β] in
theorem even_determined (F G : Field α Θ β) (hF : Even F) (hG : Even G)
    (h : ∀ p, x p ≤ y p → F p = G p) (p : Pt α Θ) : F p = G p := by
  by_cases hp : x p ≤ y p
  · exact h p hp
  · have hs : x (swap p) ≤ y (swap p) := by rw [x_swap, y_swap]; grind
    have := h (swap p) hs
    rw [hF p, hG p] at this
    exact this

open Classical in
/-- The odd extension of a field given where `x ≤ y`. -/
noncomputable def oddExt (g : Field α Θ β) : Field α Θ β :=
  fun p => if x p ≤ y p then g p else - g (swap p)

omit [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem oddExt_agrees (g : Field α Θ β) (p : Pt α Θ) (hp : x p ≤ y p) : oddExt g p = g p := by
  simp only [oddExt, hp, ↓reduceIte]

open Classical in
theorem oddExt_odd (g : Field α Θ β) (hg : ∀ p, x p = y p → g p = 0) : Odd (oddExt g) := by
  intro p
  show (if x (swap p) ≤ y (swap p) then g (swap p) else - g (swap (swap p)))
      = - (if x p ≤ y p then g p else - g (swap p))
  rw [x_swap, y_swap, swap_involutive]
  by_cases h1 : x p ≤ y p
  · by_cases h2 : y p ≤ x p
    · have he : x p = y p := by grind
      rw [(swap_fixed_iff p).mpr he]
      simp only [h1, h2, ↓reduceIte, hg p he]
      grind
    · simp only [h1, h2, ↓reduceIte]
  · have h2 : y p ≤ x p := by grind
    simp only [h1, h2, ↓reduceIte]
    grind

theorem odd_determined (F G : Field α Θ β) (hF : Odd F) (hG : Odd G)
    (h : ∀ p, x p ≤ y p → F p = G p) (p : Pt α Θ) : F p = G p := by
  by_cases hp : x p ≤ y p
  · exact h p hp
  · have hs : x (swap p) ≤ y (swap p) := by rw [x_swap, y_swap]; grind
    have := h (swap p) hs
    rw [hF p, hG p] at this
    grind

theorem odd_needs_zero_on_boundary [NoNatZeroDivisors β] (g : Field α Θ β) (p : Pt α Θ)
    (hp : x p = y p) (hg : g p ≠ 0) :
    ¬ ∃ F : Field α Θ β, Odd F ∧ ∀ q, x q ≤ y q → F q = g q := by
  intro ⟨F, hF, hagree⟩
  have h0 := odd_vanishes_on_boundary F hF p hp
  have h1 := hagree p (by grind)
  grind

end Glue

end Obelisk.SwapFields
