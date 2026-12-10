import Obelisk.Distinctions

/-!
# Two excitations: a shared port, their cross, and linking

Lean core only. Uses plus, minus, times and order; no distance, angle, measure, square root or
step in time. Follows `Obelisk.ExteriorField` (ports, the bracket, excitations) and
`Obelisk.Distinctions`. Nothing is added: every definition below is made of brackets.

**Definitions.** For two excitations `E = (p, q)` and `F = (r, s)`:
* `resultant E F` is the form of `F` at the two ports of `E`, multiplied: `[r p][s p][r q][s q]`.
* `Shares E F`: a port of `E` is wired to `F`.
* `Linked E F`: `resultant E F < 0`. On the line of directions this says the two ports of `F`
  separate the two ports of `E`.
* `cross E F` is the form
  `[p r][q w][s w] + [p s][q w][r w] + [q r][p w][s w] + [q s][p w][r w]`.

**Proved.**
1. `resultant_symm`, `shares_iff`, `shares_symm`, `shares_of_common`: the resultant is the same
   from either side; two excitations share a port exactly when it is zero; a direction wired to
   both is a shared port.
2. `cross_swap`, `cross_self`, `cross_flip`: the cross changes sign when the two excitations
   are exchanged, vanishes on one excitation with itself, and does not see the order of the two
   ports.
3. `cross_shared`: for `E = (p, q)` and `F = (q, s)`, `cross E F w = 2 [p s] [q w]²`. The cross
   of two excitations that share a port is the boundary form at that port, weighed by the
   bracket of the two ports they do not share. So any number of excitations wired to one port
   `q` have pairwise crosses that are all multiples of the one form `[q w]²`, while three
   excitations `(a, b)`, `(b, c)`, `(c, a)` that share ports in pairs have their three crosses
   at three different ports.
4. `cross_eq`, `cross_norm`: written out, the cross is `A u² + H u v + C v²` with
   `4AC − H² = −16 · resultant`.
5. `cross_boundary_iff`, `cross_interior_iff`, `cross_exterior_iff`, `linked_cross_no_port`: so
   the cross of two excitations is on the boundary exactly when they share a port, in the
   interior field exactly when they are linked, and in the exterior field exactly when they are
   neither. The cross of two linked excitations vanishes at no direction.
6. `distinctions_linked`, `cross_distinctions`: the two pairs of distinctions are linked, and
   their cross is `−2` times the unit of `Obelisk.Distinctions`. The interior element that every
   depth is measured against is the cross of `is, isNot` with `both, neither`.

*Reading (not proved):* the cross is the commutator of the two forms read as symmetric tables;
on the sandwich side the same statement is `ObeliskV6.Forms.SharedPort` (two exterior elements
share exactly one port when their commutator is nonzero with square zero). Here it needs no
table: 3 is `ExteriorField.three_term`.

Not here: more than two excitations at once beyond 3 (a knot of excitations), and any law by
which a shared port acts on the excitations wired to it.
-/
namespace Obelisk.SharedPorts

open Lean.Grind Obelisk.ExteriorField Obelisk.Distinctions

section Cross
variable {α : Type} [CommRing α]

/-- The form of `F` at the two ports of `E`, multiplied. -/
def resultant (E F : Excitation α) : α := form F E.p * form F E.q

/-- A port of `E` is wired to `F`. -/
def Shares (E F : Excitation α) : Prop := Wired F E.p ∨ Wired F E.q

/-- The cross of two excitations, a form. -/
def cross (E F : Excitation α) (w : Port α) : α :=
  bracket E.p F.p * (bracket E.q w * bracket F.q w)
    + bracket E.p F.q * (bracket E.q w * bracket F.p w)
    + bracket E.q F.p * (bracket E.p w * bracket F.q w)
    + bracket E.q F.q * (bracket E.p w * bracket F.p w)

/-- Coefficient of `u²` in the cross. -/
def crossA (E F : Excitation α) : α := 2 * (a E * h F - h E * a F)
/-- Coefficient of `u v` in the cross. -/
def crossH (E F : Excitation α) : α := 4 * (a E * c F - c E * a F)
/-- Coefficient of `v²` in the cross. -/
def crossC (E F : Excitation α) : α := 2 * (h E * c F - c E * h F)

/-- The resultant is the same from either side. -/
theorem resultant_symm (E F : Excitation α) : resultant F E = resultant E F := by
  simp only [resultant, form, bracket]; grind

/-- Exchanging the two excitations changes the sign of the cross. -/
theorem cross_swap (E F : Excitation α) (w : Port α) : cross F E w = -cross E F w := by
  simp only [cross, bracket]; grind

/-- The cross of an excitation with itself is zero. -/
theorem cross_self (E : Excitation α) (w : Port α) : cross E E w = 0 := by
  simp only [cross, bracket]; grind

/-- The cross does not see the order of the two ports. -/
theorem cross_flip (E F : Excitation α) (w : Port α) : cross ⟨E.q, E.p⟩ F w = cross E F w := by
  simp only [cross, bracket]; grind

/-- The cross of two excitations that share a port is the boundary form at that port, weighed by
the bracket of the two ports they do not share. -/
theorem cross_shared (p q s w : Port α) :
    cross ⟨p, q⟩ ⟨q, s⟩ w = 2 * bracket p s * (bracket q w * bracket q w) := by
  simp only [cross, bracket]; grind

/-- The cross written out: `A u² + H u v + C v²`. -/
theorem cross_eq (E F : Excitation α) (w : Port α) :
    cross E F w
      = crossA E F * (w.u * w.u) + crossH E F * (w.u * w.v) + crossC E F * (w.v * w.v) := by
  simp only [cross, crossA, crossH, crossC, bracket, a, h, c]; grind

/-- The norm of the cross is `−16` times the resultant. -/
theorem cross_norm (E F : Excitation α) :
    4 * crossA E F * crossC E F - crossH E F * crossH E F = -(16 * resultant E F) := by
  simp only [crossA, crossH, crossC, resultant, form, bracket, a, h, c]; grind

/-- The cross of the two pairs of distinctions is `−2` times the unit. -/
theorem cross_distinctions (w : Port α) :
    cross (isPair : Excitation α) bothPair w = -(2 * Distinctions.unit w) := by
  simp only [cross, Distinctions.unit, bracket, isPair, bothPair, is, isNot, both, neither]; grind

end Cross

section Order
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Two excitations are linked: the resultant is negative. -/
def Linked (E F : Excitation α) : Prop := resultant E F < 0

/-- Two excitations share a port exactly when the resultant is zero. -/
theorem shares_iff (E F : Excitation α) : Shares E F ↔ resultant E F = 0 := by
  simp only [Shares, Wired, resultant]
  constructor
  · rintro (h0 | h0) <;> rw [h0] <;> grind
  · exact mul_eq_zero

/-- Sharing a port is symmetric. -/
theorem shares_symm (E F : Excitation α) : Shares E F ↔ Shares F E := by
  rw [shares_iff, shares_iff, resultant_symm]

/-- A direction wired to both excitations is a shared port. -/
theorem shares_of_common (E F : Excitation α) (w : Port α) (hw : IsDirection w)
    (hE : Wired E w) (hF : Wired F w) : Shares E F := by
  have key : ∀ x : Port α, Coincide x w → Wired F x := by
    intro x hx
    rcases (wired_iff F w).mp hF with hp | hq
    · have : Coincide F.p x := by
        apply coincide_trans hw hp
        simp only [Coincide] at *; rw [bracket_swap, hx]; grind
      exact (wired_iff F x).mpr (Or.inl this)
    · have : Coincide F.q x := by
        apply coincide_trans hw hq
        simp only [Coincide] at *; rw [bracket_swap, hx]; grind
      exact (wired_iff F x).mpr (Or.inr this)
  rcases (wired_iff E w).mp hE with hp | hq
  · exact Or.inl (key E.p hp)
  · exact Or.inr (key E.q hq)

/-- The cross is on the boundary exactly when the two excitations share a port. -/
theorem cross_boundary_iff (E F : Excitation α) :
    4 * crossA E F * crossC E F - crossH E F * crossH E F = 0 ↔ Shares E F := by
  rw [cross_norm, shares_iff]; constructor <;> intro h0 <;> grind

/-- The cross is in the interior field exactly when the two excitations are linked. -/
theorem cross_interior_iff (E F : Excitation α) :
    0 < 4 * crossA E F * crossC E F - crossH E F * crossH E F ↔ Linked E F := by
  rw [cross_norm]; simp only [Linked]; constructor <;> intro h0 <;> grind

/-- The cross is in the exterior field, off the boundary, exactly when the two excitations
neither share a port nor are linked. -/
theorem cross_exterior_iff (E F : Excitation α) :
    4 * crossA E F * crossC E F - crossH E F * crossH E F < 0 ↔ 0 < resultant E F := by
  rw [cross_norm]; constructor <;> intro h0 <;> grind

/-- The cross of two linked excitations vanishes at no direction. -/
theorem linked_cross_no_port (E F : Excitation α) (hL : Linked E F) (w : Port α)
    (hw : IsDirection w) : cross E F w ≠ 0 := by
  rw [cross_eq]
  exact interior_has_no_port _ _ _ w hw ((cross_interior_iff E F).mpr hL)

/-- The two pairs of distinctions are linked. -/
theorem distinctions_linked : Linked (isPair : Excitation α) bothPair := by
  simp only [Linked, resultant, form, bracket, isPair, bothPair, is, isNot, both, neither]; grind

end Order

end Obelisk.SharedPorts
