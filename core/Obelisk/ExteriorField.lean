/-!
# The exterior field: an excitation is two ports

Lean core only. Uses plus, minus, times and order; no distance, angle, measure, square root or
step in time. Nothing here moves: there is no law of motion.

**What is put in.** A *port* is a pair `(u, v)` of ring elements, read as a direction on the
boundary; `(0, 0)` is no direction. Two ports have a *bracket* `[p q] = p.u q.v − p.v q.u`.
An *excitation* is two ports. That is all.

**What follows.**
1. `bracket_swap`, `bracket_self`, `three_term`: the bracket is antisymmetric, and for any four
   ports `[p q][r s] + [q r][p s] + [r p][q s] = 0`. Read with `s` as a reference: going round
   three ports sums to zero.
2. `coincide_trans`: two ports are the same direction when their bracket is zero (`Coincide`);
   through a port that is a direction this is transitive.
3. `form`, `Wired`, `wired_iff`: an excitation `(p, q)` meets a port `w` in the number
   `[p w][q w]`; it is *wired* to `w` when that is zero, and it is wired to exactly its own two
   ports (`wired_p`, `wired_q`). The two ports are unordered (`form_flip`).
4. `form_eq`, `norm_eq`, `norm_nonpos`, `norm_eq_zero_iff`: written out, the form is
   `a u² + h u v + c v²`, and `4ac − h² = −[p q]²`. So an excitation never has `4ac − h² > 0`,
   and has `4ac − h² = 0` exactly when its two ports coincide.
5. `interior_has_no_port`: conversely any form `a u² + h u v + c v²` with `4ac − h² > 0`
   vanishes at no direction at all.

**How this is the exterior of the conical boundary.** `4ac − h²` is four times the determinant
of the symmetric table `(a, h/2; h/2, c)`. On the wall that determinant is the norm of the
emergent law, and its sign is the field: positive in the interior field, zero on the boundary,
at most zero on the cells (`ObeliskV6.Analysis.Substrate.PairingInvariants`:
`inInterior_iff_det_pos`, `onLateralInterface_iff_det_zero`, `isCell_iff_det_nonpos`). So by 4
every excitation lies in the exterior field or on the boundary, it is on the boundary exactly
when its two ports have become one, and by 5 nothing in the interior field has a port.

*Reading (not proved):* a port is a direction along which the form is zero, an isotropic
direction. For the excitation with ports `(1, 0)` and `(0, 1)` the form is `−u v`, the
hyperbolic form of `ObeliskV6.Forms.Hyperbolic`, and its two ports are that form's two
Lagrangian lines.

Not here: that every form with `4ac − h² < 0` is an excitation. Over the reals it is (two real
roots); over the rationals the roots need a square root, so here an excitation is given by its
ports and the form is read off them. `Obelisk.Distinctions` names four ports and joins this
file to `Obelisk/Primitives.lean`.
-/
namespace Obelisk.ExteriorField

open Lean.Grind

/-- A port: a direction on the boundary, written as a pair. `(0, 0)` is no direction. -/
structure Port (α : Type) where
  u : α
  v : α
  deriving DecidableEq, Repr

/-- An excitation of the exterior field: its two ports. -/
structure Excitation (α : Type) where
  p : Port α
  q : Port α
  deriving DecidableEq, Repr

section Bracket
variable {α : Type} [CommRing α]

/-- The bracket of two ports, `p.u q.v − p.v q.u`. -/
def bracket (p q : Port α) : α := p.u * q.v - p.v * q.u

/-- Two ports are the same direction when their bracket is zero. -/
def Coincide (p q : Port α) : Prop := bracket p q = 0

/-- A port that is a direction: not `(0, 0)`. -/
def IsDirection (p : Port α) : Prop := p.u ≠ 0 ∨ p.v ≠ 0

/-- The bracket is antisymmetric. -/
theorem bracket_swap (p q : Port α) : bracket q p = -bracket p q := by
  simp only [bracket]; grind

/-- A port coincides with itself. -/
theorem bracket_self (p : Port α) : bracket p p = 0 := by
  simp only [bracket]; grind

/-- Going round three ports, each bracket weighed against a fourth port, sums to zero. -/
theorem three_term (p q r s : Port α) :
    bracket p q * bracket r s + bracket q r * bracket p s + bracket r p * bracket q s = 0 := by
  simp only [bracket]; grind

/-- The number in which an excitation meets a port: `[p w][q w]`. -/
def form (E : Excitation α) (w : Port α) : α := bracket E.p w * bracket E.q w

/-- An excitation is wired to a port when its form is zero there. -/
def Wired (E : Excitation α) (w : Port α) : Prop := form E w = 0

/-- The two ports of an excitation are unordered. -/
theorem form_flip (E : Excitation α) (w : Port α) : form ⟨E.q, E.p⟩ w = form E w := by
  simp only [form]; grind

/-- An excitation is wired to its first port. -/
theorem wired_p (E : Excitation α) : Wired E E.p := by
  simp only [Wired, form, bracket]; grind

/-- An excitation is wired to its second port. -/
theorem wired_q (E : Excitation α) : Wired E E.q := by
  simp only [Wired, form, bracket]; grind

/-- Coefficient of `u²` in the form. -/
def a (E : Excitation α) : α := E.p.v * E.q.v
/-- Coefficient of `u v` in the form. -/
def h (E : Excitation α) : α := -(E.p.u * E.q.v + E.p.v * E.q.u)
/-- Coefficient of `v²` in the form. -/
def c (E : Excitation α) : α := E.p.u * E.q.u

/-- `4ac − h²`: four times the determinant of the form. -/
def norm (E : Excitation α) : α := 4 * a E * c E - h E * h E

/-- The form written out: `a u² + h u v + c v²`. -/
theorem form_eq (E : Excitation α) (w : Port α) :
    form E w = a E * (w.u * w.u) + h E * (w.u * w.v) + c E * (w.v * w.v) := by
  simp only [form, bracket, a, h, c]; grind

/-- The norm of an excitation is minus the square of the bracket of its two ports. -/
theorem norm_eq (E : Excitation α) : norm E = -(bracket E.p E.q * bracket E.p E.q) := by
  simp only [norm, bracket, a, h, c]; grind

end Bracket

section Order
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- A nonzero number has a positive square. -/
theorem mul_self_pos {x : α} (hx : x ≠ 0) : 0 < x * x := by
  by_cases neg : x < 0
  · have pos : 0 < -x := by grind
    have := OrderedRing.mul_pos pos pos; grind
  · have pos : 0 < x := by grind
    exact OrderedRing.mul_pos pos pos

/-- A product is zero only when a factor is. -/
theorem mul_eq_zero {x y : α} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · by_cases hy : y = 0
    · exact Or.inr hy
    · have pos := OrderedRing.mul_pos (mul_self_pos hx) (mul_self_pos hy)
      have e : x * x * (y * y) = (x * y) * (x * y) := by grind
      rw [e, hxy] at pos; grind

/-- Through a port that is a direction, coinciding is transitive. -/
theorem coincide_trans {p q r : Port α} (hq : IsDirection q)
    (hpq : Coincide p q) (hqr : Coincide q r) : Coincide p r := by
  simp only [Coincide, bracket, IsDirection] at *
  have e1 : (p.u * r.v - p.v * r.u) * q.u = 0 := by grind
  have e2 : (p.u * r.v - p.v * r.u) * q.v = 0 := by grind
  rcases mul_eq_zero e1 with h1 | h1
  · exact h1
  · rcases mul_eq_zero e2 with h2 | h2
    · exact h2
    · grind

/-- An excitation is wired to exactly its own two ports. -/
theorem wired_iff (E : Excitation α) (w : Port α) :
    Wired E w ↔ Coincide E.p w ∨ Coincide E.q w := by
  simp only [Wired, form, Coincide]
  constructor
  · exact mul_eq_zero
  · rintro (h0 | h0) <;> rw [h0] <;> grind

/-- An excitation is never in the interior field: `4ac − h² ≤ 0`. -/
theorem norm_nonpos (E : Excitation α) : norm E ≤ 0 := by
  rw [norm_eq]
  by_cases h0 : bracket E.p E.q = 0
  · rw [h0]; grind
  · have := mul_self_pos h0; grind

/-- An excitation is on the boundary exactly when its two ports coincide. -/
theorem norm_eq_zero_iff (E : Excitation α) : norm E = 0 ↔ Coincide E.p E.q := by
  rw [norm_eq]; simp only [Coincide]
  constructor
  · intro h0
    have : bracket E.p E.q * bracket E.p E.q = 0 := by grind
    rcases mul_eq_zero this with h1 | h1 <;> exact h1
  · intro h0; rw [h0]; grind

/-- A form `a u² + h u v + c v²` with `4ac − h² > 0` vanishes at no direction: nothing in the
interior field has a port. -/
theorem interior_has_no_port (a h c : α) (w : Port α) (hw : IsDirection w)
    (pos : 0 < 4 * a * c - h * h) :
    a * (w.u * w.u) + h * (w.u * w.v) + c * (w.v * w.v) ≠ 0 := by
  intro zero
  have s1 : 0 ≤ (2 * a * w.u + h * w.v) * (2 * a * w.u + h * w.v) := by
    by_cases e : 2 * a * w.u + h * w.v = 0
    · rw [e]; grind
    · exact Std.le_of_lt (mul_self_pos e)
  have s2 : 0 ≤ (h * w.u + 2 * c * w.v) * (h * w.u + 2 * c * w.v) := by
    by_cases e : h * w.u + 2 * c * w.v = 0
    · rw [e]; grind
    · exact Std.le_of_lt (mul_self_pos e)
  have i1 : (2 * a * w.u + h * w.v) * (2 * a * w.u + h * w.v)
      + (4 * a * c - h * h) * (w.v * w.v) = 0 := by grind
  have i2 : (h * w.u + 2 * c * w.v) * (h * w.u + 2 * c * w.v)
      + (4 * a * c - h * h) * (w.u * w.u) = 0 := by grind
  have v0 : w.v = 0 := by
    apply Classical.byContradiction; intro hv
    have := OrderedRing.mul_pos pos (mul_self_pos hv); grind
  have u0 : w.u = 0 := by
    apply Classical.byContradiction; intro hu
    have := OrderedRing.mul_pos pos (mul_self_pos hu); grind
  rcases hw with hu | hv
  · exact hu u0
  · exact hv v0

end Order

section Inhabitance

/-- Non-vacuity witness: the excitation with ports `(1, 0)` and `(0, 1)`; its form is `−u v`. -/
def sampleExcitation : Excitation Int := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩

/-- An excitation with two distinct ports exists, with norm `−1`. -/
theorem excitation_nonempty : ∃ E : Excitation Int, ¬ Coincide E.p E.q ∧ norm E = -1 :=
  ⟨sampleExcitation, by simp only [Coincide, bracket, norm, a, h, c, sampleExcitation]; decide⟩

/-- An excitation on the boundary exists: both ports `(1, 1)`, norm `0`. -/
theorem boundary_nonempty : ∃ E : Excitation Int, Coincide E.p E.q ∧ norm E = 0 :=
  ⟨⟨⟨1, 1⟩, ⟨1, 1⟩⟩, by simp only [Coincide, bracket, norm, a, h, c]; decide⟩

end Inhabitance

end Obelisk.ExteriorField
