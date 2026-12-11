import Mathlib

/-!
# Projective incidence of infinitesimal transformations

A traceless infinitesimal transformation of two real degrees of freedom is a matrix
`A = [[a,b],[c,-a]]`. A port is a real projective direction preserved by `A`. Everything here is
metric-free: only scaling, composition, and the vanishing of the wedge `v ∧ Av` are used. No cone,
metric, angle, or interior/exterior primitive is introduced.

This module is a reading/reconstruction of the stated two-dimensional projective choice, not a
derivation of that choice from the locked Obelisk primitives.
-/

namespace Obelisk.Projective

/-- A vector in the two-dimensional real space of possibilities. -/
abbrev Vec := ℝ × ℝ

/-- A traceless generator, encoded by its three coordinates `(a, b, c)`. -/
@[ext] structure Generator where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Generator

variable (A B : Generator)

instance : Zero Generator := ⟨⟨0, 0, 0⟩⟩

@[simp] lemma zero_a : (0 : Generator).a = 0 := rfl
@[simp] lemma zero_b : (0 : Generator).b = 0 := rfl
@[simp] lemma zero_c : (0 : Generator).c = 0 := rfl

/-- The action `A v = (a·v₁ + b·v₂, c·v₁ - a·v₂)`. -/
def act (v : Vec) : Vec := (A.a * v.1 + A.b * v.2, A.c * v.1 - A.a * v.2)

lemma act_smul (r : ℝ) (v : Vec) : A.act (r • v) = r • A.act v := by
  ext <;> simp [act, smul_eq_mul] <;> ring

/-- The coordinate discriminant `a² + bc = -det(A)`. -/
def discr : ℝ := A.a ^ 2 + A.b * A.c

/-- The wedge `v₁ w₂ - v₂ w₁`; vanishes exactly on proportional vectors. -/
def wedge (v w : Vec) : ℝ := v.1 * w.2 - v.2 * w.1

lemma wedge_self (v : Vec) : wedge v v = 0 := by simp [wedge]; ring

lemma wedge_smul_left (r : ℝ) (v w : Vec) : wedge (r • v) w = r * wedge v w := by
  simp [wedge, smul_eq_mul]; ring

lemma wedge_smul_right (r : ℝ) (v w : Vec) : wedge v (r • w) = r * wedge v w := by
  simp [wedge, smul_eq_mul]; ring

/-- Incidence: `v` and its change `Av` determine the same projective direction. -/
def Incidence (v : Vec) : Prop := wedge v (A.act v) = 0

/-- The incidence equation is the quadratic `c u² - 2 a u w - b w² = 0`. -/
lemma incidence_iff (u w : ℝ) :
    A.Incidence (u, w) ↔ A.c * u ^ 2 - 2 * A.a * u * w - A.b * w ^ 2 = 0 := by
  rw [Incidence, act, wedge]
  ring_nf

/-- Incidence is homogeneous of degree two in the direction, so it descends to `ℝP¹`. -/
lemma incidence_smul (r : ℝ) (v : Vec) :
    A.Incidence (r • v) ↔ r ^ 2 = 0 ∨ A.Incidence v := by
  rw [Incidence, Incidence, act_smul, wedge_smul_left, wedge_smul_right]
  rw [← mul_assoc, ← pow_two, mul_eq_zero]

/-- The discriminant in the Lorentzian coordinates `a=x`, `b=z-t`, `c=z+t`. -/
lemma discr_conical (x z t : ℝ) :
    (⟨x, z - t, z + t⟩ : Generator).discr = x ^ 2 + z ^ 2 - t ^ 2 := by
  simp [discr]; ring

/-- The degeneracy locus `discr = 0` is the quadratic cone `x² + z² = t²`. -/
lemma discr_eq_zero_iff_cone (x z t : ℝ) :
    (⟨x, z - t, z + t⟩ : Generator).discr = 0 ↔ x ^ 2 + z ^ 2 = t ^ 2 := by
  rw [discr_conical]
  constructor <;> intro h <;> nlinarith

/-- The Killing (trace) form `K(A,B) = 4·tr(AB)`; in coordinates `8ad + 4bf + 4ce`. -/
def killing (B : Generator) : ℝ := 8 * A.a * B.a + 4 * A.b * B.c + 4 * A.c * B.b

lemma killing_self : A.killing A = 8 * A.discr := by
  simp [killing, discr]; ring

/-- The Killing form is a Lorentzian form `8(x² + z² - t²)` in the conical coordinates. -/
lemma killing_conical (x z t : ℝ) :
    (⟨x, z - t, z + t⟩ : Generator).killing ⟨x, z - t, z + t⟩ = 8 * (x ^ 2 + z ^ 2 - t ^ 2) := by
  rw [killing_self, discr_conical]

/-- The four qualitative regions of the transformation space. -/
def Exterior : Prop := 0 < A.discr
def Boundary : Prop := A.discr = 0 ∧ A ≠ 0
def Interior : Prop := A.discr < 0
def Apex : Prop := A = 0

lemma boundary_ne_zero : A.Boundary → A ≠ 0 := And.right

/-- The apex fixes every direction. -/
lemma apex_fixes_all (h : A.Apex) (v : Vec) : A.Incidence v := by
  rw [Apex] at h; subst A
  simp [Incidence, act, wedge]

/-- Cayley–Hamilton for a traceless generator: `A² = discr·id` as an operator. -/
lemma act_act_eq_discr_smul (v : Vec) : A.act (A.act v) = A.discr • v := by
  ext <;> simp [act, discr, smul_eq_mul] <;> ring

/-- A generator with `discr = 0` is nilpotent: `A² = 0` as an operator. -/
lemma nilpotent_of_discr_zero {v : Vec} (h : A.discr = 0) :
    A.act (A.act v) = 0 := by
  rw [act_act_eq_discr_smul, h, zero_smul]

end Generator

end Obelisk.Projective
