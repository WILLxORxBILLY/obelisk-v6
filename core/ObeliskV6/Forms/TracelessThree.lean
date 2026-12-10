import ObeliskV6.Forms.SharedPort

/-!
# Forms — the rung above: changes of directions of a three-dimensional space

Lean core only. Rational arithmetic on explicit 3 × 3 matrices. Continues `Forms.Traceless`
(`n = 2`) one dimension up.

A change of directions of a three-dimensional space is a traceless `A` (`M3`, `Traceless3`). It
fixes the direction `v` when `v × Av = 0` (`Fixes`): `Av` is a multiple of `v`.

**1. The invariants that replace `sq A`.** For traceless `A`, `s = tr(A²)/2` (`s3`) and
`d = det A` (`det3`), and `cayley_hamilton`: `A³ = s A + d I`. The fixed directions are the
eigenlines of the cubic `λ³ − sλ − d`, whose discriminant is `Δ = 4s³ − 27d²` (`disc3`);
`disc_roots`: when the cubic has roots `r₁, r₂, r₃`, `Δ = ((r₁ − r₂)(r₂ − r₃)(r₃ − r₁))²`.
So `Δ > 0`: three distinct real eigenvalues (three ports); `Δ < 0`: one real eigenvalue and a
complex pair (one port); `Δ = 0`: a repeated eigenvalue, the boundary.

**2. The n = 2 case inside.** `embed` puts a traceless `2 × 2` element in the upper corner.
`embed_invariants`: `s = sq A`, `d = 0`, `Δ = 4 sq³`, so the sign of `Δ` is the field of `A`.
`embed_fixes`: the added direction `e₃` is always fixed. `embed_interior_one_port`: an interior
`A` (`sq < 0`) has, after embedding, exactly one port, `e₃`.

**3. The strata with a repeated eigenvalue** (examples, each with its fixed directions):
* `jordan_two_ports`: `[[1,1,0],[0,1,0],[0,0,−2]]`, `Δ = 0`, not nilpotent: exactly two ports
  (`e₁`, `e₃`), one of them repeated.
* `split_plane_ports`: `diag(1, 1, −2)`, `Δ = 0`: a plane of ports and one more.
* `rank_one_nilpotent`: `E₁₃`, `N² = 0`: the plane `v₃ = 0` of ports.
* `regular_nilpotent`: `J = E₁₂ + E₂₃`, `J² ≠ 0`, `J³ = 0`: exactly one port, `e₁`.
* Both nilpotent examples have `s = d = 0`; `boundary_not_nilpotent`: `diag(1, 1, −2)` has
  `Δ = 0`, `s ≠ 0` and `A³ ≠ 0`.
So at `n = 3` the boundary (`Δ = 0`) is strictly larger than the nilpotent elements, and the
nilpotent elements split into two kinds (`N² = 0`, and `N³ = 0` with `N² ≠ 0`). At `n = 2` the
boundary is exactly the nonzero nilpotents (`Traceless.boundary_image_eq_kernel`).

**4. Shared ports.** In a basis whose first vectors are the shared ports:
* `share_one_kills`: if `e₁` is a port of `A` and of `B`, then `[A, B] e₁ = 0`, so
  `det [A, B] = 0`.
* `share_two_square_zero`: if `e₁`, `e₂` are ports of both, `[A, B]` kills `e₁`, `e₂` and
  `[A, B]² = 0`.
* `share_one_not_nilpotent`: sharing exactly one port does not make the commutator nilpotent:
  `A = diag(1, 2, −3)`, `B` with port `e₁` only, `[A, B]` has `s = −25 ≠ 0`.
* `singular_without_share`: `A = diag(1, 2, −3)` and a `B` with no port among `e₁, e₂, e₃` (the
  only ports of `A`, `diag_ports`) have `det [A, B] = 0`. A singular commutator no longer means a
  shared port.

**What is true at n = 3 with no n = 2 shadow.** Every change fixes at least one direction (the
cubic has a real root; proved over `ℝ` in `Analysis.Substrate.ThreeFixed`): there is no port-free
interior. The boundary is no longer the nilpotent elements. Sharing one port gives a singular
commutator, sharing two gives a square-zero one; at `n = 2` both collapse to the one statement
`[A, B]² = 0`, `[A, B] ≠ 0`. And a singular commutator can come from two elements that share no
port.

*Against the closed route "rank strata skip codimension two"* (`OPEN.md`, `Bridges.Ladder`):
that route concerns symmetric forms; here the strata are those of the cubic. Reading, a dimension
count not proved here: the pairs of elements sharing a port have codimension 2 among pairs at
`n = 3` (a shared direction is a point of a projective plane, and fixing it costs two equations on
each element), against codimension 1 at `n = 2`; so `det [A, B] = 0` (codimension 1) cannot detect
it, as `singular_without_share` shows.
-/
namespace ObeliskV6.Forms.TracelessThree

/-- A 3 × 3 matrix, row by row. -/
structure M3 where
  a11 : Rat
  a12 : Rat
  a13 : Rat
  a21 : Rat
  a22 : Rat
  a23 : Rat
  a31 : Rat
  a32 : Rat
  a33 : Rat
  deriving DecidableEq, Repr

namespace M3

def mul (A B : M3) : M3 where
  a11 := A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31
  a12 := A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32
  a13 := A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33
  a21 := A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31
  a22 := A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32
  a23 := A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33
  a31 := A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31
  a32 := A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32
  a33 := A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33

def sub (A B : M3) : M3 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a13 - B.a13, A.a21 - B.a21, A.a22 - B.a22, A.a23 - B.a23,
    A.a31 - B.a31, A.a32 - B.a32, A.a33 - B.a33⟩

def comm (A B : M3) : M3 := sub (mul A B) (mul B A)

def tr (A : M3) : Rat := A.a11 + A.a22 + A.a33

def det (A : M3) : Rat :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) - A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
    A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

def zero : M3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `A v`. -/
def app (A : M3) (v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (A.a11 * v.1 + A.a12 * v.2.1 + A.a13 * v.2.2, A.a21 * v.1 + A.a22 * v.2.1 + A.a23 * v.2.2,
    A.a31 * v.1 + A.a32 * v.2.1 + A.a33 * v.2.2)

end M3

open M3

def Traceless3 (A : M3) : Prop := A.tr = 0

/-- `s = tr(A²)/2`. -/
def s3 (A : M3) : Rat := (mul A A).tr / 2

def det3 (A : M3) : Rat := A.det

/-- `Δ = 4s³ − 27d²`. -/
def disc3 (A : M3) : Rat := 4 * (s3 A * s3 A * s3 A) - 27 * (det3 A * det3 A)

/-- `v × w`. -/
def cross (v w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (v.2.1 * w.2.2 - v.2.2 * w.2.1, v.2.2 * w.1 - v.1 * w.2.2, v.1 * w.2.1 - v.2.1 * w.1)

/-- `A` fixes the direction `v`. -/
def Fixes (A : M3) (v : Rat × Rat × Rat) : Prop := cross v (A.app v) = (0, 0, 0)

def NonZero (v : Rat × Rat × Rat) : Prop := v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0

/-! ## 1. The invariants -/

/-- **Cayley–Hamilton for traceless `A`.** `A³ = sA + dI`. -/
theorem cayley_hamilton (A : M3) (h : Traceless3 A) :
    mul A (mul A A) =
      ⟨s3 A * A.a11 + det3 A, s3 A * A.a12, s3 A * A.a13,
       s3 A * A.a21, s3 A * A.a22 + det3 A, s3 A * A.a23,
       s3 A * A.a31, s3 A * A.a32, s3 A * A.a33 + det3 A⟩ := by
  simp only [Traceless3, tr] at h
  have h33 : A.a33 = -A.a11 - A.a22 := by grind
  obtain ⟨a11, a12, a13, a21, a22, a23, a31, a32, a33⟩ := A
  simp only at h33; subst h33
  simp only [mul, s3, det3, det, tr, M3.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **The discriminant from the roots.** If `r₁ + r₂ + r₃ = 0`, `s = −(r₁r₂ + r₂r₃ + r₃r₁)` and
`d = r₁r₂r₃` (the roots of `λ³ − sλ − d`), then `4s³ − 27d² = ((r₁−r₂)(r₂−r₃)(r₃−r₁))²`. -/
theorem disc_roots (r1 r2 r3 : Rat) (h : r1 + r2 + r3 = 0) :
    4 * ((-(r1 * r2 + r2 * r3 + r3 * r1)) * (-(r1 * r2 + r2 * r3 + r3 * r1)) *
        (-(r1 * r2 + r2 * r3 + r3 * r1))) - 27 * ((r1 * r2 * r3) * (r1 * r2 * r3)) =
      ((r1 - r2) * (r2 - r3) * (r3 - r1)) * ((r1 - r2) * (r2 - r3) * (r3 - r1)) := by
  have : r3 = -r1 - r2 := by grind
  subst this; grind

/-- A diagonal traceless element has `s`, `d` from its diagonal. -/
theorem diag_invariants (a b : Rat) :
    s3 ⟨a, 0, 0, 0, b, 0, 0, 0, -a - b⟩ = -(a * b + b * (-a - b) + (-a - b) * a) ∧
      det3 ⟨a, 0, 0, 0, b, 0, 0, 0, -a - b⟩ = a * b * (-a - b) := by
  simp only [s3, det3, mul, tr, det]; constructor <;> grind

/-! ## 2. The n = 2 case inside -/

open ObeliskV6.Forms.Traceless (Traceless)

/-- The `2 × 2` element in the upper corner. -/
def embed (A : Traceless) : M3 := ⟨A.a, A.b, 0, A.c, -A.a, 0, 0, 0, 0⟩

theorem embed_invariants (A : Traceless) :
    Traceless3 (embed A) ∧ s3 (embed A) = A.sq ∧ det3 (embed A) = 0 ∧
      disc3 (embed A) = 4 * (A.sq * A.sq * A.sq) := by
  simp only [Traceless3, embed, s3, det3, disc3, mul, tr, det, Traceless.Traceless.sq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem embed_fixes (A : Traceless) : Fixes (embed A) (0, 0, 1) := by
  simp only [Fixes, cross, embed, app, Prod.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

/-- **An interior element has exactly one port after embedding: the added direction.** -/
theorem embed_interior_one_port (A : Traceless) (h : A.sq < 0) (v : Rat × Rat × Rat)
    (hv : Fixes (embed A) v) : v.1 = 0 ∧ v.2.1 = 0 := by
  obtain ⟨x, y, z⟩ := v
  simp only [Fixes, cross, embed, app, Prod.mk.injEq] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  -- The first two components: `(x, y)` is fixed by `A` (third row of the cross product), or
  -- `z ≠ 0` forces `A(x, y) = 0`.
  have hfix : A.fixPoly x y = 0 := by
    simp only [Traceless.Traceless.fixPoly]; grind
  exact ObeliskV6.Forms.Traceless.interior_no_port A h x y hfix

/-! ## 3. The strata with a repeated eigenvalue -/

def jordanTwo : M3 := ⟨1, 1, 0, 0, 1, 0, 0, 0, -2⟩
def splitPlane : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, -2⟩
def rankOneNil : M3 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩
def regularNil : M3 := ⟨0, 1, 0, 0, 0, 1, 0, 0, 0⟩

theorem jordan_two_ports :
    Traceless3 jordanTwo ∧ disc3 jordanTwo = 0 ∧ s3 jordanTwo ≠ 0 ∧
      ∀ v, Fixes jordanTwo v ↔ (v.2.1 = 0 ∧ v.2.2 = 0) ∨ (v.1 = 0 ∧ v.2.1 = 0) := by
  refine ⟨by simp only [Traceless3, jordanTwo, tr]; grind,
    by simp only [disc3, s3, det3, jordanTwo, mul, tr, det]; grind,
    by simp only [s3, jordanTwo, mul, tr]; grind, ?_⟩
  rintro ⟨x, y, z⟩
  simp only [Fixes, cross, jordanTwo, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    -- `y (x + y) − x y = y²`, so `y = 0`; then `3xz = 0`.
    have hy : y * y = 0 := by grind
    have hy0 : y = 0 := by rcases Rat.mul_eq_zero.mp hy with e | e <;> exact e
    subst hy0
    have : x * z = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · right; exact ⟨e, rfl⟩
    · left; exact ⟨rfl, e⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by grind, by grind, by grind⟩

theorem split_plane_ports :
    disc3 splitPlane = 0 ∧
      ∀ v, Fixes splitPlane v ↔ v.2.2 = 0 ∨ (v.1 = 0 ∧ v.2.1 = 0) := by
  refine ⟨by simp only [disc3, s3, det3, splitPlane, mul, tr, det]; grind, ?_⟩
  rintro ⟨x, y, z⟩
  simp only [Fixes, cross, splitPlane, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a : y * z = 0 := by grind
    have b : x * z = 0 := by grind
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      exact ⟨by rcases Rat.mul_eq_zero.mp b with e | e; exact e; exact absurd e hz,
        by rcases Rat.mul_eq_zero.mp a with e | e; exact e; exact absurd e hz⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> refine ⟨by grind, by grind, by grind⟩

theorem rank_one_nilpotent :
    mul rankOneNil rankOneNil = zero ∧ s3 rankOneNil = 0 ∧ det3 rankOneNil = 0 ∧
      ∀ v, Fixes rankOneNil v ↔ v.2.2 = 0 ∨ (v.2.1 = 0 ∧ v.2.2 = 0) := by
  refine ⟨by simp only [mul, rankOneNil, zero, M3.mk.injEq]; grind,
    by simp only [s3, mul, rankOneNil, tr]; grind, by simp only [det3, det, rankOneNil]; grind, ?_⟩
  rintro ⟨x, y, z⟩
  simp only [Fixes, cross, rankOneNil, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    left
    have a : z * z = 0 := by grind
    rcases Rat.mul_eq_zero.mp a with e | e <;> exact e
  · rintro (rfl | ⟨rfl, rfl⟩) <;> refine ⟨by grind, by grind, by grind⟩

theorem regular_nilpotent :
    mul regularNil regularNil ≠ zero ∧ mul regularNil (mul regularNil regularNil) = zero ∧
      s3 regularNil = 0 ∧ det3 regularNil = 0 ∧
      ∀ v, Fixes regularNil v ↔ (v.2.1 = 0 ∧ v.2.2 = 0) := by
  refine ⟨by simp only [mul, regularNil, zero, ne_eq, M3.mk.injEq]; grind,
    by simp only [mul, regularNil, zero, M3.mk.injEq]; grind,
    by simp only [s3, mul, regularNil, tr]; grind, by simp only [det3, det, regularNil]; grind, ?_⟩
  rintro ⟨x, y, z⟩
  simp only [Fixes, cross, regularNil, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a : z * z = 0 := by grind
    have hz : z = 0 := by rcases Rat.mul_eq_zero.mp a with e | e <;> exact e
    subst hz
    have b : y * y = 0 := by grind
    exact ⟨by rcases Rat.mul_eq_zero.mp b with e | e <;> exact e, rfl⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨by grind, by grind, by grind⟩

/-- **The boundary is larger than the nilpotent elements.** -/
theorem boundary_not_nilpotent :
    disc3 splitPlane = 0 ∧ s3 splitPlane ≠ 0 ∧ mul splitPlane (mul splitPlane splitPlane) ≠ zero := by
  refine ⟨split_plane_ports.1, by simp only [s3, mul, splitPlane, tr]; grind, ?_⟩
  simp only [mul, splitPlane, zero, ne_eq, M3.mk.injEq]; grind

/-! ## 4. Shared ports -/

/-- `e₁` is a port: the first column is `(λ, 0, 0)`. -/
def PortE1 (A : M3) : Prop := A.a21 = 0 ∧ A.a31 = 0

/-- `e₂` is a port. -/
def PortE2 (A : M3) : Prop := A.a12 = 0 ∧ A.a32 = 0

theorem portE1_iff (A : M3) : PortE1 A ↔ Fixes A (1, 0, 0) := by
  simp only [PortE1, Fixes, cross, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by grind, by grind⟩

theorem portE2_iff (A : M3) : PortE2 A ↔ Fixes A (0, 1, 0) := by
  simp only [PortE2, Fixes, cross, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by grind, by grind⟩

/-- **One shared port: the commutator is singular.** -/
theorem share_one_kills (A B : M3) (hA : PortE1 A) (hB : PortE1 B) :
    (comm A B).app (1, 0, 0) = (0, 0, 0) ∧ (comm A B).det = 0 := by
  obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2⟩ := hB
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := A; obtain ⟨_, _, _, _, _, _, _, _, _⟩ := B
  simp only at a1 a2 b1 b2; subst a1 a2 b1 b2
  simp only [comm, sub, mul, app, det, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind⟩, by grind⟩

/-- **Two shared ports: the commutator squares to zero.** -/
theorem share_two_square_zero (A B : M3) (hA1 : PortE1 A) (hB1 : PortE1 B)
    (hA2 : PortE2 A) (hB2 : PortE2 B) :
    (comm A B).app (1, 0, 0) = (0, 0, 0) ∧ (comm A B).app (0, 1, 0) = (0, 0, 0) ∧
      mul (comm A B) (comm A B) = zero := by
  obtain ⟨a1, a2⟩ := hA1; obtain ⟨b1, b2⟩ := hB1
  obtain ⟨a3, a4⟩ := hA2; obtain ⟨b3, b4⟩ := hB2
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := A; obtain ⟨_, _, _, _, _, _, _, _, _⟩ := B
  simp only at a1 a2 b1 b2 a3 a4 b3 b4; subst a1 a2 b1 b2 a3 a4 b3 b4
  simp only [comm, sub, mul, app, zero, Prod.mk.injEq, M3.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

def dA : M3 := ⟨1, 0, 0, 0, 2, 0, 0, 0, -3⟩

/-- The ports of `diag(1, 2, −3)` are exactly the three axes. -/
theorem diag_ports (v : Rat × Rat × Rat) :
    Fixes dA v ↔ (v.2.1 = 0 ∧ v.2.2 = 0) ∨ (v.1 = 0 ∧ v.2.2 = 0) ∨ (v.1 = 0 ∧ v.2.1 = 0) := by
  obtain ⟨x, y, z⟩ := v
  simp only [Fixes, cross, dA, app, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a : y * z = 0 := by grind
    have b : x * z = 0 := by grind
    have c : x * y = 0 := by grind
    rcases Rat.mul_eq_zero.mp a with ha | ha <;> rcases Rat.mul_eq_zero.mp b with hb | hb <;>
      rcases Rat.mul_eq_zero.mp c with hc | hc <;> subst_vars <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by grind, by grind, by grind⟩

def bOne : M3 := ⟨0, 1, 1, 0, 0, 1, 0, 1, 0⟩

/-- **Sharing one port does not make the commutator nilpotent.** -/
theorem share_one_not_nilpotent :
    PortE1 dA ∧ PortE1 bOne ∧ ¬ PortE2 bOne ∧ ¬ Fixes bOne (0, 0, 1) ∧
      s3 (comm dA bOne) = -25 := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp only [PortE2, bOne]; grind
  · simp only [Fixes, cross, bOne, app, Prod.mk.injEq]; grind
  · simp only [s3, comm, sub, mul, tr, dA, bOne]; grind

def bNone : M3 := ⟨0, 1, 1, 1, 0, 1, 1, 1, 0⟩

/-- **A singular commutator without a shared port.** -/
theorem singular_without_share :
    Traceless3 bNone ∧ ¬ Fixes bNone (1, 0, 0) ∧ ¬ Fixes bNone (0, 1, 0) ∧
      ¬ Fixes bNone (0, 0, 1) ∧ (comm dA bNone).det = 0 ∧ comm dA bNone ≠ zero := by
  refine ⟨by simp only [Traceless3, tr, bNone]; grind, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fixes, cross, bNone, app, Prod.mk.injEq]; grind
  · simp only [Fixes, cross, bNone, app, Prod.mk.injEq]; grind
  · simp only [Fixes, cross, bNone, app, Prod.mk.injEq]; grind
  · simp only [comm, sub, mul, det, dA, bNone]; grind
  · intro e
    have := congrArg M3.a12 e
    simp only [comm, sub, mul, dA, bNone, zero] at this; grind

end ObeliskV6.Forms.TracelessThree
