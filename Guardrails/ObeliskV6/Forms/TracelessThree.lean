import ObeliskV6.Forms.TracelessThree

/-! # Guard entries for `ObeliskV6.Forms.TracelessThree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.TracelessThree — `ObeliskV6/Forms/TracelessThree.lean` -/

/--
info: structure ObeliskV6.Forms.TracelessThree.M3 : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.TracelessThree.M3.a11 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a12 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a13 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a21 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a22 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a23 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a31 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a32 : Rat
  ObeliskV6.Forms.TracelessThree.M3.a33 : Rat
constructor:
  ObeliskV6.Forms.TracelessThree.M3.mk (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Rat) : ObeliskV6.Forms.TracelessThree.M3
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3

/--
info: def ObeliskV6.Forms.TracelessThree.M3.mul : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Forms.TracelessThree.M3 → ObeliskV6.Forms.TracelessThree.M3 :=
fun (A B : ObeliskV6.Forms.TracelessThree.M3) =>
  { a11 := A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31, a12 := A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
    a13 := A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33, a21 := A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
    a22 := A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32, a23 := A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
    a31 := A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31, a32 := A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
    a33 := A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.mul

/--
info: def ObeliskV6.Forms.TracelessThree.M3.sub : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Forms.TracelessThree.M3 → ObeliskV6.Forms.TracelessThree.M3 :=
fun (A B : ObeliskV6.Forms.TracelessThree.M3) =>
  { a11 := A.a11 - B.a11, a12 := A.a12 - B.a12, a13 := A.a13 - B.a13, a21 := A.a21 - B.a21, a22 := A.a22 - B.a22,
    a23 := A.a23 - B.a23, a31 := A.a31 - B.a31, a32 := A.a32 - B.a32, a33 := A.a33 - B.a33 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.sub

/--
info: def ObeliskV6.Forms.TracelessThree.M3.comm : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Forms.TracelessThree.M3 → ObeliskV6.Forms.TracelessThree.M3 :=
fun (A B : ObeliskV6.Forms.TracelessThree.M3) => (A.mul B).sub (B.mul A)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.comm

/--
info: def ObeliskV6.Forms.TracelessThree.M3.tr : ObeliskV6.Forms.TracelessThree.M3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => A.a11 + A.a22 + A.a33
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.tr

/--
info: def ObeliskV6.Forms.TracelessThree.M3.det : ObeliskV6.Forms.TracelessThree.M3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) =>
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) - A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
    A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.det

/--
info: def ObeliskV6.Forms.TracelessThree.M3.zero : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := 0, a13 := 0, a21 := 0, a22 := 0, a23 := 0, a31 := 0, a32 := 0, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.zero

/--
info: def ObeliskV6.Forms.TracelessThree.M3.app : ObeliskV6.Forms.TracelessThree.M3 → Rat × Rat × Rat → Rat × Rat × Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (v : Rat × Rat × Rat) =>
  (A.a11 * v.fst + A.a12 * v.snd.fst + A.a13 * v.snd.snd, A.a21 * v.fst + A.a22 * v.snd.fst + A.a23 * v.snd.snd,
    A.a31 * v.fst + A.a32 * v.snd.fst + A.a33 * v.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.M3.app

/--
info: def ObeliskV6.Forms.TracelessThree.Traceless3 : ObeliskV6.Forms.TracelessThree.M3 → Prop :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => A.tr = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.Traceless3

/--
info: def ObeliskV6.Forms.TracelessThree.s3 : ObeliskV6.Forms.TracelessThree.M3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => (A.mul A).tr / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.s3

/--
info: def ObeliskV6.Forms.TracelessThree.det3 : ObeliskV6.Forms.TracelessThree.M3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => A.det
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.det3

/--
info: def ObeliskV6.Forms.TracelessThree.disc3 : ObeliskV6.Forms.TracelessThree.M3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) =>
  4 *
      (ObeliskV6.Forms.TracelessThree.s3 A * ObeliskV6.Forms.TracelessThree.s3 A *
        ObeliskV6.Forms.TracelessThree.s3 A) -
    27 * (ObeliskV6.Forms.TracelessThree.det3 A * ObeliskV6.Forms.TracelessThree.det3 A)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.disc3

/--
info: def ObeliskV6.Forms.TracelessThree.cross : Rat × Rat × Rat → Rat × Rat × Rat → Rat × Rat × Rat :=
fun (v w : Rat × Rat × Rat) =>
  (v.snd.fst * w.snd.snd - v.snd.snd * w.snd.fst, v.snd.snd * w.fst - v.fst * w.snd.snd,
    v.fst * w.snd.fst - v.snd.fst * w.fst)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.cross

/--
info: def ObeliskV6.Forms.TracelessThree.Fixes : ObeliskV6.Forms.TracelessThree.M3 → Rat × Rat × Rat → Prop :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (v : Rat × Rat × Rat) =>
  ObeliskV6.Forms.TracelessThree.cross v (A.app v) = (0, 0, 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.Fixes

/--
info: def ObeliskV6.Forms.TracelessThree.NonZero : Rat × Rat × Rat → Prop :=
fun (v : Rat × Rat × Rat) => v.fst ≠ 0 ∨ v.snd.fst ≠ 0 ∨ v.snd.snd ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.NonZero

/--
info: 'ObeliskV6.Forms.TracelessThree.cayley_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.cayley_hamilton

/--
info: ObeliskV6.Forms.TracelessThree.cayley_hamilton (A : ObeliskV6.Forms.TracelessThree.M3)
  (h : ObeliskV6.Forms.TracelessThree.Traceless3 A) :
  A.mul (A.mul A) =
    { a11 := ObeliskV6.Forms.TracelessThree.s3 A * A.a11 + ObeliskV6.Forms.TracelessThree.det3 A,
      a12 := ObeliskV6.Forms.TracelessThree.s3 A * A.a12, a13 := ObeliskV6.Forms.TracelessThree.s3 A * A.a13,
      a21 := ObeliskV6.Forms.TracelessThree.s3 A * A.a21,
      a22 := ObeliskV6.Forms.TracelessThree.s3 A * A.a22 + ObeliskV6.Forms.TracelessThree.det3 A,
      a23 := ObeliskV6.Forms.TracelessThree.s3 A * A.a23, a31 := ObeliskV6.Forms.TracelessThree.s3 A * A.a31,
      a32 := ObeliskV6.Forms.TracelessThree.s3 A * A.a32,
      a33 := ObeliskV6.Forms.TracelessThree.s3 A * A.a33 + ObeliskV6.Forms.TracelessThree.det3 A }
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.cayley_hamilton

/--
info: 'ObeliskV6.Forms.TracelessThree.disc_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.disc_roots

/--
info: ObeliskV6.Forms.TracelessThree.disc_roots (r1 r2 r3 : Rat) (h : r1 + r2 + r3 = 0) :
  4 * (-(r1 * r2 + r2 * r3 + r3 * r1) * -(r1 * r2 + r2 * r3 + r3 * r1) * -(r1 * r2 + r2 * r3 + r3 * r1)) -
      27 * (r1 * r2 * r3 * (r1 * r2 * r3)) =
    (r1 - r2) * (r2 - r3) * (r3 - r1) * ((r1 - r2) * (r2 - r3) * (r3 - r1))
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.disc_roots

/--
info: 'ObeliskV6.Forms.TracelessThree.diag_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.diag_invariants

/--
info: ObeliskV6.Forms.TracelessThree.diag_invariants (a b : Rat) :
  ObeliskV6.Forms.TracelessThree.s3
        { a11 := a, a12 := 0, a13 := 0, a21 := 0, a22 := b, a23 := 0, a31 := 0, a32 := 0, a33 := -a - b } =
      -(a * b + b * (-a - b) + (-a - b) * a) ∧
    ObeliskV6.Forms.TracelessThree.det3
        { a11 := a, a12 := 0, a13 := 0, a21 := 0, a22 := b, a23 := 0, a31 := 0, a32 := 0, a33 := -a - b } =
      a * b * (-a - b)
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.diag_invariants

/--
info: def ObeliskV6.Forms.TracelessThree.embed : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.TracelessThree.M3 :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) =>
  { a11 := A.a, a12 := A.b, a13 := 0, a21 := A.c, a22 := -A.a, a23 := 0, a31 := 0, a32 := 0, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.embed

/--
info: 'ObeliskV6.Forms.TracelessThree.embed_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.embed_invariants

/--
info: ObeliskV6.Forms.TracelessThree.embed_invariants (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.TracelessThree.Traceless3 (ObeliskV6.Forms.TracelessThree.embed A) ∧
    ObeliskV6.Forms.TracelessThree.s3 (ObeliskV6.Forms.TracelessThree.embed A) = A.sq ∧
      ObeliskV6.Forms.TracelessThree.det3 (ObeliskV6.Forms.TracelessThree.embed A) = 0 ∧
        ObeliskV6.Forms.TracelessThree.disc3 (ObeliskV6.Forms.TracelessThree.embed A) = 4 * (A.sq * A.sq * A.sq)
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.embed_invariants

/--
info: 'ObeliskV6.Forms.TracelessThree.embed_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.embed_fixes

/--
info: ObeliskV6.Forms.TracelessThree.embed_fixes (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.TracelessThree.Fixes (ObeliskV6.Forms.TracelessThree.embed A) (0, 0, 1)
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.embed_fixes

/--
info: 'ObeliskV6.Forms.TracelessThree.embed_interior_one_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.embed_interior_one_port

/--
info: ObeliskV6.Forms.TracelessThree.embed_interior_one_port (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
  (v : Rat × Rat × Rat) (hv : ObeliskV6.Forms.TracelessThree.Fixes (ObeliskV6.Forms.TracelessThree.embed A) v) :
  v.fst = 0 ∧ v.snd.fst = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.embed_interior_one_port

/--
info: def ObeliskV6.Forms.TracelessThree.jordanTwo : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 1, a12 := 1, a13 := 0, a21 := 0, a22 := 1, a23 := 0, a31 := 0, a32 := 0, a33 := -2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.jordanTwo

/--
info: def ObeliskV6.Forms.TracelessThree.splitPlane : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 1, a12 := 0, a13 := 0, a21 := 0, a22 := 1, a23 := 0, a31 := 0, a32 := 0, a33 := -2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.splitPlane

/--
info: def ObeliskV6.Forms.TracelessThree.rankOneNil : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := 0, a13 := 1, a21 := 0, a22 := 0, a23 := 0, a31 := 0, a32 := 0, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.rankOneNil

/--
info: def ObeliskV6.Forms.TracelessThree.regularNil : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := 1, a13 := 0, a21 := 0, a22 := 0, a23 := 1, a31 := 0, a32 := 0, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.regularNil

/--
info: 'ObeliskV6.Forms.TracelessThree.jordan_two_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.jordan_two_ports

/--
info: ObeliskV6.Forms.TracelessThree.jordan_two_ports :
  ObeliskV6.Forms.TracelessThree.Traceless3 ObeliskV6.Forms.TracelessThree.jordanTwo ∧
    ObeliskV6.Forms.TracelessThree.disc3 ObeliskV6.Forms.TracelessThree.jordanTwo = 0 ∧
      ObeliskV6.Forms.TracelessThree.s3 ObeliskV6.Forms.TracelessThree.jordanTwo ≠ 0 ∧
        ∀ (v : Rat × Rat × Rat),
          ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.jordanTwo v ↔
            v.snd.fst = 0 ∧ v.snd.snd = 0 ∨ v.fst = 0 ∧ v.snd.fst = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.jordan_two_ports

/--
info: 'ObeliskV6.Forms.TracelessThree.split_plane_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.split_plane_ports

/--
info: ObeliskV6.Forms.TracelessThree.split_plane_ports :
  ObeliskV6.Forms.TracelessThree.disc3 ObeliskV6.Forms.TracelessThree.splitPlane = 0 ∧
    ∀ (v : Rat × Rat × Rat),
      ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.splitPlane v ↔
        v.snd.snd = 0 ∨ v.fst = 0 ∧ v.snd.fst = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.split_plane_ports

/--
info: 'ObeliskV6.Forms.TracelessThree.rank_one_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.rank_one_nilpotent

/--
info: ObeliskV6.Forms.TracelessThree.rank_one_nilpotent :
  ObeliskV6.Forms.TracelessThree.rankOneNil.mul ObeliskV6.Forms.TracelessThree.rankOneNil =
      ObeliskV6.Forms.TracelessThree.M3.zero ∧
    ObeliskV6.Forms.TracelessThree.s3 ObeliskV6.Forms.TracelessThree.rankOneNil = 0 ∧
      ObeliskV6.Forms.TracelessThree.det3 ObeliskV6.Forms.TracelessThree.rankOneNil = 0 ∧
        ∀ (v : Rat × Rat × Rat),
          ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.rankOneNil v ↔
            v.snd.snd = 0 ∨ v.snd.fst = 0 ∧ v.snd.snd = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.rank_one_nilpotent

/--
info: 'ObeliskV6.Forms.TracelessThree.regular_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.regular_nilpotent

/--
info: ObeliskV6.Forms.TracelessThree.regular_nilpotent :
  ObeliskV6.Forms.TracelessThree.regularNil.mul ObeliskV6.Forms.TracelessThree.regularNil ≠
      ObeliskV6.Forms.TracelessThree.M3.zero ∧
    ObeliskV6.Forms.TracelessThree.regularNil.mul
          (ObeliskV6.Forms.TracelessThree.regularNil.mul ObeliskV6.Forms.TracelessThree.regularNil) =
        ObeliskV6.Forms.TracelessThree.M3.zero ∧
      ObeliskV6.Forms.TracelessThree.s3 ObeliskV6.Forms.TracelessThree.regularNil = 0 ∧
        ObeliskV6.Forms.TracelessThree.det3 ObeliskV6.Forms.TracelessThree.regularNil = 0 ∧
          ∀ (v : Rat × Rat × Rat),
            ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.regularNil v ↔
              v.snd.fst = 0 ∧ v.snd.snd = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.regular_nilpotent

/--
info: 'ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent

/--
info: ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent :
  ObeliskV6.Forms.TracelessThree.disc3 ObeliskV6.Forms.TracelessThree.splitPlane = 0 ∧
    ObeliskV6.Forms.TracelessThree.s3 ObeliskV6.Forms.TracelessThree.splitPlane ≠ 0 ∧
      ObeliskV6.Forms.TracelessThree.splitPlane.mul
          (ObeliskV6.Forms.TracelessThree.splitPlane.mul ObeliskV6.Forms.TracelessThree.splitPlane) ≠
        ObeliskV6.Forms.TracelessThree.M3.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent

/--
info: def ObeliskV6.Forms.TracelessThree.PortE1 : ObeliskV6.Forms.TracelessThree.M3 → Prop :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => A.a21 = 0 ∧ A.a31 = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.PortE1

/--
info: def ObeliskV6.Forms.TracelessThree.PortE2 : ObeliskV6.Forms.TracelessThree.M3 → Prop :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) => A.a12 = 0 ∧ A.a32 = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.PortE2

/--
info: 'ObeliskV6.Forms.TracelessThree.portE1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.portE1_iff

/--
info: ObeliskV6.Forms.TracelessThree.portE1_iff (A : ObeliskV6.Forms.TracelessThree.M3) :
  ObeliskV6.Forms.TracelessThree.PortE1 A ↔ ObeliskV6.Forms.TracelessThree.Fixes A (1, 0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.portE1_iff

/--
info: 'ObeliskV6.Forms.TracelessThree.portE2_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.portE2_iff

/--
info: ObeliskV6.Forms.TracelessThree.portE2_iff (A : ObeliskV6.Forms.TracelessThree.M3) :
  ObeliskV6.Forms.TracelessThree.PortE2 A ↔ ObeliskV6.Forms.TracelessThree.Fixes A (0, 1, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.portE2_iff

/--
info: 'ObeliskV6.Forms.TracelessThree.share_one_kills' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.share_one_kills

/--
info: ObeliskV6.Forms.TracelessThree.share_one_kills (A B : ObeliskV6.Forms.TracelessThree.M3)
  (hA : ObeliskV6.Forms.TracelessThree.PortE1 A) (hB : ObeliskV6.Forms.TracelessThree.PortE1 B) :
  (A.comm B).app (1, 0, 0) = (0, 0, 0) ∧ (A.comm B).det = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.share_one_kills

/--
info: 'ObeliskV6.Forms.TracelessThree.share_two_square_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.share_two_square_zero

/--
info: ObeliskV6.Forms.TracelessThree.share_two_square_zero (A B : ObeliskV6.Forms.TracelessThree.M3)
  (hA1 : ObeliskV6.Forms.TracelessThree.PortE1 A) (hB1 : ObeliskV6.Forms.TracelessThree.PortE1 B)
  (hA2 : ObeliskV6.Forms.TracelessThree.PortE2 A) (hB2 : ObeliskV6.Forms.TracelessThree.PortE2 B) :
  (A.comm B).app (1, 0, 0) = (0, 0, 0) ∧
    (A.comm B).app (0, 1, 0) = (0, 0, 0) ∧ (A.comm B).mul (A.comm B) = ObeliskV6.Forms.TracelessThree.M3.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.share_two_square_zero

/--
info: def ObeliskV6.Forms.TracelessThree.dA : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 1, a12 := 0, a13 := 0, a21 := 0, a22 := 2, a23 := 0, a31 := 0, a32 := 0, a33 := -3 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.dA

/--
info: 'ObeliskV6.Forms.TracelessThree.diag_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.diag_ports

/--
info: ObeliskV6.Forms.TracelessThree.diag_ports (v : Rat × Rat × Rat) :
  ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.dA v ↔
    v.snd.fst = 0 ∧ v.snd.snd = 0 ∨ v.fst = 0 ∧ v.snd.snd = 0 ∨ v.fst = 0 ∧ v.snd.fst = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.diag_ports

/--
info: def ObeliskV6.Forms.TracelessThree.bOne : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := 1, a13 := 1, a21 := 0, a22 := 0, a23 := 1, a31 := 0, a32 := 1, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.bOne

/--
info: 'ObeliskV6.Forms.TracelessThree.share_one_not_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.share_one_not_nilpotent

/--
info: ObeliskV6.Forms.TracelessThree.share_one_not_nilpotent :
  ObeliskV6.Forms.TracelessThree.PortE1 ObeliskV6.Forms.TracelessThree.dA ∧
    ObeliskV6.Forms.TracelessThree.PortE1 ObeliskV6.Forms.TracelessThree.bOne ∧
      ¬ObeliskV6.Forms.TracelessThree.PortE2 ObeliskV6.Forms.TracelessThree.bOne ∧
        ¬ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.bOne (0, 0, 1) ∧
          ObeliskV6.Forms.TracelessThree.s3
              (ObeliskV6.Forms.TracelessThree.dA.comm ObeliskV6.Forms.TracelessThree.bOne) =
            -25
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.share_one_not_nilpotent

/--
info: def ObeliskV6.Forms.TracelessThree.bNone : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := 1, a13 := 1, a21 := 1, a22 := 0, a23 := 1, a31 := 1, a32 := 1, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TracelessThree.bNone

/--
info: 'ObeliskV6.Forms.TracelessThree.singular_without_share' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TracelessThree.singular_without_share

/--
info: ObeliskV6.Forms.TracelessThree.singular_without_share :
  ObeliskV6.Forms.TracelessThree.Traceless3 ObeliskV6.Forms.TracelessThree.bNone ∧
    ¬ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.bNone (1, 0, 0) ∧
      ¬ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.bNone (0, 1, 0) ∧
        ¬ObeliskV6.Forms.TracelessThree.Fixes ObeliskV6.Forms.TracelessThree.bNone (0, 0, 1) ∧
          (ObeliskV6.Forms.TracelessThree.dA.comm ObeliskV6.Forms.TracelessThree.bNone).det = 0 ∧
            ObeliskV6.Forms.TracelessThree.dA.comm ObeliskV6.Forms.TracelessThree.bNone ≠
              ObeliskV6.Forms.TracelessThree.M3.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.TracelessThree.singular_without_share
