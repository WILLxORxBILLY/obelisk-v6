import ObeliskV6.Forms.Traceless

/-! # Guard entries for `ObeliskV6.Forms.Traceless`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Traceless — `ObeliskV6/Forms/Traceless.lean` -/

/--
info: structure ObeliskV6.Forms.Traceless.Traceless : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.Traceless.Traceless.a : Rat
  ObeliskV6.Forms.Traceless.Traceless.b : Rat
  ObeliskV6.Forms.Traceless.Traceless.c : Rat
constructor:
  ObeliskV6.Forms.Traceless.Traceless.mk (a b c : Rat) : ObeliskV6.Forms.Traceless.Traceless
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless

/--
info: def ObeliskV6.Forms.Traceless.Traceless.matrix : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => { a := A.a, b := A.b, c := A.c, d := -A.a }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.matrix

/--
info: def ObeliskV6.Forms.Traceless.Traceless.sq : ObeliskV6.Forms.Traceless.Traceless → Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => A.a * A.a + A.b * A.c
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.sq

/--
info: def ObeliskV6.Forms.Traceless.Traceless.fixPoly : ObeliskV6.Forms.Traceless.Traceless → Rat → Rat → Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) => A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.fixPoly

/--
info: def ObeliskV6.Forms.Traceless.Traceless.app : ObeliskV6.Forms.Traceless.Traceless → Rat → Rat → Rat × Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) => (A.a * u + A.b * w, A.c * u - A.a * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.app

/--
info: def ObeliskV6.Forms.Traceless.Traceless.comm : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.Traceless.Traceless :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) =>
  { a := A.b * B.c - A.c * B.b, b := 2 * (A.a * B.b - A.b * B.a), c := 2 * (A.c * B.a - A.a * B.c) }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.comm

/--
info: def ObeliskV6.Forms.Traceless.Traceless.trMul : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) => 2 * A.a * B.a + A.b * B.c + A.c * B.b
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.trMul

/--
info: def ObeliskV6.Forms.Traceless.Traceless.zero : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.zero

/--
info: def ObeliskV6.Forms.Traceless.Traceless.smul : Rat →
  ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.Traceless.Traceless :=
fun (k : Rat) (A : ObeliskV6.Forms.Traceless.Traceless) => { a := k * A.a, b := k * A.b, c := k * A.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.Traceless.smul

/--
info: 'ObeliskV6.Forms.Traceless.mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.mul_self

/--
info: ObeliskV6.Forms.Traceless.mul_self (A : ObeliskV6.Forms.Traceless.Traceless) :
  A.matrix.mul A.matrix = { a := A.sq, b := 0, c := 0, d := A.sq }
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.mul_self

/--
info: 'ObeliskV6.Forms.Traceless.sq_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.sq_coords

/--
info: ObeliskV6.Forms.Traceless.sq_coords (x z t : Rat) : { a := x, b := z - t, c := z + t }.sq = x * x + z * z - t * t
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.sq_coords

/--
info: 'ObeliskV6.Forms.Traceless.fixPoly_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.fixPoly_wedge

/--
info: ObeliskV6.Forms.Traceless.fixPoly_wedge (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  A.fixPoly u w = u * (A.app u w).snd - w * (A.app u w).fst
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.fixPoly_wedge

/--
info: 'ObeliskV6.Forms.Traceless.comm_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.comm_matrix

/--
info: ObeliskV6.Forms.Traceless.comm_matrix (A B : ObeliskV6.Forms.Traceless.Traceless) :
  (A.comm B).matrix =
    { a := (A.matrix.mul B.matrix).a - (B.matrix.mul A.matrix).a,
      b := (A.matrix.mul B.matrix).b - (B.matrix.mul A.matrix).b,
      c := (A.matrix.mul B.matrix).c - (B.matrix.mul A.matrix).c,
      d := (A.matrix.mul B.matrix).d - (B.matrix.mul A.matrix).d }
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.comm_matrix

/--
info: 'ObeliskV6.Forms.Traceless.anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.anticomm

/--
info: ObeliskV6.Forms.Traceless.anticomm (A B : ObeliskV6.Forms.Traceless.Traceless) :
  (A.matrix.mul B.matrix).a + (B.matrix.mul A.matrix).a = A.trMul B ∧
    (A.matrix.mul B.matrix).b + (B.matrix.mul A.matrix).b = 0 ∧
      (A.matrix.mul B.matrix).c + (B.matrix.mul A.matrix).c = 0 ∧
        (A.matrix.mul B.matrix).d + (B.matrix.mul A.matrix).d = A.trMul B
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.anticomm

/--
info: def ObeliskV6.Forms.Traceless.e1 : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.e1

/--
info: def ObeliskV6.Forms.Traceless.e2 : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 1, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.e2

/--
info: def ObeliskV6.Forms.Traceless.e3 : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 0, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.e3

/--
info: def ObeliskV6.Forms.Traceless.killing : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) =>
  (A.comm (B.comm ObeliskV6.Forms.Traceless.e1)).a + (A.comm (B.comm ObeliskV6.Forms.Traceless.e2)).b +
    (A.comm (B.comm ObeliskV6.Forms.Traceless.e3)).c
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.killing

/--
info: 'ObeliskV6.Forms.Traceless.killing_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.killing_eq

/--
info: ObeliskV6.Forms.Traceless.killing_eq (A B : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.Traceless.killing A B = 4 * A.trMul B ∧ ObeliskV6.Forms.Traceless.killing A A = 8 * A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.killing_eq

/--
info: 'ObeliskV6.Forms.Traceless.flow_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.flow_invertible

/--
info: ObeliskV6.Forms.Traceless.flow_invertible (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0) (s : Rat) :
  { a := 1 + s * A.a, b := s * A.b, c := s * A.c, d := 1 - s * A.a }.mul
      { a := 1 - s * A.a, b := -(s * A.b), c := -(s * A.c), d := 1 + s * A.a } =
    ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.flow_invertible

/--
info: def ObeliskV6.Forms.Traceless.ofForm : ObeliskV6.Forms.BinaryForm.Form → ObeliskV6.Forms.Traceless.Traceless :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => { a := -Q.x, b := -(Q.t - Q.z), c := Q.t + Q.z }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.ofForm

/--
info: def ObeliskV6.Forms.Traceless.toForm : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.BinaryForm.Form :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => { t := (A.c - A.b) / 2, x := -A.a, z := (A.c + A.b) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.toForm

/--
info: 'ObeliskV6.Forms.Traceless.ofForm_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.ofForm_matrix

/--
info: ObeliskV6.Forms.Traceless.ofForm_matrix (Q : ObeliskV6.Forms.BinaryForm.Form) :
  (ObeliskV6.Forms.Traceless.ofForm Q).matrix =
    (ObeliskV6.Forms.HarmonicQuadruple.toRat
          (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)).mul
      Q.matrix
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.ofForm_matrix

/--
info: 'ObeliskV6.Forms.Traceless.toForm_ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.toForm_ofForm

/--
info: ObeliskV6.Forms.Traceless.toForm_ofForm (Q : ObeliskV6.Forms.BinaryForm.Form) :
  ObeliskV6.Forms.Traceless.toForm (ObeliskV6.Forms.Traceless.ofForm Q) = Q
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.toForm_ofForm

/--
info: 'ObeliskV6.Forms.Traceless.ofForm_toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.ofForm_toForm

/--
info: ObeliskV6.Forms.Traceless.ofForm_toForm (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.Traceless.ofForm (ObeliskV6.Forms.Traceless.toForm A) = A
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.ofForm_toForm

/--
info: 'ObeliskV6.Forms.Traceless.fixPoly_ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.fixPoly_ofForm

/--
info: ObeliskV6.Forms.Traceless.fixPoly_ofForm (Q : ObeliskV6.Forms.BinaryForm.Form) (u w : Rat) :
  (ObeliskV6.Forms.Traceless.ofForm Q).fixPoly u w = Q.val u w
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.fixPoly_ofForm

/--
info: 'ObeliskV6.Forms.Traceless.fixPoly_toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.fixPoly_toForm

/--
info: ObeliskV6.Forms.Traceless.fixPoly_toForm (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  A.fixPoly u w = (ObeliskV6.Forms.Traceless.toForm A).val u w
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.fixPoly_toForm

/--
info: 'ObeliskV6.Forms.Traceless.sq_ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.sq_ofForm

/--
info: ObeliskV6.Forms.Traceless.sq_ofForm (Q : ObeliskV6.Forms.BinaryForm.Form) :
  (ObeliskV6.Forms.Traceless.ofForm Q).sq = -Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.sq_ofForm

/--
info: 'ObeliskV6.Forms.Traceless.sq_toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.sq_toForm

/--
info: ObeliskV6.Forms.Traceless.sq_toForm (A : ObeliskV6.Forms.Traceless.Traceless) :
  A.sq = -(ObeliskV6.Forms.Traceless.toForm A).det
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.sq_toForm

/--
info: 'ObeliskV6.Forms.Traceless.toForm_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.toForm_zero_iff

/--
info: ObeliskV6.Forms.Traceless.toForm_zero_iff (A : ObeliskV6.Forms.Traceless.Traceless) :
  (ObeliskV6.Forms.Traceless.toForm A).IsZero ↔ A = ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.toForm_zero_iff

/--
info: 'ObeliskV6.Forms.Traceless.fixed_iff_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.fixed_iff_eigen

/--
info: ObeliskV6.Forms.Traceless.fixed_iff_eigen (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) :
  A.fixPoly u w = 0 ↔ ∃ (l : Rat), A.app u w = (l * u, l * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.fixed_iff_eigen

/--
info: 'ObeliskV6.Forms.Traceless.exterior_two_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.exterior_two_ports

/--
info: ObeliskV6.Forms.Traceless.exterior_two_ports (A : ObeliskV6.Forms.Traceless.Traceless) (s : Rat) (hs : s ≠ 0)
  (hsq : A.sq = s * s) (hc : A.c ≠ 0) :
  ∃ (u₁ : Rat),
    ∃ (w₁ : Rat),
      ∃ (u₂ : Rat),
        ∃ (w₂ : Rat),
          A.fixPoly u₁ w₁ = 0 ∧
            A.fixPoly u₂ w₂ = 0 ∧ (u₁ ≠ 0 ∨ w₁ ≠ 0) ∧ (u₂ ≠ 0 ∨ w₂ ≠ 0) ∧ ¬ObeliskV6.Forms.BinaryForm.Same u₁ w₁ u₂ w₂
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.exterior_two_ports

/--
info: 'ObeliskV6.Forms.Traceless.interior_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.interior_no_port

/--
info: ObeliskV6.Forms.Traceless.interior_no_port (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0) (u w : Rat)
  (hz : A.fixPoly u w = 0) : u = 0 ∧ w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.interior_no_port

/--
info: 'ObeliskV6.Forms.Traceless.boundary_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.boundary_square

/--
info: ObeliskV6.Forms.Traceless.boundary_square (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) :
  ∃ (lam : Rat),
    ∃ (p : Rat),
      ∃ (q : Rat), lam ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0) ∧ ∀ (u w : Rat), A.fixPoly u w = lam * ((p * u + q * w) * (p * u + q * w))
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.boundary_square

/--
info: 'ObeliskV6.Forms.Traceless.boundary_one_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.boundary_one_port

/--
info: ObeliskV6.Forms.Traceless.boundary_one_port (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) (u w u' w' : Rat) (h1 : A.fixPoly u w = 0)
  (h2 : A.fixPoly u' w' = 0) : ObeliskV6.Forms.BinaryForm.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.boundary_one_port

/--
info: def ObeliskV6.Forms.Traceless.kerVec : ObeliskV6.Forms.Traceless.Traceless → Rat × Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => if A.a = 0 ∧ A.b = 0 then (0, 1) else (A.b, -A.a)
-/
#guard_msgs in
#print ObeliskV6.Forms.Traceless.kerVec

/--
info: 'ObeliskV6.Forms.Traceless.kerVec_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.kerVec_spec

/--
info: ObeliskV6.Forms.Traceless.kerVec_spec (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) :
  A.app (ObeliskV6.Forms.Traceless.kerVec A).fst (ObeliskV6.Forms.Traceless.kerVec A).snd = (0, 0) ∧
    ((ObeliskV6.Forms.Traceless.kerVec A).fst ≠ 0 ∨ (ObeliskV6.Forms.Traceless.kerVec A).snd ≠ 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.kerVec_spec

/--
info: 'ObeliskV6.Forms.Traceless.kill_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.kill_two

/--
info: ObeliskV6.Forms.Traceless.kill_two (A : ObeliskV6.Forms.Traceless.Traceless) (u w u' w' : Rat) (h1 : A.app u w = (0, 0))
  (h2 : A.app u' w' = (0, 0)) (hd : ¬ObeliskV6.Forms.BinaryForm.Same u w u' w') :
  A = ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.kill_two

/--
info: 'ObeliskV6.Forms.Traceless.boundary_image_eq_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.boundary_image_eq_kernel

/--
info: ObeliskV6.Forms.Traceless.boundary_image_eq_kernel (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) (u w : Rat) :
  A.app (ObeliskV6.Forms.Traceless.kerVec A).fst (ObeliskV6.Forms.Traceless.kerVec A).snd = (0, 0) ∧
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.Traceless.kerVec A).fst (ObeliskV6.Forms.Traceless.kerVec A).snd
        (A.app u w).fst (A.app u w).snd ∧
      A.app (A.app u w).fst (A.app u w).snd = (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.boundary_image_eq_kernel

/--
info: 'ObeliskV6.Forms.Traceless.zero_all_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Traceless.zero_all_ports

/--
info: ObeliskV6.Forms.Traceless.zero_all_ports (u w : Rat) : ObeliskV6.Forms.Traceless.Traceless.zero.fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Traceless.zero_all_ports
