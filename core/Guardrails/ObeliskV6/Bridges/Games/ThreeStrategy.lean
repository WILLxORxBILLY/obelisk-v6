import ObeliskV6.Bridges.Games.ThreeStrategy

/-! # Guard entries for `ObeliskV6.Bridges.Games.ThreeStrategy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.ThreeStrategy — `core/ObeliskV6/Bridges/Games/ThreeStrategy.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Games.ThreeStrategy.V3 : Type :=
Rat × Rat × Rat
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.V3

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.quad : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Bridges.Games.ThreeStrategy.V3 :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  (x.fst * (A.app x).fst, x.snd.fst * (A.app x).snd.fst, x.snd.snd * (A.app x).snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.quad

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.Rest : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → Prop :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  ObeliskV6.Forms.TracelessThree.cross x (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x) = (0, 0, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.Rest

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.meanPay : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → Rat :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).fst + (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).snd.fst +
    (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.meanPay

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.field : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Bridges.Games.ThreeStrategy.V3 :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  ((ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).fst - ObeliskV6.Bridges.Games.ThreeStrategy.meanPay A x * x.fst,
    (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).snd.fst -
      ObeliskV6.Bridges.Games.ThreeStrategy.meanPay A x * x.snd.fst,
    (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x).snd.snd -
      ObeliskV6.Bridges.Games.ThreeStrategy.meanPay A x * x.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.field

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.rest_iff

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.rest_iff (A : ObeliskV6.Forms.TracelessThree.M3)
  (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) (h1 : x.fst + x.snd.fst + x.snd.snd = 1) :
  ObeliskV6.Bridges.Games.ThreeStrategy.field A x = (0, 0, 0) ↔ ObeliskV6.Bridges.Games.ThreeStrategy.Rest A x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.rest_iff

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.corner_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.corner_rest

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.corner_rest (A : ObeliskV6.Forms.TracelessThree.M3) :
  ObeliskV6.Bridges.Games.ThreeStrategy.Rest A (1, 0, 0) ∧
    ObeliskV6.Bridges.Games.ThreeStrategy.Rest A (0, 1, 0) ∧ ObeliskV6.Bridges.Games.ThreeStrategy.Rest A (0, 0, 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.corner_rest

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.edge_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.edge_cubic

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.edge_cubic (A : ObeliskV6.Forms.TracelessThree.M3) (x1 x2 : Rat) :
  ObeliskV6.Bridges.Games.ThreeStrategy.Rest A (x1, x2, 0) ↔
    Obelisk.Games.cubicC (A.a11 - A.a21) (A.a12 - A.a22) x1 x2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.edge_cubic

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.interior_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.interior_rest

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.interior_rest (A : ObeliskV6.Forms.TracelessThree.M3)
  (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) (μ : Rat) (h : A.app x = (μ, μ, μ)) :
  ObeliskV6.Bridges.Games.ThreeStrategy.Rest A x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.interior_rest

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.shift : ObeliskV6.Forms.TracelessThree.M3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Forms.TracelessThree.M3 :=
fun (A : ObeliskV6.Forms.TracelessThree.M3) (c : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  { a11 := A.a11 + c.fst, a12 := A.a12 + c.snd.fst, a13 := A.a13 + c.snd.snd, a21 := A.a21 + c.fst,
    a22 := A.a22 + c.snd.fst, a23 := A.a23 + c.snd.snd, a31 := A.a31 + c.fst, a32 := A.a32 + c.snd.fst,
    a33 := A.a33 + c.snd.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.shift

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.shift_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.shift_quad

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.shift_quad (A : ObeliskV6.Forms.TracelessThree.M3)
  (c x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  ObeliskV6.Forms.TracelessThree.cross x
      (ObeliskV6.Bridges.Games.ThreeStrategy.quad (ObeliskV6.Bridges.Games.ThreeStrategy.shift A c) x) =
    ObeliskV6.Forms.TracelessThree.cross x (ObeliskV6.Bridges.Games.ThreeStrategy.quad A x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.shift_quad

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.shift_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.shift_rest

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.shift_rest (A : ObeliskV6.Forms.TracelessThree.M3)
  (c x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  ObeliskV6.Bridges.Games.ThreeStrategy.Rest (ObeliskV6.Bridges.Games.ThreeStrategy.shift A c) x ↔
    ObeliskV6.Bridges.Games.ThreeStrategy.Rest A x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.shift_rest

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.dot : ObeliskV6.Bridges.Games.ThreeStrategy.V3 →
  ObeliskV6.Bridges.Games.ThreeStrategy.V3 → Rat :=
fun (u v : ObeliskV6.Bridges.Games.ThreeStrategy.V3) => u.fst * v.fst + u.snd.fst * v.snd.fst + u.snd.snd * v.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.dot

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.kernel_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.kernel_parallel

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.kernel_parallel (r1 r2 u : ObeliskV6.Bridges.Games.ThreeStrategy.V3)
  (h1 : ObeliskV6.Bridges.Games.ThreeStrategy.dot r1 u = 0) (h2 : ObeliskV6.Bridges.Games.ThreeStrategy.dot r2 u = 0) :
  ObeliskV6.Forms.TracelessThree.cross u (ObeliskV6.Forms.TracelessThree.cross r1 r2) = (0, 0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.kernel_parallel

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.row1 : Rat →
  Rat → Rat → ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Bridges.Games.ThreeStrategy.V3 :=
fun (c12 _c23 c31 : Rat) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  (x.snd.fst + c12 * x.fst, -x.snd.snd, -(c31 * x.snd.snd))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.row1

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.row2 : Rat →
  Rat → Rat → ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Bridges.Games.ThreeStrategy.V3 :=
fun (c12 c23 _c31 : Rat) (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  (-(c12 * x.fst), x.snd.snd + c23 * x.snd.fst, -x.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.row2

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.zdGame : Rat →
  Rat → Rat → ObeliskV6.Bridges.Games.ThreeStrategy.V3 → ObeliskV6.Forms.TracelessThree.M3 :=
fun (c12 c23 c31 : Rat) (u : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  { a11 := 0, a12 := u.fst, a13 := -(c31 * u.snd.snd), a21 := -(c12 * u.fst), a22 := 0, a23 := u.snd.fst,
    a31 := u.snd.snd, a32 := -(c23 * u.snd.fst), a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.zdGame

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.rows_iff

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.rows_iff (c12 c23 c31 : Rat) (u x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).fst =
        ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.fst ∧
      ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.fst =
        ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.snd ↔
    ObeliskV6.Bridges.Games.ThreeStrategy.dot (ObeliskV6.Bridges.Games.ThreeStrategy.row1 c12 c23 c31 x) u = 0 ∧
      ObeliskV6.Bridges.Games.ThreeStrategy.dot (ObeliskV6.Bridges.Games.ThreeStrategy.row2 c12 c23 c31 x) u = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.rows_iff

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.reconstruct

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.reconstruct (c12 c23 c31 : Rat) (u x : ObeliskV6.Bridges.Games.ThreeStrategy.V3)
  (h :
    ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).fst =
        ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.fst ∧
      ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.fst =
        ((ObeliskV6.Bridges.Games.ThreeStrategy.zdGame c12 c23 c31 u).app x).snd.snd) :
  ObeliskV6.Forms.TracelessThree.cross u
      (ObeliskV6.Forms.TracelessThree.cross (ObeliskV6.Bridges.Games.ThreeStrategy.row1 c12 c23 c31 x)
        (ObeliskV6.Bridges.Games.ThreeStrategy.row2 c12 c23 c31 x)) =
    (0, 0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.reconstruct

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.rps : ObeliskV6.Forms.TracelessThree.M3 :=
{ a11 := 0, a12 := -1, a13 := 1, a21 := 1, a22 := 0, a23 := -1, a31 := -1, a32 := 1, a33 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.rps

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.rps_product_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.rps_product_rate

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.rps_product_rate (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  x.snd.fst * x.snd.snd *
          (ObeliskV6.Bridges.Games.ThreeStrategy.field ObeliskV6.Bridges.Games.ThreeStrategy.rps x).fst +
        x.fst * x.snd.snd *
          (ObeliskV6.Bridges.Games.ThreeStrategy.field ObeliskV6.Bridges.Games.ThreeStrategy.rps x).snd.fst +
      x.fst * x.snd.fst *
        (ObeliskV6.Bridges.Games.ThreeStrategy.field ObeliskV6.Bridges.Games.ThreeStrategy.rps x).snd.snd =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.rps_product_rate

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.popY : ObeliskV6.Bridges.Games.ThreeStrategy.V3 →
  ObeliskV6.Forms.TracelessThree.M3 :=
fun (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) =>
  have m := (x.fst + x.snd.fst + x.snd.snd) / 3;
  { a11 := x.fst - m, a12 := 0, a13 := 0, a21 := 0, a22 := x.snd.fst - m, a23 := 0, a31 := 0, a32 := 0,
    a33 := x.snd.snd - m }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.popY

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.product_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.product_invariants

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.product_invariants (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  x.fst * x.snd.fst * x.snd.snd =
    (x.fst + x.snd.fst + x.snd.snd) / 3 * ((x.fst + x.snd.fst + x.snd.snd) / 3) *
          ((x.fst + x.snd.fst + x.snd.snd) / 3) -
        (x.fst + x.snd.fst + x.snd.snd) / 3 *
          ObeliskV6.Forms.TracelessThree.s3 (ObeliskV6.Bridges.Games.ThreeStrategy.popY x) +
      ObeliskV6.Forms.TracelessThree.det3 (ObeliskV6.Bridges.Games.ThreeStrategy.popY x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.product_invariants

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.not_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.not_commutator

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.not_commutator (B : ObeliskV6.Forms.TracelessThree.M3)
  (h1 : ObeliskV6.Forms.TracelessThree.Fixes B (1, 0, 0)) (h2 : ObeliskV6.Forms.TracelessThree.Fixes B (0, 1, 0))
  (h3 : ObeliskV6.Forms.TracelessThree.Fixes B (0, 0, 1)) (h4 : ObeliskV6.Forms.TracelessThree.Fixes B (1, 1, 1)) :
  B.a12 = 0 ∧ B.a13 = 0 ∧ B.a21 = 0 ∧ B.a23 = 0 ∧ B.a31 = 0 ∧ B.a32 = 0 ∧ B.a11 = B.a22 ∧ B.a22 = B.a33
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.not_commutator

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.rps_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.rps_moves

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.rps_moves :
  ¬ObeliskV6.Bridges.Games.ThreeStrategy.Rest ObeliskV6.Bridges.Games.ThreeStrategy.rps (1, 2, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.rps_moves

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.constant_fitness_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.constant_fitness_linear

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.constant_fitness_linear (f x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  (x.fst * f.fst, x.snd.fst * f.snd.fst, x.snd.snd * f.snd.snd) =
    { a11 := f.fst, a12 := 0, a13 := 0, a21 := 0, a22 := f.snd.fst, a23 := 0, a31 := 0, a32 := 0, a33 := f.snd.snd }.app
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.constant_fitness_linear

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.cornersAgent : Obelisk.ExteriorField.Excitation Rat :=
{ p := { u := 1, v := 0 }, q := { u := 0, v := 1 } }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.cornersAgent

/--
info: def ObeliskV6.Bridges.Games.ThreeStrategy.footPoleAgent : Rat → Rat → Obelisk.ExteriorField.Excitation Rat :=
fun (u v : Rat) => { p := { u := u, v := v }, q := { u := 1, v := -1 } }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeStrategy.footPoleAgent

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.resultant_foot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.resultant_foot

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.resultant_foot (u v : Rat) :
  Obelisk.SharedPorts.resultant ObeliskV6.Bridges.Games.ThreeStrategy.cornersAgent
      (ObeliskV6.Bridges.Games.ThreeStrategy.footPoleAgent u v) =
    -(u * v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.resultant_foot

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.inside_iff_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.inside_iff_linked

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.inside_iff_linked (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3) :
  0 < x.fst * x.snd.fst ∧ 0 < x.snd.fst * x.snd.snd ↔
    Obelisk.SharedPorts.Linked ObeliskV6.Bridges.Games.ThreeStrategy.cornersAgent
        (ObeliskV6.Bridges.Games.ThreeStrategy.footPoleAgent x.fst x.snd.fst) ∧
      Obelisk.SharedPorts.Linked ObeliskV6.Bridges.Games.ThreeStrategy.cornersAgent
        (ObeliskV6.Bridges.Games.ThreeStrategy.footPoleAgent x.snd.fst x.snd.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.inside_iff_linked

/--
info: 'ObeliskV6.Bridges.Games.ThreeStrategy.third_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeStrategy.third_edge

/--
info: ObeliskV6.Bridges.Games.ThreeStrategy.third_edge (x : ObeliskV6.Bridges.Games.ThreeStrategy.V3)
  (h1 : 0 < x.fst * x.snd.fst) (h2 : 0 < x.snd.fst * x.snd.snd) : 0 < x.fst * x.snd.snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeStrategy.third_edge
