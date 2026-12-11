import ObeliskV6.Bridges.CrossedJunction

/-! # Guard entries for `ObeliskV6.Bridges.CrossedJunction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CrossedJunction — `core/ObeliskV6/Bridges/CrossedJunction.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.CrossedJunction.G : Type :=
Fin 32
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.G

/--
info: def ObeliskV6.Bridges.CrossedJunction.ex : ObeliskV6.Bridges.CrossedJunction.G → Nat :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) => (↑g : Nat) % 16 / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.ex

/--
info: def ObeliskV6.Bridges.CrossedJunction.ey : ObeliskV6.Bridges.CrossedJunction.G → Nat :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) => (↑g : Nat) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.ey

/--
info: def ObeliskV6.Bridges.CrossedJunction.eε : ObeliskV6.Bridges.CrossedJunction.G → Nat :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) => (↑g : Nat) / 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.eε

/--
info: def ObeliskV6.Bridges.CrossedJunction.mk : Nat → Nat → Nat → ObeliskV6.Bridges.CrossedJunction.G :=
fun (x y ε : Nat) => ⟨16 * (ε % 2) + 4 * (x % 4) + y % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.mk

/--
info: def ObeliskV6.Bridges.CrossedJunction.gmul : ObeliskV6.Bridges.CrossedJunction.G →
  ObeliskV6.Bridges.CrossedJunction.G → ObeliskV6.Bridges.CrossedJunction.G :=
fun (g h : ObeliskV6.Bridges.CrossedJunction.G) =>
  have wx :=
    if ObeliskV6.Bridges.CrossedJunction.eε g = 0 then ObeliskV6.Bridges.CrossedJunction.ex h
    else 4 - ObeliskV6.Bridges.CrossedJunction.ey h;
  have wy :=
    if ObeliskV6.Bridges.CrossedJunction.eε g = 0 then ObeliskV6.Bridges.CrossedJunction.ey h
    else 4 - ObeliskV6.Bridges.CrossedJunction.ex h;
  have c := if ObeliskV6.Bridges.CrossedJunction.eε g = 1 ∧ ObeliskV6.Bridges.CrossedJunction.eε h = 1 then 2 else 0;
  ObeliskV6.Bridges.CrossedJunction.mk (ObeliskV6.Bridges.CrossedJunction.ex g + wx + c)
    (ObeliskV6.Bridges.CrossedJunction.ey g + wy + c)
    (ObeliskV6.Bridges.CrossedJunction.eε g + ObeliskV6.Bridges.CrossedJunction.eε h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.gmul

/--
info: def ObeliskV6.Bridges.CrossedJunction.one : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 0 0 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.one

/--
info: def ObeliskV6.Bridges.CrossedJunction.eh : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 1 0 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.eh

/--
info: def ObeliskV6.Bridges.CrossedJunction.mh : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 0 1 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.mh

/--
info: def ObeliskV6.Bridges.CrossedJunction.fh : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 1 1 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.fh

/--
info: def ObeliskV6.Bridges.CrossedJunction.t : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 0 0 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.t

/--
info: def ObeliskV6.Bridges.CrossedJunction.P : ObeliskV6.Bridges.CrossedJunction.G :=
ObeliskV6.Bridges.CrossedJunction.mk 2 2 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.P

/--
info: def ObeliskV6.Bridges.CrossedJunction.ginv : ObeliskV6.Bridges.CrossedJunction.G →
  ObeliskV6.Bridges.CrossedJunction.G :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) =>
  (List.find?
        (fun (h : ObeliskV6.Bridges.CrossedJunction.G) =>
          decide (ObeliskV6.Bridges.CrossedJunction.gmul g h = ObeliskV6.Bridges.CrossedJunction.one))
        (List.finRange 32)).getD
    ObeliskV6.Bridges.CrossedJunction.one
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.ginv

/--
info: 'ObeliskV6.Bridges.CrossedJunction.G_group' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.G_group

/--
info: ObeliskV6.Bridges.CrossedJunction.G_group :
  (∀ (a b c : ObeliskV6.Bridges.CrossedJunction.G),
      ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.gmul a b) c =
        ObeliskV6.Bridges.CrossedJunction.gmul a (ObeliskV6.Bridges.CrossedJunction.gmul b c)) ∧
    (∀ (a : ObeliskV6.Bridges.CrossedJunction.G),
        ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.one a = a ∧
          ObeliskV6.Bridges.CrossedJunction.gmul a ObeliskV6.Bridges.CrossedJunction.one = a) ∧
      ∀ (a : ObeliskV6.Bridges.CrossedJunction.G),
        ObeliskV6.Bridges.CrossedJunction.gmul a (ObeliskV6.Bridges.CrossedJunction.ginv a) =
          ObeliskV6.Bridges.CrossedJunction.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.G_group

/--
info: 'ObeliskV6.Bridges.CrossedJunction.t_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.t_sq

/--
info: ObeliskV6.Bridges.CrossedJunction.t_sq :
  ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.t ObeliskV6.Bridges.CrossedJunction.t =
    ObeliskV6.Bridges.CrossedJunction.P
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.t_sq

/--
info: 'ObeliskV6.Bridges.CrossedJunction.U_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.U_sq

/--
info: ObeliskV6.Bridges.CrossedJunction.U_sq :
  ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.fh ObeliskV6.Bridges.CrossedJunction.fh =
    ObeliskV6.Bridges.CrossedJunction.P
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.U_sq

/--
info: 'ObeliskV6.Bridges.CrossedJunction.U_is_EM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.U_is_EM

/--
info: ObeliskV6.Bridges.CrossedJunction.U_is_EM :
  ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.eh ObeliskV6.Bridges.CrossedJunction.mh =
    ObeliskV6.Bridges.CrossedJunction.fh
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.U_is_EM

/--
info: 'ObeliskV6.Bridges.CrossedJunction.commutator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.commutator

/--
info: ObeliskV6.Bridges.CrossedJunction.commutator :
  ObeliskV6.Bridges.CrossedJunction.gmul
      (ObeliskV6.Bridges.CrossedJunction.gmul
        (ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.t
          ObeliskV6.Bridges.CrossedJunction.mh)
        (ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.t))
      (ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.mh) =
    ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.fh
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.commutator

/--
info: 'ObeliskV6.Bridges.CrossedJunction.conj_gates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.conj_gates

/--
info: ObeliskV6.Bridges.CrossedJunction.conj_gates :
  ObeliskV6.Bridges.CrossedJunction.gmul
        (ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.t
          ObeliskV6.Bridges.CrossedJunction.eh)
        (ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.t) =
      ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.mh ∧
    ObeliskV6.Bridges.CrossedJunction.gmul
        (ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.t
          ObeliskV6.Bridges.CrossedJunction.mh)
        (ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.t) =
      ObeliskV6.Bridges.CrossedJunction.ginv ObeliskV6.Bridges.CrossedJunction.eh
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.conj_gates

/--
info: 'ObeliskV6.Bridges.CrossedJunction.P_central' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.P_central

/--
info: ObeliskV6.Bridges.CrossedJunction.P_central (g : ObeliskV6.Bridges.CrossedJunction.G) :
  ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.P g =
    ObeliskV6.Bridges.CrossedJunction.gmul g ObeliskV6.Bridges.CrossedJunction.P
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.P_central

/--
info: def ObeliskV6.Bridges.CrossedJunction.inA4 : ObeliskV6.Bridges.CrossedJunction.G → Bool :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) =>
  decide (ObeliskV6.Bridges.CrossedJunction.eε g = 0) &&
    decide (ObeliskV6.Bridges.CrossedJunction.ex g = ObeliskV6.Bridges.CrossedJunction.ey g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.inA4

/--
info: 'ObeliskV6.Bridges.CrossedJunction.A4_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.A4_normal

/--
info: ObeliskV6.Bridges.CrossedJunction.A4_normal (g a : ObeliskV6.Bridges.CrossedJunction.G) :
  ObeliskV6.Bridges.CrossedJunction.inA4 a = true →
    ObeliskV6.Bridges.CrossedJunction.inA4
        (ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.gmul g a)
          (ObeliskV6.Bridges.CrossedJunction.ginv g)) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.A4_normal

/--
info: 'ObeliskV6.Bridges.CrossedJunction.quotient_abelian' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.quotient_abelian

/--
info: ObeliskV6.Bridges.CrossedJunction.quotient_abelian (g h : ObeliskV6.Bridges.CrossedJunction.G) :
  ObeliskV6.Bridges.CrossedJunction.inA4
      (ObeliskV6.Bridges.CrossedJunction.gmul
        (ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.gmul g h)
          (ObeliskV6.Bridges.CrossedJunction.ginv g))
        (ObeliskV6.Bridges.CrossedJunction.ginv h)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.quotient_abelian

/--
info: def ObeliskV6.Bridges.CrossedJunction.qorder : ObeliskV6.Bridges.CrossedJunction.G → Nat :=
fun (g : ObeliskV6.Bridges.CrossedJunction.G) =>
  if ObeliskV6.Bridges.CrossedJunction.inA4 g = true then 1
  else
    if ObeliskV6.Bridges.CrossedJunction.inA4 (ObeliskV6.Bridges.CrossedJunction.gmul g g) = true then 2
    else
      if
          ObeliskV6.Bridges.CrossedJunction.inA4
              (ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.gmul g g)
                (ObeliskV6.Bridges.CrossedJunction.gmul g g)) =
            true then
        4
      else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.qorder

/--
info: 'ObeliskV6.Bridges.CrossedJunction.pi1_orders' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.pi1_orders

/--
info: ObeliskV6.Bridges.CrossedJunction.pi1_orders :
  List.count 1 (List.map ObeliskV6.Bridges.CrossedJunction.qorder (List.finRange 32)) = 4 ∧
    List.count 2 (List.map ObeliskV6.Bridges.CrossedJunction.qorder (List.finRange 32)) = 12 ∧
      List.count 4 (List.map ObeliskV6.Bridges.CrossedJunction.qorder (List.finRange 32)) = 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.pi1_orders

/--
info: def ObeliskV6.Bridges.CrossedJunction.revMinusI : Nat → Nat → Nat × Nat :=
fun (u v : Nat) => ((4 * 4 - v - u) % 4, (4 * 4 - u - v) % 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.revMinusI

/--
info: 'ObeliskV6.Bridges.CrossedJunction.curvature_reversing' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.curvature_reversing

/--
info: ObeliskV6.Bridges.CrossedJunction.curvature_reversing (u v : Fin 4) :
  ((↑u : Nat) + (↑v : Nat)) % 2 = 1 →
    ObeliskV6.Bridges.CrossedJunction.revMinusI (↑u : Nat) (↑v : Nat) =
        ((4 - ((↑u : Nat) + (↑v : Nat)) % 4) % 4, (4 - ((↑u : Nat) + (↑v : Nat)) % 4) % 4) ∧
      (2 * (ObeliskV6.Bridges.CrossedJunction.revMinusI (↑u : Nat) (↑v : Nat)).fst % 4,
          2 * (ObeliskV6.Bridges.CrossedJunction.revMinusI (↑u : Nat) (↑v : Nat)).snd % 4) =
        (2, 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.curvature_reversing

/--
info: 'ObeliskV6.Bridges.CrossedJunction.curvature_preserving' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.curvature_preserving

/--
info: ObeliskV6.Bridges.CrossedJunction.curvature_preserving :
  ((1 + 4 - 0) % 4, (0 + 4 - 1) % 4) = (1, 3) ∧ (2 * 1 % 4, 2 * 3 % 4) = (2, 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.curvature_preserving

/--
info: def ObeliskV6.Bridges.CrossedJunction.χ : Int → Int → Int → Int :=
fun (x y d : Int) => (x + y + 2 * d) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.χ

/--
info: def ObeliskV6.Bridges.CrossedJunction.φ : Int → Int → Int → Int × Int × Int :=
fun (x y d : Int) => (-x, y, y - d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CrossedJunction.φ

/--
info: 'ObeliskV6.Bridges.CrossedJunction.chi_reversed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.chi_reversed

/--
info: ObeliskV6.Bridges.CrossedJunction.chi_reversed (x y d : Fin 4) :
  (ObeliskV6.Bridges.CrossedJunction.χ
          (ObeliskV6.Bridges.CrossedJunction.φ (↑(↑x : Nat) : Int) (↑(↑y : Nat) : Int) (↑(↑d : Nat) : Int)).fst
          (ObeliskV6.Bridges.CrossedJunction.φ (↑(↑x : Nat) : Int) (↑(↑y : Nat) : Int) (↑(↑d : Nat) : Int)).snd.fst
          (ObeliskV6.Bridges.CrossedJunction.φ (↑(↑x : Nat) : Int) (↑(↑y : Nat) : Int) (↑(↑d : Nat) : Int)).snd.snd +
        ObeliskV6.Bridges.CrossedJunction.χ (↑(↑x : Nat) : Int) (↑(↑y : Nat) : Int) (↑(↑d : Nat) : Int)) %
      4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.chi_reversed

/--
info: 'ObeliskV6.Bridges.CrossedJunction.mapping_torus' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.mapping_torus

/--
info: ObeliskV6.Bridges.CrossedJunction.mapping_torus (k : Fin 4) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.QuaternionClass.Twisted.emul 4 ⟨(↑k : Nat), ⋯⟩) 12 =
    ⟨(4 - (↑k : Nat)) % 4, ⋯⟩
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.mapping_torus

/--
info: 'ObeliskV6.Bridges.CrossedJunction.boundary_klein' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CrossedJunction.boundary_klein

/--
info: ObeliskV6.Bridges.CrossedJunction.boundary_klein :
  ObeliskV6.Bridges.WilsonLift.inH 4 = true ∧
    ObeliskV6.Bridges.WilsonLift.inJ 5 = true ∧
      ObeliskV6.Bridges.CrossedJunction.χ 0 0 1 = 2 ∧
        ObeliskV6.Bridges.WilsonLift.inH 2 = true ∧ ObeliskV6.Bridges.WilsonLift.inJ 2 = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.CrossedJunction.boundary_klein
