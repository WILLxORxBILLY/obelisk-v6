import ObeliskV6.Bridges.LiftVariation

/-! # Guard entries for `ObeliskV6.Bridges.LiftVariation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LiftVariation — `core/ObeliskV6/Bridges/LiftVariation.lean` -/

/--
info: def ObeliskV6.Bridges.LiftVariation.t : Nat → Nat → Nat :=
fun (x y : Nat) => if 4 ≤ x % 4 + y % 4 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.t

/--
info: @[reducible] def ObeliskV6.Bridges.LiftVariation.Uv : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.Uv

/--
info: def ObeliskV6.Bridges.LiftVariation.umul : ObeliskV6.Bridges.LiftVariation.Uv →
  ObeliskV6.Bridges.LiftVariation.Uv → ObeliskV6.Bridges.LiftVariation.Uv :=
fun (g h : ObeliskV6.Bridges.LiftVariation.Uv) =>
  ⟨8 * (((↑g : Nat) / 8 + (↑h : Nat) / 8) % 2) + 4 * (((↑g : Nat) / 4 % 2 + (↑h : Nat) / 4 % 2) % 2) +
      ((↑g : Nat) % 4 + (↑h : Nat) % 4) % 4,
    ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.umul

/--
info: def ObeliskV6.Bridges.LiftVariation.ua : ObeliskV6.Bridges.LiftVariation.Uv → Nat :=
fun (g : ObeliskV6.Bridges.LiftVariation.Uv) => (↑g : Nat) / 4 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ua

/--
info: def ObeliskV6.Bridges.LiftVariation.uj : ObeliskV6.Bridges.LiftVariation.Uv → Nat :=
fun (g : ObeliskV6.Bridges.LiftVariation.Uv) => (↑g : Nat) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.uj

/--
info: def ObeliskV6.Bridges.LiftVariation.ul : ObeliskV6.Bridges.LiftVariation.Uv → Nat :=
fun (g : ObeliskV6.Bridges.LiftVariation.Uv) => (↑g : Nat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ul

/--
info: def ObeliskV6.Bridges.LiftVariation.uJ : ObeliskV6.Bridges.LiftVariation.Uv → Nat :=
fun (g : ObeliskV6.Bridges.LiftVariation.Uv) =>
  (ObeliskV6.Bridges.LiftVariation.uj g + 2 * ObeliskV6.Bridges.LiftVariation.ul g) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.uJ

/--
info: def ObeliskV6.Bridges.LiftVariation.κ : ObeliskV6.Bridges.LiftVariation.Uv → Nat :=
fun (g : ObeliskV6.Bridges.LiftVariation.Uv) =>
  ObeliskV6.Bridges.LiftVariation.ul g * (ObeliskV6.Bridges.LiftVariation.uj g / 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.κ

/--
info: 'ObeliskV6.Bridges.LiftVariation.bockstein_identity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.bockstein_identity

/--
info: ObeliskV6.Bridges.LiftVariation.bockstein_identity (g h : ObeliskV6.Bridges.LiftVariation.Uv) :
  (ObeliskV6.Bridges.LiftVariation.t (ObeliskV6.Bridges.LiftVariation.uJ g) (ObeliskV6.Bridges.LiftVariation.uJ h) +
            ObeliskV6.Bridges.LiftVariation.t (ObeliskV6.Bridges.LiftVariation.uj g)
              (ObeliskV6.Bridges.LiftVariation.uj h) +
          ObeliskV6.Bridges.LiftVariation.ul g * ObeliskV6.Bridges.LiftVariation.ul h +
        ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.LiftVariation.umul ObeliskV6.Bridges.LiftVariation.κ g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.bockstein_identity

/--
info: 'ObeliskV6.Bridges.LiftVariation.variation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.variation

/--
info: ObeliskV6.Bridges.LiftVariation.variation (g h k : ObeliskV6.Bridges.LiftVariation.Uv) :
  (ObeliskV6.Bridges.LiftVariation.ua g *
              ObeliskV6.Bridges.LiftVariation.t (ObeliskV6.Bridges.LiftVariation.uJ h)
                (ObeliskV6.Bridges.LiftVariation.uJ k) +
            ObeliskV6.Bridges.LiftVariation.ua g *
              ObeliskV6.Bridges.LiftVariation.t (ObeliskV6.Bridges.LiftVariation.uj h)
                (ObeliskV6.Bridges.LiftVariation.uj k) +
          ObeliskV6.Bridges.LiftVariation.ua g * ObeliskV6.Bridges.LiftVariation.ul h *
            ObeliskV6.Bridges.LiftVariation.ul k +
        ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.LiftVariation.umul
          (fun (x y : Fin 16) => ObeliskV6.Bridges.LiftVariation.ua x * ObeliskV6.Bridges.LiftVariation.κ y) g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.variation

/--
info: def ObeliskV6.Bridges.LiftVariation.j : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.j

/--
info: def ObeliskV6.Bridges.LiftVariation.θ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.r g + ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.b g
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.θ

/--
info: 'ObeliskV6.Bridges.LiftVariation.pin_class_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.pin_class_trivial

/--
info: ObeliskV6.Bridges.LiftVariation.pin_class_trivial (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.a h +
          ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.b h +
        ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul ObeliskV6.Bridges.LiftVariation.θ
          g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.pin_class_trivial

/--
info: 'ObeliskV6.Bridges.LiftVariation.swap_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.swap_trivial

/--
info: ObeliskV6.Bridges.LiftVariation.swap_trivial (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.b h +
          ObeliskV6.Bridges.WilsonLift.b g * ObeliskV6.Bridges.WilsonLift.a h +
        ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
          (fun (x : Fin 16) => ObeliskV6.Bridges.WilsonLift.a x * ObeliskV6.Bridges.WilsonLift.b x) g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.swap_trivial

/--
info: def ObeliskV6.Bridges.LiftVariation.ΩE : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E →
    ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (lc : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.a g *
    ObeliskV6.Bridges.LiftVariation.t ((ObeliskV6.Bridges.LiftVariation.j h + 2 * lc h) % 4)
      ((ObeliskV6.Bridges.LiftVariation.j k + 2 * lc k) % 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ΩE

/--
info: def ObeliskV6.Bridges.LiftVariation.ηa : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.LiftVariation.θ h +
      ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.s h +
    ObeliskV6.Bridges.LiftVariation.θ g * ObeliskV6.Bridges.WilsonLift.b h
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ηa

/--
info: def ObeliskV6.Bridges.LiftVariation.ηb : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.a g * ObeliskV6.Bridges.WilsonLift.s h
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ηb

/--
info: def ObeliskV6.Bridges.LiftVariation.ηab : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.LiftVariation.ηa g h + ObeliskV6.Bridges.LiftVariation.ηb g h +
    ObeliskV6.Bridges.WilsonLift.a g * (ObeliskV6.Bridges.WilsonLift.a h * ObeliskV6.Bridges.WilsonLift.b h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ηab

/--
info: def ObeliskV6.Bridges.LiftVariation.lab : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  (ObeliskV6.Bridges.WilsonLift.a g + ObeliskV6.Bridges.WilsonLift.b g) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.lab

/--
info: 'ObeliskV6.Bridges.LiftVariation.lift_invariant_E' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.lift_invariant_E

/--
info: ObeliskV6.Bridges.LiftVariation.lift_invariant_E :
  (∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      (ObeliskV6.Bridges.LiftVariation.ΩE ObeliskV6.Bridges.WilsonLift.a g h k +
              ObeliskV6.Bridges.LiftVariation.ΩE (fun (x : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0) g h k +
            ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
              (fun (x y : Fin 16) =>
                ObeliskV6.Bridges.WilsonLift.a x *
                    (ObeliskV6.Bridges.WilsonLift.a y * (ObeliskV6.Bridges.LiftVariation.j y / 2)) +
                  ObeliskV6.Bridges.LiftVariation.ηa x y)
              g h k) %
          2 =
        0) ∧
    (∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
        (ObeliskV6.Bridges.LiftVariation.ΩE ObeliskV6.Bridges.WilsonLift.b g h k +
                ObeliskV6.Bridges.LiftVariation.ΩE (fun (x : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0) g h k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                (fun (x y : Fin 16) =>
                  ObeliskV6.Bridges.WilsonLift.a x *
                      (ObeliskV6.Bridges.WilsonLift.b y * (ObeliskV6.Bridges.LiftVariation.j y / 2)) +
                    ObeliskV6.Bridges.LiftVariation.ηb x y)
                g h k) %
            2 =
          0) ∧
      ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
        (ObeliskV6.Bridges.LiftVariation.ΩE ObeliskV6.Bridges.LiftVariation.lab g h k +
                ObeliskV6.Bridges.LiftVariation.ΩE (fun (x : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0) g h k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                (fun (x y : Fin 16) =>
                  ObeliskV6.Bridges.WilsonLift.a x *
                      (ObeliskV6.Bridges.LiftVariation.lab y * (ObeliskV6.Bridges.LiftVariation.j y / 2)) +
                    ObeliskV6.Bridges.LiftVariation.ηab x y)
                g h k) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.lift_invariant_E

/--
info: def ObeliskV6.Bridges.LiftVariation.ga : ObeliskV6.Bridges.WilsonLift.Gf → Nat :=
fun (u : ObeliskV6.Bridges.WilsonLift.Gf) => (↑u : Nat) / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ga

/--
info: def ObeliskV6.Bridges.LiftVariation.gj : ObeliskV6.Bridges.WilsonLift.Gf → Nat :=
fun (u : ObeliskV6.Bridges.WilsonLift.Gf) => (↑u : Nat) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.gj

/--
info: def ObeliskV6.Bridges.LiftVariation.ΩG : (ObeliskV6.Bridges.WilsonLift.Gf → Nat) →
  ObeliskV6.Bridges.WilsonLift.Gf → ObeliskV6.Bridges.WilsonLift.Gf → ObeliskV6.Bridges.WilsonLift.Gf → Nat :=
fun (lc : ObeliskV6.Bridges.WilsonLift.Gf → Nat) (g h k : ObeliskV6.Bridges.WilsonLift.Gf) =>
  ObeliskV6.Bridges.LiftVariation.ga g *
    ObeliskV6.Bridges.LiftVariation.t ((ObeliskV6.Bridges.LiftVariation.gj h + 2 * lc h) % 4)
      ((ObeliskV6.Bridges.LiftVariation.gj k + 2 * lc k) % 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.ΩG

/--
info: 'ObeliskV6.Bridges.LiftVariation.not_coboundary2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.not_coboundary2

/--
info: ObeliskV6.Bridges.LiftVariation.not_coboundary2 {n : Nat} (mul : Fin n → Fin n → Fin n)
  (f : Fin n → Fin n → Fin n → Nat) (w : List (Fin n × Fin n × Fin n)) (Q : List (Fin n × Fin n))
  (hw : (ObeliskV6.Bridges.WilsonLift.faces2 mul w).Perm (Q ++ Q))
  (odd : ObeliskV6.Bridges.WilsonLift.par3 f w % 2 = 1) :
  ¬∃ (η : Fin n → Fin n → Nat), ∀ (g h k : Fin n), (f g h k + ObeliskV6.Bridges.WilsonLift.d2 mul η g h k) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.not_coboundary2

/--
info: def ObeliskV6.Bridges.LiftVariation.rp3 : List
  (ObeliskV6.Bridges.WilsonLift.Gf × ObeliskV6.Bridges.WilsonLift.Gf × ObeliskV6.Bridges.WilsonLift.Gf) :=
[(4, 0, 4), (4, 4, 4)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LiftVariation.rp3

/--
info: 'ObeliskV6.Bridges.LiftVariation.rp3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.rp3_closed

/--
info: ObeliskV6.Bridges.LiftVariation.rp3_closed :
  (ObeliskV6.Bridges.WilsonLift.faces2 ObeliskV6.Bridges.WilsonLift.gmul ObeliskV6.Bridges.LiftVariation.rp3).Perm
    ([(4, 4), (4, 4), (0, 4), (4, 0)] ++ [(4, 4), (4, 4), (0, 4), (4, 0)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.rp3_closed

/--
info: 'ObeliskV6.Bridges.LiftVariation.a_cubed_detected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.a_cubed_detected

/--
info: ObeliskV6.Bridges.LiftVariation.a_cubed_detected :
  ¬∃ (η : ObeliskV6.Bridges.WilsonLift.Gf → ObeliskV6.Bridges.WilsonLift.Gf → Nat),
      ∀ (g h k : ObeliskV6.Bridges.WilsonLift.Gf),
        (ObeliskV6.Bridges.LiftVariation.ga g * ObeliskV6.Bridges.LiftVariation.ga h *
                ObeliskV6.Bridges.LiftVariation.ga k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.WilsonLift.gmul η g h k) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.a_cubed_detected

/--
info: 'ObeliskV6.Bridges.LiftVariation.variation_G' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.variation_G

/--
info: ObeliskV6.Bridges.LiftVariation.variation_G (g h k : ObeliskV6.Bridges.WilsonLift.Gf) :
  (ObeliskV6.Bridges.LiftVariation.ΩG ObeliskV6.Bridges.LiftVariation.ga g h k +
            ObeliskV6.Bridges.LiftVariation.ΩG (fun (x : ObeliskV6.Bridges.WilsonLift.Gf) => 0) g h k +
          ObeliskV6.Bridges.LiftVariation.ga g * ObeliskV6.Bridges.LiftVariation.ga h *
            ObeliskV6.Bridges.LiftVariation.ga k +
        ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.WilsonLift.gmul
          (fun (x y : Fin 8) =>
            ObeliskV6.Bridges.LiftVariation.ga x *
              (ObeliskV6.Bridges.LiftVariation.ga y * (ObeliskV6.Bridges.LiftVariation.gj y / 2)))
          g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.variation_G

/--
info: 'ObeliskV6.Bridges.LiftVariation.lift_changes_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LiftVariation.lift_changes_response

/--
info: ObeliskV6.Bridges.LiftVariation.lift_changes_response :
  ¬∃ (η : ObeliskV6.Bridges.WilsonLift.Gf → ObeliskV6.Bridges.WilsonLift.Gf → Nat),
      ∀ (g h k : ObeliskV6.Bridges.WilsonLift.Gf),
        (ObeliskV6.Bridges.LiftVariation.ΩG ObeliskV6.Bridges.LiftVariation.ga g h k +
                ObeliskV6.Bridges.LiftVariation.ΩG (fun (x : ObeliskV6.Bridges.WilsonLift.Gf) => 0) g h k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.WilsonLift.gmul η g h k) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LiftVariation.lift_changes_response
