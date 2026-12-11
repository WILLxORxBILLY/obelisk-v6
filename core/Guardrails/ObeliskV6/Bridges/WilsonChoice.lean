import ObeliskV6.Bridges.WilsonChoice

/-! # Guard entries for `ObeliskV6.Bridges.WilsonChoice`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.WilsonChoice — `core/ObeliskV6/Bridges/WilsonChoice.lean` -/

/--
info: def ObeliskV6.Bridges.WilsonChoice.IsChar : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) → Prop :=
fun (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) =>
  (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g ≤ 1) ∧
    ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      χ (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) = (χ g + χ h) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.IsChar

/--
info: def ObeliskV6.Bridges.WilsonChoice.ab : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  (ObeliskV6.Bridges.WilsonLift.a g + ObeliskV6.Bridges.WilsonLift.b g) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.ab

/--
info: def ObeliskV6.Bridges.WilsonChoice.z0 : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (x : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.z0

/--
info: 'ObeliskV6.Bridges.WilsonChoice.z0_isChar' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.z0_isChar

/--
info: ObeliskV6.Bridges.WilsonChoice.z0_isChar : ObeliskV6.Bridges.WilsonChoice.IsChar ObeliskV6.Bridges.WilsonChoice.z0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.z0_isChar

/--
info: 'ObeliskV6.Bridges.WilsonChoice.a_isChar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.a_isChar

/--
info: ObeliskV6.Bridges.WilsonChoice.a_isChar : ObeliskV6.Bridges.WilsonChoice.IsChar ObeliskV6.Bridges.WilsonLift.a
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.a_isChar

/--
info: 'ObeliskV6.Bridges.WilsonChoice.b_isChar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.b_isChar

/--
info: ObeliskV6.Bridges.WilsonChoice.b_isChar : ObeliskV6.Bridges.WilsonChoice.IsChar ObeliskV6.Bridges.WilsonLift.b
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.b_isChar

/--
info: 'ObeliskV6.Bridges.WilsonChoice.ab_isChar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.ab_isChar

/--
info: ObeliskV6.Bridges.WilsonChoice.ab_isChar : ObeliskV6.Bridges.WilsonChoice.IsChar ObeliskV6.Bridges.WilsonChoice.ab
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.ab_isChar

/--
info: def ObeliskV6.Bridges.WilsonChoice.iPart : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => ⟨(↑g : Nat) % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.iPart

/--
info: def ObeliskV6.Bridges.WilsonChoice.jPart : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => ⟨4 * ((↑g : Nat) / 4), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.jPart

/--
info: 'ObeliskV6.Bridges.WilsonChoice.e_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.e_split

/--
info: ObeliskV6.Bridges.WilsonChoice.e_split (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.WilsonChoice.iPart g)
      (ObeliskV6.Bridges.WilsonChoice.jPart g) =
    g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.e_split

/--
info: 'ObeliskV6.Bridges.WilsonChoice.chars_of_E' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.chars_of_E

/--
info: ObeliskV6.Bridges.WilsonChoice.chars_of_E (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hχ : ObeliskV6.Bridges.WilsonChoice.IsChar χ) :
  (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g = ObeliskV6.Bridges.WilsonChoice.z0 g) ∨
    (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g = ObeliskV6.Bridges.WilsonLift.a g) ∨
      (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g = ObeliskV6.Bridges.WilsonLift.b g) ∨
        ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g = ObeliskV6.Bridges.WilsonChoice.ab g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.chars_of_E

/--
info: def ObeliskV6.Bridges.WilsonChoice.ρOn : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W → ObeliskV6.Bridges.WilsonLift.W :=
fun (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E)
    (x : ObeliskV6.Bridges.WilsonLift.W) =>
  if χ g = 1 ∧ ObeliskV6.Bridges.WilsonLift.mbit x = 1 then ObeliskV6.Bridges.WilsonLift.wadd x 1 else x
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.ρOn

/--
info: def ObeliskV6.Bridges.WilsonChoice.CrossedOn : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) →
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W) → Prop :=
fun (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
    (q : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W) =>
  ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
    q (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
      ObeliskV6.Bridges.WilsonLift.wadd (q g) (ObeliskV6.Bridges.WilsonChoice.ρOn χ g (q h))
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.CrossedOn

/--
info: def ObeliskV6.Bridges.WilsonChoice.SelfLifts : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) → Prop :=
fun (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) =>
  ∃ (q : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W),
    ObeliskV6.Bridges.WilsonChoice.CrossedOn χ q ∧
      ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), ObeliskV6.Bridges.WilsonLift.mbit (q g) = χ g
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.SelfLifts

/--
info: 'ObeliskV6.Bridges.WilsonChoice.fbit_law_on' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.fbit_law_on

/--
info: ObeliskV6.Bridges.WilsonChoice.fbit_law_on (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hχ : ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g ≤ 1) (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E)
  (x y : ObeliskV6.Bridges.WilsonLift.W) :
  ObeliskV6.Bridges.WilsonLift.fbit (ObeliskV6.Bridges.WilsonLift.wadd x (ObeliskV6.Bridges.WilsonChoice.ρOn χ g y)) =
    (ObeliskV6.Bridges.WilsonLift.fbit x + ObeliskV6.Bridges.WilsonLift.fbit y +
        χ g * ObeliskV6.Bridges.WilsonLift.mbit y) %
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.fbit_law_on

/--
info: def ObeliskV6.Bridges.WilsonChoice.zC : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(1, 4), (5, 1)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonChoice.zC

/--
info: 'ObeliskV6.Bridges.WilsonChoice.zC_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.zC_closed

/--
info: ObeliskV6.Bridges.WilsonChoice.zC_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonChoice.zC).Perm
    ([1, 4, 5] ++ [1, 4, 5])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.zC_closed

/--
info: 'ObeliskV6.Bridges.WilsonChoice.no_self_lift_of_zC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.no_self_lift_of_zC

/--
info: ObeliskV6.Bridges.WilsonChoice.no_self_lift_of_zC (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hχ : ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), χ g ≤ 1)
  (hodd :
    (List.map
            (fun (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
              χ p.fst * χ p.snd)
            ObeliskV6.Bridges.WilsonChoice.zC).sum %
        2 =
      1) :
  ¬ObeliskV6.Bridges.WilsonChoice.SelfLifts χ
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.no_self_lift_of_zC

/--
info: 'ObeliskV6.Bridges.WilsonChoice.a_no_self_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.a_no_self_lift

/--
info: ObeliskV6.Bridges.WilsonChoice.a_no_self_lift : ¬ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonLift.a
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.a_no_self_lift

/--
info: 'ObeliskV6.Bridges.WilsonChoice.ab_no_self_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.ab_no_self_lift

/--
info: ObeliskV6.Bridges.WilsonChoice.ab_no_self_lift :
  ¬ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonChoice.ab
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.ab_no_self_lift

/--
info: 'ObeliskV6.Bridges.WilsonChoice.b_self_lifts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.b_self_lifts

/--
info: ObeliskV6.Bridges.WilsonChoice.b_self_lifts : ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonLift.b
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.b_self_lifts

/--
info: 'ObeliskV6.Bridges.WilsonChoice.b_unique_self_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.b_unique_self_lift

/--
info: ObeliskV6.Bridges.WilsonChoice.b_unique_self_lift :
  ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonLift.b ∧
    ¬ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonLift.a ∧
      ¬ObeliskV6.Bridges.WilsonChoice.SelfLifts ObeliskV6.Bridges.WilsonChoice.ab
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.b_unique_self_lift

/--
info: 'ObeliskV6.Bridges.WilsonChoice.a_zero_on_H' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.a_zero_on_H

/--
info: ObeliskV6.Bridges.WilsonChoice.a_zero_on_H (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.inH g = true → ObeliskV6.Bridges.WilsonLift.a g = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.a_zero_on_H

/--
info: 'ObeliskV6.Bridges.WilsonChoice.ab_zero_on_J' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.ab_zero_on_J

/--
info: ObeliskV6.Bridges.WilsonChoice.ab_zero_on_J (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.inJ g = true → ObeliskV6.Bridges.WilsonChoice.ab g = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.ab_zero_on_J

/--
info: 'ObeliskV6.Bridges.WilsonChoice.b_unique_on_both_stabilisers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonChoice.b_unique_on_both_stabilisers

/--
info: ObeliskV6.Bridges.WilsonChoice.b_unique_on_both_stabilisers (χ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hχ : ObeliskV6.Bridges.WilsonChoice.IsChar χ)
  (hH : ∃ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), ObeliskV6.Bridges.WilsonLift.inH g = true ∧ χ g ≠ 0)
  (hJ : ∃ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E), ObeliskV6.Bridges.WilsonLift.inJ g = true ∧ χ g ≠ 0)
  (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) : χ g = ObeliskV6.Bridges.WilsonLift.b g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonChoice.b_unique_on_both_stabilisers
