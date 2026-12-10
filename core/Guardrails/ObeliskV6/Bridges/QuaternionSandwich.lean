import ObeliskV6.Bridges.QuaternionSandwich

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionSandwich`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionSandwich — `core/ObeliskV6/Bridges/QuaternionSandwich.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.ω : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat :=
ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.c3
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.ω

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.memQ : Fin 256 → ObeliskV6.Bridges.QuaternionClass.Q → Bool :=
fun (s : Fin 256) (g : ObeliskV6.Bridges.QuaternionClass.Q) => (↑s : Nat).testBit (↑g : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.memQ

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.isSub : Fin 256 → Bool :=
fun (s : Fin 256) =>
  ObeliskV6.Bridges.QuaternionSandwich.memQ s 0 &&
    (List.finRange 8).all fun (a : Fin 8) =>
      (List.finRange 8).all fun (b : Fin 8) =>
        !(ObeliskV6.Bridges.QuaternionSandwich.memQ s a && ObeliskV6.Bridges.QuaternionSandwich.memQ s b) ||
          ObeliskV6.Bridges.QuaternionSandwich.memQ s (ObeliskV6.Bridges.QuaternionClass.mul a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.isSub

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.isAb : Fin 256 → Bool :=
fun (s : Fin 256) =>
  (List.finRange 8).all fun (a : Fin 8) =>
    (List.finRange 8).all fun (b : Fin 8) =>
      !(ObeliskV6.Bridges.QuaternionSandwich.memQ s a && ObeliskV6.Bridges.QuaternionSandwich.memQ s b) ||
        decide (ObeliskV6.Bridges.QuaternionClass.mul a b = ObeliskV6.Bridges.QuaternionClass.mul b a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.isAb

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.full : Fin 256 :=
⟨255, ObeliskV6.Bridges.QuaternionSandwich.full._proof_1⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.full

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.proper_abelian' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.proper_abelian

/--
info: ObeliskV6.Bridges.QuaternionSandwich.proper_abelian (s : Fin 256) :
  ObeliskV6.Bridges.QuaternionSandwich.isSub s = true →
    s ≠ ObeliskV6.Bridges.QuaternionSandwich.full → ObeliskV6.Bridges.QuaternionSandwich.isAb s = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.proper_abelian

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.full_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.full_all

/--
info: ObeliskV6.Bridges.QuaternionSandwich.full_all (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionSandwich.memQ ObeliskV6.Bridges.QuaternionSandwich.full g = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.full_all

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.isSub_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.isSub_iff

/--
info: ObeliskV6.Bridges.QuaternionSandwich.isSub_iff (s : Fin 256) :
  ObeliskV6.Cited.DijkgraafWitten.IsSubgroup ⋯ ObeliskV6.Bridges.QuaternionClass.mul
      (ObeliskV6.Bridges.QuaternionSandwich.memQ s) ↔
    ObeliskV6.Bridges.QuaternionSandwich.isSub s = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.isSub_iff

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.δ2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.δ2_one

/--
info: ObeliskV6.Bridges.QuaternionSandwich.δ2_one
  (η : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat)
  (g h k : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.mul ObeliskV6.Bridges.QuaternionClass.one η g h
      k =
    η h k - η (ObeliskV6.Bridges.QuaternionClass.mul g h) k + η g (ObeliskV6.Bridges.QuaternionClass.mul h k) - η g h
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.δ2_one

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.trivialOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.trivialOn_iff

/--
info: ObeliskV6.Bridges.QuaternionSandwich.trivialOn_iff (s : Fin 256)
  (hs : ObeliskV6.Bridges.QuaternionSandwich.isSub s = true) :
  ObeliskV6.Cited.DijkgraafWitten.TrivialOn ObeliskV6.Bridges.QuaternionClass.mul ObeliskV6.Bridges.QuaternionSandwich.ω
      (ObeliskV6.Bridges.QuaternionSandwich.memQ s) ↔
    s ≠ ObeliskV6.Bridges.QuaternionSandwich.full
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.trivialOn_iff

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.untwisted_trivialOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.untwisted_trivialOn

/--
info: ObeliskV6.Bridges.QuaternionSandwich.untwisted_trivialOn (H : ObeliskV6.Bridges.QuaternionClass.Q → Bool) :
  ObeliskV6.Cited.DijkgraafWitten.TrivialOn ObeliskV6.Bridges.QuaternionClass.mul (fun (x x_1 x_2 : Fin 8) => 0) H
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.untwisted_trivialOn

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.boundaries

/--
info: ObeliskV6.Bridges.QuaternionSandwich.boundaries (hasT hasU : (ObeliskV6.Bridges.QuaternionClass.Q → Bool) → Prop)
  (hT :
    ObeliskV6.Cited.DijkgraafWitten.ModuleCategories ⋯ ObeliskV6.Bridges.QuaternionClass.mul
      ObeliskV6.Bridges.QuaternionSandwich.ω hasT)
  (hU :
    ObeliskV6.Cited.DijkgraafWitten.ModuleCategories ⋯ ObeliskV6.Bridges.QuaternionClass.mul
      (fun (x x_1 x_2 : Fin 8) => 0) hasU) :
  (∀ (s : Fin 256),
      ObeliskV6.Bridges.QuaternionSandwich.isSub s = true →
        ObeliskV6.Bridges.QuaternionSandwich.isAb s = true →
          hasT (ObeliskV6.Bridges.QuaternionSandwich.memQ s) ∧ hasU (ObeliskV6.Bridges.QuaternionSandwich.memQ s)) ∧
    hasU (ObeliskV6.Bridges.QuaternionSandwich.memQ ObeliskV6.Bridges.QuaternionSandwich.full) ∧
      ¬hasT (ObeliskV6.Bridges.QuaternionSandwich.memQ ObeliskV6.Bridges.QuaternionSandwich.full)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.boundaries

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.inv : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => if (↑g : Nat) % 4 = 0 then g else ⟨((↑g : Nat) + 4) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.inv

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.inv_spec' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.inv_spec

/--
info: ObeliskV6.Bridges.QuaternionSandwich.inv_spec (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul g (ObeliskV6.Bridges.QuaternionSandwich.inv g) = 0 ∧
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionSandwich.inv g) g = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.inv_spec

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.betaNum : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (a h g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  ObeliskV6.Bridges.QuaternionClass.c3 a h g +
      ObeliskV6.Bridges.QuaternionClass.c3 h
        (ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionSandwich.inv h)
          (ObeliskV6.Bridges.QuaternionClass.mul a h))
        g +
    ObeliskV6.Bridges.QuaternionClass.c3 h g
      (ObeliskV6.Bridges.QuaternionClass.mul
        (ObeliskV6.Bridges.QuaternionSandwich.inv (ObeliskV6.Bridges.QuaternionClass.mul h g))
        (ObeliskV6.Bridges.QuaternionClass.mul a (ObeliskV6.Bridges.QuaternionClass.mul h g)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.betaNum

/--
info: def ObeliskV6.Bridges.QuaternionSandwich.εnum : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (a c : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if (↑a : Nat) = 3 then (↑c : Nat) / 4
  else if (↑a : Nat) = 7 then if (↑c : Nat) = 3 ∨ (↑c : Nat) = 4 then 1 else 0 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSandwich.εnum

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.εnum_check' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.εnum_check

/--
info: ObeliskV6.Bridges.QuaternionSandwich.εnum_check (a h g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul h a = ObeliskV6.Bridges.QuaternionClass.mul a h →
    ObeliskV6.Bridges.QuaternionClass.mul g a = ObeliskV6.Bridges.QuaternionClass.mul a g →
      (ObeliskV6.Bridges.QuaternionSandwich.betaNum a h g + ObeliskV6.Bridges.QuaternionSandwich.εnum a h +
              ObeliskV6.Bridges.QuaternionSandwich.εnum a g +
            ObeliskV6.Bridges.QuaternionSandwich.εnum a (ObeliskV6.Bridges.QuaternionClass.mul h g)) %
          2 =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.εnum_check

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.εnum_self' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.εnum_self

/--
info: ObeliskV6.Bridges.QuaternionSandwich.εnum_self (a : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionSandwich.εnum a a = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.εnum_self

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.lift_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.lift_beta

/--
info: ObeliskV6.Bridges.QuaternionSandwich.lift_beta (x y z e1 e2 e3 : Nat) (h : (x + y + z + e1 + e2 + e3) % 2 = 0) :
  ∃ (m : Int),
    (↑x : Rat) / 2 - (↑y : Rat) / 2 + (↑z : Rat) / 2 - ((↑e1 : Rat) / 2 + (↑e2 : Rat) / 2 - (↑e3 : Rat) / 2) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.lift_beta

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.beta_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.beta_trivial

/--
info: ObeliskV6.Bridges.QuaternionSandwich.beta_trivial (a : ObeliskV6.Bridges.QuaternionClass.Q) :
  ∃ (ε : ObeliskV6.Bridges.QuaternionClass.Q → Rat),
    ε a = 0 ∧
      ∀ (h g : ObeliskV6.Bridges.QuaternionClass.Q),
        ObeliskV6.Bridges.QuaternionClass.mul h a = ObeliskV6.Bridges.QuaternionClass.mul a h →
          ObeliskV6.Bridges.QuaternionClass.mul g a = ObeliskV6.Bridges.QuaternionClass.mul a g →
            ∃ (m : Int),
              ObeliskV6.Cited.DijkgraafWitten.cgrBeta ObeliskV6.Bridges.QuaternionClass.mul
                    ObeliskV6.Bridges.QuaternionSandwich.inv ObeliskV6.Bridges.QuaternionSandwich.ω a h g -
                  (ε h + ε g - ε (ObeliskV6.Bridges.QuaternionClass.mul h g)) =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.beta_trivial

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.beta_central_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.beta_central_zero

/--
info: ObeliskV6.Bridges.QuaternionSandwich.beta_central_zero (h g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionSandwich.betaNum 0 h g % 2 = 0 ∧
    ObeliskV6.Bridges.QuaternionSandwich.betaNum 4 h g % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.beta_central_zero

/--
info: 'ObeliskV6.Bridges.QuaternionSandwich.central_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSandwich.central_rigid

/--
info: ObeliskV6.Bridges.QuaternionSandwich.central_rigid (a : ObeliskV6.Bridges.QuaternionClass.Q) (ha : a = 0 ∨ a = 4)
  (ε : ObeliskV6.Bridges.QuaternionClass.Q → Rat)
  (hε :
    ∀ (h g : ObeliskV6.Bridges.QuaternionClass.Q),
      ∃ (m : Int),
        ObeliskV6.Cited.DijkgraafWitten.cgrBeta ObeliskV6.Bridges.QuaternionClass.mul
              ObeliskV6.Bridges.QuaternionSandwich.inv ObeliskV6.Bridges.QuaternionSandwich.ω a h g -
            (ε h + ε g - ε (ObeliskV6.Bridges.QuaternionClass.mul h g)) =
          (↑m : Rat)) :
  ∃ (m : Int), ε a = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSandwich.central_rigid
