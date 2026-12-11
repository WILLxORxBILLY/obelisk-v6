import ObeliskV6.Bridges.QuaternionFieldAnomaly

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionFieldAnomaly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionFieldAnomaly — `core/ObeliskV6/Bridges/QuaternionFieldAnomaly.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionFieldAnomaly.s : ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if (↑g : Nat) = 1 ∨ (↑g : Nat) = 2 ∨ (↑g : Nat) = 3 ∨ (↑g : Nat) = 4 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldAnomaly.s

/--
info: 'ObeliskV6.Bridges.QuaternionFieldAnomaly.w2_dies' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldAnomaly.w2_dies

/--
info: ObeliskV6.Bridges.QuaternionFieldAnomaly.w2_dies (g h : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.x h +
                ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.y h +
              ObeliskV6.Bridges.QuaternionClass.y g * ObeliskV6.Bridges.QuaternionClass.y h +
            ObeliskV6.Bridges.QuaternionFieldAnomaly.s h +
          ObeliskV6.Bridges.QuaternionFieldAnomaly.s (ObeliskV6.Bridges.QuaternionClass.mul g h) +
        ObeliskV6.Bridges.QuaternionFieldAnomaly.s g) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldAnomaly.w2_dies

/--
info: def ObeliskV6.Bridges.QuaternionFieldAnomaly.sym : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionClass.Q) =>
  (ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.y h +
      ObeliskV6.Bridges.QuaternionClass.y g * ObeliskV6.Bridges.QuaternionClass.y h) *
    ObeliskV6.Bridges.QuaternionClass.y k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldAnomaly.sym

/--
info: def ObeliskV6.Bridges.QuaternionFieldAnomaly.sy : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Q) =>
  ObeliskV6.Bridges.QuaternionFieldAnomaly.s g * ObeliskV6.Bridges.QuaternionClass.y h
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldAnomaly.sy

/--
info: 'ObeliskV6.Bridges.QuaternionFieldAnomaly.beta_symbols' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldAnomaly.beta_symbols

/--
info: ObeliskV6.Bridges.QuaternionFieldAnomaly.beta_symbols (g h k : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.QuaternionClass.c3 g h k + ObeliskV6.Bridges.QuaternionFieldAnomaly.sym g h k +
              ObeliskV6.Bridges.QuaternionFieldAnomaly.sy h k +
            ObeliskV6.Bridges.QuaternionFieldAnomaly.sy (ObeliskV6.Bridges.QuaternionClass.mul g h) k +
          ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g (ObeliskV6.Bridges.QuaternionClass.mul h k) +
        ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldAnomaly.beta_symbols

/--
info: 'ObeliskV6.Bridges.QuaternionFieldAnomaly.constant_split' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldAnomaly.constant_split

/--
info: ObeliskV6.Bridges.QuaternionFieldAnomaly.constant_split :
  ObeliskV6.Cited.QuaternionEmbedding.classSign [(1, 0, 1, 0)] = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldAnomaly.constant_split

/--
info: 'ObeliskV6.Bridges.QuaternionFieldAnomaly.sym_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldAnomaly.sym_pairing

/--
info: ObeliskV6.Bridges.QuaternionFieldAnomaly.sym_pairing :
  ObeliskV6.Bridges.QuaternionClass.pair3
      (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionFieldAnomaly.sym)
      ObeliskV6.Bridges.QuaternionClass.cyc =
    -3 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldAnomaly.sym_pairing

/--
info: 'ObeliskV6.Bridges.QuaternionFieldAnomaly.symbol_class_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldAnomaly.symbol_class_nonzero

/--
info: ObeliskV6.Bridges.QuaternionFieldAnomaly.symbol_class_nonzero :
  ¬∃ (η : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionFieldAnomaly.sym g h k -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.mul
                ObeliskV6.Bridges.QuaternionClass.one η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldAnomaly.symbol_class_nonzero
