import ObeliskV6.Bridges.ClassicalCrossing

/-! # Guard entries for `ObeliskV6.Bridges.ClassicalCrossing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ClassicalCrossing — `core/ObeliskV6/Bridges/ClassicalCrossing.lean` -/

/--
info: def ObeliskV6.Bridges.ClassicalCrossing.onPorts : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α →
        Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → ObeliskV6.Fusion.Crossing.Two α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p q r s : Obelisk.ExteriorField.Port α) (x : ObeliskV6.Fusion.Crossing.Two α) =>
  x.one * (Obelisk.ExteriorField.bracket q r * Obelisk.ExteriorField.bracket p s) +
    x.e * (Obelisk.ExteriorField.bracket p q * Obelisk.ExteriorField.bracket r s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ClassicalCrossing.onPorts

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.classical_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.classical_crossing

/--
info: ObeliskV6.Bridges.ClassicalCrossing.classical_crossing {α : Type} [Lean.Grind.CommRing α]
  (p q r s : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts p q r s (ObeliskV6.Fusion.Crossing.cross 1 1) =
    Obelisk.ExteriorField.bracket p r * Obelisk.ExteriorField.bracket q s
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.classical_crossing

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.classical_crossing_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.classical_crossing_neg

/--
info: ObeliskV6.Bridges.ClassicalCrossing.classical_crossing_neg {α : Type} [Lean.Grind.CommRing α]
  (p q r s : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts p q r s (ObeliskV6.Fusion.Crossing.cross (-1) (-1)) =
    -(Obelisk.ExteriorField.bracket p r * Obelisk.ExteriorField.bracket q s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.classical_crossing_neg

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.deformed_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.deformed_crossing

/--
info: ObeliskV6.Bridges.ClassicalCrossing.deformed_crossing {α : Type} [Lean.Grind.CommRing α] (A B : α)
  (p q r s : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts p q r s (ObeliskV6.Fusion.Crossing.cross A B) =
    A * (Obelisk.ExteriorField.bracket p r * Obelisk.ExteriorField.bracket q s) +
      (B - A) * (Obelisk.ExteriorField.bracket p q * Obelisk.ExteriorField.bracket r s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.deformed_crossing

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions

/--
info: ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions {α : Type} [Lean.Grind.CommRing α] :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts Obelisk.Distinctions.is Obelisk.Distinctions.both
      Obelisk.Distinctions.isNot Obelisk.Distinctions.neither (ObeliskV6.Fusion.Crossing.cross 1 1) =
    Obelisk.ExteriorField.bracket Obelisk.Distinctions.is Obelisk.Distinctions.isNot *
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.both Obelisk.Distinctions.neither
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions_value

/--
info: ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions_value {α : Type} [Lean.Grind.CommRing α] :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts Obelisk.Distinctions.is Obelisk.Distinctions.both
        Obelisk.Distinctions.isNot Obelisk.Distinctions.neither (ObeliskV6.Fusion.Crossing.cross 1 1) =
      2 ∧
    Obelisk.ExteriorField.bracket Obelisk.Distinctions.both Obelisk.Distinctions.isNot *
          Obelisk.ExteriorField.bracket Obelisk.Distinctions.is Obelisk.Distinctions.neither =
        1 ∧
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.is Obelisk.Distinctions.both *
          Obelisk.ExteriorField.bracket Obelisk.Distinctions.isNot Obelisk.Distinctions.neither =
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.crossing_distinctions_value

/--
info: 'ObeliskV6.Bridges.ClassicalCrossing.crossing_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ClassicalCrossing.crossing_linked

/--
info: ObeliskV6.Bridges.ClassicalCrossing.crossing_linked {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] :
  ObeliskV6.Bridges.ClassicalCrossing.onPorts Obelisk.Distinctions.is Obelisk.Distinctions.both
        Obelisk.Distinctions.isNot Obelisk.Distinctions.neither (ObeliskV6.Fusion.Crossing.cross 1 1) =
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.isPair.p Obelisk.Distinctions.isPair.q *
        Obelisk.ExteriorField.bracket Obelisk.Distinctions.bothPair.p Obelisk.Distinctions.bothPair.q ∧
    Obelisk.SharedPorts.Linked Obelisk.Distinctions.isPair Obelisk.Distinctions.bothPair
-/
#guard_msgs in
#check ObeliskV6.Bridges.ClassicalCrossing.crossing_linked
