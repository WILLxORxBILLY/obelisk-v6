import ObeliskV6.Bridges.ThreeSums

/-! # Guard entries for `ObeliskV6.Bridges.ThreeSums`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ThreeSums — `core/ObeliskV6/Bridges/ThreeSums.lean` -/

/--
info: 'ObeliskV6.Bridges.ThreeSums.pairs_sumTo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ThreeSums.pairs_sumTo_eq

/--
info: ObeliskV6.Bridges.ThreeSums.pairs_sumTo_eq (n : Nat) (f : Nat → Rat) : Obelisk.sumTo n f = ObeliskV6.Sums.S n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.ThreeSums.pairs_sumTo_eq

/--
info: 'ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast

/--
info: ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast (f : Nat → Nat) (n : Nat) :
  (↑(ObeliskV6.Fusion.sumTo f n) : Rat) = ObeliskV6.Sums.S n fun (i : Nat) => (↑(f i) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast

/--
info: 'ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast_int' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast_int

/--
info: ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast_int (f : Nat → Nat) (n : Nat) :
  (↑(ObeliskV6.Fusion.sumTo f n) : Int) = ObeliskV6.Sums.S n fun (i : Nat) => (↑(f i) : Int)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ThreeSums.fusion_sumTo_cast_int

/--
info: 'ObeliskV6.Bridges.ThreeSums.convolution_S_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ThreeSums.convolution_S_eq

/--
info: ObeliskV6.Bridges.ThreeSums.convolution_S_eq {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α) :
  ObeliskV6.Fusion.Convolution.S n f = ObeliskV6.Sums.S n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.ThreeSums.convolution_S_eq
