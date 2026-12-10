import ObeliskV6.Cocycles.OrderThree

/-! # Guard entries for `ObeliskV6.Cocycles.OrderThree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `ObeliskV6/Cocycles/OrderThree.lean` -/

/--
info: def ObeliskV6.Cocycles.OrderThree.par : Bool → Bool → Bool → Int :=
fun (a b c : Bool) => if (a ^^ b ^^ c) = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.par

/--
info: 'ObeliskV6.Cocycles.OrderThree.pairwise_kernel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.pairwise_kernel

/--
info: ObeliskV6.Cocycles.OrderThree.pairwise_kernel (f : Bool → Bool → Bool → Int)
  (h12 : ∀ (a b : Bool), f a b false + f a b true = 0) (h13 : ∀ (a c : Bool), f a false c + f a true c = 0)
  (h23 : ∀ (b c : Bool), f false b c + f true b c = 0) (a b c : Bool) :
  f a b c = ObeliskV6.Cocycles.OrderThree.par a b c * f false false false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.pairwise_kernel

/--
info: 'ObeliskV6.Cocycles.OrderThree.parity_in_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.parity_in_kernel

/--
info: ObeliskV6.Cocycles.OrderThree.parity_in_kernel :
  (∀ (a b : Bool), ObeliskV6.Cocycles.OrderThree.par a b false + ObeliskV6.Cocycles.OrderThree.par a b true = 0) ∧
    (∀ (a c : Bool), ObeliskV6.Cocycles.OrderThree.par a false c + ObeliskV6.Cocycles.OrderThree.par a true c = 0) ∧
      ∀ (b c : Bool), ObeliskV6.Cocycles.OrderThree.par false b c + ObeliskV6.Cocycles.OrderThree.par true b c = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.parity_in_kernel

/--
info: def ObeliskV6.Cocycles.OrderThree.uniform : Bool → Bool → Bool → Nat :=
fun (x x_1 x_2 : Bool) => 1
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.uniform

/--
info: def ObeliskV6.Cocycles.OrderThree.xorW : Bool → Bool → Bool → Nat :=
fun (a b c : Bool) => if (c == (a ^^ b)) = true then 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.xorW

/--
info: 'ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind

/--
info: ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind :
  (∀ (a b : Bool),
      ObeliskV6.Cocycles.OrderThree.uniform a b false + ObeliskV6.Cocycles.OrderThree.uniform a b true =
        ObeliskV6.Cocycles.OrderThree.xorW a b false + ObeliskV6.Cocycles.OrderThree.xorW a b true) ∧
    (∀ (a c : Bool),
        ObeliskV6.Cocycles.OrderThree.uniform a false c + ObeliskV6.Cocycles.OrderThree.uniform a true c =
          ObeliskV6.Cocycles.OrderThree.xorW a false c + ObeliskV6.Cocycles.OrderThree.xorW a true c) ∧
      ∀ (b c : Bool),
        ObeliskV6.Cocycles.OrderThree.uniform false b c + ObeliskV6.Cocycles.OrderThree.uniform true b c =
          ObeliskV6.Cocycles.OrderThree.xorW false b c + ObeliskV6.Cocycles.OrderThree.xorW true b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind

/--
info: 'ObeliskV6.Cocycles.OrderThree.xor_triple_differs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.xor_triple_differs

/--
info: ObeliskV6.Cocycles.OrderThree.xor_triple_differs :
  ObeliskV6.Cocycles.OrderThree.uniform false false true ≠ ObeliskV6.Cocycles.OrderThree.xorW false false true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.xor_triple_differs

/--
info: def ObeliskV6.Cocycles.OrderThree.chi : Bool → Bool → Bool → Bool :=
fun (c12 c23 c31 : Bool) => c12 ^^ c23 ^^ c31
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.chi

/--
info: def ObeliskV6.Cocycles.OrderThree.flip : Bool → Bool → Bool → Bool :=
fun (gi gj c : Bool) => c ^^ gi ^^ gj
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.flip

/--
info: 'ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant

/--
info: ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant (g1 g2 g3 c12 c23 c31 : Bool) :
  ObeliskV6.Cocycles.OrderThree.chi (ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12)
      (ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23) (ObeliskV6.Cocycles.OrderThree.flip g3 g1 c31) =
    ObeliskV6.Cocycles.OrderThree.chi c12 c23 c31
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant

/--
info: 'ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial

/--
info: ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial (c12 c23 : Bool) :
  ∃ (g1 : Bool),
    ∃ (g2 : Bool),
      ∃ (g3 : Bool),
        ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12 = false ∧ ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23 = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial

/--
info: 'ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial

/--
info: ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial (c12 c23 c31 : Bool) :
  ObeliskV6.Cocycles.OrderThree.chi c12 c23 c31 = true →
    ¬∃ (g1 : Bool),
        ∃ (g2 : Bool),
          ∃ (g3 : Bool),
            ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12 = false ∧
              ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23 = false ∧
                ObeliskV6.Cocycles.OrderThree.flip g3 g1 c31 = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial
