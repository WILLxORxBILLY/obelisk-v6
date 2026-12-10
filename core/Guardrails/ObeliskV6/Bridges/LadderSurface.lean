import ObeliskV6.Bridges.LadderSurface

/-! # Guard entries for `ObeliskV6.Bridges.LadderSurface`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderSurface — `core/ObeliskV6/Bridges/LadderSurface.lean` -/

/--
info: def ObeliskV6.Bridges.LadderSurface.chi : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.LadderFive.om a b + ObeliskV6.Bridges.LadderFive.om b a) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.chi

/--
info: 'ObeliskV6.Bridges.LadderSurface.chi_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.chi_symmetric

/--
info: ObeliskV6.Bridges.LadderSurface.chi_symmetric :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.LadderSurface.chi a b == ObeliskV6.Bridges.LadderSurface.chi b a) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.chi_symmetric

/--
info: 'ObeliskV6.Bridges.LadderSurface.chi_bicharacter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.chi_bicharacter

/--
info: ObeliskV6.Bridges.LadderSurface.chi_bicharacter :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Cocycles.Z2xZ2.add a b) c ==
              (ObeliskV6.Bridges.LadderSurface.chi a c + ObeliskV6.Bridges.LadderSurface.chi b c) % 2 &&
            ObeliskV6.Bridges.LadderSurface.chi a (ObeliskV6.Cocycles.Z2xZ2.add b c) ==
              (ObeliskV6.Bridges.LadderSurface.chi a b + ObeliskV6.Bridges.LadderSurface.chi a c) % 2) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.chi_bicharacter

/--
info: 'ObeliskV6.Bridges.LadderSurface.chi_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.chi_nondegenerate

/--
info: ObeliskV6.Bridges.LadderSurface.chi_nondegenerate :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      a == ObeliskV6.Cocycles.Z2xZ2.zero ||
        ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.chi a b == 1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.chi_nondegenerate

/--
info: def ObeliskV6.Bridges.LadderSurface.tyRequirement : Prop :=
(ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.LadderSurface.chi a b == ObeliskV6.Bridges.LadderSurface.chi b a) =
    true ∧
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      a == ObeliskV6.Cocycles.Z2xZ2.zero ||
        ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.chi a b == 1) =
    true
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.tyRequirement

/--
info: 'ObeliskV6.Bridges.LadderSurface.ty_requirement_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.ty_requirement_holds

/--
info: ObeliskV6.Bridges.LadderSurface.ty_requirement_holds : ObeliskV6.Bridges.LadderSurface.tyRequirement
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.ty_requirement_holds

/--
info: 'ObeliskV6.Bridges.LadderSurface.ty_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.ty_exists

/--
info: ObeliskV6.Bridges.LadderSurface.ty_exists (exists_ : Bool → Prop)
  (h : ObeliskV6.Cited.HigherDefects.TYClassification ObeliskV6.Bridges.LadderSurface.tyRequirement exists_)
  (ε : Bool) : exists_ ε
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.ty_exists

/--
info: def ObeliskV6.Bridges.LadderSurface.swap : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (a.snd, a.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.swap

/--
info: def ObeliskV6.Bridges.LadderSurface.shear : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (a.fst, a.fst ^^ a.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.shear

/--
info: def ObeliskV6.Bridges.LadderSurface.cycle : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  match a with
  | (false, false) => (false, false)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.cycle

/--
info: def ObeliskV6.Bridges.LadderSurface.mono : Nat →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (i : Nat) (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  have xs := [a, b, c, d];
  if
      (((List.take i xs).all fun (t : ObeliskV6.Cocycles.Z2xZ2.G) => t.fst) &&
          (List.drop i xs).all fun (t : ObeliskV6.Cocycles.Z2xZ2.G) => t.snd) =
        true then
    1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.mono

/--
info: def ObeliskV6.Bridges.LadderSurface.monoSum : Nat →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (mask : Nat) (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  List.foldl (fun (s : Int) (i : Nat) => s + ObeliskV6.Bridges.LadderSurface.mono i a b c d) 0
      (List.filter (fun (i : Nat) => mask.testBit i) (List.range 5)) %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.monoSum

/--
info: def ObeliskV6.Bridges.LadderSurface.corr : Nat →
  List
      (ObeliskV6.Cocycles.Z2xZ2.G ×
        ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (mask : Nat)
    (l :
      List
        (ObeliskV6.Cocycles.Z2xZ2.G ×
          ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G))
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderSurface.monoSum mask a b c d + 2 * if l.contains (a, b, c, d) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.corr

/--
info: def ObeliskV6.Bridges.LadderSurface.preserves : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) →
  (ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
    Bool :=
fun (φ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G)
    (B :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) =>
  ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
    ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (2 *
                    (ObeliskV6.Bridges.LadderFive.c1 (φ a) (φ b) (φ c) (φ d) (φ e) -
                      ObeliskV6.Bridges.LadderFive.c1 a b c d e) -
                  ObeliskV6.Bridges.LadderFive.cob5I B a b c d e) %
                4 ==
              0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.preserves

/--
info: def ObeliskV6.Bridges.LadderSurface.swapB1 : List
  (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[((true, false), (false, true), (false, true), true, true), ((true, false), (false, true), (true, true), false, true),
  ((true, false), (false, true), (true, true), true, false), ((true, false), (false, true), (true, true), true, true),
  ((true, false), (true, false), (false, true), true, true), ((true, false), (true, false), (true, true), true, true),
  ((true, false), (true, true), (false, true), true, false), ((true, false), (true, true), (false, true), true, true),
  ((true, false), (true, true), (true, false), false, true), ((true, false), (true, true), (true, false), true, true),
  ((true, true), (false, true), (false, true), true, false), ((true, true), (false, true), (true, false), true, false),
  ((true, true), (false, true), (true, false), true, true), ((true, true), (false, true), (true, true), false, true),
  ((true, true), (false, true), (true, true), true, false), ((true, true), (false, true), (true, true), true, true),
  ((true, true), (true, false), (false, true), true, true), ((true, true), (true, false), (true, true), true, true),
  ((true, true), (true, true), (true, false), false, true), ((true, true), (true, true), (true, false), true, false)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.swapB1

/--
info: def ObeliskV6.Bridges.LadderSurface.swapMask : Nat :=
0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.swapMask

/--
info: def ObeliskV6.Bridges.LadderSurface.shearB1 : List
  (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[((true, false), (true, false), (false, true), true, true), ((true, false), (true, false), (true, false), true, true),
  ((true, false), (true, true), (false, true), true, false), ((true, false), (true, true), (true, false), false, true),
  ((true, false), (true, true), (true, true), false, true), ((true, false), (true, true), (true, true), true, false),
  ((true, true), (true, false), (false, true), true, true), ((true, true), (true, false), (true, false), true, true),
  ((true, true), (true, true), (false, true), true, false), ((true, true), (true, true), (true, false), false, true),
  ((true, true), (true, true), (true, true), false, true), ((true, true), (true, true), (true, true), true, false)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.shearB1

/--
info: def ObeliskV6.Bridges.LadderSurface.shearMask : Nat :=
8
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.shearMask

/--
info: def ObeliskV6.Bridges.LadderSurface.cycleB1 : List
  (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[((true, false), (false, true), (false, true), true, true), ((true, false), (false, true), (true, true), false, true),
  ((true, false), (true, false), (true, false), true, true), ((true, false), (true, false), (true, true), false, true),
  ((true, false), (true, true), (false, true), true, false), ((true, false), (true, true), (true, false), false, true),
  ((true, false), (true, true), (true, true), false, true), ((true, false), (true, true), (true, true), true, false),
  ((true, true), (false, true), (false, true), true, false), ((true, true), (false, true), (true, true), false, true),
  ((true, true), (false, true), (true, true), true, false), ((true, true), (false, true), (true, true), true, true),
  ((true, true), (true, false), (false, true), true, false), ((true, true), (true, false), (false, true), true, true),
  ((true, true), (true, false), (true, false), true, true), ((true, true), (true, false), (true, true), false, true),
  ((true, true), (true, false), (true, true), true, false), ((true, true), (true, false), (true, true), true, true),
  ((true, true), (true, true), (false, true), true, false), ((true, true), (true, true), (true, false), false, true),
  ((true, true), (true, true), (true, true), false, true), ((true, true), (true, true), (true, true), true, false)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.cycleB1

/--
info: def ObeliskV6.Bridges.LadderSurface.cycleMask : Nat :=
8
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSurface.cycleMask

/--
info: 'ObeliskV6.Bridges.LadderSurface.swap_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.swap_preserves

/--
info: ObeliskV6.Bridges.LadderSurface.swap_preserves :
  ObeliskV6.Bridges.LadderSurface.preserves ObeliskV6.Bridges.LadderSurface.swap
      (ObeliskV6.Bridges.LadderSurface.corr ObeliskV6.Bridges.LadderSurface.swapMask
        ObeliskV6.Bridges.LadderSurface.swapB1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.swap_preserves

/--
info: 'ObeliskV6.Bridges.LadderSurface.shear_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.shear_preserves

/--
info: ObeliskV6.Bridges.LadderSurface.shear_preserves :
  ObeliskV6.Bridges.LadderSurface.preserves ObeliskV6.Bridges.LadderSurface.shear
      (ObeliskV6.Bridges.LadderSurface.corr ObeliskV6.Bridges.LadderSurface.shearMask
        ObeliskV6.Bridges.LadderSurface.shearB1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.shear_preserves

/--
info: 'ObeliskV6.Bridges.LadderSurface.cycle_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.cycle_preserves

/--
info: ObeliskV6.Bridges.LadderSurface.cycle_preserves :
  ObeliskV6.Bridges.LadderSurface.preserves ObeliskV6.Bridges.LadderSurface.cycle
      (ObeliskV6.Bridges.LadderSurface.corr ObeliskV6.Bridges.LadderSurface.cycleMask
        ObeliskV6.Bridges.LadderSurface.cycleB1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.cycle_preserves

/--
info: 'ObeliskV6.Bridges.LadderSurface.swap_on_boundaries' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSurface.swap_on_boundaries

/--
info: ObeliskV6.Bridges.LadderSurface.swap_on_boundaries :
  ObeliskV6.Bridges.LadderSurface.swap ObeliskV6.Bridges.LadderBoundaries.gX = ObeliskV6.Bridges.LadderBoundaries.gZ ∧
    ObeliskV6.Bridges.LadderSurface.swap ObeliskV6.Bridges.LadderBoundaries.gZ = ObeliskV6.Bridges.LadderBoundaries.gX ∧
      ObeliskV6.Bridges.LadderSurface.swap ObeliskV6.Bridges.LadderBoundaries.gXZ =
          ObeliskV6.Bridges.LadderBoundaries.gXZ ∧
        ObeliskV6.Bridges.LadderSurface.cycle ObeliskV6.Bridges.LadderBoundaries.gX =
            ObeliskV6.Bridges.LadderBoundaries.gZ ∧
          ObeliskV6.Bridges.LadderSurface.cycle ObeliskV6.Bridges.LadderBoundaries.gZ =
              ObeliskV6.Bridges.LadderBoundaries.gXZ ∧
            ObeliskV6.Bridges.LadderSurface.cycle ObeliskV6.Bridges.LadderBoundaries.gXZ =
              ObeliskV6.Bridges.LadderBoundaries.gX
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSurface.swap_on_boundaries
