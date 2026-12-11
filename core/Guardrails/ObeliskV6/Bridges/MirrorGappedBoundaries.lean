import ObeliskV6.Bridges.MirrorGappedBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.MirrorGappedBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorGappedBoundaries — `core/ObeliskV6/Bridges/MirrorGappedBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.idx : ObeliskV6.Bridges.MirrorExtension.D → Nat :=
fun (x : ObeliskV6.Bridges.MirrorExtension.D) =>
  ((if x.snd = true then 4 else 0) + if x.fst.fst = true then 2 else 0) + if x.fst.snd = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.idx

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.memM : Nat → ObeliskV6.Bridges.MirrorExtension.D → Bool :=
fun (m : Nat) (x : ObeliskV6.Bridges.MirrorExtension.D) => m.testBit (ObeliskV6.Bridges.MirrorGappedBoundaries.idx x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.memM

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.isSub : Nat → Bool :=
fun (m : Nat) =>
  ObeliskV6.Bridges.MirrorGappedBoundaries.memM m ObeliskV6.Bridges.MirrorExtension.one &&
    ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        !ObeliskV6.Bridges.MirrorGappedBoundaries.memM m a || !ObeliskV6.Bridges.MirrorGappedBoundaries.memM m b ||
          ObeliskV6.Bridges.MirrorGappedBoundaries.memM m (ObeliskV6.Bridges.MirrorExtension.mul a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.isSub

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks : List Nat :=
[1, 3, 5, 9, 15, 17, 105, 129, 153, 255]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.subgroups_complete' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.subgroups_complete

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.subgroups_complete :
  List.filter ObeliskV6.Bridges.MirrorGappedBoundaries.isSub (List.range 256) =
    ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.subgroups_complete

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.L : Nat → List ObeliskV6.Bridges.MirrorExtension.D :=
fun (m : Nat) => List.filter (ObeliskV6.Bridges.MirrorGappedBoundaries.memM m) ObeliskV6.Bridges.MirrorExtension.allD
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.L

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.conjM : ObeliskV6.Bridges.MirrorExtension.D → Nat → Nat :=
fun (g : ObeliskV6.Bridges.MirrorExtension.D) (m : Nat) =>
  List.foldl
    (fun (acc : Nat) (x : ObeliskV6.Bridges.MirrorExtension.D) =>
      acc ||| 1 <<< ObeliskV6.Bridges.MirrorGappedBoundaries.idx (ObeliskV6.Bridges.MirrorTwoCategory.conj g x))
    0 (ObeliskV6.Bridges.MirrorGappedBoundaries.L m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.conjM

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.rep : Nat → Nat :=
fun (m : Nat) =>
  List.foldl min m
    (List.map (fun (g : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorGappedBoundaries.conjM g m)
      ObeliskV6.Bridges.MirrorExtension.allD)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.rep

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.conjugacy_classes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.conjugacy_classes

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.conjugacy_classes :
  (List.map ObeliskV6.Bridges.MirrorGappedBoundaries.rep ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks).eraseDups =
      [1, 3, 9, 15, 17, 105, 153, 255] ∧
    ObeliskV6.Bridges.MirrorGappedBoundaries.rep 5 = 3 ∧ ObeliskV6.Bridges.MirrorGappedBoundaries.rep 129 = 17
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.conjugacy_classes

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks : List Nat :=
[1, 3, 5, 9, 17, 105, 129, 153]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.free_and_obstructed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.free_and_obstructed

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.free_and_obstructed :
  List.filter (fun (m : Nat) => !ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains m)
        ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks =
      [15, 255] ∧
    ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.all ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks.contains =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.free_and_obstructed

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.C4support : List
  (ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D) :=
[(((false, false), false), ((false, false), false), (false, true), true),
  (((false, false), false), ((false, false), false), (true, true), false),
  (((false, false), false), ((false, true), true), (true, false), true),
  (((false, false), false), ((false, true), true), (true, true), false),
  (((false, false), false), ((true, false), true), (true, false), true),
  (((false, false), false), ((true, false), true), (true, true), false),
  (((false, false), false), ((true, true), false), (false, true), true),
  (((false, false), false), ((true, true), false), (true, true), false),
  (((false, true), true), ((false, false), false), (false, true), true),
  (((false, true), true), ((false, false), false), (true, true), false),
  (((false, true), true), ((true, false), true), (false, true), true),
  (((false, true), true), ((true, false), true), (true, true), false),
  (((false, true), true), ((true, true), false), (false, true), true),
  (((false, true), true), ((true, true), false), (true, true), false),
  (((true, false), true), ((false, false), false), (false, true), true),
  (((true, false), true), ((false, false), false), (true, true), false),
  (((true, false), true), ((false, true), true), (false, true), true),
  (((true, false), true), ((false, true), true), (true, true), false),
  (((true, false), true), ((true, false), true), (false, true), true),
  (((true, false), true), ((true, false), true), (true, true), false),
  (((true, true), false), ((false, false), false), (false, true), true),
  (((true, true), false), ((false, false), false), (true, true), false),
  (((true, true), false), ((false, true), true), (false, true), true),
  (((true, true), false), ((false, true), true), (true, true), false)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.C4support

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.beta : Nat →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (m : Nat) (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  if (m == 105 && ObeliskV6.Bridges.MirrorGappedBoundaries.C4support.contains (a, b, c)) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.beta

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised (m : Nat) :
  m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks →
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                  d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                    (ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d -
                          ObeliskV6.Bridges.MirrorExtension.d4 (ObeliskV6.Bridges.MirrorGappedBoundaries.beta m) a b c
                            d) %
                        2 =
                      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun
    (B :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (a b c d : ObeliskV6.Bridges.MirrorExtension.D) =>
  B b c d - B (ObeliskV6.Bridges.MirrorExtension.mul a b) c d + B a (ObeliskV6.Bridges.MirrorExtension.mul b c) d -
      B a b (ObeliskV6.Bridges.MirrorExtension.mul c d) +
    B a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised_Q

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised_Q (m : Nat)
  (hm : m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks) :
  ∃ (B :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                  d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                    ∃ (n : Int),
                      (↑(ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d) : Rat) / 2 -
                          ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q B a b c d =
                        (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.trivialised_Q

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.K_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.K_obstructed

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.K_obstructed :
  ¬∃ (B :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
      ∀ (a b c d : ObeliskV6.Bridges.MirrorExtension.D),
        ObeliskV6.Bridges.MirrorGappedBoundaries.memM 15 a = true →
          ObeliskV6.Bridges.MirrorGappedBoundaries.memM 15 b = true →
            ObeliskV6.Bridges.MirrorGappedBoundaries.memM 15 c = true →
              ObeliskV6.Bridges.MirrorGappedBoundaries.memM 15 d = true →
                ∃ (n : Int),
                  (↑(ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d) : Rat) / 2 -
                      ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q B a b c d =
                    (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.K_obstructed

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.D8_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.D8_obstructed

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.D8_obstructed :
  ¬∃ (B :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
      ∀ (a b c d : ObeliskV6.Bridges.MirrorExtension.D),
        ObeliskV6.Bridges.MirrorGappedBoundaries.memM 255 a = true →
          ObeliskV6.Bridges.MirrorGappedBoundaries.memM 255 b = true →
            ObeliskV6.Bridges.MirrorGappedBoundaries.memM 255 c = true →
              ObeliskV6.Bridges.MirrorGappedBoundaries.memM 255 d = true →
                ∃ (n : Int),
                  (↑(ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d) : Rat) / 2 -
                      ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q B a b c d =
                    (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.D8_obstructed

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.centL : Nat →
  ObeliskV6.Bridges.MirrorExtension.D → List ObeliskV6.Bridges.MirrorExtension.D :=
fun (m : Nat) (g : ObeliskV6.Bridges.MirrorExtension.D) =>
  List.filter
    (fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.mul g a == ObeliskV6.Bridges.MirrorExtension.mul a g)
    (ObeliskV6.Bridges.MirrorGappedBoundaries.L m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.centL

/--
info: def ObeliskV6.Bridges.MirrorGappedBoundaries.eta : Nat →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (m : Nat) (g a b : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorGappedBoundaries.beta m g a b - ObeliskV6.Bridges.MirrorGappedBoundaries.beta m a g b +
    ObeliskV6.Bridges.MirrorGappedBoundaries.beta m a b g
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorGappedBoundaries.eta

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.flux_mod2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.flux_mod2

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.flux_mod2 (m : Nat) :
  m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks →
    ∀ (g : ObeliskV6.Bridges.MirrorExtension.D),
      g ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
          a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
            ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
              b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
                ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
                  c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
                    (ObeliskV6.Bridges.MirrorFluxSectors.insertFlux g a b c -
                          ObeliskV6.Bridges.MirrorExtension.d3 (ObeliskV6.Bridges.MirrorGappedBoundaries.eta m g) a b
                            c) %
                        2 =
                      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.flux_mod2

/--
info: 'ObeliskV6.Bridges.MirrorGappedBoundaries.boundary_fluxes_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorGappedBoundaries.boundary_fluxes_vanish

/--
info: ObeliskV6.Bridges.MirrorGappedBoundaries.boundary_fluxes_vanish (m : Nat)
  (hm : m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks) (g : ObeliskV6.Bridges.MirrorExtension.D)
  (hg : g ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m) :
  ∃ (B : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.centL m g →
                ∃ (n : Int),
                  (↑(ObeliskV6.Bridges.MirrorFluxSectors.insertFlux g a b c) : Rat) / 2 -
                      ObeliskV6.Bridges.MirrorFlux.cob B a b c =
                    (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorGappedBoundaries.boundary_fluxes_vanish
