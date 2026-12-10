import ObeliskV6.Bridges.OneFormSandwich

/-! # Guard entries for `ObeliskV6.Bridges.OneFormSandwich`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.OneFormSandwich — `core/ObeliskV6/Bridges/OneFormSandwich.lean` -/

/--
info: def ObeliskV6.Bridges.OneFormSandwich.qf : ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.LadderFive.om a a % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneFormSandwich.qf

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.q_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.q_values

/--
info: ObeliskV6.Bridges.OneFormSandwich.q_values :
  ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gX = 0 ∧
    ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gZ = 0 ∧
      ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gXZ = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.q_values

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.q_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.q_refines

/--
info: ObeliskV6.Bridges.OneFormSandwich.q_refines :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        (ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Cocycles.Z2xZ2.add a b) -
                  ObeliskV6.Bridges.OneFormSandwich.qf a -
                ObeliskV6.Bridges.OneFormSandwich.qf b -
              ObeliskV6.Bridges.LadderSurface.chi a b) %
            2 ==
          0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.q_refines

/--
info: def ObeliskV6.Bridges.OneFormSandwich.chiLagr : List ObeliskV6.Cocycles.Z2xZ2.G :=
List.filter
  (fun (u : ObeliskV6.Cocycles.Z2xZ2.G) =>
    u != ObeliskV6.Cocycles.Z2xZ2.zero && ObeliskV6.Bridges.LadderSurface.chi u u == 0)
  ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneFormSandwich.chiLagr

/--
info: def ObeliskV6.Bridges.OneFormSandwich.quadLagr : List ObeliskV6.Cocycles.Z2xZ2.G :=
List.filter
  (fun (u : ObeliskV6.Cocycles.Z2xZ2.G) =>
    u != ObeliskV6.Cocycles.Z2xZ2.zero && ObeliskV6.Bridges.LadderSurface.chi u u == 0 &&
      ObeliskV6.Bridges.OneFormSandwich.qf u == 0)
  ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneFormSandwich.quadLagr

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.chi_lagrangians' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.chi_lagrangians

/--
info: ObeliskV6.Bridges.OneFormSandwich.chi_lagrangians :
  ObeliskV6.Bridges.OneFormSandwich.chiLagr =
      [ObeliskV6.Bridges.LadderBoundaries.gX, ObeliskV6.Bridges.LadderBoundaries.gZ,
        ObeliskV6.Bridges.LadderBoundaries.gXZ] ∧
    ObeliskV6.Cocycles.Z2xZ2.allG.length = 2 * 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.chi_lagrangians

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.quadratic_lagrangians' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.quadratic_lagrangians

/--
info: ObeliskV6.Bridges.OneFormSandwich.quadratic_lagrangians :
  ObeliskV6.Bridges.OneFormSandwich.quadLagr =
    [ObeliskV6.Bridges.LadderBoundaries.gX, ObeliskV6.Bridges.LadderBoundaries.gZ]
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.quadratic_lagrangians

/--
info: def ObeliskV6.Bridges.OneFormSandwich.toN : ObeliskV6.Cocycles.Z2xZ2.G → Nat × Nat :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (if a.fst = true then 1 else 0, if a.snd = true then 1 else 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneFormSandwich.toN

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.matches_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.matches_forms

/--
info: ObeliskV6.Bridges.OneFormSandwich.matches_forms :
  ObeliskV6.Forms.Hyperbolic.lagrangians 2 =
      [[(0, 0), ObeliskV6.Bridges.OneFormSandwich.toN ObeliskV6.Bridges.LadderBoundaries.gX],
        [(0, 0), ObeliskV6.Bridges.OneFormSandwich.toN ObeliskV6.Bridges.LadderBoundaries.gZ]] ∧
    ObeliskV6.Forms.Bilinear.spinLagrangians 2 =
        [[(0, 0), ObeliskV6.Bridges.OneFormSandwich.toN ObeliskV6.Bridges.LadderBoundaries.gXZ]] ∧
      (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Forms.Bilinear.bil2 (ObeliskV6.Bridges.OneFormSandwich.toN a)
                  (ObeliskV6.Bridges.OneFormSandwich.toN b) ==
                (ObeliskV6.Bridges.LadderSurface.chi a b == 0)) =
          true ∧
        ObeliskV6.Forms.Bilinear.bilinearIsotropic2.length = ObeliskV6.Bridges.OneFormSandwich.chiLagr.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.matches_forms

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.swap_preserves_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.swap_preserves_both

/--
info: ObeliskV6.Bridges.OneFormSandwich.swap_preserves_both :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Bridges.LadderSurface.swap a)
              (ObeliskV6.Bridges.LadderSurface.swap b) ==
            ObeliskV6.Bridges.LadderSurface.chi a b) =
      true ∧
    (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Bridges.LadderSurface.swap a) ==
          ObeliskV6.Bridges.OneFormSandwich.qf a) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.swap_preserves_both

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.cycle_preserves_chi_not_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.cycle_preserves_chi_not_q

/--
info: ObeliskV6.Bridges.OneFormSandwich.cycle_preserves_chi_not_q :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Bridges.LadderSurface.cycle a)
              (ObeliskV6.Bridges.LadderSurface.cycle b) ==
            ObeliskV6.Bridges.LadderSurface.chi a b) =
      true ∧
    ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Bridges.LadderSurface.cycle ObeliskV6.Bridges.LadderBoundaries.gZ) ≠
      ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.cycle_preserves_chi_not_q

/--
info: 'ObeliskV6.Bridges.OneFormSandwich.s3_relations' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneFormSandwich.s3_relations

/--
info: ObeliskV6.Bridges.OneFormSandwich.s3_relations :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.LadderSurface.swap (ObeliskV6.Bridges.LadderSurface.swap a) == a) =
      true ∧
    (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSurface.cycle
              (ObeliskV6.Bridges.LadderSurface.cycle (ObeliskV6.Bridges.LadderSurface.cycle a)) ==
            a) =
        true ∧
      ObeliskV6.Bridges.LadderSurface.cycle
            (ObeliskV6.Bridges.LadderSurface.cycle ObeliskV6.Bridges.LadderBoundaries.gX) ≠
          ObeliskV6.Bridges.LadderBoundaries.gX ∧
        (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Bridges.LadderSurface.swap
                (ObeliskV6.Bridges.LadderSurface.cycle (ObeliskV6.Bridges.LadderSurface.swap a)) ==
              ObeliskV6.Bridges.LadderSurface.cycle (ObeliskV6.Bridges.LadderSurface.cycle a)) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneFormSandwich.s3_relations
