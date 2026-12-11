import ObeliskV6.Bridges.QuaternionStateSpace

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionStateSpace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionStateSpace — `core/ObeliskV6/Bridges/QuaternionStateSpace.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionStateSpace.cent : ObeliskV6.Bridges.QuaternionFourClass.G ×
    ObeliskV6.Bridges.QuaternionFourClass.G →
  List ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
  List.filter
    (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
      ObeliskV6.Bridges.QuaternionFourClass.gmul g p.fst == ObeliskV6.Bridges.QuaternionFourClass.gmul p.fst g &&
        ObeliskV6.Bridges.QuaternionFourClass.gmul g p.snd == ObeliskV6.Bridges.QuaternionFourClass.gmul p.snd g)
    (List.finRange 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionStateSpace.cent

/--
info: def ObeliskV6.Bridges.QuaternionStateSpace.phaseSum : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G → Int :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
  (List.map
      (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
        ObeliskV6.Bridges.QuaternionPartitionFunction.phase w
          (ObeliskV6.Bridges.QuaternionFourClass.crossL g
            (ObeliskV6.Bridges.QuaternionPartitionFunction.push p ObeliskV6.Bridges.QuaternionClass.cyc)))
      (ObeliskV6.Bridges.QuaternionStateSpace.cent p)).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionStateSpace.phaseSum

/--
info: def ObeliskV6.Bridges.QuaternionStateSpace.abelianImage : ObeliskV6.Bridges.QuaternionFourClass.G ×
    ObeliskV6.Bridges.QuaternionFourClass.G →
  Bool :=
fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionFourClass.gmul p.fst p.snd == ObeliskV6.Bridges.QuaternionFourClass.gmul p.snd p.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionStateSpace.abelianImage

/--
info: 'ObeliskV6.Bridges.QuaternionStateSpace.kept_iff_abelian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionStateSpace.kept_iff_abelian

/--
info: ObeliskV6.Bridges.QuaternionStateSpace.kept_iff_abelian :
  (ObeliskV6.Bridges.QuaternionPartitionFunction.homsG.all
      fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
      ObeliskV6.Bridges.QuaternionStateSpace.phaseSum ObeliskV6.Bridges.QuaternionFourClass.om p ==
        if ObeliskV6.Bridges.QuaternionStateSpace.abelianImage p = true then
          (↑(ObeliskV6.Bridges.QuaternionStateSpace.cent p).length : Int)
        else 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionStateSpace.kept_iff_abelian

/--
info: 'ObeliskV6.Bridges.QuaternionStateSpace.untwisted_all_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionStateSpace.untwisted_all_kept

/--
info: ObeliskV6.Bridges.QuaternionStateSpace.untwisted_all_kept :
  (ObeliskV6.Bridges.QuaternionPartitionFunction.homsG.all
      fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
      ObeliskV6.Bridges.QuaternionStateSpace.phaseSum
          (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) p ==
        (↑(ObeliskV6.Bridges.QuaternionStateSpace.cent p).length : Int)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionStateSpace.untwisted_all_kept

/--
info: 'ObeliskV6.Bridges.QuaternionStateSpace.nonabelian_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionStateSpace.nonabelian_count

/--
info: ObeliskV6.Bridges.QuaternionStateSpace.nonabelian_count :
  (List.filter
          (fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
            !ObeliskV6.Bridges.QuaternionStateSpace.abelianImage p)
          ObeliskV6.Bridges.QuaternionPartitionFunction.homsG).length =
      96 ∧
    ((List.filter
              (fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
                !ObeliskV6.Bridges.QuaternionStateSpace.abelianImage p)
              ObeliskV6.Bridges.QuaternionPartitionFunction.homsG).all
          fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
          (ObeliskV6.Bridges.QuaternionStateSpace.cent p).length == 4) =
        true ∧
      (List.filter ObeliskV6.Bridges.QuaternionStateSpace.abelianImage
              ObeliskV6.Bridges.QuaternionPartitionFunction.homsG).length =
          16 ∧
        ((List.filter ObeliskV6.Bridges.QuaternionStateSpace.abelianImage
                ObeliskV6.Bridges.QuaternionPartitionFunction.homsG).all
            fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
            (ObeliskV6.Bridges.QuaternionStateSpace.cent p).length == 16) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionStateSpace.nonabelian_count
