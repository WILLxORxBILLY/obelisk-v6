import ObeliskV6.Bridges.SwapConeBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.SwapConeBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapConeBoundaries — `core/ObeliskV6/Bridges/SwapConeBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.SwapConeBoundaries.q8Mask : Nat :=
255
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapConeBoundaries.q8Mask

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.q8_in_freeMasks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.q8_in_freeMasks

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.q8_in_freeMasks :
  ObeliskV6.Bridges.SwapConeBoundaries.q8Mask ∈ ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.q8_in_freeMasks

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.q8_imgD_and_meetN' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.q8_imgD_and_meetN

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.q8_imgD_and_meetN :
  ObeliskV6.Bridges.SwapGappedBoundaries.imgD ObeliskV6.Bridges.SwapConeBoundaries.q8Mask = 15 ∧
    ObeliskV6.Bridges.SwapConeBoundaries.q8Mask &&& 4369 = 17
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.q8_imgD_and_meetN

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.q8_nappe_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.q8_nappe_obstructed

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.q8_nappe_obstructed : 65535 ∈ ObeliskV6.Bridges.SwapGappedBoundaries.obsMasks
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.q8_nappe_obstructed

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.coneGt_in_q8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.coneGt_in_q8

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.coneGt_in_q8 (s : Bool) (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.SwapConeBoundaries.q8Mask.testBit (↑(ObeliskV6.Bridges.MirrorConeDefect.coneGt s g) : Nat) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.coneGt_in_q8

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.coneGt_eq_iota_toQ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.coneGt_eq_iota_toQ

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.coneGt_eq_iota_toQ (s : Bool) (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  (↑(ObeliskV6.Bridges.MirrorConeDefect.coneGt s g) : Nat) =
    (↑(ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.coneGt_eq_iota_toQ

/--
info: def ObeliskV6.Bridges.SwapConeBoundaries.countInD8Class : Nat → Nat :=
fun (c : Nat) =>
  (List.filter
      (fun (m : Nat) =>
        ObeliskV6.Bridges.MirrorGappedBoundaries.rep (ObeliskV6.Bridges.SwapGappedBoundaries.imgD m) == c)
      ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapConeBoundaries.countInD8Class

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.free_six_classes_counts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.free_six_classes_counts

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.free_six_classes_counts :
  List.map (fun (c : Nat) => (c, ObeliskV6.Bridges.SwapConeBoundaries.countInD8Class c)) [1, 3, 9, 17, 105, 153] =
    [(1, 5), (3, 6), (9, 3), (17, 14), (105, 2), (153, 1)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.free_six_classes_counts

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.free_d8_obstructed_lifts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.free_d8_obstructed_lifts

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.free_d8_obstructed_lifts :
  List.filter
        (fun (m : Nat) =>
          ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 15 || ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 255)
        ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks =
      [255, 26265, 43605, 52275, 16711935, 1721329305] ∧
    (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 15)
            ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
        4 ∧
      (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 255)
            ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
        2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.free_d8_obstructed_lifts

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.free_partition_total' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.free_partition_total

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.free_partition_total :
  List.foldl (fun (x1 x2 : Nat) => x1 + x2) 0
        (List.map ObeliskV6.Bridges.SwapConeBoundaries.countInD8Class [1, 3, 9, 17, 105, 153]) +
      (List.filter
          (fun (m : Nat) =>
            ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 15 || ObeliskV6.Bridges.SwapGappedBoundaries.imgD m == 255)
          ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
    37
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.free_partition_total

/--
info: def ObeliskV6.Bridges.SwapConeBoundaries.hasMirror : Nat → Bool :=
fun (m : Nat) =>
  (List.finRange 32).any fun (u : Fin 32) => m.testBit (↑u : Nat) && (ObeliskV6.Bridges.SwapExtension.toD u).snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapConeBoundaries.hasMirror

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.hasMirror_iff_ge' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.hasMirror_iff_ge

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.hasMirror_iff_ge (m : Nat) :
  m ∈ ObeliskV6.Bridges.SwapGappedBoundaries.masks →
    (ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m = true ↔ m ≥ 65536)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.hasMirror_iff_ge

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_proper' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_proper

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_proper (m : Nat) :
  m ∈ ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks →
    ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m = true → m &&& 4369 = 1 ∨ m &&& 4369 = 17 ∨ m &&& 4369 = 257
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_proper

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_counts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_counts

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_counts :
  (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 1)
          ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
      8 ∧
    (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 17)
            ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
        7 ∧
      (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 257)
              ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
          4 ∧
        (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 4097)
                ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
            0 ∧
          (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 4369)
                ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
            0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.mirror_free_meetN_counts

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.mirror_higher_order_forces_minus_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.mirror_higher_order_forces_minus_one

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.mirror_higher_order_forces_minus_one (m : Nat) :
  m ∈ ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks →
    ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m = true →
      ObeliskV6.Bridges.MirrorGappedBoundaries.rep (ObeliskV6.Bridges.SwapGappedBoundaries.imgD m) = 105 ∨
          ObeliskV6.Bridges.MirrorGappedBoundaries.rep (ObeliskV6.Bridges.SwapGappedBoundaries.imgD m) = 153 ∨
            ObeliskV6.Bridges.SwapGappedBoundaries.imgD m = 255 →
        m &&& 4369 = 17
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.mirror_higher_order_forces_minus_one

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.mirror_minus_nappe_obstructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.mirror_minus_nappe_obstructed

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.mirror_minus_nappe_obstructed (m : Nat) :
  m ∈ ObeliskV6.Bridges.SwapGappedBoundaries.masks →
    ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m = true →
      m &&& 4369 = 4097 → m ∈ ObeliskV6.Bridges.SwapGappedBoundaries.obsMasks
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.mirror_minus_nappe_obstructed

/--
info: 'ObeliskV6.Bridges.SwapConeBoundaries.swap_cone_boundaries_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapConeBoundaries.swap_cone_boundaries_witness

/--
info: ObeliskV6.Bridges.SwapConeBoundaries.swap_cone_boundaries_witness :
  (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 1)
          ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
      8 ∧
    (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 17)
            ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
        7 ∧
      (List.filter (fun (m : Nat) => ObeliskV6.Bridges.SwapConeBoundaries.hasMirror m && m &&& 4369 == 257)
            ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks).length =
        4
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapConeBoundaries.swap_cone_boundaries_witness
