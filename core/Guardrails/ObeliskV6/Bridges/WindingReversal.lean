import ObeliskV6.Bridges.WindingReversal

/-! # Guard entries for `ObeliskV6.Bridges.WindingReversal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.WindingReversal — `core/ObeliskV6/Bridges/WindingReversal.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.WindingReversal.V : Type :=
Fin 4 × Fin 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.V

/--
info: @[reducible] def ObeliskV6.Bridges.WindingReversal.Mat : Type :=
ObeliskV6.Bridges.WindingReversal.V × ObeliskV6.Bridges.WindingReversal.V
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.Mat

/--
info: def ObeliskV6.Bridges.WindingReversal.app : ObeliskV6.Bridges.WindingReversal.Mat →
  ObeliskV6.Bridges.WindingReversal.V → ObeliskV6.Bridges.WindingReversal.V :=
fun (m : ObeliskV6.Bridges.WindingReversal.Mat) (v : ObeliskV6.Bridges.WindingReversal.V) =>
  (m.fst.fst * v.fst + m.fst.snd * v.snd, m.snd.fst * v.fst + m.snd.snd * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.app

/--
info: def ObeliskV6.Bridges.WindingReversal.mats : List ObeliskV6.Bridges.WindingReversal.Mat :=
List.flatMap
  (fun (r : ObeliskV6.Bridges.WindingReversal.V) =>
    List.map (fun (s : ObeliskV6.Bridges.WindingReversal.V) => (r, s)) ObeliskV6.Bridges.WindingCondensate.all16)
  ObeliskV6.Bridges.WindingCondensate.all16
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.mats

/--
info: def ObeliskV6.Bridges.WindingReversal.bij : ObeliskV6.Bridges.WindingReversal.Mat → Bool :=
fun (m : ObeliskV6.Bridges.WindingReversal.Mat) =>
  ObeliskV6.Bridges.WindingCondensate.all16.all fun (w : Fin 4 × Fin 4) =>
    ObeliskV6.Bridges.WindingCondensate.all16.any fun (v : Fin 4 × Fin 4) =>
      ObeliskV6.Bridges.WindingReversal.app m v == w
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.bij

/--
info: def ObeliskV6.Bridges.WindingReversal.signs : List ObeliskV6.Bridges.WindingReversal.Mat :=
[((1, 0), 0, 1), ((1, 0), 0, 3), ((3, 0), 0, 1), ((3, 0), 0, 3)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.signs

/--
info: def ObeliskV6.Bridges.WindingReversal.swapSigns : List ObeliskV6.Bridges.WindingReversal.Mat :=
[((0, 1), 1, 0), ((0, 1), 3, 0), ((0, 3), 1, 0), ((0, 3), 3, 0)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.swapSigns

/--
info: 'ObeliskV6.Bridges.WindingReversal.isoms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.isoms

/--
info: ObeliskV6.Bridges.WindingReversal.isoms :
  List.filter
      (fun (m : ObeliskV6.Bridges.WindingReversal.Mat) =>
        ObeliskV6.Bridges.WindingReversal.bij m &&
          ObeliskV6.Bridges.WindingCondensate.all16.all fun (v : Fin 4 × Fin 4) =>
            ObeliskV6.Bridges.WindingCondensate.Qd 1 (ObeliskV6.Bridges.WindingReversal.app m v) ==
              ObeliskV6.Bridges.WindingCondensate.Qd 1 v)
      ObeliskV6.Bridges.WindingReversal.mats =
    ObeliskV6.Bridges.WindingReversal.signs
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.isoms

/--
info: 'ObeliskV6.Bridges.WindingReversal.antiIsoms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.antiIsoms

/--
info: ObeliskV6.Bridges.WindingReversal.antiIsoms :
  List.filter
      (fun (m : ObeliskV6.Bridges.WindingReversal.Mat) =>
        ObeliskV6.Bridges.WindingReversal.bij m &&
          ObeliskV6.Bridges.WindingCondensate.all16.all fun (v : Fin 4 × Fin 4) =>
            ObeliskV6.Bridges.WindingCondensate.Qd 1 (ObeliskV6.Bridges.WindingReversal.app m v) ==
              (8 - ObeliskV6.Bridges.WindingCondensate.Qd 1 v) % 8)
      ObeliskV6.Bridges.WindingReversal.mats =
    ObeliskV6.Bridges.WindingReversal.swapSigns
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.antiIsoms

/--
info: def ObeliskV6.Bridges.WindingReversal.rev1 : ObeliskV6.Bridges.WindingReversal.Mat :=
((3, 0), 0, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.rev1

/--
info: def ObeliskV6.Bridges.WindingReversal.rev2 : ObeliskV6.Bridges.WindingReversal.Mat :=
((1, 0), 0, 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.rev2

/--
info: def ObeliskV6.Bridges.WindingReversal.swap : ObeliskV6.Bridges.WindingReversal.Mat :=
((0, 1), 1, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.swap

/--
info: def ObeliskV6.Bridges.WindingReversal.rot : ObeliskV6.Bridges.WindingReversal.Mat :=
((0, 1), 3, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingReversal.rot

/--
info: 'ObeliskV6.Bridges.WindingReversal.rot_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.rot_order

/--
info: ObeliskV6.Bridges.WindingReversal.rot_order :
  (ObeliskV6.Bridges.WindingCondensate.all16.all fun (v : Fin 4 × Fin 4) =>
        ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
            (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
              (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
                (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot v))) ==
          v) =
      true ∧
    (ObeliskV6.Bridges.WindingCondensate.all16.all fun (v : Fin 4 × Fin 4) =>
        ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
            (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot v) ==
          v) =
      false
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.rot_order

/--
info: 'ObeliskV6.Bridges.WindingReversal.swap_rot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.swap_rot

/--
info: ObeliskV6.Bridges.WindingReversal.swap_rot (v : Fin 4 × Fin 4) :
  v ∈ ObeliskV6.Bridges.WindingCondensate.all16 →
    ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.swap
        (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
          (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.swap v)) =
      ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
        (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot
          (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.rot v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.swap_rot

/--
info: 'ObeliskV6.Bridges.WindingReversal.preserve_H' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.preserve_H

/--
info: ObeliskV6.Bridges.WindingReversal.preserve_H (m : ObeliskV6.Bridges.WindingReversal.Mat) :
  m ∈ ObeliskV6.Bridges.WindingReversal.signs ++ ObeliskV6.Bridges.WindingReversal.swapSigns →
    ObeliskV6.Bridges.WindingReversal.app m ObeliskV6.Bridges.WindingCondensate.h =
        ObeliskV6.Bridges.WindingCondensate.h ∧
      ObeliskV6.Bridges.WindingReversal.app m (0, 0) = (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.preserve_H

/--
info: 'ObeliskV6.Bridges.WindingReversal.preserve_perp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.preserve_perp

/--
info: ObeliskV6.Bridges.WindingReversal.preserve_perp (m : ObeliskV6.Bridges.WindingReversal.Mat) :
  m ∈ ObeliskV6.Bridges.WindingReversal.signs ++ ObeliskV6.Bridges.WindingReversal.swapSigns →
    ∀ (v : Fin 4 × Fin 4),
      v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
        ObeliskV6.Bridges.WindingCondensate.perp (ObeliskV6.Bridges.WindingReversal.app m v) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.preserve_perp

/--
info: 'ObeliskV6.Bridges.WindingReversal.rev_is_em' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.rev_is_em

/--
info: ObeliskV6.Bridges.WindingReversal.rev_is_em (m : ObeliskV6.Bridges.WindingReversal.Mat) :
  m ∈ [ObeliskV6.Bridges.WindingReversal.rev1, ObeliskV6.Bridges.WindingReversal.rev2] →
    ∀ (v : Fin 4 × Fin 4),
      v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
        ObeliskV6.Bridges.WindingCondensate.toQuot (ObeliskV6.Bridges.WindingReversal.app m v) =
          if (ObeliskV6.Bridges.WindingCondensate.toQuot v == ObeliskV6.Bridges.LadderBoundaries.gX) = true then
            ObeliskV6.Bridges.LadderBoundaries.gZ
          else
            if (ObeliskV6.Bridges.WindingCondensate.toQuot v == ObeliskV6.Bridges.LadderBoundaries.gZ) = true then
              ObeliskV6.Bridges.LadderBoundaries.gX
            else ObeliskV6.Bridges.WindingCondensate.toQuot v
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.rev_is_em

/--
info: 'ObeliskV6.Bridges.WindingReversal.both_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.both_trivial

/--
info: ObeliskV6.Bridges.WindingReversal.both_trivial (v : Fin 4 × Fin 4) :
  v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
    ObeliskV6.Bridges.WindingCondensate.toQuot (ObeliskV6.Bridges.WindingReversal.app ((3, 0), 0, 3) v) =
      ObeliskV6.Bridges.WindingCondensate.toQuot v
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.both_trivial

/--
info: 'ObeliskV6.Bridges.WindingReversal.swap_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingReversal.swap_trivial

/--
info: ObeliskV6.Bridges.WindingReversal.swap_trivial (v : Fin 4 × Fin 4) :
  v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
    ObeliskV6.Bridges.WindingCondensate.toQuot
        (ObeliskV6.Bridges.WindingReversal.app ObeliskV6.Bridges.WindingReversal.swap v) =
      ObeliskV6.Bridges.WindingCondensate.toQuot v
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingReversal.swap_trivial
