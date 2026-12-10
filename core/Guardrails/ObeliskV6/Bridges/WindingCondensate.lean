import ObeliskV6.Bridges.WindingCondensate

/-! # Guard entries for `ObeliskV6.Bridges.WindingCondensate`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.WindingCondensate — `core/ObeliskV6/Bridges/WindingCondensate.lean` -/

/--
info: def ObeliskV6.Bridges.WindingCondensate.qk : Nat → Fin 4 → Nat :=
fun (k : Nat) (x : Fin 4) => k * (↑x : Nat) * (↑x : Nat) % 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.qk

/--
info: def ObeliskV6.Bridges.WindingCondensate.ks : List Nat :=
[1, 3, 5, 7]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.ks

/--
info: 'ObeliskV6.Bridges.WindingCondensate.refines_linking' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.refines_linking

/--
info: ObeliskV6.Bridges.WindingCondensate.refines_linking (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ∀ (x y : Fin 4),
      (ObeliskV6.Bridges.WindingCondensate.qk k (x + y) + 16 - ObeliskV6.Bridges.WindingCondensate.qk k x -
            ObeliskV6.Bridges.WindingCondensate.qk k y) %
          8 =
        2 * k * (↑x : Nat) * (↑y : Nat) % 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.refines_linking

/--
info: 'ObeliskV6.Bridges.WindingCondensate.central_fermion_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.central_fermion_all

/--
info: ObeliskV6.Bridges.WindingCondensate.central_fermion_all (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks → ObeliskV6.Bridges.WindingCondensate.qk k 2 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.central_fermion_all

/--
info: def ObeliskV6.Bridges.WindingCondensate.Qd : Nat → Fin 4 × Fin 4 → Nat :=
fun (k : Nat) (v : Fin 4 × Fin 4) =>
  (ObeliskV6.Bridges.WindingCondensate.qk k v.fst + 8 - ObeliskV6.Bridges.WindingCondensate.qk k v.snd) % 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.Qd

/--
info: def ObeliskV6.Bridges.WindingCondensate.Bd : Nat → Fin 4 × Fin 4 → Fin 4 × Fin 4 → Nat :=
fun (k : Nat) (v w : Fin 4 × Fin 4) =>
  (k * (↑v.fst : Nat) * (↑w.fst : Nat) + 4 * 4 - k * (↑v.snd : Nat) * (↑w.snd : Nat) % 4) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.Bd

/--
info: def ObeliskV6.Bridges.WindingCondensate.vadd : Fin 4 × Fin 4 → Fin 4 × Fin 4 → Fin 4 × Fin 4 :=
fun (v w : Fin 4 × Fin 4) => (v.fst + w.fst, v.snd + w.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.vadd

/--
info: def ObeliskV6.Bridges.WindingCondensate.all16 : List (Fin 4 × Fin 4) :=
List.flatMap (fun (x : Fin 4) => List.map (fun (y : Fin 4) => (x, y)) [0, 1, 2, 3]) [0, 1, 2, 3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.all16

/--
info: 'ObeliskV6.Bridges.WindingCondensate.polarization' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.polarization

/--
info: ObeliskV6.Bridges.WindingCondensate.polarization (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ∀ (v : Fin 4 × Fin 4),
      v ∈ ObeliskV6.Bridges.WindingCondensate.all16 →
        ∀ (w : Fin 4 × Fin 4),
          w ∈ ObeliskV6.Bridges.WindingCondensate.all16 →
            (ObeliskV6.Bridges.WindingCondensate.Qd k (ObeliskV6.Bridges.WindingCondensate.vadd v w) + 16 -
                    ObeliskV6.Bridges.WindingCondensate.Qd k v -
                  ObeliskV6.Bridges.WindingCondensate.Qd k w) %
                8 =
              2 * ObeliskV6.Bridges.WindingCondensate.Bd k v w % 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.polarization

/--
info: def ObeliskV6.Bridges.WindingCondensate.h : Fin 4 × Fin 4 :=
(2, 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.h

/--
info: 'ObeliskV6.Bridges.WindingCondensate.diagonal_boson' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.diagonal_boson

/--
info: ObeliskV6.Bridges.WindingCondensate.diagonal_boson (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ObeliskV6.Bridges.WindingCondensate.Qd k ObeliskV6.Bridges.WindingCondensate.h = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.diagonal_boson

/--
info: 'ObeliskV6.Bridges.WindingCondensate.H_isotropic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.H_isotropic

/--
info: ObeliskV6.Bridges.WindingCondensate.H_isotropic (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ObeliskV6.Bridges.WindingCondensate.Qd k (0, 0) = 0 ∧
      ObeliskV6.Bridges.WindingCondensate.Qd k ObeliskV6.Bridges.WindingCondensate.h = 0 ∧
        ObeliskV6.Bridges.WindingCondensate.Bd k ObeliskV6.Bridges.WindingCondensate.h
            ObeliskV6.Bridges.WindingCondensate.h =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.H_isotropic

/--
info: def ObeliskV6.Bridges.WindingCondensate.perp : Fin 4 × Fin 4 → Bool :=
fun (v : Fin 4 × Fin 4) => (↑v.fst : Nat) % 2 == (↑v.snd : Nat) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.perp

/--
info: 'ObeliskV6.Bridges.WindingCondensate.perp_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.perp_iff

/--
info: ObeliskV6.Bridges.WindingCondensate.perp_iff (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ∀ (v : Fin 4 × Fin 4),
      v ∈ ObeliskV6.Bridges.WindingCondensate.all16 →
        (ObeliskV6.Bridges.WindingCondensate.Bd k v ObeliskV6.Bridges.WindingCondensate.h == 0) =
          ObeliskV6.Bridges.WindingCondensate.perp v
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.perp_iff

/--
info: 'ObeliskV6.Bridges.WindingCondensate.perp_card' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.perp_card

/--
info: ObeliskV6.Bridges.WindingCondensate.perp_card :
  (List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16).length = 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.perp_card

/--
info: def ObeliskV6.Bridges.WindingCondensate.toQuot : Fin 4 × Fin 4 → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (v : Fin 4 × Fin 4) =>
  if ((↑v.fst : Nat) % 2 == 0) = true then
    if (v.fst == v.snd) = true then ObeliskV6.Cocycles.Z2xZ2.zero else ObeliskV6.Bridges.LadderBoundaries.gXZ
  else if (v.fst == v.snd) = true then ObeliskV6.Bridges.LadderBoundaries.gX else ObeliskV6.Bridges.LadderBoundaries.gZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.WindingCondensate.toQuot

/--
info: 'ObeliskV6.Bridges.WindingCondensate.toQuot_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.toQuot_hom

/--
info: ObeliskV6.Bridges.WindingCondensate.toQuot_hom (v : Fin 4 × Fin 4) :
  v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
    ∀ (w : Fin 4 × Fin 4),
      w ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
        ObeliskV6.Bridges.WindingCondensate.toQuot (ObeliskV6.Bridges.WindingCondensate.vadd v w) =
          ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.WindingCondensate.toQuot v)
            (ObeliskV6.Bridges.WindingCondensate.toQuot w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.toQuot_hom

/--
info: 'ObeliskV6.Bridges.WindingCondensate.toQuot_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.toQuot_kernel

/--
info: ObeliskV6.Bridges.WindingCondensate.toQuot_kernel (v : Fin 4 × Fin 4) :
  v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
    (ObeliskV6.Bridges.WindingCondensate.toQuot v == ObeliskV6.Cocycles.Z2xZ2.zero) =
      (v == (0, 0) || v == ObeliskV6.Bridges.WindingCondensate.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.toQuot_kernel

/--
info: 'ObeliskV6.Bridges.WindingCondensate.toQuot_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.toQuot_onto

/--
info: ObeliskV6.Bridges.WindingCondensate.toQuot_onto (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  a ∈ ObeliskV6.Cocycles.Z2xZ2.allG →
    ∃ (v : Fin 4 × Fin 4),
      v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 ∧
        ObeliskV6.Bridges.WindingCondensate.toQuot v = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.toQuot_onto

/--
info: 'ObeliskV6.Bridges.WindingCondensate.condensed_is_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.condensed_is_toric

/--
info: ObeliskV6.Bridges.WindingCondensate.condensed_is_toric (k : Nat) :
  k ∈ ObeliskV6.Bridges.WindingCondensate.ks →
    ∀ (v : Fin 4 × Fin 4),
      v ∈ List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16 →
        (↑(ObeliskV6.Bridges.WindingCondensate.Qd k v) : Int) =
          4 * ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Bridges.WindingCondensate.toQuot v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.condensed_is_toric

/--
info: 'ObeliskV6.Bridges.WindingCondensate.sensitive_iff_confined' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.sensitive_iff_confined

/--
info: ObeliskV6.Bridges.WindingCondensate.sensitive_iff_confined (v : Fin 4 × Fin 4) :
  v ∈ ObeliskV6.Bridges.WindingCondensate.all16 →
    (ObeliskV6.Bridges.WindingCondensate.ks.all fun (k : Nat) =>
        ObeliskV6.Bridges.WindingCondensate.Qd k v == ObeliskV6.Bridges.WindingCondensate.Qd 1 v) =
      ObeliskV6.Bridges.WindingCondensate.perp v
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.sensitive_iff_confined

/--
info: 'ObeliskV6.Bridges.WindingCondensate.one_bit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WindingCondensate.one_bit

/--
info: ObeliskV6.Bridges.WindingCondensate.one_bit :
  ObeliskV6.Bridges.WindingCondensate.all16.length = 2 * 2 * 4 ∧
    (List.filter ObeliskV6.Bridges.WindingCondensate.perp ObeliskV6.Bridges.WindingCondensate.all16).length = 2 * 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.WindingCondensate.one_bit
