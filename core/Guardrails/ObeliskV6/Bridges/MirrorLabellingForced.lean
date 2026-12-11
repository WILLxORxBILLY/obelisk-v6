import ObeliskV6.Bridges.MirrorLabellingForced

/-! # Guard entries for `ObeliskV6.Bridges.MirrorLabellingForced`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorLabellingForced — `core/ObeliskV6/Bridges/MirrorLabellingForced.lean` -/

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.gaugedMirror_bosons_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.gaugedMirror_bosons_forced

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.gaugedMirror_bosons_forced :
  List.filter
        (fun (p : ObeliskV6.Bridges.GaugedMirror.I3 × ObeliskV6.Bridges.GaugedMirror.I3) =>
          p != (0, 0) && ObeliskV6.Bridges.GaugedMirror.nsig p == 0 && ObeliskV6.Bridges.GaugedMirror.tw p == 0)
        ObeliskV6.Bridges.GaugedMirror.all9 =
      [ObeliskV6.Bridges.GaugedMirror.gaugeCharge] ∧
    List.filter
          (fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
            ObeliskV6.Bridges.GaugedMirror.nsig p != 0 && ObeliskV6.Bridges.GaugedMirror.tw p == 0)
          ObeliskV6.Bridges.GaugedMirror.all9 =
        [(2, 2)] ∧
      List.filter
          (fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
            ObeliskV6.Bridges.GaugedMirror.unconfined p && ObeliskV6.Bridges.GaugedMirror.tw p == 8)
          ObeliskV6.Bridges.GaugedMirror.all9 =
        [(0, 1), (1, 0)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.gaugedMirror_bosons_forced

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.allMaps6to3 : List (Nat → Nat) :=
have L := [0, 1, 2];
List.flatMap
  (fun (a0 : Nat) =>
    List.flatMap
      (fun (a1 : Nat) =>
        List.flatMap
          (fun (a2 : Nat) =>
            List.flatMap
              (fun (a3 : Nat) =>
                List.flatMap
                  (fun (a4 : Nat) =>
                    List.map
                      (fun (a5 x : Nat) =>
                        match x with
                        | 0 => a0
                        | 1 => a1
                        | 2 => a2
                        | 3 => a3
                        | 4 => a4
                        | x => a5)
                      L)
                  L)
              L)
          L)
      L)
  L
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.allMaps6to3

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.isTwistIsingHom : (Nat → Nat) → Bool :=
fun (q : Nat → Nat) =>
  (q 0 == 0 && [0, 1, 2].all fun (k : Nat) => (List.range 6).any fun (a : Nat) => q a == k) &&
    (List.range 6).all fun (a : Nat) =>
      (List.range 6).all fun (b : Nat) =>
        (List.range 3).all fun (k : Nat) =>
          have lhs :=
            List.foldl (fun (s c : Nat) => s + ObeliskV6.Bridges.TwistDefects.twistRing.N a b c) 0
              (List.filter (fun (c : Nat) => q c == k) (List.range 6));
          lhs == ObeliskV6.Fusion.ising.N (q a) (q b) k
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.isTwistIsingHom

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.swapEM6 : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 1 => 2
  | 2 => 1
  | x => x
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.swapEM6

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.twistIsing_hom_forced_up_to_em' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.twistIsing_hom_forced_up_to_em

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.twistIsing_hom_forced_up_to_em :
  (List.filter ObeliskV6.Bridges.MirrorLabellingForced.isTwistIsingHom
          ObeliskV6.Bridges.MirrorLabellingForced.allMaps6to3).length =
      2 ∧
    (ObeliskV6.Bridges.MirrorLabellingForced.allMaps6to3.all fun (q : Nat → Nat) =>
        !ObeliskV6.Bridges.MirrorLabellingForced.isTwistIsingHom q ||
          (((List.range 6).all fun (x : Nat) => q x == ObeliskV6.Bridges.TwistIsing.p x) ||
            (List.range 6).all fun (x : Nat) =>
              q x == ObeliskV6.Bridges.TwistIsing.p (ObeliskV6.Bridges.MirrorLabellingForced.swapEM6 x))) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.twistIsing_hom_forced_up_to_em

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.perms5 : List (List Nat) :=
have L := [0, 1, 2, 3, 4];
List.filter (fun (xs : List Nat) => decide xs.Nodup)
  (List.flatMap
    (fun (a : Nat) =>
      List.flatMap
        (fun (b : Nat) =>
          List.flatMap
            (fun (c : Nat) => List.flatMap (fun (d : Nat) => List.map (fun (e : Nat) => [a, b, c, d, e]) L) L) L)
        L)
    L)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.perms5

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.isTyKleinAut : List Nat → Bool :=
fun (π : List Nat) =>
  have f := fun (x : Nat) => π.getD x 0;
  f 0 == 0 &&
    (List.range 5).all fun (i : Nat) =>
      (List.range 5).all fun (j : Nat) =>
        (List.range 5).all fun (k : Nat) =>
          ObeliskV6.Fusion.tyKlein.N (f i) (f j) (f k) == ObeliskV6.Fusion.tyKlein.N i j k
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.isTyKleinAut

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.tyKlein_aut_orbit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.tyKlein_aut_orbit

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.tyKlein_aut_orbit :
  ObeliskV6.Bridges.MirrorLabellingForced.perms5.length = 120 ∧
    (List.filter ObeliskV6.Bridges.MirrorLabellingForced.isTyKleinAut
            ObeliskV6.Bridges.MirrorLabellingForced.perms5).length =
        6 ∧
      (ObeliskV6.Bridges.MirrorLabellingForced.perms5.all fun (π : List Nat) =>
            !ObeliskV6.Bridges.MirrorLabellingForced.isTyKleinAut π || π.getD 0 9 == 0 && π.getD 4 9 == 4) =
          true ∧
        List.filter (fun (π : List Nat) => ObeliskV6.Bridges.MirrorLabellingForced.isTyKleinAut π && π.getD 2 9 == 2)
            ObeliskV6.Bridges.MirrorLabellingForced.perms5 =
          [[0, 1, 2, 3, 4], [0, 3, 2, 1, 4]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.tyKlein_aut_orbit

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.distPort : Nat → Obelisk.ExteriorField.Port Rat :=
fun (x : Nat) =>
  match x with
  | 0 => Obelisk.Distinctions.is
  | 1 => Obelisk.Distinctions.both
  | 2 => Obelisk.Distinctions.isNot
  | x => Obelisk.Distinctions.neither
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.distPort

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.perms4List : List (List Nat) :=
have L := [0, 1, 2, 3];
List.filter (fun (xs : List Nat) => decide xs.Nodup)
  (List.flatMap
    (fun (a : Nat) =>
      List.flatMap (fun (b : Nat) => List.flatMap (fun (c : Nat) => List.map (fun (d : Nat) => [a, b, c, d]) L) L) L)
    L)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.perms4List

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.crossingVal : List Nat → Rat :=
fun (π : List Nat) =>
  ObeliskV6.Bridges.ClassicalCrossing.onPorts (ObeliskV6.Bridges.MirrorLabellingForced.distPort (π.getD 0 0))
    (ObeliskV6.Bridges.MirrorLabellingForced.distPort (π.getD 1 0))
    (ObeliskV6.Bridges.MirrorLabellingForced.distPort (π.getD 2 0))
    (ObeliskV6.Bridges.MirrorLabellingForced.distPort (π.getD 3 0)) (ObeliskV6.Fusion.Crossing.cross 1 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.crossingVal

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.crossing_alternation_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.crossing_alternation_forced

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.crossing_alternation_forced :
  ObeliskV6.Bridges.MirrorLabellingForced.perms4List.length = 24 ∧
    (List.filter
            (fun (π : List Nat) =>
              ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == 2 ||
                ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == -2)
            ObeliskV6.Bridges.MirrorLabellingForced.perms4List).length =
        8 ∧
      (List.filter
              (fun (π : List Nat) =>
                ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == 1 ||
                  ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == -1)
              ObeliskV6.Bridges.MirrorLabellingForced.perms4List).length =
          16 ∧
        (ObeliskV6.Bridges.MirrorLabellingForced.perms4List.all fun (π : List Nat) =>
            (ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == 2 ||
                ObeliskV6.Bridges.MirrorLabellingForced.crossingVal π == -2) ==
              (π.getD 0 0 % 2 == π.getD 2 0 % 2 && π.getD 0 0 % 2 != π.getD 1 0 % 2)) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.crossing_alternation_forced

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.allCommutatorsCJ : List ObeliskV6.Bridges.CrossedJunction.G :=
(List.flatMap
    (fun (g : ObeliskV6.Bridges.CrossedJunction.G) =>
      List.map
        (fun (h : ObeliskV6.Bridges.CrossedJunction.G) =>
          ObeliskV6.Bridges.CrossedJunction.gmul
            (ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.gmul g h)
              (ObeliskV6.Bridges.CrossedJunction.ginv g))
            (ObeliskV6.Bridges.CrossedJunction.ginv h))
        (List.finRange 32))
    (List.finRange 32)).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.allCommutatorsCJ

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.crossedJunction_derived_eq_A4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.crossedJunction_derived_eq_A4

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.crossedJunction_derived_eq_A4 :
  ObeliskV6.Bridges.MirrorLabellingForced.allCommutatorsCJ.length = 4 ∧
    ((List.finRange 32).all fun (g : Fin 32) =>
          ObeliskV6.Bridges.MirrorLabellingForced.allCommutatorsCJ.contains g ==
            ObeliskV6.Bridges.CrossedJunction.inA4 g) =
        true ∧
      List.filter
          (fun (g : ObeliskV6.Bridges.CrossedJunction.G) =>
            ObeliskV6.Bridges.CrossedJunction.inA4 g && g != ObeliskV6.Bridges.CrossedJunction.one &&
              ObeliskV6.Bridges.CrossedJunction.gmul g g == ObeliskV6.Bridges.CrossedJunction.one)
          (List.finRange 32) =
        [ObeliskV6.Bridges.CrossedJunction.P]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.crossedJunction_derived_eq_A4

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.Jt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := -1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.Jt

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.pauliTriple : List ObeliskV6.Forms.Traceless.Traceless :=
[ObeliskV6.Forms.PortCrossRatio.Xt, ObeliskV6.Forms.PortCrossRatio.Zt, ObeliskV6.Bridges.MirrorLabellingForced.Jt]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.pauliTriple

/--
info: def ObeliskV6.Bridges.MirrorLabellingForced.anticommutesT : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Bool :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) =>
  have M1 := A.matrix.mul B.matrix;
  have M2 := (B.matrix.mul A.matrix).neg;
  M1 == M2
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorLabellingForced.anticommutesT

/--
info: 'ObeliskV6.Bridges.MirrorLabellingForced.junctionPair_pauli_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorLabellingForced.junctionPair_pauli_forced

/--
info: ObeliskV6.Bridges.MirrorLabellingForced.junctionPair_pauli_forced :
  List.flatMap
      (fun (A : ObeliskV6.Forms.Traceless.Traceless) =>
        List.filterMap
          (fun (B : ObeliskV6.Forms.Traceless.Traceless) =>
            if (decide (0 < A.sq ∧ 0 < B.sq) && ObeliskV6.Bridges.MirrorLabellingForced.anticommutesT A B) = true then
              some (A, B)
            else none)
          ObeliskV6.Bridges.MirrorLabellingForced.pauliTriple)
      ObeliskV6.Bridges.MirrorLabellingForced.pauliTriple =
    [(ObeliskV6.Forms.PortCrossRatio.Xt, ObeliskV6.Forms.PortCrossRatio.Zt),
      (ObeliskV6.Forms.PortCrossRatio.Zt, ObeliskV6.Forms.PortCrossRatio.Xt)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorLabellingForced.junctionPair_pauli_forced
