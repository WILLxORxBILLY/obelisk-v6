import ObeliskV6.Bridges.NappeSpinLift

/-! # Guard entries for `ObeliskV6.Bridges.NappeSpinLift`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.NappeSpinLift — `core/ObeliskV6/Bridges/NappeSpinLift.lean` -/

/--
info: def ObeliskV6.Bridges.NappeSpinLift.bneg : Int × Nat → Int × Nat :=
fun (x : Int × Nat) => (-x.fst, x.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.bneg

/--
info: def ObeliskV6.Bridges.NappeSpinLift.omegaBlade : Int × Nat :=
(1, 15)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.omegaBlade

/--
info: def ObeliskV6.Bridges.NappeSpinLift.tangentMasks : List Nat :=
[1, 2, 4, 8]
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.tangentMasks

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.bsign_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.bsign_assoc

/--
info: ObeliskV6.Bridges.NappeSpinLift.bsign_assoc (m1 m2 m3 : Fin 16) :
  ObeliskV6.Bridges.ConeSign.bsign (↑m1 : Nat) (↑m2 : Nat) *
      ObeliskV6.Bridges.ConeSign.bsign ((↑m1 : Nat) ^^^ (↑m2 : Nat)) (↑m3 : Nat) =
    ObeliskV6.Bridges.ConeSign.bsign (↑m2 : Nat) (↑m3 : Nat) *
      ObeliskV6.Bridges.ConeSign.bsign (↑m1 : Nat) ((↑m2 : Nat) ^^^ (↑m3 : Nat))
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.bsign_assoc

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.bmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.bmul_assoc

/--
info: ObeliskV6.Bridges.NappeSpinLift.bmul_assoc (s1 s2 s3 : Int) (m1 m2 m3 : Fin 16) :
  ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.ConeSign.bmul (s1, (↑m1 : Nat)) (s2, (↑m2 : Nat)))
      (s3, (↑m3 : Nat)) =
    ObeliskV6.Bridges.ConeSign.bmul (s1, (↑m1 : Nat))
      (ObeliskV6.Bridges.ConeSign.bmul (s2, (↑m2 : Nat)) (s3, (↑m3 : Nat)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.bmul_assoc

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.omega_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.omega_sq

/--
info: ObeliskV6.Bridges.NappeSpinLift.omega_sq :
  ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.NappeSpinLift.omegaBlade
      ObeliskV6.Bridges.NappeSpinLift.omegaBlade =
    (1, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.omega_sq

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.omega_commutes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.omega_commutes

/--
info: ObeliskV6.Bridges.NappeSpinLift.omega_commutes :
  ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.NappeSpinLift.omegaBlade ObeliskV6.Bridges.ConeSign.Fhat =
      ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.NappeSpinLift.omegaBlade ∧
    ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.NappeSpinLift.omegaBlade ObeliskV6.Bridges.ConeSign.chat =
      ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.chat ObeliskV6.Bridges.NappeSpinLift.omegaBlade
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.omega_commutes

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.omega_conjugates_tangent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.omega_conjugates_tangent

/--
info: ObeliskV6.Bridges.NappeSpinLift.omega_conjugates_tangent (m : Nat) :
  m ∈ ObeliskV6.Bridges.NappeSpinLift.tangentMasks →
    ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.NappeSpinLift.omegaBlade (1, m))
        ObeliskV6.Bridges.NappeSpinLift.omegaBlade =
      (-1, m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.omega_conjugates_tangent

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.minus_one_fixes_tangent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.minus_one_fixes_tangent

/--
info: ObeliskV6.Bridges.NappeSpinLift.minus_one_fixes_tangent (m : Nat) :
  m ∈ ObeliskV6.Bridges.NappeSpinLift.tangentMasks →
    ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.ConeSign.bmul (-1, 0) (1, m)) (-1, 0) = (1, m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.minus_one_fixes_tangent

/--
info: def ObeliskV6.Bridges.NappeSpinLift.q8Lift : ObeliskV6.Bridges.QuaternionClass.Q → Int × Nat :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  have base :=
    match (↑q : Nat) % 4 with
    | 0 => (1, 0)
    | 1 => ObeliskV6.Bridges.ConeSign.Fhat
    | 2 => ObeliskV6.Bridges.ConeSign.chat
    | x => ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat;
  if (↑q : Nat) / 4 = 0 then base else ObeliskV6.Bridges.NappeSpinLift.bneg base
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.q8Lift

/--
info: def ObeliskV6.Bridges.NappeSpinLift.liftMap : ObeliskV6.Bridges.QuaternionFourClass.G → Int × Nat :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  if ObeliskV6.Bridges.QuaternionFourClass.aa g = 0 then
    ObeliskV6.Bridges.NappeSpinLift.q8Lift (ObeliskV6.Bridges.QuaternionFourClass.pq g)
  else
    ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.NappeSpinLift.omegaBlade
      (ObeliskV6.Bridges.NappeSpinLift.q8Lift (ObeliskV6.Bridges.QuaternionFourClass.pq g))
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.liftMap

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.q8Lift_bit0_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.q8Lift_bit0_false

/--
info: ObeliskV6.Bridges.NappeSpinLift.q8Lift_bit0_false (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.NappeSpinLift.q8Lift q).snd.testBit 0 = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.q8Lift_bit0_false

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.omega_not_in_Q8' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.omega_not_in_Q8

/--
info: ObeliskV6.Bridges.NappeSpinLift.omega_not_in_Q8 (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.NappeSpinLift.q8Lift q ≠ ObeliskV6.Bridges.NappeSpinLift.omegaBlade
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.omega_not_in_Q8

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.liftMap_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.liftMap_hom

/--
info: ObeliskV6.Bridges.NappeSpinLift.liftMap_hom (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.NappeSpinLift.liftMap (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
    ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.NappeSpinLift.liftMap g)
      (ObeliskV6.Bridges.NappeSpinLift.liftMap h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.liftMap_hom

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.liftMap_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.liftMap_injective

/--
info: ObeliskV6.Bridges.NappeSpinLift.liftMap_injective (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.NappeSpinLift.liftMap g = ObeliskV6.Bridges.NappeSpinLift.liftMap h → g = h
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.liftMap_injective

/--
info: def ObeliskV6.Bridges.NappeSpinLift.conjTangentSign : Int × Nat → Nat → Int :=
fun (x : Int × Nat) (m : Nat) =>
  have inv := (x.fst * (ObeliskV6.Bridges.ConeSign.bmul x x).fst, x.snd);
  (ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.ConeSign.bmul x (1, m)) inv).fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeSpinLift.conjTangentSign

/--
info: 'ObeliskV6.Bridges.NappeSpinLift.conjugation_matches_nappe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeSpinLift.conjugation_matches_nappe

/--
info: ObeliskV6.Bridges.NappeSpinLift.conjugation_matches_nappe :
  List.map (ObeliskV6.Bridges.NappeSpinLift.conjTangentSign ObeliskV6.Bridges.ConeSign.Fhat)
        ObeliskV6.Bridges.NappeSpinLift.tangentMasks =
      [1, 1, -1, -1] ∧
    List.map (ObeliskV6.Bridges.NappeSpinLift.conjTangentSign ObeliskV6.Bridges.ConeSign.chat)
          ObeliskV6.Bridges.NappeSpinLift.tangentMasks =
        [1, -1, 1, -1] ∧
      List.map (ObeliskV6.Bridges.NappeSpinLift.conjTangentSign ObeliskV6.Bridges.NappeSpinLift.omegaBlade)
            ObeliskV6.Bridges.NappeSpinLift.tangentMasks =
          [-1, -1, -1, -1] ∧
        List.map (ObeliskV6.Bridges.NappeSpinLift.conjTangentSign (-1, 0))
            ObeliskV6.Bridges.NappeSpinLift.tangentMasks =
          [1, 1, 1, 1]
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeSpinLift.conjugation_matches_nappe
