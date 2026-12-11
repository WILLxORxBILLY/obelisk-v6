import ObeliskV6.Bridges.PairingIsingBraid

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingBraid`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingBraid — `core/ObeliskV6/Bridges/PairingIsingBraid.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.evalC_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.evalC_EqMod

/--
info: ObeliskV6.Bridges.PairingIsingBraid.evalC_EqMod {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e)
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n s t) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f = ObeliskV6.Bridges.PairingCyclotomicAction.evalC e f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.evalC_EqMod

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.evalC_ideal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.evalC_ideal_zero

/--
info: ObeliskV6.Bridges.PairingIsingBraid.evalC_ideal_zero {n m : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d)
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n s t) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f = ObeliskV6.Bridges.PairingCyclotomicAction.zeroC
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.evalC_ideal_zero

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.local_f3_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.local_f3_zero

/--
info: ObeliskV6.Bridges.PairingIsingBraid.local_f3_zero (n : Nat) (i : Fin (n + 1))
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i) f =
    ObeliskV6.Bridges.PairingCyclotomicAction.zeroC
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.local_f3_zero

/--
info: def ObeliskV6.Bridges.PairingIsingBraid.eC : {n : Nat} →
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t →
        ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t :=
fun {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) =>
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC (ObeliskV6.Bridges.PairingTemperleyLieb.eTerm n i) f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingBraid.eC

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_add

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_add {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (f g : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i (ObeliskV6.Bridges.PairingCyclotomicAction.addC f g) =
    ObeliskV6.Bridges.PairingCyclotomicAction.addC (ObeliskV6.Bridges.PairingIsingBraid.eC i f)
      (ObeliskV6.Bridges.PairingIsingBraid.eC i g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_add

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_scale

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_scale {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff)
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i (ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z (ObeliskV6.Bridges.PairingIsingBraid.eC i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_scale

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_embed

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_embed {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i (ObeliskV6.Bridges.PairingCyclotomicAction.embedVec f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.embedVec (ObeliskV6.Bridges.PairingTemperleyLieb.e i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_embed

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_square

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_square {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i (ObeliskV6.Bridges.PairingIsingBraid.eC i f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.scaleC
      (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
      (ObeliskV6.Bridges.PairingIsingBraid.eC i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_square

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_left

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_left {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i.castSucc
      (ObeliskV6.Bridges.PairingIsingBraid.eC i.succ (ObeliskV6.Bridges.PairingIsingBraid.eC i.castSucc f)) =
    ObeliskV6.Bridges.PairingIsingBraid.eC i.castSucc f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_left

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_right

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_right {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i.succ
      (ObeliskV6.Bridges.PairingIsingBraid.eC i.castSucc (ObeliskV6.Bridges.PairingIsingBraid.eC i.succ f)) =
    ObeliskV6.Bridges.PairingIsingBraid.eC i.succ f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_adjacent_right

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.eC_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.eC_distant

/--
info: ObeliskV6.Bridges.PairingIsingBraid.eC_distant {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i j : Fin (n + 1)) (hij : (↑i : Nat) + 2 ≤ (↑j : Nat))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.eC i (ObeliskV6.Bridges.PairingIsingBraid.eC j f) =
    ObeliskV6.Bridges.PairingIsingBraid.eC j (ObeliskV6.Bridges.PairingIsingBraid.eC i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.eC_distant

/--
info: def ObeliskV6.Bridges.PairingIsingBraid.crossing : {n : Nat} →
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff →
        Fin (n + 1) →
          ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t →
            ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t :=
fun {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (u v : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (i : Fin (n + 1))
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) =>
  ObeliskV6.Bridges.PairingCyclotomicAction.addC (ObeliskV6.Bridges.PairingCyclotomicAction.scaleC u f)
    (ObeliskV6.Bridges.PairingCyclotomicAction.scaleC v (ObeliskV6.Bridges.PairingIsingBraid.eC i f))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingBraid.crossing

/--
info: def ObeliskV6.Bridges.PairingIsingBraid.R : {n : Nat} →
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t →
        ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t :=
fun {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) =>
  ObeliskV6.Bridges.PairingIsingBraid.crossing Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv i f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingBraid.R

/--
info: def ObeliskV6.Bridges.PairingIsingBraid.Rinv : {n : Nat} →
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t →
        ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t :=
fun {n : Nat} {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) =>
  ObeliskV6.Bridges.PairingIsingBraid.crossing Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a i f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingBraid.Rinv

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.crossing_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.crossing_inverse

/--
info: ObeliskV6.Bridges.PairingIsingBraid.crossing_inverse {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u v : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (huv : u * v = 1)
  (hloop :
    u * u + v * v +
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
      0)
  (i : Fin (n + 1)) (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.crossing u v i (ObeliskV6.Bridges.PairingIsingBraid.crossing v u i f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.crossing_inverse

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.crossing_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.crossing_distant

/--
info: ObeliskV6.Bridges.PairingIsingBraid.crossing_distant {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u v x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (i j : Fin (n + 1))
  (hij : (↑i : Nat) + 2 ≤ (↑j : Nat)) (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.crossing u v i (ObeliskV6.Bridges.PairingIsingBraid.crossing x y j f) =
    ObeliskV6.Bridges.PairingIsingBraid.crossing x y j (ObeliskV6.Bridges.PairingIsingBraid.crossing u v i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.crossing_distant

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.crossing_braid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.crossing_braid

/--
info: ObeliskV6.Bridges.PairingIsingBraid.crossing_braid {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u v : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (huv : u * v = 1)
  (hloop :
    u * u + v * v +
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
      0)
  (i : Fin (n + 1)) (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.castSucc
      (ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.succ
        (ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.castSucc f)) =
    ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.succ
      (ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.castSucc
        (ObeliskV6.Bridges.PairingIsingBraid.crossing u v i.succ f))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.crossing_braid

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII

/--
info: ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.R i (ObeliskV6.Bridges.PairingIsingBraid.Rinv i f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII_reverse

/--
info: ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII_reverse {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.Rinv i (ObeliskV6.Bridges.PairingIsingBraid.R i f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.reidemeisterII_reverse

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation

/--
info: ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : (↑i : Nat) + 2 ≤ (↑j : Nat))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.R i (ObeliskV6.Bridges.PairingIsingBraid.R j f) =
    ObeliskV6.Bridges.PairingIsingBraid.R j (ObeliskV6.Bridges.PairingIsingBraid.R i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation_of_separated

/--
info: ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation_of_separated {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1))
  (hij : (↑i : Nat) + 2 ≤ (↑j : Nat) ∨ (↑j : Nat) + 2 ≤ (↑i : Nat))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 2) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.R i (ObeliskV6.Bridges.PairingIsingBraid.R j f) =
    ObeliskV6.Bridges.PairingIsingBraid.R j (ObeliskV6.Bridges.PairingIsingBraid.R i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.distant_braid_commutation_of_separated

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII

/--
info: ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.R i.castSucc
      (ObeliskV6.Bridges.PairingIsingBraid.R i.succ (ObeliskV6.Bridges.PairingIsingBraid.R i.castSucc f)) =
    ObeliskV6.Bridges.PairingIsingBraid.R i.succ
      (ObeliskV6.Bridges.PairingIsingBraid.R i.castSucc (ObeliskV6.Bridges.PairingIsingBraid.R i.succ f))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII

/--
info: 'ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII_inverse

/--
info: ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII_inverse {n : Nat}
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (n + 3) s t) :
  ObeliskV6.Bridges.PairingIsingBraid.Rinv i.castSucc
      (ObeliskV6.Bridges.PairingIsingBraid.Rinv i.succ (ObeliskV6.Bridges.PairingIsingBraid.Rinv i.castSucc f)) =
    ObeliskV6.Bridges.PairingIsingBraid.Rinv i.succ
      (ObeliskV6.Bridges.PairingIsingBraid.Rinv i.castSucc (ObeliskV6.Bridges.PairingIsingBraid.Rinv i.succ f))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingBraid.reidemeisterIII_inverse
