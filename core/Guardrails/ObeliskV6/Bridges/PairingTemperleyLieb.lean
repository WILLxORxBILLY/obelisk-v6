import ObeliskV6.Bridges.PairingTemperleyLieb

/-! # Guard entries for `ObeliskV6.Bridges.PairingTemperleyLieb`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingTemperleyLieb — `core/ObeliskV6/Bridges/PairingTemperleyLieb.lean` -/

/--
info: def ObeliskV6.Bridges.PairingTemperleyLieb.eTerm : (n : Nat) →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 2) (n + 2) :=
fun (n : Nat) (i : Fin (n + 1)) =>
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i).comp
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingTemperleyLieb.eTerm

/--
info: def ObeliskV6.Bridges.PairingTemperleyLieb.e : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) =>
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i f)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingTemperleyLieb.e

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.eval_eTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.eval_eTerm

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.eval_eTerm (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingTemperleyLieb.eTerm n i) f =
    ObeliskV6.Bridges.PairingTemperleyLieb.e i f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.eval_eTerm

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_add

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_add {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (ObeliskV6.Bridges.PairingTemperleyLieb.e i f)
      (ObeliskV6.Bridges.PairingTemperleyLieb.e i g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_add

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_scale

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_scale {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (ObeliskV6.Bridges.PairingTemperleyLieb.e i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_scale

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_square

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_square {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i : Fin (n + 1)) (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i (ObeliskV6.Bridges.PairingTemperleyLieb.e i f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (ObeliskV6.Bridges.PairingTemperleyLieb.e i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_square

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_left

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_left {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 3) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i.castSucc
      (ObeliskV6.Bridges.PairingTemperleyLieb.e i.succ (ObeliskV6.Bridges.PairingTemperleyLieb.e i.castSucc f)) =
    ObeliskV6.Bridges.PairingTemperleyLieb.e i.castSucc f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_left

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_right

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_right {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 3) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i.succ
      (ObeliskV6.Bridges.PairingTemperleyLieb.e i.castSucc (ObeliskV6.Bridges.PairingTemperleyLieb.e i.succ f)) =
    ObeliskV6.Bridges.PairingTemperleyLieb.e i.succ f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_adjacent_right

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_distant_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_distant_chart

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_distant_chart {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 4) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e (Fin.castAdd 2 i) (ObeliskV6.Bridges.PairingTemperleyLieb.e j.succ.succ f) =
    ObeliskV6.Bridges.PairingTemperleyLieb.e j.succ.succ (ObeliskV6.Bridges.PairingTemperleyLieb.e (Fin.castAdd 2 i) f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_distant_chart

/--
info: 'ObeliskV6.Bridges.PairingTemperleyLieb.e_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingTemperleyLieb.e_distant

/--
info: ObeliskV6.Bridges.PairingTemperleyLieb.e_distant {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (i j : Fin (n + 1)) (hij : (↑i : Nat) + 2 ≤ (↑j : Nat))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  ObeliskV6.Bridges.PairingTemperleyLieb.e i (ObeliskV6.Bridges.PairingTemperleyLieb.e j f) =
    ObeliskV6.Bridges.PairingTemperleyLieb.e j (ObeliskV6.Bridges.PairingTemperleyLieb.e i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingTemperleyLieb.e_distant
