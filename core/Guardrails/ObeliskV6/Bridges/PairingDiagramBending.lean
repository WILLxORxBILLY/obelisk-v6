import ObeliskV6.Bridges.PairingDiagramBending

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramBending`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramBending — `core/ObeliskV6/Bridges/PairingDiagramBending.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.cup_natural' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.cup_natural

/--
info: ObeliskV6.Bridges.PairingDiagramBending.cup_natural {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((ObeliskV6.Bridges.PairingDiagramShift.shift (ObeliskV6.Bridges.PairingDiagramShift.shift d)).comp
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n 0))
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup m 0).comp d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.cup_natural

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.cap_natural' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.cap_natural

/--
info: ObeliskV6.Bridges.PairingDiagramBending.cap_natural {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap m 0).comp
      (ObeliskV6.Bridges.PairingDiagramShift.shift (ObeliskV6.Bridges.PairingDiagramShift.shift d)))
    (d.comp (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.cap_natural

/--
info: def ObeliskV6.Bridges.PairingDiagramBending.bendOne : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1) :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m) =>
  (ObeliskV6.Bridges.PairingDiagramShift.shift d).comp (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramBending.bendOne

/--
info: def ObeliskV6.Bridges.PairingDiagramBending.unbendOne : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m :=
fun {n m : Nat} (u : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1)) =>
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap m 0).comp (ObeliskV6.Bridges.PairingDiagramShift.shift u)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramBending.unbendOne

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.unbendOne_bendOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.unbendOne_bendOne

/--
info: ObeliskV6.Bridges.PairingDiagramBending.unbendOne_bendOne {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramBending.unbendOne (ObeliskV6.Bridges.PairingDiagramBending.bendOne d)) d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.unbendOne_bendOne

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.bendOne_unbendOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.bendOne_unbendOne

/--
info: ObeliskV6.Bridges.PairingDiagramBending.bendOne_unbendOne {n m : Nat}
  (u : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramBending.bendOne (ObeliskV6.Bridges.PairingDiagramBending.unbendOne u)) u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.bendOne_unbendOne

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.bendOne_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.bendOne_related

/--
info: ObeliskV6.Bridges.PairingDiagramBending.bendOne_related {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramBending.bendOne d)
    (ObeliskV6.Bridges.PairingDiagramBending.bendOne e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.bendOne_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.unbendOne_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.unbendOne_related

/--
info: ObeliskV6.Bridges.PairingDiagramBending.unbendOne_related {n m : Nat}
  {u v : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1)}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related u v) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramBending.unbendOne u)
    (ObeliskV6.Bridges.PairingDiagramBending.unbendOne v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.unbendOne_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.bendOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.bendOne_zero

/--
info: ObeliskV6.Bridges.PairingDiagramBending.bendOne_zero (n m : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramBending.bendOne
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero (n + 1) m))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n (m + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.bendOne_zero

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.unbendOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.unbendOne_zero

/--
info: ObeliskV6.Bridges.PairingDiagramBending.unbendOne_zero (n m : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramBending.unbendOne
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n (m + 1)))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero (n + 1) m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.unbendOne_zero

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.bendOne_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.bendOne_EqMod

/--
info: ObeliskV6.Bridges.PairingDiagramBending.bendOne_EqMod {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m}
  (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramBending.bendOne d)
    (ObeliskV6.Bridges.PairingDiagramBending.bendOne e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.bendOne_EqMod

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.unbendOne_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.unbendOne_EqMod

/--
info: ObeliskV6.Bridges.PairingDiagramBending.unbendOne_EqMod {n m : Nat}
  {u v : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1)}
  (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod u v) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramBending.unbendOne u)
    (ObeliskV6.Bridges.PairingDiagramBending.unbendOne v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.unbendOne_EqMod

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.bendOne_inIdeal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.bendOne_inIdeal_iff

/--
info: ObeliskV6.Bridges.PairingDiagramBending.bendOne_inIdeal_iff {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (ObeliskV6.Bridges.PairingDiagramBending.bendOne d) ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.bendOne_inIdeal_iff

/--
info: def ObeliskV6.Bridges.PairingDiagramBending.ActsZero : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
  ∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramBending.ActsZero

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.actsZero_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.actsZero_shift

/--
info: ObeliskV6.Bridges.PairingDiagramBending.actsZero_shift {n m : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : ObeliskV6.Bridges.PairingDiagramBending.ActsZero d) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero (ObeliskV6.Bridges.PairingDiagramShift.shift d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.actsZero_shift

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne

/--
info: ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne {n m : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m}
  (h : ObeliskV6.Bridges.PairingDiagramBending.ActsZero d) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero (ObeliskV6.Bridges.PairingDiagramBending.bendOne d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.actsZero_unbendOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.actsZero_unbendOne

/--
info: ObeliskV6.Bridges.PairingDiagramBending.actsZero_unbendOne {n m : Nat}
  {u : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (m + 1)}
  (h : ObeliskV6.Bridges.PairingDiagramBending.ActsZero u) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero (ObeliskV6.Bridges.PairingDiagramBending.unbendOne u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.actsZero_unbendOne

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne_iff

/--
info: ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne_iff {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) m) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero (ObeliskV6.Bridges.PairingDiagramBending.bendOne d) ↔
    ObeliskV6.Bridges.PairingDiagramBending.ActsZero d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.actsZero_bendOne_iff

/--
info: 'ObeliskV6.Bridges.PairingDiagramBending.kernel_from_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramBending.kernel_from_vacuum

/--
info: ObeliskV6.Bridges.PairingDiagramBending.kernel_from_vacuum
  (hvacuum :
    ∀ (m : Nat) (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 m),
      ObeliskV6.Bridges.PairingDiagramBending.ActsZero t → ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal t)
  {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (hzero : ObeliskV6.Bridges.PairingDiagramBending.ActsZero d) : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramBending.kernel_from_vacuum
