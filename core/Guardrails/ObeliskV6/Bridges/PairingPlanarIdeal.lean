import ObeliskV6.Bridges.PairingPlanarIdeal

/-! # Guard entries for `ObeliskV6.Bridges.PairingPlanarIdeal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingPlanarIdeal — `core/ObeliskV6/Bridges/PairingPlanarIdeal.lean` -/

/--
info: def ObeliskV6.Bridges.PairingPlanarIdeal.localE : (n : Nat) →
  Fin (n + 2) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 3) (n + 3) :=
fun (n : Nat) (i : Fin (n + 2)) =>
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i).comp
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarIdeal.localE

/--
info: def ObeliskV6.Bridges.PairingPlanarIdeal.localF3 : (n : Nat) →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 3) (n + 3) :=
fun (n : Nat) (i : Fin (n + 1)) =>
  ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity (n + 3)).add
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
          ((ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.castSucc).add
            (ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.succ)))).add
    (((ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.castSucc).comp
          (ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.succ)).add
      ((ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.succ).comp
        (ObeliskV6.Bridges.PairingPlanarIdeal.localE n i.castSucc)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarIdeal.localF3

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.localF3_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.localF3_zero

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.localF3_zero :
  ObeliskV6.Bridges.PairingPlanarIdeal.localF3 0 0 = ObeliskV6.Bridges.PairingJonesWenzl.f3Term
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.localF3_zero

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3_head

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3_head (n : Nat)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 3) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n 0) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3_head

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3 (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 3) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.eval_localF3

/--
info: inductive ObeliskV6.Bridges.PairingPlanarIdeal.EqMod : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop
number of parameters: 0
constructors:
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.ofRelated : ∀ {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e → ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.refl : ∀ {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m), ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d d
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.symm : ∀ {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e → ObeliskV6.Bridges.PairingPlanarIdeal.EqMod e d
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.trans : ∀ {n m : Nat}
  {d e f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e →
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod e f → ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d f
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.comp_congr : ∀ {n m k : Nat}
  {d d' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k}
  {e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d d' →
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod e e' → ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (d.comp e) (d'.comp e')
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.add_congr : ∀ {n m : Nat}
  {d d' e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d d' →
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod e e' → ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (d.add e) (d'.add e')
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.scale_congr : ∀ {n m : Nat}
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e →
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z e)
ObeliskV6.Bridges.PairingPlanarIdeal.EqMod.local_f3 : ∀ (n : Nat) (i : Fin (n + 1)),
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero (n + 3) (n + 3))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarIdeal.EqMod

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.shift_localF3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.shift_localF3

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.shift_localF3 (n : Nat) (i : Fin (n + 1)) :
  ObeliskV6.Bridges.PairingDiagramShift.shift (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i) =
    ObeliskV6.Bridges.PairingPlanarIdeal.localF3 (n + 1) i.succ
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.shift_localF3

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_localF3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_localF3

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_localF3 (n : Nat) (i : Fin (n + 1)) :
  ObeliskV6.Bridges.PairingDiagramShift.rightShift (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i) =
    ObeliskV6.Bridges.PairingPlanarIdeal.localF3 (n + 1) i.castSucc
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_localF3

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.shift_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.shift_EqMod

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.shift_EqMod {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramShift.shift d)
    (ObeliskV6.Bridges.PairingDiagramShift.shift e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.shift_EqMod

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_EqMod

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_EqMod {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramShift.rightShift d)
    (ObeliskV6.Bridges.PairingDiagramShift.rightShift e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.rightShift_EqMod

/--
info: def ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.eval_eq_of_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.eval_eq_of_EqMod

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.eval_eq_of_EqMod {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.eval_eq_of_EqMod

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.ideal_acts_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.ideal_acts_zero

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.ideal_acts_zero {n m : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.ideal_acts_zero

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.related_add_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.related_add_neg

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.related_add_neg {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (d.add (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1) d))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.related_add_neg

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.related_sub_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.related_sub_add

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.related_sub_add {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((d.add (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1) e)).add e) d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.related_sub_add

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.eqMod_iff_difference_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.eqMod_iff_difference_ideal

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.eqMod_iff_difference_ideal {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal
      (d.add (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1) e))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.eqMod_iff_difference_ideal

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.ideal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.ideal_add

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.ideal_add {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (hd : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d)
  (he : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal e) : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (d.add e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.ideal_add

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.ideal_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.ideal_scale

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.ideal_scale {n m : Nat} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (hd : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.ideal_scale

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_left

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_left {n m k : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (hd : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d)
  (above : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (above.comp d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_left

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_right

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_right {n m k : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k} (hd : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d)
  (below : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (d.comp below)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.ideal_comp_right

/--
info: def ObeliskV6.Bridges.PairingPlanarIdeal.bentPair : (n : Nat) →
  Fin (n + 4) → Fin (n + 2) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) (n + 5) :=
fun (n : Nat) (i : Fin (n + 4)) (j : Fin (n + 2)) =>
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 3) i).comp
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) j)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarIdeal.bentPair

/--
info: 'ObeliskV6.Bridges.PairingPlanarIdeal.bent_f3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarIdeal.bent_f3

/--
info: ObeliskV6.Bridges.PairingPlanarIdeal.bent_f3 (n : Nat) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingPlanarIdeal.bentPair n 2 1)
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
          (ObeliskV6.Bridges.PairingPlanarIdeal.bentPair n 1 1)).add
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1)
            (ObeliskV6.Bridges.PairingPlanarIdeal.bentPair n 0 1)).add
        ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1)
              (ObeliskV6.Bridges.PairingPlanarIdeal.bentPair n 1 0)).add
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
            (ObeliskV6.Bridges.PairingPlanarIdeal.bentPair n 0 0)))))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarIdeal.bent_f3
