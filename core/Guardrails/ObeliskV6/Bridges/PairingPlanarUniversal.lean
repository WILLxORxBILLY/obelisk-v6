import ObeliskV6.Bridges.PairingPlanarUniversal

/-! # Guard entries for `ObeliskV6.Bridges.PairingPlanarUniversal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingPlanarUniversal — `core/ObeliskV6/Bridges/PairingPlanarUniversal.lean` -/

/--
info: structure ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.rel : {n m : Nat} →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.ofRelated : ∀ {n m : Nat}
      {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e → self.rel d e
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.refl : ∀ {n m : Nat}
      (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m), self.rel d d
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.symm : ∀ {n m : Nat}
      {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}, self.rel d e → self.rel e d
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.trans : ∀ {n m : Nat}
      {d e f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}, self.rel d e → self.rel e f → self.rel d f
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.comp_congr : ∀ {n m k : Nat}
      {d d' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k}
      {e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      self.rel d d' → self.rel e e' → self.rel (d.comp e) (d'.comp e')
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.add_congr : ∀ {n m : Nat}
      {d d' e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      self.rel d d' → self.rel e e' → self.rel (d.add e) (d'.add e')
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.scale_congr : ∀ {n m : Nat}
      (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
      {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      self.rel d e →
        self.rel (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z e)
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.shift_congr : ∀ {n m : Nat}
      {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      self.rel d e →
        self.rel (ObeliskV6.Bridges.PairingDiagramShift.shift d) (ObeliskV6.Bridges.PairingDiagramShift.shift e)
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.rightShift_congr : ∀ {n m : Nat}
      {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
      self.rel d e →
        self.rel (ObeliskV6.Bridges.PairingDiagramShift.rightShift d)
          (ObeliskV6.Bridges.PairingDiagramShift.rightShift e)
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.f3_zero : self.rel
      ObeliskV6.Bridges.PairingJonesWenzl.f3Term (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 3 3)
constructor:
  ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence.mk
    (rel :
      {n m : Nat} →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
          Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop)
    (ofRelated :
      ∀ {n m : Nat} {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e → rel d e)
    (refl : ∀ {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m), rel d d)
    (symm : ∀ {n m : Nat} {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}, rel d e → rel e d)
    (trans :
      ∀ {n m : Nat} {d e f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}, rel d e → rel e f → rel d f)
    (comp_congr :
      ∀ {n m k : Nat} {d d' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k}
        {e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        rel d d' → rel e e' → rel (d.comp e) (d'.comp e'))
    (add_congr :
      ∀ {n m : Nat} {d d' e e' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        rel d d' → rel e e' → rel (d.add e) (d'.add e'))
    (scale_congr :
      ∀ {n m : Nat} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
        {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        rel d e →
          rel (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
            (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z e))
    (shift_congr :
      ∀ {n m : Nat} {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        rel d e → rel (ObeliskV6.Bridges.PairingDiagramShift.shift d) (ObeliskV6.Bridges.PairingDiagramShift.shift e))
    (rightShift_congr :
      ∀ {n m : Nat} {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
        rel d e →
          rel (ObeliskV6.Bridges.PairingDiagramShift.rightShift d) (ObeliskV6.Bridges.PairingDiagramShift.rightShift e))
    (f3_zero :
      rel ObeliskV6.Bridges.PairingJonesWenzl.f3Term (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 3 3)) :
    ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence

/--
info: 'ObeliskV6.Bridges.PairingPlanarUniversal.contains_localF3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarUniversal.contains_localF3

/--
info: ObeliskV6.Bridges.PairingPlanarUniversal.contains_localF3
  (R : ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence) (n : Nat) (i : Fin (n + 1)) :
  R.rel (ObeliskV6.Bridges.PairingPlanarIdeal.localF3 n i)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero (n + 3) (n + 3))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarUniversal.contains_localF3

/--
info: 'ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_minimal

/--
info: ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_minimal (R : ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence)
  {n m : Nat} {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) : R.rel d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_minimal

/--
info: def ObeliskV6.Bridges.PairingPlanarUniversal.generatedCongruence : ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence :=
{ rel := fun {n m : Nat} => ObeliskV6.Bridges.PairingPlanarIdeal.EqMod, ofRelated := ⋯, refl := ⋯, symm := ⋯,
  trans := ⋯, comp_congr := ⋯, add_congr := ⋯, scale_congr := ⋯, shift_congr := ⋯, rightShift_congr := ⋯,
  f3_zero := ObeliskV6.Bridges.PairingPlanarUniversal.generatedCongruence._proof_2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarUniversal.generatedCongruence

/--
info: 'ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_iff_every_planar_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_iff_every_planar_congruence

/--
info: ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_iff_every_planar_congruence {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e ↔
    ∀ (R : ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence), R.rel d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarUniversal.eqMod_iff_every_planar_congruence

/--
info: 'ObeliskV6.Bridges.PairingPlanarUniversal.ideal_iff_every_planar_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarUniversal.ideal_iff_every_planar_congruence

/--
info: ObeliskV6.Bridges.PairingPlanarUniversal.ideal_iff_every_planar_congruence {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d ↔
    ∀ (R : ObeliskV6.Bridges.PairingPlanarUniversal.PlanarCongruence),
      R.rel d (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarUniversal.ideal_iff_every_planar_congruence
