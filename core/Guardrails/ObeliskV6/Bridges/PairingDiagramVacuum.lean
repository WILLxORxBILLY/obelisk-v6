import ObeliskV6.Bridges.PairingDiagramVacuum

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramVacuum`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramVacuum — `core/ObeliskV6/Bridges/PairingDiagramVacuum.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.cap_insert_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.cap_insert_same

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.cap_insert_same {m : Nat} (i : Fin (2 * m + 1))
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (2 * m) i).comp
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i w)))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.cap_insert_same

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.cap_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.cap_word

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.cap_word (m : Nat) (i : Fin (2 * m + 1))
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (m + 1)) :
  ∃ (a : Obelisk.Readings.Pairing.PairingIsing.Scalar),
    ∃ (v : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
        ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (2 * m) i).comp
          (ObeliskV6.Bridges.PairingDiagramNormalForm.term w))
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a
          (ObeliskV6.Bridges.PairingDiagramNormalForm.term v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.cap_word

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.cup_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.cup_sum

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.cup_sum (m : Nat) (i : Fin (2 * m + 1))
  (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m) :
  ∃ (d : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination (m + 1)),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (2 * m) i).comp
        (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c))
      (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.cup_sum

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.cap_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.cap_sum

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.cap_sum (m : Nat) (i : Fin (2 * m + 1))
  (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination (m + 1)) :
  ∃ (d : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (2 * m) i).comp
        (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c))
      (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.cap_sum

/--
info: def ObeliskV6.Bridges.PairingDiagramVacuum.castTarget : {n m k : Nat} →
  m = k →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n k :=
fun {n m k : Nat} (h : m = k) (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) => h ▸ t
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramVacuum.castTarget

/--
info: def ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n → Prop :=
fun {n : Nat} (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related t
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 n) ∨
    ∃ (m : Nat),
      ∃ (h : 2 * m = n),
        ∃ (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m),
          Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related t
            (ObeliskV6.Bridges.PairingDiagramVacuum.castTarget h (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_related

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_related {n : Nat}
  {t s : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n}
  (ht : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t)
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related s t) : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum s
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_sum

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_sum {m : Nat}
  (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m) :
  ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_sum

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_add

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_add {n : Nat}
  {t s : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n}
  (ht : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t) (hs : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum s) :
  ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum (t.add s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_add

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_scale

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_scale {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  {t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n}
  (ht : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t) :
  ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_scale

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cup

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cup (n : Nat) (i : Fin (n + 1))
  {t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n}
  (ht : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t) :
  ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i).comp t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cup

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cap

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cap (n : Nat) (i : Fin (n + 1))
  {t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (n + 2)}
  (ht : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t) :
  ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i).comp t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.isCupSum_cap

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.applyTerm_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.applyTerm_normalize

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.applyTerm_normalize {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (u : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n)
  (hu : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum u) : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum (d.comp u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.applyTerm_normalize

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.term_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.term_normalize

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.term_normalize {n : Nat}
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 n) : ObeliskV6.Bridges.PairingDiagramVacuum.IsCupSum t
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.term_normalize

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_normalize

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_normalize (m : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * m)) :
  ∃ (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related t (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_normalize

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_odd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_odd_zero

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_odd_zero (m : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * m + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related t
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 (2 * m + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.vacuum_odd_zero

/--
info: 'ObeliskV6.Bridges.PairingDiagramVacuum.applyCupWord_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramVacuum.applyCupWord_normalize

/--
info: ObeliskV6.Bridges.PairingDiagramVacuum.applyCupWord_normalize (m k : Nat)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (2 * m) (2 * k))
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ∃ (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination k),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (d.comp (ObeliskV6.Bridges.PairingDiagramNormalForm.term w))
      (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramVacuum.applyCupWord_normalize
