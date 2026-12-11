import ObeliskV6.Bridges.PairingPlanarCompleteness

/-! # Guard entries for `ObeliskV6.Bridges.PairingPlanarCompleteness`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingPlanarCompleteness — `core/ObeliskV6/Bridges/PairingPlanarCompleteness.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.kernel_iff_planar_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.kernel_iff_planar_ideal

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.kernel_iff_planar_ideal {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero d ↔ ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.kernel_iff_planar_ideal

/--
info: def ObeliskV6.Bridges.PairingPlanarCompleteness.differenceTerm : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m :=
fun {n m : Nat} (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
  d.add (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-1) e)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarCompleteness.differenceTerm

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.difference_actsZero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.difference_actsZero_iff

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.difference_actsZero_iff {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingDiagramBending.ActsZero (ObeliskV6.Bridges.PairingPlanarCompleteness.differenceTerm d e) ↔
    ∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.difference_actsZero_iff

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.eval_eq_iff_EqMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.eval_eq_iff_EqMod

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.eval_eq_iff_EqMod {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f =
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f) ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.eval_eq_iff_EqMod

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.term_planar_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.term_planar_completeness

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.term_planar_completeness {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f =
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f) ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (ObeliskV6.Bridges.PairingPlanarCompleteness.differenceTerm d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.term_planar_completeness

/--
info: def ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m → Prop :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) =>
  Quotient.liftOn d ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.diagramInIdeal_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.diagramInIdeal_ofTerm

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.diagramInIdeal_ofTerm {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm d) ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.diagramInIdeal_ofTerm

/--
info: def ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m :=
fun {n m : Nat} (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram d
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram (-1) e)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram_ofTerm

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram_ofTerm {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm d)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm e) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
      (ObeliskV6.Bridges.PairingPlanarCompleteness.differenceTerm d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram_ofTerm

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.planar_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.planar_completeness

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.planar_completeness {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d f = Obelisk.Readings.Pairing.PairingIsing.Diagrams.act e f) ↔
    ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal
      (ObeliskV6.Bridges.PairingPlanarCompleteness.differenceDiagram d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.planar_completeness

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.diagram_kernel_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.diagram_kernel_iff

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.diagram_kernel_iff {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) ↔
    ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.diagram_kernel_iff

/--
info: 'ObeliskV6.Bridges.PairingPlanarCompleteness.identity_zero_not_inIdeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPlanarCompleteness.identity_zero_not_inIdeal

/--
info: ObeliskV6.Bridges.PairingPlanarCompleteness.identity_zero_not_inIdeal :
  ¬ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPlanarCompleteness.identity_zero_not_inIdeal
