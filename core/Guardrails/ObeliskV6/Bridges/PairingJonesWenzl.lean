import ObeliskV6.Bridges.PairingJonesWenzl

/-! # Guard entries for `ObeliskV6.Bridges.PairingJonesWenzl`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingJonesWenzl — `core/ObeliskV6/Bridges/PairingJonesWenzl.lean` -/

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.e1Term : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 3 3 :=
(Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup 1 0).comp
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap 1 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.e1Term

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.e2Term : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 3 3 :=
(Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup 1 (Fin.succ 0)).comp
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap 1 (Fin.succ 0))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.e2Term

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.f3Term : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 3 3 :=
((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity 3).add
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
        (ObeliskV6.Bridges.PairingJonesWenzl.e1Term.add ObeliskV6.Bridges.PairingJonesWenzl.e2Term))).add
  ((ObeliskV6.Bridges.PairingJonesWenzl.e1Term.comp ObeliskV6.Bridges.PairingJonesWenzl.e2Term).add
    (ObeliskV6.Bridges.PairingJonesWenzl.e2Term.comp ObeliskV6.Bridges.PairingJonesWenzl.e1Term))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.f3Term

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.f3Diagram : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram 3 3 :=
Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm ObeliskV6.Bridges.PairingJonesWenzl.f3Term
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.f3Diagram

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.eval_f3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.eval_f3

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.eval_f3 {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval ObeliskV6.Bridges.PairingJonesWenzl.f3Term f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.eval_f3

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.act_f3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.act_f3

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.act_f3 {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act ObeliskV6.Bridges.PairingJonesWenzl.f3Diagram f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.act_f3

/--
info: structure ObeliskV6.Bridges.PairingJonesWenzl.Coefficients : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.unitCoeff : Obelisk.Readings.Pairing.PairingIsing.Scalar
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.first : Obelisk.Readings.Pairing.PairingIsing.Scalar
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.second : Obelisk.Readings.Pairing.PairingIsing.Scalar
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.forward : Obelisk.Readings.Pairing.PairingIsing.Scalar
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.backward : Obelisk.Readings.Pairing.PairingIsing.Scalar
constructor:
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients.mk
    (unitCoeff first second forward backward : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
    ObeliskV6.Bridges.PairingJonesWenzl.Coefficients
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.Coefficients

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients : Obelisk.Readings.Pairing.PairingIsing.Scalar →
  ObeliskV6.Bridges.PairingJonesWenzl.Coefficients :=
fun (t : Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  { unitCoeff := t, first := -Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * t,
    second := -Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * t, forward := t, backward := t }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 3 3 :=
fun (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) =>
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale c.unitCoeff
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity 3)).add
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale c.first ObeliskV6.Bridges.PairingJonesWenzl.e1Term).add
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale c.second
            ObeliskV6.Bridges.PairingJonesWenzl.e2Term).add
        ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale c.forward
              (ObeliskV6.Bridges.PairingJonesWenzl.e1Term.comp ObeliskV6.Bridges.PairingJonesWenzl.e2Term)).add
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale c.backward
            (ObeliskV6.Bridges.PairingJonesWenzl.e2Term.comp ObeliskV6.Bridges.PairingJonesWenzl.e1Term)))))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.combinationDiagram : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram 3 3 :=
fun (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.combinationDiagram

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_related

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_related (t : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm (ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients t))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale t ObeliskV6.Bridges.PairingJonesWenzl.f3Term)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_related

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_diagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_diagram

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_diagram (t : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingJonesWenzl.combinationDiagram (ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients t) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram t ObeliskV6.Bridges.PairingJonesWenzl.f3Diagram
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_diagram

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.eval_kernelCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.eval_kernelCoefficients

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.eval_kernelCoefficients {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (t : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm (ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients t))
      f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec t
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval ObeliskV6.Bridges.PairingJonesWenzl.f3Term f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.eval_kernelCoefficients

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_vanish

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_vanish
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (t : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm (ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients t))
      f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients_vanish

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.firstPath : Obelisk.Readings.Pairing.PairingIsing.Charges.Path 3
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
  (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_one
    (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.firstPath

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.secondPath : Obelisk.Readings.Pairing.PairingIsing.Charges.Path 3
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
  (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_psi
    (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.psi_sigma
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.secondPath

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.firstProbe : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
fun
    (x :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path 3 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) =>
  match x with
  |
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge_1 tail) =>
    if c = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.firstProbe

/--
info: def ObeliskV6.Bridges.PairingJonesWenzl.secondProbe : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
fun
    (x :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path 3 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) =>
  match x with
  |
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge_1 tail) =>
    if c = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesWenzl.secondProbe

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.combination_firstPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.combination_firstPath

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.combination_firstPath (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c) f
      ObeliskV6.Bridges.PairingJonesWenzl.firstPath =
    (c.unitCoeff + Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * c.first +
              Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * c.second +
            c.forward +
          c.backward) *
        f ObeliskV6.Bridges.PairingJonesWenzl.firstPath +
      (Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * c.second + c.forward) *
        f ObeliskV6.Bridges.PairingJonesWenzl.secondPath
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.combination_firstPath

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.combination_secondPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.combination_secondPath

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.combination_secondPath (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c) f
      ObeliskV6.Bridges.PairingJonesWenzl.secondPath =
    (Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * c.second + c.backward) *
        f ObeliskV6.Bridges.PairingJonesWenzl.firstPath +
      (c.unitCoeff + Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * c.second) *
        f ObeliskV6.Bridges.PairingJonesWenzl.secondPath
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.combination_secondPath

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.one_sigma_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.one_sigma_kernel

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.one_sigma_kernel (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) :
  (∀
      (f :
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
          Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c) f =
        Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) ↔
    c = ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients c.unitCoeff
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.one_sigma_kernel

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c) f =
        Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) ↔
    c = ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients c.unitCoeff
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel_exists

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel_exists (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingJonesWenzl.combinationTerm c) f =
        Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) ↔
    ∃ (t : Obelisk.Readings.Pairing.PairingIsing.Scalar), c = ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients t
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.exact_local_kernel_exists

/--
info: 'ObeliskV6.Bridges.PairingJonesWenzl.exact_local_diagram_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesWenzl.exact_local_diagram_kernel

/--
info: ObeliskV6.Bridges.PairingJonesWenzl.exact_local_diagram_kernel (c : ObeliskV6.Bridges.PairingJonesWenzl.Coefficients) :
  (∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 3 a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (ObeliskV6.Bridges.PairingJonesWenzl.combinationDiagram c) f =
        Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) ↔
    c = ObeliskV6.Bridges.PairingJonesWenzl.kernelCoefficients c.unitCoeff
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesWenzl.exact_local_diagram_kernel
