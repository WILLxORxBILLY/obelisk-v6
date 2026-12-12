import ObeliskV6.Bridges.PairingAdaptiveProtocol

/-! # Guard entries for `ObeliskV6.Bridges.PairingAdaptiveProtocol`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingAdaptiveProtocol — `core/ObeliskV6/Bridges/PairingAdaptiveProtocol.lean` -/

/--
info: inductive ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction : Nat → Type
number of parameters: 1
constructors:
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.tl : {n : Nat} →
  Fin (2 * n + 1) → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos : {n : Nat} →
  Fin (2 * n + 1) → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidNeg : {n : Nat} →
  Fin (2 * n + 1) → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condTL : {n : Nat} →
  Fin (2 * n + 1) → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condBraid : {n : Nat} →
  Fin (2 * n + 1) → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction

/--
info: inductive ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect : Nat → Type
number of parameters: 1
constructors:
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n
ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop : {n : Nat} →
  ObeliskV6.Bridges.PairingIsingLinear.Matching n → ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect

/--
info: @[reducible] def ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC

/--
info: @[reducible] def ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC : Nat → Type :=
fun (n : Nat) =>
  (s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
    ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n →
    Bool →
      {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
        ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t →
          ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t :=
fun (n : Nat) (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
    {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t) =>
  match act with
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.tl i => ObeliskV6.Bridges.PairingIsingBraid.eC i f
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos i => ObeliskV6.Bridges.PairingIsingBraid.R i f
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidNeg i => ObeliskV6.Bridges.PairingIsingBraid.Rinv i f
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condTL i =>
    if o = true then ObeliskV6.Bridges.PairingIsingBraid.eC i f else f
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condBraid i =>
    if o = true then ObeliskV6.Bridges.PairingIsingBraid.R i f else ObeliskV6.Bridges.PairingIsingBraid.Rinv i f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_zero

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_zero (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o ObeliskV6.Bridges.PairingCyclotomicAction.zeroC =
    ObeliskV6.Bridges.PairingCyclotomicAction.zeroC
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_zero

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_add

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_add (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o (ObeliskV6.Bridges.PairingCyclotomicAction.addC f g) =
    ObeliskV6.Bridges.PairingCyclotomicAction.addC (ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o f)
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_add

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_scale

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_scale (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  {s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff)
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) s t) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o (ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z (ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC_scale

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n →
    ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun (n : Nat) (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n)
    (q :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
  b (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube n q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC : (n : Nat) →
  ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1)) Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n :=
fun (n : Nat)
    (f :
      ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC_toVacuumVecC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC_toVacuumVecC

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC_toVacuumVecC (n : Nat)
  (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC n b) =
    b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC_toVacuumVecC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC_ofVacuumVecC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC_ofVacuumVecC

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC_ofVacuumVecC (n : Nat)
  (f :
    ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC n f) =
    f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC_ofVacuumVecC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n → ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n :=
fun (n : Nat) (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n)
    (s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  match s, t with
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one,
    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one =>
    ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC n b
  | x, x_1 => ObeliskV6.Bridges.PairingCyclotomicAction.zeroC
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n → ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n :=
fun (n : Nat) (Ψ : ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC n
    (Ψ Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n →
    Bool →
      ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n → ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n :=
fun (n : Nat) (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
    (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC n
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.toVacuumVecC n b))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n →
    Bool →
      ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n →
        ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n :=
fun (n : Nat) (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
    (Ψ : ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n)
    (s t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.vecStepC n act o (Ψ s t)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.cubeSumC : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) →
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (x : Nat)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cube x → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (Obelisk.Readings.Pairing.PairingIsing.Cube x → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff)
    x ObeliskV6.Bridges.PairingAdaptiveProtocol.cubeSumC._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.cubeSumC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.formC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (n : Nat) (u v : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) =>
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar
      (Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight (n + 1)) *
    ObeliskV6.Bridges.PairingAdaptiveProtocol.cubeSumC n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      u x * v x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.formC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingBoundaryC : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.Matching n → ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n :=
fun (n : Nat) (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (ObeliskV6.Bridges.PairingIsingLinear.state n q x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingBoundaryC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (n : Nat) (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n)
    (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) =>
  match eff with
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord w =>
    b (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q =>
    ObeliskV6.Bridges.PairingAdaptiveProtocol.formC n b
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingBoundaryC n q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorObserveC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (n : Nat) (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n)
    (Ψ : ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n eff
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n Ψ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorObserveC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_embedSectorC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_embedSectorC

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_embedSectorC (n : Nat)
  (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC n b) =
    b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_embedSectorC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC_step

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC_step (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  (b : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC n act o
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC n b) =
    ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC n act o b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC_step

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_step

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_step (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  (Ψ : ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC n act o Ψ) =
    ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC n act o
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n Ψ)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC_step

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.isingRep : (n : Nat) →
  ObeliskV6.Forms.AdaptiveProtocol.Representation (ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n)
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n)
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) Bool
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n) Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (n : Nat) =>
  { boundaryStep := ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC n,
    carrierStep := ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC n,
    boundaryObserve := ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n,
    carrierObserve := ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorObserveC n,
    embed := ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC n,
    retract := ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n, retract_embed := ⋯, embed_step := ⋯,
    retract_step := ⋯, observe_retract := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.isingRep

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC_separates

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC_separates (n : Nat)
  (left right : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n)
  (h :
    ∀ (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n),
      ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n eff left =
        ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n eff right) :
  left = right
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC_separates

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.loopObserveC_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.loopObserveC_separates

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.loopObserveC_separates (n : Nat)
  (left right : ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n)
  (h :
    ∀ (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n),
      ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q) left =
        ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q) right) :
  left = right
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.loopObserveC_separates

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.ising_sector_samePredictions_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.ising_sector_samePredictions_iff

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.ising_sector_samePredictions_iff (n : Nat)
  (Ψ Φ : ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n) :
  (ObeliskV6.Bridges.PairingAdaptiveProtocol.isingRep n).SamePredictions Ψ Φ ↔
    ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n Ψ =
      ObeliskV6.Bridges.PairingAdaptiveProtocol.retractSectorC n Φ
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.ising_sector_samePredictions_iff

/--
info: @[reducible] def ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC : Nat → Type :=
fun (n : Nat) =>
  List
    (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff ×
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n →
    Bool →
      ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n →
        ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n :=
fun (n : Nat) (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
    (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  match act with
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.tl i =>
    ObeliskV6.Bridges.PairingAdaptiveProtocol.stepTLComb✝ n i c
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos i =>
    ObeliskV6.Bridges.PairingAdaptiveProtocol.stepCrossingComb✝ n Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv i c
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidNeg i =>
    ObeliskV6.Bridges.PairingAdaptiveProtocol.stepCrossingComb✝ n Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a i c
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condTL i =>
    if o = true then ObeliskV6.Bridges.PairingAdaptiveProtocol.stepTLComb✝ n i c else c
  | ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.condBraid i =>
    if o = true then
      ObeliskV6.Bridges.PairingAdaptiveProtocol.stepCrossingComb✝ n Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv i c
    else
      ObeliskV6.Bridges.PairingAdaptiveProtocol.stepCrossingComb✝ n
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a i c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombVecC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n →
    ObeliskV6.Bridges.PairingCyclotomicAction.VecC (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun (n : Nat) (x : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  List.brecOn x (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombVecC._f n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombVecC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n → ObeliskV6.Bridges.PairingAdaptiveProtocol.BoundaryC n :=
fun (n : Nat) (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.ofVacuumVecC n
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombVecC n c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.SectorCarrierC n :=
fun (n : Nat) (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.embedSectorC n (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (n : Nat) (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n)
    (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryObserveC n eff
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_step

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_step (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n act o c) =
    ObeliskV6.Bridges.PairingAdaptiveProtocol.boundaryStepC n act o
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_step

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC_step

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC_step (n : Nat)
  (act : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) (o : Bool)
  (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n act o c) =
    ObeliskV6.Bridges.PairingAdaptiveProtocol.sectorStepC n act o
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC n c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC_step

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramEval_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramEval_intertwines

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramEval_intertwines {n d : Nat}
  (protocol :
    ObeliskV6.Forms.AdaptiveProtocol.Protocol (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) Bool
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n) d)
  (record : List Bool) (c : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) :
  ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n) protocol record c =
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.isingRep n).carrierLaw protocol record
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.combToSectorC n c) ∧
    ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n) protocol record c =
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.isingRep n).boundaryLaw protocol record
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramEval_intertwines

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions : (n : Nat) →
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n →
    ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n → Prop :=
fun (n : Nat) (c₁ c₂ : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) =>
  ∀ (d : Nat)
    (protocol :
      ObeliskV6.Forms.AdaptiveProtocol.Protocol (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction n) Bool
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect n) d)
    (record : List Bool),
    ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n) protocol record c₁ =
      ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC n)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n) protocol record c₂
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_realize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_realize_eq

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_realize_eq (n : Nat)
  (c₁ c₂ : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions n c₁ c₂ ↔
    ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c₁ =
      ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n c₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_realize_eq

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_loops_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_loops_eq

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_loops_eq (n : Nat)
  (c₁ c₂ : ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions n c₁ c₂ ↔
    ∀ (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n),
      ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q) c₁ =
        ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q) c₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramComb_samePredictions_iff_loops_eq

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingTerm : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.Matching n →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1)) :=
fun (n : Nat) (p : ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
  ObeliskV6.Bridges.PairingDiagramNormalForm.term
    (ObeliskV6.Bridges.PairingDiagramNormalForm.encode (n + 1) p.raw ⋯ ⋯ ⋯)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingTerm

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramCombC n :=
fun (n : Nat) (s : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
  List.map
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
      match x with
      | (a, p) =>
        (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar a,
          ObeliskV6.Bridges.PairingAdaptiveProtocol.matchingTerm n p))
    s
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_ofFormalSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_ofFormalSum

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_ofFormalSum (n : Nat)
  (s : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC n (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s)
      x =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (ObeliskV6.Bridges.PairingIsingLinear.realize n s x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.realizeCombC_ofFormalSum

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC_loop_ofFormalSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC_loop_ofFormalSum

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC_loop_ofFormalSum (n : Nat)
  (s : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC n
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop q)
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (ObeliskV6.Bridges.PairingIsingLinear.loopEval n s q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC_loop_ofFormalSum

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.formalSum_samePredictions_iff_realize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.formalSum_samePredictions_iff_realize_eq

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.formalSum_samePredictions_iff_realize_eq (n : Nat)
  (s₁ s₂ : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  (ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions n
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s₁)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s₂) ↔
      ObeliskV6.Bridges.PairingIsingLinear.realize n s₁ = ObeliskV6.Bridges.PairingIsingLinear.realize n s₂) ∧
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions n
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s₁)
        (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum n s₂) ↔
      ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n s₁ s₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.formalSum_samePredictions_iff_realize_eq

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.planarTerm_samePredictions_iff_eqMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.planarTerm_samePredictions_iff_eqMod

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.planarTerm_samePredictions_iff_eqMod (n : Nat)
  (t₁ t₂ : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1))) :
  ObeliskV6.Bridges.PairingAdaptiveProtocol.DiagramSamePredictions n [(1, t₁)] [(1, t₂)] ↔
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod t₁ t₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.planarTerm_samePredictions_iff_eqMod

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1 : ObeliskV6.Bridges.PairingIsingLinear.Matching 1 :=
{ raw := ObeliskV6.Bridges.PairingGram.p₁, valid := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1._proof_1,
  nc := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1._proof_2,
  size := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1._proof_3 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2 : ObeliskV6.Bridges.PairingIsingLinear.Matching 1 :=
{ raw := ObeliskV6.Bridges.PairingGram.p₂, valid := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2._proof_1,
  nc := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2._proof_2,
  size := ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2._proof_3 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2 : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1 →
  ObeliskV6.Forms.AdaptiveProtocol.Protocol (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction 1) Bool
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1) 2 :=
fun (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1) =>
  ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos
      ⟨1, ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2._proof_1⟩)
    fun (x : Bool) =>
    ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos
        ⟨0, ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2._proof_2⟩)
      fun (x : Bool) => ObeliskV6.Forms.AdaptiveProtocol.Protocol.finish eff
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2

/--
info: def ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP2ToP1 : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1 →
  ObeliskV6.Forms.AdaptiveProtocol.Protocol (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction 1) Bool
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1) 2 :=
fun (eff : ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect 1) =>
  ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch
    (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos
      ⟨0, ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2._proof_2⟩)
    fun (x : Bool) =>
    ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch
      (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingAction.braidPos
        ⟨1, ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2._proof_1⟩)
      fun (x : Bool) => ObeliskV6.Forms.AdaptiveProtocol.Protocol.finish eff
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP2ToP1

/--
info: 'ObeliskV6.Bridges.PairingAdaptiveProtocol.pairing_adaptive_two_cell_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingAdaptiveProtocol.pairing_adaptive_two_cell_witness

/--
info: ObeliskV6.Bridges.PairingAdaptiveProtocol.pairing_adaptive_two_cell_witness :
  (ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord (false, ())))
          [true, true]
          (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
            [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1)]) =
        some
          (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar
            Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) ∧
      ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord (true, ())))
            [true, true]
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
              [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1)]) =
          some
            (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar
              Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) ∧
        ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2
                (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop
                  ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1))
              [true, true]
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
                [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1)]) =
            some
              (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar
                Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) ∧
          ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP1ToP2
                (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.loop
                  ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2))
              [true, true]
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
                [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP1)]) =
            some 2) ∧
    (ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP2ToP1
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord (false, ())))
            [true, true]
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
              [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2)]) =
          some 2 ∧
        ObeliskV6.Forms.AdaptiveProtocol.eval (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramStepC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.diagramObserveC 1)
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.braidP2ToP1
              (ObeliskV6.Bridges.PairingAdaptiveProtocol.IsingEffect.coord (true, ())))
            [true, true]
            (ObeliskV6.Bridges.PairingAdaptiveProtocol.ofFormalSum 1
              [(1, ObeliskV6.Bridges.PairingAdaptiveProtocol.mP2)]) =
          some 0) ∧
      (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                    ObeliskPairing.Majorana.Majorana.C4).fst :
              Rat) /
            (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                    ObeliskPairing.Majorana.Majorana.A4).fst :
              Rat) =
          1 / 2 ∧
        ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap false
            (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4) =
          ObeliskV6.Bridges.AdaptiveMajorana.scaleC 2
            (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingAdaptiveProtocol.pairing_adaptive_two_cell_witness
