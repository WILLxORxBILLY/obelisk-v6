import ObeliskV6.Bridges.RemainingAuditForced

/-! # Guard entries for `ObeliskV6.Bridges.RemainingAuditForced`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.RemainingAuditForced — `core/ObeliskV6/Bridges/RemainingAuditForced.lean` -/

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.d8BitFn : Nat → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (m : Nat) (g : ObeliskV6.Bridges.MirrorExtension.D) =>
  match List.idxOf? g ObeliskV6.Bridges.MirrorExtension.allD with
  | some i => if m.testBit i = true then 1 else 0
  | none => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.d8BitFn

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.isValidXChar : Nat → Bool :=
fun (m : Nat) =>
  have χ := ObeliskV6.Bridges.RemainingAuditForced.d8BitFn m;
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        (χ b - χ (ObeliskV6.Bridges.MirrorExtension.mul a b) + χ a) % 2 == 0) &&
    ObeliskV6.Cocycles.Z2xZ2.allG.all fun (k : ObeliskV6.Cocycles.Z2xZ2.G) =>
      χ (ObeliskV6.Bridges.MirrorExtension.iota k) == ObeliskV6.Bridges.MirrorExtension.bv (k.fst ^^ k.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.isValidXChar

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.lineSatisfiesTY : ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  have H := [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota a];
  have conjH := List.map (ObeliskV6.Bridges.MirrorTwoCategory.conj ObeliskV6.Bridges.MirrorExtension.mirror) H;
  List.filter (fun (h : ObeliskV6.Bridges.MirrorExtension.D) => conjH.contains h) H ==
    [ObeliskV6.Bridges.MirrorExtension.one]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.lineSatisfiesTY

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.mirrorTwoCategory_x_and_H_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.mirrorTwoCategory_x_and_H_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.mirrorTwoCategory_x_and_H_forced :
  (List.filter ObeliskV6.Bridges.RemainingAuditForced.isValidXChar (List.range 256)).length = 2 ∧
    List.filter ObeliskV6.Bridges.RemainingAuditForced.lineSatisfiesTY ObeliskV6.Bridges.MirrorTwoCategory.lines =
      [(true, false), (false, true)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.mirrorTwoCategory_x_and_H_forced

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.maxAbelian3 : List (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) :=
[ObeliskV6.Bridges.QuaternionFourClass.Mi, ObeliskV6.Bridges.QuaternionFourClass.Mj,
  ObeliskV6.Bridges.QuaternionFourClass.Mk]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.maxAbelian3

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.embedSubGt : (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) →
  ObeliskV6.Bridges.SwapExtension.Gt → Bool :=
fun (M : ObeliskV6.Bridges.QuaternionFourClass.G → Bool) (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  decide ((↑u : Nat) < 16) && M ⟨(↑u : Nat) % 16, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.embedSubGt

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.meetsInN : (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) → Bool :=
fun (M : ObeliskV6.Bridges.QuaternionFourClass.G → Bool) =>
  have H := List.filter (ObeliskV6.Bridges.RemainingAuditForced.embedSubGt M) (List.finRange 32);
  (List.finRange 32).all fun (u : Fin 32) =>
    (ObeliskV6.Bridges.RemainingAuditForced.embedSubGt M u &&
        H.any fun (h : ObeliskV6.Bridges.SwapExtension.Gt) =>
          ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s h == u) ==
      ObeliskV6.Bridges.SwapExtension.inN u
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.meetsInN

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.swapExtension_H_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.swapExtension_H_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.swapExtension_H_forced :
  ObeliskV6.Bridges.RemainingAuditForced.meetsInN ObeliskV6.Bridges.QuaternionFourClass.Mi = true ∧
    ObeliskV6.Bridges.RemainingAuditForced.meetsInN ObeliskV6.Bridges.QuaternionFourClass.Mj = true ∧
      ObeliskV6.Bridges.RemainingAuditForced.meetsInN ObeliskV6.Bridges.QuaternionFourClass.Mk = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.swapExtension_H_forced

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.e01F2 : ObeliskV6.Bridges.LorentzCone.F2 :=
fun (k : Nat) => if k = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.e01F2

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.spinorTwoForms_eigenvalues_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.spinorTwoForms_eigenvalues_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.spinorTwoForms_eigenvalues_forced (c : ObeliskV6.Forms.Gauss.GQ) :
  ((∀ (F : ObeliskV6.Bridges.LorentzCone.F2),
        ObeliskV6.Bridges.SpinorTwoForms.phiPlus (ObeliskV6.Bridges.LorentzCone.applyJ F) =
          ObeliskV6.Forms.Hermitian.smulM c (ObeliskV6.Bridges.SpinorTwoForms.phiPlus F)) ↔
      c = ObeliskV6.Forms.Gauss.GQ.I) ∧
    ((∀ (F : ObeliskV6.Bridges.LorentzCone.F2),
        ObeliskV6.Bridges.SpinorTwoForms.phiMinus (ObeliskV6.Bridges.LorentzCone.applyJ F) =
          ObeliskV6.Forms.Hermitian.smulM c (ObeliskV6.Bridges.SpinorTwoForms.phiMinus F)) ↔
      c = -ObeliskV6.Forms.Gauss.GQ.I)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.spinorTwoForms_eigenvalues_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.selfDualHolonomy_sign_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.selfDualHolonomy_sign_invisible

/--
info: ObeliskV6.Bridges.RemainingAuditForced.selfDualHolonomy_sign_invisible (k : ObeliskV6.Forms.Gauss.GQ)
  (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P) (hx : Obelisk.ExteriorField.bracket x s ≠ 0)
  (hy : Obelisk.ExteriorField.bracket y s ≠ 0) :
  (ObeliskV6.Forms.Hermitian.detM
          (ObeliskV6.Forms.Hermitian.smulM k
            (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y))) =
        1 ↔
      k = 1 ∨ k = -1) ∧
    ∀ (Q : ObeliskV6.Forms.Hermitian.MC),
      ObeliskV6.Bridges.LorentzCone.lorentz
          (ObeliskV6.Bridges.LorentzCone.negM
            (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y)))
          Q =
        ObeliskV6.Bridges.LorentzCone.lorentz
          (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y)) Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.selfDualHolonomy_sign_invisible

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.hqPort : Nat → Obelisk.ExteriorField.Port Rat :=
fun (x : Nat) =>
  match x with
  | 0 => ObeliskV6.Bridges.SignedCycleHolonomy.pInf
  | 1 => ObeliskV6.Bridges.SignedCycleHolonomy.pOne
  | 2 => ObeliskV6.Bridges.SignedCycleHolonomy.pZero
  | x => ObeliskV6.Bridges.SignedCycleHolonomy.pMinus
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.hqPort

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.perms4HQ : List (List Nat) :=
have L := [0, 1, 2, 3];
List.filter (fun (xs : List Nat) => decide xs.Nodup)
  (List.flatMap
    (fun (a : Nat) =>
      List.flatMap (fun (b : Nat) => List.flatMap (fun (c : Nat) => List.map (fun (d : Nat) => [a, b, c, d]) L) L) L)
    L)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.perms4HQ

/--
info: def ObeliskV6.Bridges.RemainingAuditForced.isFlatSquarePerm : List Nat → Bool :=
fun (π : List Nat) =>
  have p0 := ObeliskV6.Bridges.RemainingAuditForced.hqPort (π.getD 0 0);
  have p1 := ObeliskV6.Bridges.RemainingAuditForced.hqPort (π.getD 1 0);
  have p2 := ObeliskV6.Bridges.RemainingAuditForced.hqPort (π.getD 2 0);
  have p3 := ObeliskV6.Bridges.RemainingAuditForced.hqPort (π.getD 3 0);
  ObeliskV6.Bridges.PortTransport.squareHol p0 p1 p2 p3 ObeliskV6.Bridges.SignedCycleHolonomy.pInf ==
      ObeliskV6.Bridges.PortTransport.negP ObeliskV6.Bridges.SignedCycleHolonomy.pInf &&
    ObeliskV6.Bridges.PortTransport.squareHol p0 p1 p2 p3 ObeliskV6.Bridges.SignedCycleHolonomy.pZero ==
      ObeliskV6.Bridges.PortTransport.negP ObeliskV6.Bridges.SignedCycleHolonomy.pZero
-/
#guard_msgs in
#print ObeliskV6.Bridges.RemainingAuditForced.isFlatSquarePerm

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.signedCycle_flat_squares_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.signedCycle_flat_squares_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.signedCycle_flat_squares_forced :
  ObeliskV6.Bridges.RemainingAuditForced.perms4HQ.length = 24 ∧
    (List.filter ObeliskV6.Bridges.RemainingAuditForced.isFlatSquarePerm
            ObeliskV6.Bridges.RemainingAuditForced.perms4HQ).length =
        8 ∧
      (ObeliskV6.Bridges.RemainingAuditForced.perms4HQ.all fun (π : List Nat) =>
          ObeliskV6.Bridges.RemainingAuditForced.isFlatSquarePerm π ==
            (π.getD 0 0 % 2 == π.getD 2 0 % 2 && π.getD 0 0 % 2 != π.getD 1 0 % 2)) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.signedCycle_flat_squares_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.nullEnergy_root_sign_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.nullEnergy_root_sign_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.nullEnergy_root_sign_forced (l : Rat) (hl : l = 1 ∨ l = -1) :
  (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pplus F) ↔ l = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.nullEnergy_root_sign_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.complexPorts_tau_dihedral_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.complexPorts_tau_dihedral_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.complexPorts_tau_dihedral_forced :
  ObeliskV6.Bridges.Games.ComplexPorts.crossNumC ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
        ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pMinus ≠
      ObeliskV6.Bridges.Games.ComplexPorts.crossNumC ObeliskV6.Forms.ComplexChange.pInf
        ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pMinus ∧
    ∀ (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC),
      ObeliskV6.Bridges.Games.ComplexPorts.tauNum b a c d = ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b c d ∧
        ObeliskV6.Bridges.Games.ComplexPorts.tauDen b a c d = ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b c d ∧
          ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b d c = ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b c d ∧
            ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b d c = ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b c d ∧
              ObeliskV6.Bridges.Games.ComplexPorts.tauNum c d a b =
                  ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b c d ∧
                ObeliskV6.Bridges.Games.ComplexPorts.tauDen c d a b =
                  ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.complexPorts_tau_dihedral_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.twoPortGluing_dual_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.twoPortGluing_dual_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.twoPortGluing_dual_forced (a₀ a₁ β : Rat) (hf0 : (a₀ + a₁ * 0) / (1 + β * 0) = 1)
  (hf1 : (a₀ + a₁ * 1) / (1 + β * 1) = 0) (hden1 : 1 + β ≠ 0) (hden2 : 1 + β * (1 / 2) ≠ 0)
  (hden4 : 1 + β * (1 / 4) ≠ 0)
  (hden_op : 1 + (a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2)) * ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2))) ≠ 0)
  (hsp :
    (a₀ + a₁ * (1 / 4)) / (1 + β * (1 / 4)) =
      ObeliskV6.Bridges.Games.TwoPortGluing.oplus ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2)))
        ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2)))) :
  a₀ = 1 ∧
    a₁ = -1 ∧
      β = 1 ∧
        1 - 1 / 4 ≠ ObeliskV6.Bridges.Games.TwoPortGluing.oplus (1 - 1 / 2) (1 - 1 / 2) ∧
          ∀ (c : Rat), (a₀ + a₁ * c) / (1 + β * c) = ObeliskV6.Bridges.Games.TwoPortGluing.dual c
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.twoPortGluing_dual_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.entropicOrder_dims_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.entropicOrder_dims_unique

/--
info: ObeliskV6.Bridges.RemainingAuditForced.entropicOrder_dims_unique :
  (∀ (d₀ d₁ d₂ : Rat),
      0 < d₂ →
        (∀ (a b : Nat),
            a < 3 →
              b < 3 →
                have d := fun (i : Nat) => if i = 0 then d₀ else if i = 1 then d₁ else d₂;
                d a * d b =
                  (↑(ObeliskV6.Fusion.ising.N a b 0) : Rat) * d 0 + (↑(ObeliskV6.Fusion.ising.N a b 1) : Rat) * d 1 +
                    (↑(ObeliskV6.Fusion.ising.N a b 2) : Rat) * d 2) →
          d₀ = 1 ∧ d₁ = 1 ∧ d₂ * d₂ = 2) ∧
    ∀ (d₀ d₁ d₂ : Rat),
      0 < d₂ →
        (∀ (a b : Nat),
            a < 3 →
              b < 3 →
                have d := fun (i : Nat) => if i = 0 then d₀ else if i = 1 then d₁ else d₂;
                d a * d b =
                  (↑(ObeliskV6.Fusion.repS3.N a b 0) : Rat) * d 0 + (↑(ObeliskV6.Fusion.repS3.N a b 1) : Rat) * d 1 +
                    (↑(ObeliskV6.Fusion.repS3.N a b 2) : Rat) * d 2) →
          d₀ = 1 ∧ d₁ = 1 ∧ d₂ = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.entropicOrder_dims_unique

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.sharedSeed_four_joint_states_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.sharedSeed_four_joint_states_forced

/--
info: ObeliskV6.Bridges.RemainingAuditForced.sharedSeed_four_joint_states_forced (msgF ansF : Bool → Bool → Bool → Bool)
  (hexact :
    ∀ (b s p o : Bool),
      ((if ansF (msgF b s false) false p = o then 1 else 0) + if ansF (msgF b s true) true p = o then 1 else 0) =
        ObeliskV6.Bridges.Information.SharedSeed.tableHalves b s p o)
  (k m : Bool) : ∃ (s : Bool), (k, msgF false s k) = (k, m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.sharedSeed_four_joint_states_forced

/--
info: 'ObeliskV6.Bridges.RemainingAuditForced.vacuumWords_klein_symplectic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RemainingAuditForced.vacuumWords_klein_symplectic

/--
info: ObeliskV6.Bridges.RemainingAuditForced.vacuumWords_klein_symplectic :
  ((List.range 16).all fun (v : Nat) =>
        ObeliskV6.Bridges.Information.VacuumWords.swapV (ObeliskV6.Bridges.Information.VacuumWords.swapV v) == v &&
            ObeliskV6.Bridges.Information.VacuumWords.exchV (ObeliskV6.Bridges.Information.VacuumWords.exchV v) == v &&
          ObeliskV6.Bridges.Information.VacuumWords.swapV (ObeliskV6.Bridges.Information.VacuumWords.exchV v) ==
            ObeliskV6.Bridges.Information.VacuumWords.exchV (ObeliskV6.Bridges.Information.VacuumWords.swapV v)) =
      true ∧
    ((List.range 16).all fun (u : Nat) =>
          (List.range 16).all fun (v : Nat) =>
            ObeliskV6.Bridges.ManyCells.sympN (ObeliskV6.Bridges.Information.VacuumWords.swapV u)
                  (ObeliskV6.Bridges.Information.VacuumWords.swapV v) ==
                ObeliskV6.Bridges.ManyCells.sympN u v &&
              ObeliskV6.Bridges.ManyCells.sympN (ObeliskV6.Bridges.Information.VacuumWords.exchV u)
                  (ObeliskV6.Bridges.Information.VacuumWords.exchV v) ==
                ObeliskV6.Bridges.ManyCells.sympN u v) =
        true ∧
      (List.map (fun (s : List Nat × Bool × Bool) => s.fst)
            ObeliskV6.Bridges.Information.VacuumWords.invStates).eraseDups =
        [[0, 6, 9, 15], [0, 3, 12, 15]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.RemainingAuditForced.vacuumWords_klein_symplectic
