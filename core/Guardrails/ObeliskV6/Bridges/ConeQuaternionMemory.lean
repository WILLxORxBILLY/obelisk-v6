import ObeliskV6.Bridges.ConeQuaternionMemory

/-! # Guard entries for `ObeliskV6.Bridges.ConeQuaternionMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeQuaternionMemory — `core/ObeliskV6/Bridges/ConeQuaternionMemory.lean` -/

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.tX_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.tX_sq

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.tX_sq : ObeliskV6.Bridges.SpinBoundary.tX.sq = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.tX_sq

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.tZ_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.tZ_sq

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.tZ_sq : ObeliskV6.Bridges.SpinBoundary.tZ.sq = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.tZ_sq

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.tX_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.tX_duality

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.tX_duality :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.SpinBoundary.tX.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.tX_duality

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.tZ_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.tZ_duality

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.tZ_duality :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.SpinBoundary.tZ.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.tZ_duality

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.g_tX_tZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.g_tX_tZ

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.g_tX_tZ :
  ObeliskV6.Bridges.Information.MemoryInvariant.g ObeliskV6.Bridges.SpinBoundary.tX.matrix
      ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.g_tX_tZ

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.loop_is_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.loop_is_k

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.loop_is_k :
  ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
      ObeliskV6.Bridges.SpinBoundary.tXZ.matrix ∧
    ObeliskV6.Bridges.QuaternionFourClass.gmul
        (ObeliskV6.Bridges.QuaternionFourClass.ι
          (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gX)))
        (ObeliskV6.Bridges.QuaternionFourClass.ι
          (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gZ))) =
      ObeliskV6.Bridges.QuaternionFourClass.ι
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gXZ))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.loop_is_k

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.q8_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.q8_memory

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.q8_memory :
  ObeliskV6.Bridges.Information.MemoryInvariant.g ObeliskV6.Bridges.SpinBoundary.tX.matrix
        ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
      0 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
          ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
        2 ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tZ.matrix
            ObeliskV6.Bridges.SpinBoundary.tX.matrix =
          2 ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
            (ObeliskV6.Bridges.Information.MemoryInvariant.neg ObeliskV6.Bridges.SpinBoundary.tZ.matrix) =
          2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.q8_memory

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.q8_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.q8_holonomy

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.q8_holonomy :
  ObeliskV6.Bridges.SelfDualHolonomy.mat
        (ObeliskV6.Bridges.SelfDualHolonomy.app
          (ObeliskV6.Bridges.MemoryHolonomy.embed ObeliskV6.Bridges.SpinBoundary.tXZ.matrix)) =
      ObeliskV6.Bridges.MemoryHolonomy.embed ObeliskV6.Bridges.SpinBoundary.tXZ.matrix ∧
    (∀ (v : Rat × Rat),
        ObeliskV6.Bridges.SharedPortMemory.loop
            (ObeliskV6.Bridges.SharedPortMemory.ap ObeliskV6.Bridges.SpinBoundary.tX)
            (ObeliskV6.Bridges.SharedPortMemory.ap ObeliskV6.Bridges.SpinBoundary.tZ) v =
          ObeliskV6.Bridges.Information.PortCost.mv ObeliskV6.Bridges.SpinBoundary.tXZ.matrix v) ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
            ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
          2 + (ObeliskV6.Bridges.MemoryHolonomy.embed ObeliskV6.Bridges.SpinBoundary.tXZ.matrix).a.re +
            (ObeliskV6.Bridges.MemoryHolonomy.embed ObeliskV6.Bridges.SpinBoundary.tXZ.matrix).d.re ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
            ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
          2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.q8_holonomy

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.commutator_is_anticommutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.commutator_is_anticommutation

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.commutator_is_anticommutation :
  ObeliskV6.Bridges.QuaternionFourClass.gmul 1 2 =
      ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1)
        (ObeliskV6.Bridges.QuaternionFourClass.gmul 2 1) ∧
    ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1 =
        ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (true, false, false)) ∧
      ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
          ObeliskV6.Bridges.Information.MemoryInvariant.neg
            (ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul ObeliskV6.Bridges.SpinBoundary.tX.matrix) ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.add
            (ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix)
            (ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul ObeliskV6.Bridges.SpinBoundary.tX.matrix) =
          { a := 2 * 0, b := 0, c := 0, d := 2 * 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.commutator_is_anticommutation

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.channel_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.channel_constant

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.channel_constant (d : Rat) (hd : d ≠ 0) :
  (ObeliskV6.Bridges.Information.MemoryInvariant.add
          (ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix)
          (ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul ObeliskV6.Bridges.SpinBoundary.tX.matrix) =
        { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
          d := 2 * ObeliskV6.Bridges.PairingGram.gramC d } ↔
      4 / d ^ 2 =
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
          ObeliskV6.Bridges.SpinBoundary.tZ.matrix) ∧
    (4 / d ^ 2 = 2 ↔ d ^ 2 = 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.channel_constant

/--
info: 'ObeliskV6.Bridges.ConeQuaternionMemory.q8_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeQuaternionMemory.q8_gram

/--
info: ObeliskV6.Bridges.ConeQuaternionMemory.q8_gram (d : Rat) (hd : 0 < d) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
      0 ↔
    4 / d ^ 2 = 4 ∨
      4 / d ^ 2 =
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
          ObeliskV6.Bridges.SpinBoundary.tZ.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeQuaternionMemory.q8_gram
