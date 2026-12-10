import ObeliskV6.Analysis.Substrate.PairingSpace

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingSpace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingSpace — `ObeliskV6/Analysis/Substrate/PairingSpace.lean` -/

/--
info: def Obelisk.Substrate.pairingOp : Obelisk.Substrate.Spin3 → Matrix (Fin 2) (Fin 2) ℝ :=
fun (x : Obelisk.Substrate.Spin3) => !![x.1 + x.2.1, x.2.2; x.2.2, x.1 - x.2.1]
-/
#guard_msgs in
#print Obelisk.Substrate.pairingOp

/--
info: 'Obelisk.Substrate.pairingOp_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_transpose

/--
info: Obelisk.Substrate.pairingOp_transpose (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairingOp x).transpose = Obelisk.Substrate.pairingOp x
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_transpose

/--
info: 'Obelisk.Substrate.pairingOp_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_surjective

/--
info: Obelisk.Substrate.pairingOp_surjective (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.transpose = M) :
  ∃ (x : Obelisk.Substrate.Spin3), Obelisk.Substrate.pairingOp x = M
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_surjective

/--
info: 'Obelisk.Substrate.pairingOp_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_injective

/--
info: Obelisk.Substrate.pairingOp_injective : Function.Injective Obelisk.Substrate.pairingOp
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_injective

/--
info: 'Obelisk.Substrate.pairingOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mul

/--
info: Obelisk.Substrate.pairingOp_mul (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.spin3Law.mul x y) =
    (1 / 2) •
      (Obelisk.Substrate.pairingOp x * Obelisk.Substrate.pairingOp y +
        Obelisk.Substrate.pairingOp y * Obelisk.Substrate.pairingOp x)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mul

/--
info: 'Obelisk.Substrate.pairingOp_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_unit

/--
info: Obelisk.Substrate.pairingOp_unit : Obelisk.Substrate.pairingOp Obelisk.Substrate.spin3Law.e = 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_unit

/--
info: 'Obelisk.Substrate.pairingOp_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_trace

/--
info: Obelisk.Substrate.pairingOp_trace (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) x = (Obelisk.Substrate.pairingOp x).trace / 2
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_trace

/--
info: 'Obelisk.Substrate.pairingOp_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_det

/--
info: Obelisk.Substrate.pairingOp_det (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spin3Law.norm x = (Obelisk.Substrate.pairingOp x).det
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_det

/--
info: def Obelisk.Substrate.chanOne : Obelisk.Substrate.Spin3 :=
(1 / 2, 1 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.chanOne

/--
info: def Obelisk.Substrate.chanPsi : Obelisk.Substrate.Spin3 :=
(1 / 2, -1 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.chanPsi

/--
info: 'Obelisk.Substrate.pairingOp_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_chanOne

/--
info: Obelisk.Substrate.pairingOp_chanOne : Obelisk.Substrate.pairingOp Obelisk.Substrate.chanOne = !![1, 0; 0, 0]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_chanOne

/--
info: 'Obelisk.Substrate.pairingOp_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_chanPsi

/--
info: Obelisk.Substrate.pairingOp_chanPsi : Obelisk.Substrate.pairingOp Obelisk.Substrate.chanPsi = !![0, 0; 0, 1]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_chanPsi

/--
info: 'Obelisk.Substrate.channels_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.channels_frame

/--
info: Obelisk.Substrate.channels_frame :
  Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanOne Obelisk.Substrate.chanOne = Obelisk.Substrate.chanOne ∧
    Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanPsi Obelisk.Substrate.chanPsi = Obelisk.Substrate.chanPsi ∧
      Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanOne Obelisk.Substrate.chanPsi = 0 ∧
        Obelisk.Substrate.chanOne + Obelisk.Substrate.chanPsi = Obelisk.Substrate.spin3Law.e ∧
          Obelisk.Substrate.spin3Law.norm Obelisk.Substrate.chanOne = 0 ∧
            Obelisk.Substrate.spin3Law.norm Obelisk.Substrate.chanPsi = 0
-/
#guard_msgs in
#check Obelisk.Substrate.channels_frame

/--
info: def Obelisk.Substrate.rootHalf : ℝ :=
√(1 / 2)
-/
#guard_msgs in
#print Obelisk.Substrate.rootHalf

/--
info: 'Obelisk.Substrate.rootHalf_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rootHalf_mul_self

/--
info: Obelisk.Substrate.rootHalf_mul_self : Obelisk.Substrate.rootHalf * Obelisk.Substrate.rootHalf = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.rootHalf_mul_self

/--
info: def Obelisk.Substrate.recoupling : Matrix (Fin 2) (Fin 2) ℝ :=
!![Obelisk.Substrate.rootHalf, Obelisk.Substrate.rootHalf; Obelisk.Substrate.rootHalf, -Obelisk.Substrate.rootHalf]
-/
#guard_msgs in
#print Obelisk.Substrate.recoupling

/--
info: 'Obelisk.Substrate.recoupling_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recoupling_mul_self

/--
info: Obelisk.Substrate.recoupling_mul_self : Obelisk.Substrate.recoupling * Obelisk.Substrate.recoupling = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recoupling_mul_self

/--
info: def Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.repair

/--
info: 'Obelisk.Substrate.repair_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_apply

/--
info: Obelisk.Substrate.repair_apply (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x = (x.1, x.2.2, x.2.1)
-/
#guard_msgs in
#check Obelisk.Substrate.repair_apply

/--
info: 'Obelisk.Substrate.pairingOp_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_repair

/--
info: Obelisk.Substrate.pairingOp_repair (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp ((Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x) =
    Obelisk.Substrate.recoupling * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.recoupling
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_repair

/--
info: 'Obelisk.Substrate.repair_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_isAut

/--
info: Obelisk.Substrate.repair_isAut : Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law Obelisk.Substrate.repair
-/
#guard_msgs in
#check Obelisk.Substrate.repair_isAut

/--
info: 'Obelisk.Substrate.repair_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_channels

/--
info: Obelisk.Substrate.repair_channels :
  (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) Obelisk.Substrate.chanOne =
      (1 / 2, 0, 1 / 2) ∧
    (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) Obelisk.Substrate.chanPsi =
      (1 / 2, 0, -1 / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.repair_channels

/--
info: def Obelisk.Substrate.isingElt : ObeliskV6.Fusion.Ising.L → Obelisk.Substrate.Spin3 :=
fun (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => (1, 0, 0)
  | ObeliskV6.Fusion.Ising.L.eta => (0, 1, 0)
  | ObeliskV6.Fusion.Ising.L.N => (Obelisk.Substrate.rootHalf, Obelisk.Substrate.rootHalf, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.isingElt

/--
info: 'Obelisk.Substrate.ising_fusion_in_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ising_fusion_in_law

/--
info: Obelisk.Substrate.ising_fusion_in_law (x y : ObeliskV6.Fusion.Ising.L) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.isingElt x) (Obelisk.Substrate.isingElt y) =
    (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.one) : ℝ) •
          Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one +
        (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.eta) : ℝ) •
          Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta +
      (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.N) : ℝ) •
        Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check Obelisk.Substrate.ising_fusion_in_law

/--
info: 'Obelisk.Substrate.isingElt_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isingElt_norm

/--
info: Obelisk.Substrate.isingElt_norm :
  Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N) = 0 ∧
    Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one) = 1 ∧
      Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta) = -1
-/
#guard_msgs in
#check Obelisk.Substrate.isingElt_norm

/--
info: 'Obelisk.Substrate.isingElt_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isingElt_N

/--
info: Obelisk.Substrate.isingElt_N :
  Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N = (2 * Obelisk.Substrate.rootHalf) • Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.isingElt_N

/--
info: 'Obelisk.Substrate.pairingSpace_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingSpace_card

/--
info: Obelisk.Substrate.pairingSpace_card : Fintype.card (Fin 2) = Obelisk.Sandwich.ising.pairingDim 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingSpace_card
