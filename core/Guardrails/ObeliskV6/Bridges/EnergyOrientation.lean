import ObeliskV6.Bridges.EnergyOrientation

/-! # Guard entries for `ObeliskV6.Bridges.EnergyOrientation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.EnergyOrientation — `core/ObeliskV6/Bridges/EnergyOrientation.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.EnergyOrientation.F6 : Type :=
Nat → Rat
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.F6

/--
info: def ObeliskV6.Bridges.EnergyOrientation.jm : ObeliskV6.Bridges.EnergyOrientation.F6 →
  ObeliskV6.Bridges.EnergyOrientation.F6 :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) (k : Nat) =>
  if k < 3 then F (k + 3) else if k < 6 then -F (k - 3) else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.jm

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.jm_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.jm_matrix

/--
info: ObeliskV6.Bridges.EnergyOrientation.jm_matrix :
  (ObeliskV6.Bridges.DualityResponse.six.all fun (r : Nat) =>
      ObeliskV6.Bridges.DualityResponse.six.all fun (c : Nat) =>
        ObeliskV6.Bridges.DualityResponse.jMinus r c ==
          if r < 3 ∧ c = r + 3 then 1 else if 3 ≤ r ∧ c + 3 = r then -1 else 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.jm_matrix

/--
info: def ObeliskV6.Bridges.EnergyOrientation.resp : Rat →
  Rat → ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6 :=
fun (α l : Rat) (F : ObeliskV6.Bridges.EnergyOrientation.F6) (k : Nat) =>
  α * F k + l * ObeliskV6.Bridges.EnergyOrientation.jm F k
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.resp

/--
info: def ObeliskV6.Bridges.EnergyOrientation.energy : (ObeliskV6.Bridges.EnergyOrientation.F6 →
    ObeliskV6.Bridges.EnergyOrientation.F6) →
  ObeliskV6.Bridges.EnergyOrientation.F6 → Rat :=
fun (κ : ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6)
    (F : ObeliskV6.Bridges.EnergyOrientation.F6) =>
  -F 0 * κ F 3 + F 3 * κ F 0 + (-F 1 * κ F 4 + F 4 * κ F 1) + (-F 2 * κ F 5 + F 5 * κ F 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.energy

/--
info: def ObeliskV6.Bridges.EnergyOrientation.sumSq : ObeliskV6.Bridges.EnergyOrientation.F6 → Rat :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) =>
  F 0 * F 0 + F 1 * F 1 + F 2 * F 2 + F 3 * F 3 + F 4 * F 4 + F 5 * F 5
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.sumSq

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.energy_resp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.energy_resp

/--
info: ObeliskV6.Bridges.EnergyOrientation.energy_resp (α l : Rat) (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  ObeliskV6.Bridges.EnergyOrientation.energy (ObeliskV6.Bridges.EnergyOrientation.resp α l) F =
    l * ObeliskV6.Bridges.EnergyOrientation.sumSq F
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.energy_resp

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.sq_pos

/--
info: ObeliskV6.Bridges.EnergyOrientation.sq_pos (a : Rat) (h : a ≠ 0) : 0 < a * a
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.sq_pos

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.sq_nn

/--
info: ObeliskV6.Bridges.EnergyOrientation.sq_nn (a : Rat) : 0 ≤ a * a
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.sq_nn

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.sumSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.sumSq_pos

/--
info: ObeliskV6.Bridges.EnergyOrientation.sumSq_pos (F : ObeliskV6.Bridges.EnergyOrientation.F6)
  (h : ∃ (k : Nat), k < 6 ∧ F k ≠ 0) : 0 < ObeliskV6.Bridges.EnergyOrientation.sumSq F
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.sumSq_pos

/--
info: def ObeliskV6.Bridges.EnergyOrientation.e01 : ObeliskV6.Bridges.EnergyOrientation.F6 :=
fun (k : Nat) => if k = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.e01

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.e01_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.e01_ne

/--
info: ObeliskV6.Bridges.EnergyOrientation.e01_ne : ∃ (k : Nat), k < 6 ∧ ObeliskV6.Bridges.EnergyOrientation.e01 k ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.e01_ne

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.sumSq_e01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.sumSq_e01

/--
info: ObeliskV6.Bridges.EnergyOrientation.sumSq_e01 :
  ObeliskV6.Bridges.EnergyOrientation.sumSq ObeliskV6.Bridges.EnergyOrientation.e01 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.sumSq_e01

/--
info: def ObeliskV6.Bridges.EnergyOrientation.PositiveOn : (ObeliskV6.Bridges.EnergyOrientation.F6 →
    ObeliskV6.Bridges.EnergyOrientation.F6) →
  Prop :=
fun (κ : ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6) =>
  ∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6),
    (∃ (k : Nat), k < 6 ∧ F k ≠ 0) → 0 < ObeliskV6.Bridges.EnergyOrientation.energy κ F
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.PositiveOn

/--
info: def ObeliskV6.Bridges.EnergyOrientation.NegativeOn : (ObeliskV6.Bridges.EnergyOrientation.F6 →
    ObeliskV6.Bridges.EnergyOrientation.F6) →
  Prop :=
fun (κ : ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6) =>
  ∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6),
    (∃ (k : Nat), k < 6 ∧ F k ≠ 0) → ObeliskV6.Bridges.EnergyOrientation.energy κ F < 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.NegativeOn

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.positive_iff

/--
info: ObeliskV6.Bridges.EnergyOrientation.positive_iff (α l : Rat) :
  ObeliskV6.Bridges.EnergyOrientation.PositiveOn (ObeliskV6.Bridges.EnergyOrientation.resp α l) ↔ 0 < l
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.positive_iff

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.negative_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.negative_iff

/--
info: ObeliskV6.Bridges.EnergyOrientation.negative_iff (α l : Rat) :
  ObeliskV6.Bridges.EnergyOrientation.NegativeOn (ObeliskV6.Bridges.EnergyOrientation.resp α l) ↔ l < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.negative_iff

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.root_selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.root_selected

/--
info: ObeliskV6.Bridges.EnergyOrientation.root_selected :
  ObeliskV6.Bridges.EnergyOrientation.PositiveOn (ObeliskV6.Bridges.EnergyOrientation.resp 0 1) ∧
    ¬ObeliskV6.Bridges.EnergyOrientation.PositiveOn (ObeliskV6.Bridges.EnergyOrientation.resp 0 (-1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.root_selected

/--
info: def ObeliskV6.Bridges.EnergyOrientation.parF : ObeliskV6.Bridges.EnergyOrientation.F6 →
  ObeliskV6.Bridges.EnergyOrientation.F6 :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) (k : Nat) => if k < 3 then -F k else F k
-/
#guard_msgs in
#print ObeliskV6.Bridges.EnergyOrientation.parF

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.parity_flips_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.parity_flips_energy

/--
info: ObeliskV6.Bridges.EnergyOrientation.parity_flips_energy
  (κ : ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6)
  (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  ObeliskV6.Bridges.EnergyOrientation.energy
      (fun (G : ObeliskV6.Bridges.EnergyOrientation.F6) =>
        ObeliskV6.Bridges.EnergyOrientation.parF (κ (ObeliskV6.Bridges.EnergyOrientation.parF G)))
      (ObeliskV6.Bridges.EnergyOrientation.parF F) =
    -ObeliskV6.Bridges.EnergyOrientation.energy κ F
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.parity_flips_energy

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.pauli_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.pauli_orientation

/--
info: ObeliskV6.Bridges.EnergyOrientation.pauli_orientation :
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Yc).mul
        ObeliskV6.Forms.Hermitian.Zc =
      ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I ObeliskV6.Forms.Hermitian.Ic ∧
    ((ObeliskV6.Forms.HarmonicQuadruple.M2.neg ObeliskV6.Forms.Hermitian.Xc).mul
            (ObeliskV6.Forms.HarmonicQuadruple.M2.neg ObeliskV6.Forms.Hermitian.Yc)).mul
        (ObeliskV6.Forms.HarmonicQuadruple.M2.neg ObeliskV6.Forms.Hermitian.Zc) =
      ObeliskV6.Forms.Hermitian.smulM (-ObeliskV6.Forms.Gauss.GQ.I) ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.pauli_orientation

/--
info: 'ObeliskV6.Bridges.EnergyOrientation.orientation_from_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EnergyOrientation.orientation_from_energy

/--
info: ObeliskV6.Bridges.EnergyOrientation.orientation_from_energy
  (physical : (ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6) → Prop)
  (hcite : ObeliskV6.Cited.EnergySign.PositiveEnergy physical ObeliskV6.Bridges.EnergyOrientation.PositiveOn)
  (α l : Rat) (hphys : physical (ObeliskV6.Bridges.EnergyOrientation.resp α l)) : 0 < l
-/
#guard_msgs in
#check ObeliskV6.Bridges.EnergyOrientation.orientation_from_energy
