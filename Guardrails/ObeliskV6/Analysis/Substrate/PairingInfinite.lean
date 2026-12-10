import ObeliskV6.Analysis.Substrate.PairingInfinite

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingInfinite`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingInfinite — `ObeliskV6/Analysis/Substrate/PairingInfinite.lean` -/

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_six

/--
info: Obelisk.Substrate.cos_rational_angle_ne_six (a b : ℕ) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑6 : ℝ))) +
      Real.cos (2 * Real.pi / (↑6 : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_six

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_ten

/--
info: Obelisk.Substrate.cos_rational_angle_ne_ten (a b : ℕ) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑10 : ℝ))) +
      Real.cos (2 * Real.pi / (↑10 : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_ten

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_all

/--
info: Obelisk.Substrate.cos_rational_angle_ne_all (n : ℕ) (hn : 5 ≤ n) (a b : ℕ) (hb : 0 < b) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) +
      Real.cos (2 * Real.pi / (↑n : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_all

/--
info: def Obelisk.Substrate.spinRot : ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (φ : ℝ) (x : Obelisk.Substrate.Spin3) =>
  (x.1, Real.cos φ * x.2.1 - Real.sin φ * x.2.2, Real.sin φ * x.2.1 + Real.cos φ * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.spinRot

/--
info: 'Obelisk.Substrate.spinRot_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinRot_add

/--
info: Obelisk.Substrate.spinRot_add (φ ψ : ℝ) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spinRot φ (Obelisk.Substrate.spinRot ψ x) = Obelisk.Substrate.spinRot (φ + ψ) x
-/
#guard_msgs in
#check Obelisk.Substrate.spinRot_add

/--
info: 'Obelisk.Substrate.spinRot_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinRot_iterate

/--
info: Obelisk.Substrate.spinRot_iterate (φ : ℝ) (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.spinRot φ)^[k] x = Obelisk.Substrate.spinRot ((↑k : ℝ) * φ) x
-/
#guard_msgs in
#check Obelisk.Substrate.spinRot_iterate

/--
info: 'Obelisk.Substrate.pairRotation_eq_spinRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_eq_spinRot

/--
info: Obelisk.Substrate.pairRotation_eq_spinRot (θ : ℝ) :
  Obelisk.Substrate.pairRotation (Real.cos θ) (Real.sin θ) = Obelisk.Substrate.spinRot (2 * θ)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_eq_spinRot

/--
info: 'Obelisk.Substrate.cos_rational_of_pairRotation_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_of_pairRotation_iterate

/--
info: Obelisk.Substrate.cos_rational_of_pairRotation_iterate (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ) (hk : 0 < k)
  (hid : (Obelisk.Substrate.pairRotation u v)^[k] = id) : ∃ (a : ℕ), Real.cos (Real.pi * (↑a : ℝ) / (↑k : ℝ)) = u
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_of_pairRotation_iterate

/--
info: 'Obelisk.Substrate.mirror_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirror_axis_unit

/--
info: Obelisk.Substrate.mirror_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (2 / d ^ 2 - 1) ^ 2 + (2 * s / d ^ 2) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirror_axis_unit

/--
info: 'Obelisk.Substrate.pairRotation_iterate_ne_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_iterate_ne_id

/--
info: Obelisk.Substrate.pairRotation_iterate_ne_id (n : ℕ) (hn : 5 ≤ n) (d s : ℝ)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  (Obelisk.Substrate.pairRotation (2 / d ^ 2 - 1) (2 * s / d ^ 2))^[k] ≠ id
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_iterate_ne_id

/--
info: 'Obelisk.Substrate.mirrorOne_mirrorOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOne_mirrorOne

/--
info: Obelisk.Substrate.mirrorOne_mirrorOne (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorOne (Obelisk.Substrate.mirrorOne x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOne_mirrorOne

/--
info: 'Obelisk.Substrate.mirrorAxis_mirrorAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_mirrorAxis

/--
info: Obelisk.Substrate.mirrorAxis_mirrorAxis (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorAxis u v x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_mirrorAxis

/--
info: def Obelisk.Substrate.mirrorOneEquiv : Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
{ toFun := Obelisk.Substrate.mirrorOne, map_add' := Obelisk.Substrate.mirrorOneEquiv._proof_1,
  map_smul' := Obelisk.Substrate.mirrorOneEquiv._proof_2, invFun := Obelisk.Substrate.mirrorOne,
  left_inv := Obelisk.Substrate.mirrorOne_mirrorOne, right_inv := Obelisk.Substrate.mirrorOne_mirrorOne }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorOneEquiv

/--
info: def Obelisk.Substrate.mirrorAxisEquiv : (u v : ℝ) →
  u ^ 2 + v ^ 2 = 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) =>
  { toFun := Obelisk.Substrate.mirrorAxis u v, map_add' := ⋯, map_smul' := ⋯,
    invFun := Obelisk.Substrate.mirrorAxis u v, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxisEquiv

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_apply

/--
info: Obelisk.Substrate.mirrorOneEquiv_apply (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.mirrorOneEquiv : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorOne x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_apply

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_apply

/--
info: Obelisk.Substrate.mirrorAxisEquiv_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.mirrorAxisEquiv u v h : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorAxis u v x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_apply

/--
info: def Obelisk.Substrate.pairRotationEquiv : (u v : ℝ) →
  u ^ 2 + v ^ 2 = 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) => Obelisk.Substrate.mirrorAxisEquiv u v h * Obelisk.Substrate.mirrorOneEquiv
-/
#guard_msgs in
#print Obelisk.Substrate.pairRotationEquiv

/--
info: 'Obelisk.Substrate.pairRotationEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_apply

/--
info: Obelisk.Substrate.pairRotationEquiv_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairRotationEquiv u v h : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.pairRotation u v x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_apply

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_mul_self

/--
info: Obelisk.Substrate.mirrorOneEquiv_mul_self : Obelisk.Substrate.mirrorOneEquiv * Obelisk.Substrate.mirrorOneEquiv = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_mul_self

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_mul_self

/--
info: Obelisk.Substrate.mirrorAxisEquiv_mul_self (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.mirrorAxisEquiv u v h * Obelisk.Substrate.mirrorAxisEquiv u v h = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_mul_self

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_isAut

/--
info: Obelisk.Substrate.mirrorOneEquiv_isAut :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law Obelisk.Substrate.mirrorOneEquiv
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_isAut

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_isAut

/--
info: Obelisk.Substrate.mirrorAxisEquiv_isAut (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law (Obelisk.Substrate.mirrorAxisEquiv u v h)
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_isAut

/--
info: 'Obelisk.Substrate.pairRotationEquiv_mem_aut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_mem_aut

/--
info: Obelisk.Substrate.pairRotationEquiv_mem_aut (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.pairRotationEquiv u v h ∈ Obelisk.Substrate.autSubgroup Obelisk.Substrate.spin3Law
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_mem_aut

/--
info: 'Obelisk.Substrate.mirrorOne_conj_pairRotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOne_conj_pairRotation

/--
info: Obelisk.Substrate.mirrorOne_conj_pairRotation (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.mirrorOneEquiv * Obelisk.Substrate.pairRotationEquiv u v h * Obelisk.Substrate.mirrorOneEquiv =
    (Obelisk.Substrate.pairRotationEquiv u v h)⁻¹
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOne_conj_pairRotation

/--
info: 'Obelisk.Substrate.pairRotationEquiv_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_pow_apply

/--
info: Obelisk.Substrate.pairRotationEquiv_pow_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairRotationEquiv u v h ^ k : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    (Obelisk.Substrate.pairRotation u v)^[k] x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_pow_apply

/--
info: 'Obelisk.Substrate.pairRotationEquiv_pow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_pow_ne_one

/--
info: Obelisk.Substrate.pairRotationEquiv_pow_ne_one (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  Obelisk.Substrate.pairRotationEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯ ^ k ≠ 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_pow_ne_one

/--
info: 'Obelisk.Substrate.orderOf_pairRotationEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.orderOf_pairRotationEquiv

/--
info: Obelisk.Substrate.orderOf_pairRotationEquiv (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) :
  orderOf (Obelisk.Substrate.pairRotationEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.orderOf_pairRotationEquiv

/--
info: 'Obelisk.Substrate.pairingMirrors_closure_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingMirrors_closure_infinite

/--
info: Obelisk.Substrate.pairingMirrors_closure_infinite (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) :
  Subgroup.closure
        {Obelisk.Substrate.mirrorOneEquiv, Obelisk.Substrate.mirrorAxisEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯} ≤
      Obelisk.Substrate.autSubgroup Obelisk.Substrate.spin3Law ∧
    (↑(Subgroup.closure
            {Obelisk.Substrate.mirrorOneEquiv, Obelisk.Substrate.mirrorAxisEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯}) :
        Set (Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3)).Infinite
-/
#guard_msgs in
#check Obelisk.Substrate.pairingMirrors_closure_infinite
