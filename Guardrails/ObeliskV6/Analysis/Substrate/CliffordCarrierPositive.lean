import ObeliskV6.Analysis.Substrate.CliffordCarrierPositive

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordCarrierPositive`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordCarrierPositive — `ObeliskV6/Analysis/Substrate/CliffordCarrierPositive.lean` -/

/--
info: def Obelisk.Substrate.CliffordCarrier.Cone : {d : ℕ} → Obelisk.Substrate.CliffordCarrier.Boundary d → Prop :=
fun {d : ℕ} (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  0 ≤ z.1 ∧ Obelisk.Substrate.CliffordCarrier.dot z.2 z.2 ≤ z.1 ^ 2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cone

/--
info: def Obelisk.Substrate.CliffordCarrier.ValidEffect : {d : ℕ} → Obelisk.Substrate.CliffordCarrier.Boundary d → Prop :=
fun {d : ℕ} (e : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  0 ≤ e.1 ∧
    e.1 ≤ 1 ∧
      Obelisk.Substrate.CliffordCarrier.dot e.2 e.2 ≤ e.1 ^ 2 ∧
        Obelisk.Substrate.CliffordCarrier.dot e.2 e.2 ≤ (1 - e.1) ^ 2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.ValidEffect

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_nonneg_of_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_nonneg_of_psd

/--
info: Obelisk.Substrate.CliffordCarrier.tr_nonneg_of_psd.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {A : Obelisk.Substrate.CliffordCarrier.Mat ι} (hA : Matrix.PosSemidef A) : 0 ≤ Obelisk.Substrate.CliffordCarrier.tr A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_nonneg_of_psd

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          ℝ → Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (t : ℝ)
    (x : Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  t • 1 + (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_hermitian.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (t : ℝ) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Matrix.conjTranspose (D.unnorm t x) = D.unnorm t x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_square

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_square.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (t : ℝ) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  D.unnorm t x * D.unnorm t x =
    (t ^ 2 + Obelisk.Substrate.CliffordCarrier.dot x x) • 1 +
      (2 * t) • (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.positive_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.positive_certificate

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.positive_certificate.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (t : ℝ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  (2 * t) • D.unnorm t x =
    Matrix.conjTranspose (D.unnorm t x) * D.unnorm t x + (t ^ 2 - Obelisk.Substrate.CliffordCarrier.dot x x) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.positive_certificate

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_of_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_of_cone

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_of_cone.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (t : ℝ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast d) (ht : 0 ≤ t)
  (hx : Obelisk.Substrate.CliffordCarrier.dot x x ≤ t ^ 2) : Matrix.PosSemidef (D.unnorm t x)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_of_cone

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.minus_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.minus_square

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.minus_square.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (s : ℝ) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  (s • 1 - (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) *
      (s • 1 - (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
    (s ^ 2 + Obelisk.Substrate.CliffordCarrier.dot x x) • 1 -
      (2 * s) • (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.minus_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.congruence_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.congruence_trace

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.congruence_trace.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) (s : ℝ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.tr
      ((s • 1 - (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) *
          A *
        (s • 1 -
          (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x)) =
    (s ^ 2 + Obelisk.Substrate.CliffordCarrier.dot x x) * Obelisk.Substrate.CliffordCarrier.tr A - 2 * s * D.moment A x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.congruence_trace

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.q_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.q_cone

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.q_cone.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {A : Obelisk.Substrate.CliffordCarrier.Mat ι}
  (hA : Matrix.PosSemidef A) : Obelisk.Substrate.CliffordCarrier.Cone (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.q_cone

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_psd_iff

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_psd_iff.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  Matrix.PosSemidef (D.Phi z) ↔ Obelisk.Substrate.CliffordCarrier.Cone z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_psd_iff

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_iff

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_iff.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (t : ℝ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Matrix.PosSemidef (D.unnorm t x) ↔ Obelisk.Substrate.CliffordCarrier.Cone (t, x)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.unnorm_psd_iff

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.validEffect_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.validEffect_iff

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.validEffect_iff.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (e : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  Obelisk.Substrate.CliffordCarrier.ValidEffect e ↔
    Matrix.PosSemidef (D.effectMatrix e) ∧ Matrix.PosSemidef (1 - D.effectMatrix e)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.validEffect_iff

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.luders_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.luders_psd

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.luders_psd.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) {A : Obelisk.Substrate.CliffordCarrier.Mat ι}
  (hA : Matrix.PosSemidef A) : Matrix.PosSemidef (D.luders v A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.luders_psd

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.T_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.T_cone

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.T_cone.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1)
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) (hz : Obelisk.Substrate.CliffordCarrier.Cone z) :
  Obelisk.Substrate.CliffordCarrier.Cone (Obelisk.Substrate.CliffordCarrier.T v z)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.T_cone

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.weight_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.weight_nonneg

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.weight_nonneg.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1)
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) (hz : Obelisk.Substrate.CliffordCarrier.Cone z) :
  0 ≤ Obelisk.Substrate.CliffordCarrier.weight v z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.weight_nonneg

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.binary_weight_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.binary_weight_sum

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.binary_weight_sum {d : ℕ}
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  Obelisk.Substrate.CliffordCarrier.weight v z + Obelisk.Substrate.CliffordCarrier.weight (-v) z = z.1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.binary_weight_sum

/--
info: 'Obelisk.Substrate.CliffordCarrier.valid_effects_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.valid_effects_separate

/--
info: Obelisk.Substrate.CliffordCarrier.valid_effects_separate {d : ℕ} (z w : Obelisk.Substrate.CliffordCarrier.Boundary d)
  (h :
    ∀ (e : Obelisk.Substrate.CliffordCarrier.Boundary d),
      Obelisk.Substrate.CliffordCarrier.ValidEffect e →
        Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve e z =
          Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve e w) :
  z = w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.valid_effects_separate
