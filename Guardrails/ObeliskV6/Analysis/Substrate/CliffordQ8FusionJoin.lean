import ObeliskV6.Analysis.Substrate.CliffordQ8FusionJoin

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordQ8FusionJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordQ8FusionJoin — `ObeliskV6/Analysis/Substrate/CliffordQ8FusionJoin.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.Γ : Fin 2 →
  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) :=
fun (i : Fin 2) => Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2) i
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Γ

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.Ld : Fin 2 →
  Obelisk.Substrate.CliffordCarrier.Mat
    (Obelisk.Substrate.CliffordCarrier.Cube.Index 2 × Obelisk.Substrate.CliffordCarrier.Cube.Index 2) :=
fun (i : Fin 2) =>
  Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2)
    (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2) i
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Ld

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.P : Obelisk.Substrate.CliffordSign.Mask 2 →
  Obelisk.Substrate.CliffordCarrier.Mat
    (Obelisk.Substrate.CliffordCarrier.Cube.Index 2 × Obelisk.Substrate.CliffordCarrier.Cube.Index 2) :=
fun (s : Obelisk.Substrate.CliffordSign.Mask 2) =>
  Obelisk.Substrate.CliffordSign.joint
    (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2))
    s
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.P

/--
info: 'Obelisk.Substrate.CliffordSign.gen_cube_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_cube_transpose

/--
info: Obelisk.Substrate.CliffordSign.gen_cube_transpose {n : ℕ} (i : Fin n) :
  Matrix.transpose (Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube n) i) =
    Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube n) i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_cube_transpose

/--
info: 'Obelisk.Substrate.CliffordSign.doubled_cube_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubled_cube_eq

/--
info: Obelisk.Substrate.CliffordSign.doubled_cube_eq (i : Fin 2) :
  Obelisk.Substrate.CliffordSign.Ld i =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Obelisk.Substrate.CliffordSign.Γ i)
      (Obelisk.Substrate.CliffordSign.Γ i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubled_cube_eq

/--
info: def Obelisk.Substrate.CliffordSign.W₁₂ : Obelisk.Substrate.CliffordCarrier.Mat
  (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) :=
Complex.I • (Obelisk.Substrate.CliffordSign.Γ 0 * Obelisk.Substrate.CliffordSign.Γ 1)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.W₁₂

/--
info: 'Obelisk.Substrate.CliffordSign.W₁₂_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.W₁₂_hermitian

/--
info: Obelisk.Substrate.CliffordSign.W₁₂_hermitian :
  Matrix.conjTranspose Obelisk.Substrate.CliffordSign.W₁₂ = Obelisk.Substrate.CliffordSign.W₁₂
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.W₁₂_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.pair_word_doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pair_word_doubled

/--
info: Obelisk.Substrate.CliffordSign.pair_word_doubled :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose Obelisk.Substrate.CliffordSign.W₁₂)
      Obelisk.Substrate.CliffordSign.W₁₂ =
    Obelisk.Substrate.CliffordSign.Ld 0 * Obelisk.Substrate.CliffordSign.Ld 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pair_word_doubled

/--
info: 'Obelisk.Substrate.CliffordSign.word_doubled_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_doubled_full

/--
info: Obelisk.Substrate.CliffordSign.word_doubled_full :
  Obelisk.Substrate.CliffordSign.word
      (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2)
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2))
      (Obelisk.Substrate.CliffordSign.fullMask 2) =
    Obelisk.Substrate.CliffordSign.Ld 0 * Obelisk.Substrate.CliffordSign.Ld 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_doubled_full

/--
info: def Obelisk.Substrate.CliffordSign.ℓ : Obelisk.Substrate.CliffordSign.Mask 2 → Option (Fin 3) :=
fun (s : Obelisk.Substrate.CliffordSign.Mask 2) =>
  if s 0 = true then if s 1 = true then some 2 else some 1 else if s 1 = true then some 0 else none
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.ℓ

/--
info: def Obelisk.Substrate.CliffordSign.signInt : Bool → ℤ :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.signInt

/--
info: 'Obelisk.Substrate.CliffordSign.sign_eq_signInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_eq_signInt

/--
info: Obelisk.Substrate.CliffordSign.sign_eq_signInt (b : Bool) :
  Obelisk.Substrate.CliffordSign.sign b = (↑(Obelisk.Substrate.CliffordSign.signInt b) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_eq_signInt

/--
info: 'Obelisk.Substrate.CliffordSign.ℓ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ℓ_injective

/--
info: Obelisk.Substrate.CliffordSign.ℓ_injective : Function.Injective Obelisk.Substrate.CliffordSign.ℓ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ℓ_injective

/--
info: 'Obelisk.Substrate.CliffordSign.ℓ_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ℓ_surjective

/--
info: Obelisk.Substrate.CliffordSign.ℓ_surjective : Function.Surjective Obelisk.Substrate.CliffordSign.ℓ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ℓ_surjective

/--
info: 'Obelisk.Substrate.CliffordSign.ℓ_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ℓ_bijective

/--
info: Obelisk.Substrate.CliffordSign.ℓ_bijective : Function.Bijective Obelisk.Substrate.CliffordSign.ℓ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ℓ_bijective

/--
info: 'Obelisk.Substrate.CliffordSign.lin_ℓ_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.lin_ℓ_table

/--
info: Obelisk.Substrate.CliffordSign.lin_ℓ_table (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 0) =
      Obelisk.Substrate.CliffordSign.signInt (s 0) ∧
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 1) =
        Obelisk.Substrate.CliffordSign.signInt (s 1) ∧
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 2) =
        Obelisk.Substrate.CliffordSign.signInt (s 0) * Obelisk.Substrate.CliffordSign.signInt (s 1)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.lin_ℓ_table

/--
info: 'Obelisk.Substrate.CliffordSign.channel_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channel_reads

/--
info: Obelisk.Substrate.CliffordSign.channel_reads (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
            (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 0)) :
        ℝ) =
      Obelisk.Substrate.CliffordSign.sign (s 0) ∧
    (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
              (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 1)) :
          ℝ) =
        Obelisk.Substrate.CliffordSign.sign (s 1) ∧
      (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
              (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 2)) :
          ℝ) =
        Obelisk.Substrate.CliffordSign.sign (s 0) * Obelisk.Substrate.CliffordSign.sign (s 1)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channel_reads

/--
info: 'Obelisk.Substrate.CliffordSign.rho_rho_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rho_rho_channels

/--
info: Obelisk.Substrate.CliffordSign.rho_rho_channels (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g * ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask 2,
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rho_rho_channels

/--
info: 'Obelisk.Substrate.CliffordSign.Ld_mul_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Ld_mul_P

/--
info: Obelisk.Substrate.CliffordSign.Ld_mul_P (i : Fin 2) (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Obelisk.Substrate.CliffordSign.Ld i * Obelisk.Substrate.CliffordSign.P s =
    Obelisk.Substrate.CliffordSign.sign (s i) • Obelisk.Substrate.CliffordSign.P s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Ld_mul_P

/--
info: 'Obelisk.Substrate.CliffordSign.q8_fusion_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.q8_fusion_join

/--
info: Obelisk.Substrate.CliffordSign.q8_fusion_join :
  Function.Bijective Obelisk.Substrate.CliffordSign.ℓ ∧
    ∑ s : Obelisk.Substrate.CliffordSign.Mask 2, Obelisk.Substrate.CliffordSign.P s = 1 ∧
      (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2),
          Obelisk.Substrate.CliffordSign.Ld 0 * Obelisk.Substrate.CliffordSign.P s =
            (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
                    (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 0)) :
                ℝ) •
              Obelisk.Substrate.CliffordSign.P s) ∧
        (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2),
            Obelisk.Substrate.CliffordSign.Ld 1 * Obelisk.Substrate.CliffordSign.P s =
              (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 1)) :
                  ℝ) •
                Obelisk.Substrate.CliffordSign.P s) ∧
          (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2),
              Obelisk.Substrate.CliffordSign.Ld 0 * Obelisk.Substrate.CliffordSign.Ld 1 *
                  Obelisk.Substrate.CliffordSign.P s =
                (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s)
                        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 2)) :
                    ℝ) •
                  Obelisk.Substrate.CliffordSign.P s) ∧
            ∀ (g : ObeliskV6.Bridges.QuaternionClass.Q),
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g *
                  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g =
                ∑ s : Obelisk.Substrate.CliffordSign.Mask 2,
                  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.q8_fusion_join

/--
info: 'Obelisk.Substrate.CliffordSign.fermion_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.fermion_point

/--
info: Obelisk.Substrate.CliffordSign.fermion_point (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  (1 - Obelisk.Substrate.CliffordSign.sign (s 0)) * (1 - Obelisk.Substrate.CliffordSign.sign (s 1)) =
    4 * if s = Obelisk.Substrate.CliffordSign.fullMask 2 then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.fermion_point

/--
info: 'Obelisk.Substrate.CliffordSign.fermion_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.fermion_mass

/--
info: Obelisk.Substrate.CliffordSign.fermion_mass (μ : Obelisk.Substrate.CliffordSign.Law 2) :
  4 * μ.mass (Obelisk.Substrate.CliffordSign.fullMask 2) =
    1 - Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask 0) -
        Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask 1) +
      Obelisk.Substrate.CliffordSign.moment μ.mass
        (Obelisk.Substrate.CliffordSign.xorMask (Obelisk.Substrate.CliffordSign.singletonMask 0)
          (Obelisk.Substrate.CliffordSign.singletonMask 1))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.fermion_mass

/--
info: 'Obelisk.Substrate.CliffordSign.pair_moment_lower_iff_fermion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pair_moment_lower_iff_fermion

/--
info: Obelisk.Substrate.CliffordSign.pair_moment_lower_iff_fermion (μ : Obelisk.Substrate.CliffordSign.Law 2) :
  Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask 0) +
          Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask 1) -
        1 ≤
      Obelisk.Substrate.CliffordSign.moment μ.mass
        (Obelisk.Substrate.CliffordSign.xorMask (Obelisk.Substrate.CliffordSign.singletonMask 0)
          (Obelisk.Substrate.CliffordSign.singletonMask 1)) ↔
    0 ≤ μ.mass (Obelisk.Substrate.CliffordSign.fullMask 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pair_moment_lower_iff_fermion

/--
info: 'Obelisk.Substrate.CliffordSign.choi_fermion_channel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.choi_fermion_channel

/--
info: Obelisk.Substrate.CliffordSign.choi_fermion_channel
  (J :
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index 2 × Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
  (hJ : Matrix.PosSemidef J) (ht : Obelisk.Substrate.CliffordCarrier.tr J = 1) :
  4 *
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.P (Obelisk.Substrate.CliffordSign.fullMask 2) * J) =
      1 - Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Ld 0 * J) -
          Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Ld 1 * J) +
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.Ld 0 * Obelisk.Substrate.CliffordSign.Ld 1 * J) ∧
    0 ≤
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.P (Obelisk.Substrate.CliffordSign.fullMask 2) * J)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.choi_fermion_channel
