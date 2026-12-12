import ObeliskV6.Analysis.Substrate.CliffordForgettingDefect

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordForgettingDefect`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordForgettingDefect — `ObeliskV6/Analysis/Substrate/CliffordForgettingDefect.lean` -/

/--
info: def Obelisk.Substrate.CliffordSign.flipAll : (d : ℕ) →
  Obelisk.Substrate.CliffordSign.Mask d ≃ Obelisk.Substrate.CliffordSign.Mask d :=
fun (d : ℕ) =>
  { toFun := fun (s : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d) => !s i,
    invFun := fun (s : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d) => !s i, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.flipAll

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_flipAll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_flipAll

/--
info: Obelisk.Substrate.CliffordSign.signSum_flipAll {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum
      ((Obelisk.Substrate.CliffordSign.flipAll d :
          Obelisk.Substrate.CliffordSign.Mask d → Obelisk.Substrate.CliffordSign.Mask d)
        s) =
    -Obelisk.Substrate.CliffordSign.signSum s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_flipAll

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_int

/--
info: Obelisk.Substrate.CliffordSign.signSum_int {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum s = (↑((↑d : ℤ) - 2 * (↑(Obelisk.Substrate.CliffordSign.degree s) : ℤ)) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_int

/--
info: 'Obelisk.Substrate.CliffordSign.card_masks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.card_masks

/--
info: Obelisk.Substrate.CliffordSign.card_masks (d : ℕ) :
  (↑(Fintype.card (Obelisk.Substrate.CliffordSign.Mask d)) : ℝ) = Obelisk.Substrate.CliffordSign.scale d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.card_masks

/--
info: 'Obelisk.Substrate.CliffordSign.sum_signSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_signSum

/--
info: Obelisk.Substrate.CliffordSign.sum_signSum (d : ℕ) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.signSum s = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_signSum

/--
info: def Obelisk.Substrate.CliffordSign.negMass : ℕ → ℝ :=
fun (d : ℕ) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * max 0 (-1 - Obelisk.Substrate.CliffordSign.signSum s)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.negMass

/--
info: 'Obelisk.Substrate.CliffordSign.negMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.negMass_nonneg

/--
info: Obelisk.Substrate.CliffordSign.negMass_nonneg (d : ℕ) : 0 ≤ Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.negMass_nonneg

/--
info: def Obelisk.Substrate.CliffordSign.absSum : ℕ → ℝ :=
fun (d : ℕ) => ∑ s : Obelisk.Substrate.CliffordSign.Mask d, |Obelisk.Substrate.CliffordSign.signSum s|
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.absSum

/--
info: def Obelisk.Substrate.CliffordSign.zeroCount : ℕ → ℝ :=
fun (d : ℕ) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, if Obelisk.Substrate.CliffordSign.signSum s = 0 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.zeroCount

/--
info: 'Obelisk.Substrate.CliffordSign.absSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.absSum_succ

/--
info: Obelisk.Substrate.CliffordSign.absSum_succ (d : ℕ) :
  Obelisk.Substrate.CliffordSign.absSum (d + 1) =
    2 * Obelisk.Substrate.CliffordSign.absSum d + 2 * Obelisk.Substrate.CliffordSign.zeroCount d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.absSum_succ

/--
info: 'Obelisk.Substrate.CliffordSign.zeroCount_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.zeroCount_even

/--
info: Obelisk.Substrate.CliffordSign.zeroCount_even (m : ℕ) :
  Obelisk.Substrate.CliffordSign.zeroCount (2 * m) = (↑m.centralBinom : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.zeroCount_even

/--
info: 'Obelisk.Substrate.CliffordSign.zeroCount_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.zeroCount_odd

/--
info: Obelisk.Substrate.CliffordSign.zeroCount_odd (m : ℕ) : Obelisk.Substrate.CliffordSign.zeroCount (2 * m + 1) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.zeroCount_odd

/--
info: 'Obelisk.Substrate.CliffordSign.absSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.absSum_zero

/--
info: Obelisk.Substrate.CliffordSign.absSum_zero : Obelisk.Substrate.CliffordSign.absSum 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.absSum_zero

/--
info: 'Obelisk.Substrate.CliffordSign.absSum_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.absSum_closed

/--
info: Obelisk.Substrate.CliffordSign.absSum_closed (m : ℕ) :
  Obelisk.Substrate.CliffordSign.absSum (2 * m) = 2 * (↑m : ℝ) * (↑m.centralBinom : ℝ) ∧
    Obelisk.Substrate.CliffordSign.absSum (2 * m + 1) = 2 * (2 * (↑m : ℝ) + 1) * (↑m.centralBinom : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.absSum_closed

/--
info: 'Obelisk.Substrate.CliffordSign.negMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.negMass_eq

/--
info: Obelisk.Substrate.CliffordSign.negMass_eq (d : ℕ) :
  Obelisk.Substrate.CliffordSign.negMass d =
    (Obelisk.Substrate.CliffordSign.absSum d - Obelisk.Substrate.CliffordSign.scale d +
        Obelisk.Substrate.CliffordSign.zeroCount d) /
      (2 * Obelisk.Substrate.CliffordSign.scale d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.negMass_eq

/--
info: 'Obelisk.Substrate.CliffordSign.negMass_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.negMass_closed

/--
info: Obelisk.Substrate.CliffordSign.negMass_closed (d : ℕ) :
  Obelisk.Substrate.CliffordSign.negMass d =
    ((↑(2 * (d / 2) + 1) : ℝ) * (↑(d / 2).centralBinom : ℝ) / 4 ^ (d / 2) - 1) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.negMass_closed

/--
info: def Obelisk.Substrate.CliffordSign.IsProj.{u_1} : {κ : Type u_1} →
  [Fintype κ] → Obelisk.Substrate.CliffordCarrier.Mat κ → Prop :=
fun {κ : Type u_1} [Fintype κ] (E : Obelisk.Substrate.CliffordCarrier.Mat κ) => Matrix.conjTranspose E = E ∧ E * E = E
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.IsProj

/--
info: 'Obelisk.Substrate.CliffordSign.IsProj.compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.IsProj.compl

/--
info: Obelisk.Substrate.CliffordSign.IsProj.compl.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {E : Obelisk.Substrate.CliffordCarrier.Mat κ} (h : Obelisk.Substrate.CliffordSign.IsProj E) :
  Obelisk.Substrate.CliffordSign.IsProj (1 - E)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.IsProj.compl

/--
info: 'Obelisk.Substrate.CliffordSign.IsProj.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.IsProj.zero

/--
info: Obelisk.Substrate.CliffordSign.IsProj.zero.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ] :
  Obelisk.Substrate.CliffordSign.IsProj 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.IsProj.zero

/--
info: 'Obelisk.Substrate.CliffordSign.tr_proj_mul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_proj_mul_nonneg

/--
info: Obelisk.Substrate.CliffordSign.tr_proj_mul_nonneg.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {E A : Obelisk.Substrate.CliffordCarrier.Mat κ} (hE : Obelisk.Substrate.CliffordSign.IsProj E)
  (hA : Matrix.PosSemidef A) : 0 ≤ Obelisk.Substrate.CliffordCarrier.tr (E * A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_proj_mul_nonneg

/--
info: 'Obelisk.Substrate.CliffordSign.tr_proj_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_proj_mul_le

/--
info: Obelisk.Substrate.CliffordSign.tr_proj_mul_le.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {E A : Obelisk.Substrate.CliffordCarrier.Mat κ} (hE : Obelisk.Substrate.CliffordSign.IsProj E)
  (hA : Matrix.PosSemidef A) : Obelisk.Substrate.CliffordCarrier.tr (E * A) ≤ Obelisk.Substrate.CliffordCarrier.tr A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_proj_mul_le

/--
info: def Obelisk.Substrate.CliffordSign.measuredGap.{u_1} : {κ : Type u_1} →
  [Fintype κ] → Obelisk.Substrate.CliffordCarrier.Mat κ → Obelisk.Substrate.CliffordCarrier.Mat κ → ℝ :=
fun {κ : Type u_1} [Fintype κ] (A B : Obelisk.Substrate.CliffordCarrier.Mat κ) =>
  sSup
    ((fun (E : Obelisk.Substrate.CliffordCarrier.Mat κ) => Obelisk.Substrate.CliffordCarrier.tr (E * (A - B))) ''
      {E : Obelisk.Substrate.CliffordCarrier.Mat κ | Obelisk.Substrate.CliffordSign.IsProj E})
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.measuredGap

/--
info: 'Obelisk.Substrate.CliffordSign.le_measuredGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.le_measuredGap

/--
info: Obelisk.Substrate.CliffordSign.le_measuredGap.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {A B E : Obelisk.Substrate.CliffordCarrier.Mat κ} (hE : Obelisk.Substrate.CliffordSign.IsProj E) {c : ℝ}
  (hc :
    ∀ (Q : Obelisk.Substrate.CliffordCarrier.Mat κ),
      Obelisk.Substrate.CliffordSign.IsProj Q → Obelisk.Substrate.CliffordCarrier.tr (Q * (A - B)) ≤ c) :
  Obelisk.Substrate.CliffordCarrier.tr (E * (A - B)) ≤ Obelisk.Substrate.CliffordSign.measuredGap A B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.le_measuredGap

/--
info: 'Obelisk.Substrate.CliffordSign.measuredGap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.measuredGap_le

/--
info: Obelisk.Substrate.CliffordSign.measuredGap_le.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {A B : Obelisk.Substrate.CliffordCarrier.Mat κ} {c : ℝ}
  (hc :
    ∀ (Q : Obelisk.Substrate.CliffordCarrier.Mat κ),
      Obelisk.Substrate.CliffordSign.IsProj Q → Obelisk.Substrate.CliffordCarrier.tr (Q * (A - B)) ≤ c) :
  Obelisk.Substrate.CliffordSign.measuredGap A B ≤ c
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.measuredGap_le

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.Pc : (d : ℕ) →
  Obelisk.Substrate.CliffordSign.Mask d →
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d) :=
fun (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  Obelisk.Substrate.CliffordSign.joint
    (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
    s
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Pc

/--
info: 'Obelisk.Substrate.CliffordSign.Pc_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Pc_mul

/--
info: Obelisk.Substrate.CliffordSign.Pc_mul (d : ℕ) (s t : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.Pc d s * Obelisk.Substrate.CliffordSign.Pc d t =
    if s = t then Obelisk.Substrate.CliffordSign.Pc d s else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Pc_mul

/--
info: 'Obelisk.Substrate.CliffordSign.Pc_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Pc_proj

/--
info: Obelisk.Substrate.CliffordSign.Pc_proj (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.IsProj (Obelisk.Substrate.CliffordSign.Pc d s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Pc_proj

/--
info: 'Obelisk.Substrate.CliffordSign.Pc_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Pc_psd

/--
info: Obelisk.Substrate.CliffordSign.Pc_psd (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.Pc d s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Pc_psd

/--
info: 'Obelisk.Substrate.CliffordSign.card_index_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.card_index_real

/--
info: Obelisk.Substrate.CliffordSign.card_index_real (d : ℕ) :
  (↑(Fintype.card (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) : ℝ) = Obelisk.Substrate.CliffordSign.scale d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.card_index_real

/--
info: 'Obelisk.Substrate.CliffordSign.tr_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_Pc

/--
info: Obelisk.Substrate.CliffordSign.tr_Pc (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Pc d s) = Obelisk.Substrate.CliffordSign.scale d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_Pc

/--
info: def Obelisk.Substrate.CliffordSign.spec : (d : ℕ) →
  (Obelisk.Substrate.CliffordSign.Mask d → ℝ) →
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d) :=
fun (d : ℕ) (a : Obelisk.Substrate.CliffordSign.Mask d → ℝ) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, a s • Obelisk.Substrate.CliffordSign.Pc d s
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.spec

/--
info: 'Obelisk.Substrate.CliffordSign.spec_mul_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.spec_mul_Pc

/--
info: Obelisk.Substrate.CliffordSign.spec_mul_Pc (d : ℕ) (a : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (t : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.spec d a * Obelisk.Substrate.CliffordSign.Pc d t =
    a t • Obelisk.Substrate.CliffordSign.Pc d t
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.spec_mul_Pc

/--
info: 'Obelisk.Substrate.CliffordSign.spec_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.spec_mul

/--
info: Obelisk.Substrate.CliffordSign.spec_mul (d : ℕ) (a b : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordSign.spec d a * Obelisk.Substrate.CliffordSign.spec d b =
    Obelisk.Substrate.CliffordSign.spec d fun (s : Obelisk.Substrate.CliffordSign.Mask d) => a s * b s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.spec_mul

/--
info: 'Obelisk.Substrate.CliffordSign.spec_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.spec_hermitian

/--
info: Obelisk.Substrate.CliffordSign.spec_hermitian (d : ℕ) (a : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.spec d a) = Obelisk.Substrate.CliffordSign.spec d a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.spec_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.tr_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_mul_spec

/--
info: Obelisk.Substrate.CliffordSign.tr_mul_spec (d : ℕ)
  (Q :
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (a : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordCarrier.tr (Q * Obelisk.Substrate.CliffordSign.spec d a) =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      a s * Obelisk.Substrate.CliffordCarrier.tr (Q * Obelisk.Substrate.CliffordSign.Pc d s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_mul_spec

/--
info: 'Obelisk.Substrate.CliffordSign.eq_spec_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.eq_spec_of_mul

/--
info: Obelisk.Substrate.CliffordSign.eq_spec_of_mul (d : ℕ)
  (X :
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (a : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (h :
    ∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
      X * Obelisk.Substrate.CliffordSign.Pc d s = a s • Obelisk.Substrate.CliffordSign.Pc d s) :
  X = Obelisk.Substrate.CliffordSign.spec d a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.eq_spec_of_mul

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.J₁ : (d : ℕ) →
  Obelisk.Substrate.CliffordCarrier.Mat
    (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d) :=
fun (d : ℕ) =>
  Obelisk.Substrate.CliffordSign.normalizedChoi
    (Obelisk.Substrate.CliffordSign.firstMap (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.J₁

/--
info: def Obelisk.Substrate.CliffordSign.lam : (d : ℕ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  (Obelisk.Substrate.CliffordSign.scale d)⁻¹ *
    ((Obelisk.Substrate.CliffordSign.scale d)⁻¹ * (1 + Obelisk.Substrate.CliffordSign.signSum s))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.lam

/--
info: 'Obelisk.Substrate.CliffordSign.J₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.J₁_eq

/--
info: Obelisk.Substrate.CliffordSign.J₁_eq (d : ℕ) :
  Obelisk.Substrate.CliffordSign.J₁ d = Obelisk.Substrate.CliffordSign.spec d (Obelisk.Substrate.CliffordSign.lam d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.J₁_eq

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_choi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_choi_eq

/--
info: Obelisk.Substrate.CliffordSign.multiplier_choi_eq (d : ℕ) (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.normalizedChoi
      (Obelisk.Substrate.CliffordSign.multiplier (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) μ) =
    Obelisk.Substrate.CliffordSign.spec d fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * μ.mass s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_choi_eq

/--
info: 'Obelisk.Substrate.CliffordSign.negMass_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.negMass_spectral

/--
info: Obelisk.Substrate.CliffordSign.negMass_spectral (d : ℕ) :
  Obelisk.Substrate.CliffordSign.negMass d =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      max 0 (-Obelisk.Substrate.CliffordSign.lam d s) *
        Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Pc d s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.negMass_spectral

/--
info: def Obelisk.Substrate.CliffordSign.negIndicator : (d : ℕ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  if 1 + Obelisk.Substrate.CliffordSign.signSum s < 0 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.negIndicator

/--
info: 'Obelisk.Substrate.CliffordSign.negProj_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.negProj_proj

/--
info: Obelisk.Substrate.CliffordSign.negProj_proj (d : ℕ) :
  Obelisk.Substrate.CliffordSign.IsProj
    (Obelisk.Substrate.CliffordSign.spec d (Obelisk.Substrate.CliffordSign.negIndicator d))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.negProj_proj

/--
info: 'Obelisk.Substrate.CliffordSign.tr_negProj_J₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_negProj_J₁

/--
info: Obelisk.Substrate.CliffordSign.tr_negProj_J₁ (d : ℕ) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.spec d (Obelisk.Substrate.CliffordSign.negIndicator d) *
        Obelisk.Substrate.CliffordSign.J₁ d) =
    -Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_negProj_J₁

/--
info: 'Obelisk.Substrate.CliffordSign.defect_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.defect_lower

/--
info: Obelisk.Substrate.CliffordSign.defect_lower (d : ℕ)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) :
  Obelisk.Substrate.CliffordSign.negMass d ≤
    Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.spec d (Obelisk.Substrate.CliffordSign.negIndicator d) *
        (Obelisk.Substrate.CliffordSign.normalizedChoi L - Obelisk.Substrate.CliffordSign.J₁ d))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.defect_lower

/--
info: 'Obelisk.Substrate.CliffordSign.gap_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gap_bounded

/--
info: Obelisk.Substrate.CliffordSign.gap_bounded (d : ℕ)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hL : Obelisk.Substrate.CliffordSign.CPTP L)
  (Q :
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hQ : Obelisk.Substrate.CliffordSign.IsProj Q) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Q * (Obelisk.Substrate.CliffordSign.normalizedChoi L - Obelisk.Substrate.CliffordSign.J₁ d)) ≤
    1 +
      ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
        |Obelisk.Substrate.CliffordSign.lam d s| *
          Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Pc d s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gap_bounded

/--
info: 'Obelisk.Substrate.CliffordSign.defect_lower_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.defect_lower_gap

/--
info: Obelisk.Substrate.CliffordSign.defect_lower_gap (d : ℕ)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) :
  Obelisk.Substrate.CliffordSign.negMass d ≤
    Obelisk.Substrate.CliffordSign.measuredGap (Obelisk.Substrate.CliffordSign.normalizedChoi L)
      (Obelisk.Substrate.CliffordSign.J₁ d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.defect_lower_gap

/--
info: 'Obelisk.Substrate.CliffordSign.sum_pos_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_pos_part

/--
info: Obelisk.Substrate.CliffordSign.sum_pos_part (d : ℕ) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * max 0 (1 + Obelisk.Substrate.CliffordSign.signSum s) =
    1 + Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_pos_part

/--
info: def Obelisk.Substrate.CliffordSign.posLaw : (d : ℕ) → Obelisk.Substrate.CliffordSign.Law d :=
fun (d : ℕ) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * max 0 (1 + Obelisk.Substrate.CliffordSign.signSum s) /
        (1 + Obelisk.Substrate.CliffordSign.negMass d),
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.posLaw

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.posChannel : (d : ℕ) →
  Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d) :=
fun (d : ℕ) =>
  Obelisk.Substrate.CliffordSign.multiplier (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
    (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) (Obelisk.Substrate.CliffordSign.posLaw d)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.posChannel

/--
info: 'Obelisk.Substrate.CliffordSign.posChannel_cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.posChannel_cptp

/--
info: Obelisk.Substrate.CliffordSign.posChannel_cptp (d : ℕ) :
  Obelisk.Substrate.CliffordSign.CPTP (Obelisk.Substrate.CliffordSign.posChannel d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.posChannel_cptp

/--
info: 'Obelisk.Substrate.CliffordSign.defect_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.defect_upper

/--
info: Obelisk.Substrate.CliffordSign.defect_upper (d : ℕ)
  (Q :
    Obelisk.Substrate.CliffordCarrier.Mat
      (Obelisk.Substrate.CliffordCarrier.Cube.Index d × Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hQ : Obelisk.Substrate.CliffordSign.IsProj Q) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Q *
        (Obelisk.Substrate.CliffordSign.normalizedChoi (Obelisk.Substrate.CliffordSign.posChannel d) -
          Obelisk.Substrate.CliffordSign.J₁ d)) ≤
    Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.defect_upper

/--
info: 'Obelisk.Substrate.CliffordSign.defect_upper_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.defect_upper_gap

/--
info: Obelisk.Substrate.CliffordSign.defect_upper_gap (d : ℕ) :
  Obelisk.Substrate.CliffordSign.measuredGap
      (Obelisk.Substrate.CliffordSign.normalizedChoi (Obelisk.Substrate.CliffordSign.posChannel d))
      (Obelisk.Substrate.CliffordSign.J₁ d) ≤
    Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.defect_upper_gap

/--
info: 'Obelisk.Substrate.CliffordSign.forgetting_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.forgetting_defect

/--
info: Obelisk.Substrate.CliffordSign.forgetting_defect (d : ℕ) :
  IsLeast
      {δ : ℝ |
        ∃ (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
          Obelisk.Substrate.CliffordSign.CPTP L ∧
            Obelisk.Substrate.CliffordSign.measuredGap (Obelisk.Substrate.CliffordSign.normalizedChoi L)
                (Obelisk.Substrate.CliffordSign.J₁ d) =
              δ}
      (Obelisk.Substrate.CliffordSign.negMass d) ∧
    Obelisk.Substrate.CliffordSign.negMass d =
        ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
          max 0 (-Obelisk.Substrate.CliffordSign.lam d s) *
            Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.Pc d s) ∧
      Obelisk.Substrate.CliffordSign.negMass d =
        ((↑(2 * (d / 2) + 1) : ℝ) * (↑(d / 2).centralBinom : ℝ) / 4 ^ (d / 2) - 1) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.forgetting_defect

/--
info: def Obelisk.Substrate.CliffordSign.hAmplify : {α β κ : Type} →
  (Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) →
    Obelisk.Substrate.CliffordCarrier.Mat (κ × α) → Obelisk.Substrate.CliffordCarrier.Mat (κ × β) :=
fun {α β κ : Type} (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β)
    (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × α)) =>
  (Matrix.of : (κ × β → κ × β → ℂ) → Matrix (κ × β) (κ × β) ℂ) fun (p q : κ × β) =>
    (L : Obelisk.Substrate.CliffordCarrier.Mat α → Obelisk.Substrate.CliffordCarrier.Mat β)
      ((Matrix.of : (α → α → ℂ) → Matrix α α ℂ) fun (i j : α) => A (p.1, i) (q.1, j)) p.2 q.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.hAmplify

/--
info: structure Obelisk.Substrate.CliffordSign.HCPTP {α β : Type} [Fintype α] [Fintype β]
  (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) : Prop
number of parameters: 5
fields:
  Obelisk.Substrate.CliffordSign.HCPTP.cp : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × α)),
      Matrix.PosSemidef A → Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.hAmplify L A)
  Obelisk.Substrate.CliffordSign.HCPTP.tp : ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat α),
      Matrix.trace ((L : Obelisk.Substrate.CliffordCarrier.Mat α → Obelisk.Substrate.CliffordCarrier.Mat β) A) =
        Matrix.trace A
constructor:
  Obelisk.Substrate.CliffordSign.HCPTP.mk {α β : Type} [Fintype α] [Fintype β]
    {L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β}
    (cp :
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × α)),
        Matrix.PosSemidef A → Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.hAmplify L A))
    (tp :
      ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat α),
        Matrix.trace ((L : Obelisk.Substrate.CliffordCarrier.Mat α → Obelisk.Substrate.CliffordCarrier.Mat β) A) =
          Matrix.trace A) :
    Obelisk.Substrate.CliffordSign.HCPTP L
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.HCPTP

/--
info: 'Obelisk.Substrate.CliffordSign.hAmplify_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hAmplify_sub

/--
info: Obelisk.Substrate.CliffordSign.hAmplify_sub {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {κ : Type} (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β)
  (A B : Obelisk.Substrate.CliffordCarrier.Mat (κ × α)) :
  Obelisk.Substrate.CliffordSign.hAmplify L (A - B) =
    Obelisk.Substrate.CliffordSign.hAmplify L A - Obelisk.Substrate.CliffordSign.hAmplify L B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hAmplify_sub

/--
info: 'Obelisk.Substrate.CliffordSign.hAmplify_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hAmplify_smul

/--
info: Obelisk.Substrate.CliffordSign.hAmplify_smul {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {κ : Type} (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) (c : ℂ)
  (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × α)) :
  Obelisk.Substrate.CliffordSign.hAmplify L (c • A) = c • Obelisk.Substrate.CliffordSign.hAmplify L A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hAmplify_smul

/--
info: 'Obelisk.Substrate.CliffordSign.hAmplify_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hAmplify_one

/--
info: Obelisk.Substrate.CliffordSign.hAmplify_one {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) :
  Obelisk.Substrate.CliffordSign.hAmplify L 1 =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1
      ((L : Obelisk.Substrate.CliffordCarrier.Mat α → Obelisk.Substrate.CliffordCarrier.Mat β) 1)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hAmplify_one

/--
info: def Obelisk.Substrate.CliffordSign.hChoi : {α β : Type} →
  [DecidableEq α] →
    (Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) →
      Obelisk.Substrate.CliffordCarrier.Mat (α × β) :=
fun {α β : Type} [DecidableEq α]
    (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) =>
  Obelisk.Substrate.CliffordSign.hAmplify L Obelisk.Substrate.CliffordSign.omegaMatrix
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.hChoi

/--
info: 'Obelisk.Substrate.CliffordSign.hChoi_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hChoi_apply

/--
info: Obelisk.Substrate.CliffordSign.hChoi_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β) (p q : α × β) :
  Obelisk.Substrate.CliffordSign.hChoi L p q =
    (L : Obelisk.Substrate.CliffordCarrier.Mat α → Obelisk.Substrate.CliffordCarrier.Mat β) (Matrix.single p.1 q.1 1)
      p.2 q.2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hChoi_apply

/--
info: 'Obelisk.Substrate.CliffordSign.hChoi_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hChoi_psd

/--
info: Obelisk.Substrate.CliffordSign.hChoi_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β}
  (hL : Obelisk.Substrate.CliffordSign.HCPTP L) : Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.hChoi L)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hChoi_psd

/--
info: 'Obelisk.Substrate.CliffordSign.hChoi_ptr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.hChoi_ptr

/--
info: Obelisk.Substrate.CliffordSign.hChoi_ptr {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {L : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β}
  (hL : Obelisk.Substrate.CliffordSign.HCPTP L) (i j : α) :
  ∑ b : β, Obelisk.Substrate.CliffordSign.hChoi L (i, b) (j, b) = if i = j then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.hChoi_ptr

/--
info: 'Obelisk.Substrate.CliffordSign.amplify_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.amplify_comp

/--
info: Obelisk.Substrate.CliffordSign.amplify_comp {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (Enc : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β)
  (Dec : Obelisk.Substrate.CliffordCarrier.Mat β →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat α)
  (A : Obelisk.Substrate.CliffordCarrier.Mat (α × α)) :
  Obelisk.Substrate.CliffordSign.amplify (Dec ∘ₗ Enc) A =
    Obelisk.Substrate.CliffordSign.hAmplify Dec (Obelisk.Substrate.CliffordSign.hAmplify Enc A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.amplify_comp

/--
info: 'Obelisk.Substrate.CliffordSign.comp_cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.comp_cptp

/--
info: Obelisk.Substrate.CliffordSign.comp_cptp {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {Enc : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β}
  {Dec : Obelisk.Substrate.CliffordCarrier.Mat β →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat α}
  (hE : Obelisk.Substrate.CliffordSign.HCPTP Enc) (hD : Obelisk.Substrate.CliffordSign.HCPTP Dec) :
  Obelisk.Substrate.CliffordSign.CPTP (Dec ∘ₗ Enc)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.comp_cptp

/--
info: 'Obelisk.Substrate.CliffordSign.rawChoi_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rawChoi_comp

/--
info: Obelisk.Substrate.CliffordSign.rawChoi_comp {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (Enc : Obelisk.Substrate.CliffordCarrier.Mat α →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat β)
  (Dec : Obelisk.Substrate.CliffordCarrier.Mat β →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat α) :
  Obelisk.Substrate.CliffordSign.rawChoi (Dec ∘ₗ Enc) =
    Obelisk.Substrate.CliffordSign.hAmplify Dec (Obelisk.Substrate.CliffordSign.hChoi Enc)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rawChoi_comp

/--
info: def Obelisk.Substrate.CliffordSign.blockMove : {α β : Type} → [DecidableEq β] → (α × β → ℂ) → β → β → α × β → ℂ :=
fun {α β : Type} [DecidableEq β] (x : α × β → ℂ) (b b' : β) (p : α × β) => if p.2 = b' then x (p.1, b) else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.blockMove

/--
info: 'Obelisk.Substrate.CliffordSign.memory_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.memory_le

/--
info: Obelisk.Substrate.CliffordSign.memory_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {C : Obelisk.Substrate.CliffordCarrier.Mat (α × β)} (hC : Matrix.PosSemidef C)
  (hptr : ∀ (i j : α), ∑ b : β, C (i, b) (j, b) = if i = j then 1 else 0) :
  Matrix.PosSemidef ((↑(Fintype.card β) : ℂ) • 1 - C)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.memory_le

/--
info: 'Obelisk.Substrate.CliffordSign.tr_natCast_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_natCast_smul

/--
info: Obelisk.Substrate.CliffordSign.tr_natCast_smul.{u_1} {κ : Type u_1} [Fintype κ] (n : ℕ)
  (A : Obelisk.Substrate.CliffordCarrier.Mat κ) :
  Obelisk.Substrate.CliffordCarrier.tr ((↑n : ℂ) • A) = (↑n : ℝ) * Obelisk.Substrate.CliffordCarrier.tr A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_natCast_smul

/--
info: 'Obelisk.Substrate.CliffordSign.tr_Pc_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_Pc_kron

/--
info: Obelisk.Substrate.CliffordSign.tr_Pc_kron (d : ℕ) (s : Obelisk.Substrate.CliffordSign.Mask d)
  (X : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.Pc d s * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 X) =
    Obelisk.Substrate.CliffordCarrier.tr X
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_Pc_kron

/--
info: 'Obelisk.Substrate.CliffordSign.trace_one_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_one_fin

/--
info: Obelisk.Substrate.CliffordSign.trace_one_fin (m : ℕ) : Obelisk.Substrate.CliffordCarrier.tr 1 = (↑m : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_one_fin

/--
info: 'Obelisk.Substrate.CliffordSign.memory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.memory_mass_le

/--
info: Obelisk.Substrate.CliffordSign.memory_mass_le (d : ℕ) {m : ℕ}
  (Enc :
    Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Fin m))
  (Dec :
    Obelisk.Substrate.CliffordCarrier.Mat (Fin m) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hE : Obelisk.Substrate.CliffordSign.HCPTP Enc) (hD : Obelisk.Substrate.CliffordSign.HCPTP Dec)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.Pc d s * Obelisk.Substrate.CliffordSign.rawChoi (Dec ∘ₗ Enc)) ≤
    (↑m : ℝ) * (↑m : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.memory_mass_le

/--
info: 'Obelisk.Substrate.CliffordSign.channelSignLaw_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channelSignLaw_mass

/--
info: Obelisk.Substrate.CliffordSign.channelSignLaw_mass (d : ℕ)
  {L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d)}
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.channelSignLaw (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) L hL).mass
      s =
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ *
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.Pc d s * Obelisk.Substrate.CliffordSign.rawChoi L)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channelSignLaw_mass

/--
info: 'Obelisk.Substrate.CliffordSign.entropy_ge_of_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.entropy_ge_of_mass_le

/--
info: Obelisk.Substrate.CliffordSign.entropy_ge_of_mass_le (d : ℕ) {μ : Obelisk.Substrate.CliffordSign.Law d} {M : ℝ}
  (hM : 0 < M) (h : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), μ.mass s ≤ M) :
  -Real.log M ≤ Obelisk.Substrate.CliffordSign.entropy μ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.entropy_ge_of_mass_le

/--
info: 'Obelisk.Substrate.CliffordSign.quantum_memory_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.quantum_memory_bound

/--
info: Obelisk.Substrate.CliffordSign.quantum_memory_bound (d : ℕ) {m : ℕ}
  (Enc :
    Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Fin m))
  (Dec :
    Obelisk.Substrate.CliffordCarrier.Mat (Fin m) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hE : Obelisk.Substrate.CliffordSign.HCPTP Enc) (hD : Obelisk.Substrate.CliffordSign.HCPTP Dec) {ε : ℝ} (hε0 : 0 ≤ ε)
  (hε1 : ε ≤ 1)
  (hret :
    ∀ (i : Fin d),
      1 - ε ≤
        Obelisk.Substrate.CliffordSign.transfer (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) (Dec ∘ₗ Enc)
          (Obelisk.Substrate.CliffordSign.singletonMask i)) :
  (↑d : ℝ) / 2 * (1 - Real.binEntropy (ε / 2) / Real.log 2) ≤ Real.logb 2 (↑m : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.quantum_memory_bound

/--
info: 'Obelisk.Substrate.CliffordSign.entry_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.entry_norm_le

/--
info: Obelisk.Substrate.CliffordSign.entry_norm_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (j : n) :
  ‖A j j‖ ≤ ‖A‖
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.entry_norm_le

/--
info: 'Obelisk.Substrate.CliffordSign.norm_le_one_of_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.norm_le_one_of_unitary

/--
info: Obelisk.Substrate.CliffordSign.norm_le_one_of_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
  (hU : U.conjTranspose * U = 1) : ‖U‖ ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.norm_le_one_of_unitary

/--
info: 'Obelisk.Substrate.CliffordSign.re_trace_mul_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.re_trace_mul_ge

/--
info: Obelisk.Substrate.CliffordSign.re_trace_mul_ge {n : Type} [Fintype n] [DecidableEq n] (E U : Matrix n n ℂ)
  (hU : U.conjTranspose * U = 1) : -((↑(Fintype.card n) : ℝ) * ‖E‖) ≤ (E * U).trace.re
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.re_trace_mul_ge

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_ge_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_ge_of_dual

/--
info: Obelisk.Substrate.CliffordSign.transfer_ge_of_dual (d : ℕ)
  (Λ Λstar : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hadj :
    ∀ (X Y : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      (X *
            (Λ :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              Y).trace =
        ((Λstar :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              X *
            Y).trace)
  (i : Fin d) {ε : ℝ}
  (h :
    ‖(Λstar :
              Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
            (Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i) -
          Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i‖ ≤
      ε) :
  1 - ε ≤
    Obelisk.Substrate.CliffordSign.transfer (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) Λ (Obelisk.Substrate.CliffordSign.singletonMask i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_ge_of_dual

/--
info: 'Obelisk.Substrate.CliffordSign.quantum_memory_bound_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.quantum_memory_bound_opNorm

/--
info: Obelisk.Substrate.CliffordSign.quantum_memory_bound_opNorm (d : ℕ) {m : ℕ}
  (Enc :
    Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Fin m))
  (Dec :
    Obelisk.Substrate.CliffordCarrier.Mat (Fin m) →ₗ[ℂ]
      Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hE : Obelisk.Substrate.CliffordSign.HCPTP Enc) (hD : Obelisk.Substrate.CliffordSign.HCPTP Dec)
  (Λstar : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hadj :
    ∀ (X Y : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      (X *
            (Dec ∘ₗ Enc :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              Y).trace =
        ((Λstar :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              X *
            Y).trace)
  {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
  (hret :
    ∀ (i : Fin d),
      ‖(Λstar :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              (Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i) -
            Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i‖ ≤
        ε) :
  (↑d : ℝ) / 2 * (1 - Real.binEntropy (ε / 2) / Real.log 2) ≤ Real.logb 2 (↑m : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.quantum_memory_bound_opNorm
