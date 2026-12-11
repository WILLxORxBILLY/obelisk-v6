import ObeliskV6.Analysis.Substrate.CliffordSignProjections

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordSignProjections`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordSignProjections — `ObeliskV6/Analysis/Substrate/CliffordSignProjections.lean` -/

/--
info: def Obelisk.Substrate.CliffordSign.factor.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → Obelisk.Substrate.CliffordCarrier.Mat ι → Bool → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u_1} [DecidableEq ι] (K : Obelisk.Substrate.CliffordCarrier.Mat ι) (b : Bool) =>
  (1 / 2) • (1 + Obelisk.Substrate.CliffordSign.sign b • K)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.factor

/--
info: 'Obelisk.Substrate.CliffordSign.factor_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.factor_sum

/--
info: Obelisk.Substrate.CliffordSign.factor_sum.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordSign.factor K false + Obelisk.Substrate.CliffordSign.factor K true = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.factor_sum

/--
info: 'Obelisk.Substrate.CliffordSign.factor_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.factor_diff

/--
info: Obelisk.Substrate.CliffordSign.factor_diff.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordSign.factor K false - Obelisk.Substrate.CliffordSign.factor K true = K
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.factor_diff

/--
info: 'Obelisk.Substrate.CliffordSign.factor_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.factor_comm

/--
info: Obelisk.Substrate.CliffordSign.factor_comm.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A K : Obelisk.Substrate.CliffordCarrier.Mat ι) (h : A * K = K * A) (b : Bool) :
  A * Obelisk.Substrate.CliffordSign.factor K b = Obelisk.Substrate.CliffordSign.factor K b * A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.factor_comm

/--
info: 'Obelisk.Substrate.CliffordSign.factor_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.factor_hermitian

/--
info: Obelisk.Substrate.CliffordSign.factor_hermitian.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : Obelisk.Substrate.CliffordCarrier.Mat ι) (h : Matrix.conjTranspose K = K) (b : Bool) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.factor K b) = Obelisk.Substrate.CliffordSign.factor K b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.factor_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.factor_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.factor_mul

/--
info: Obelisk.Substrate.CliffordSign.factor_mul.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : Obelisk.Substrate.CliffordCarrier.Mat ι) (h : K * K = 1) (b c : Bool) :
  Obelisk.Substrate.CliffordSign.factor K b * Obelisk.Substrate.CliffordSign.factor K c =
    if b = c then Obelisk.Substrate.CliffordSign.factor K b else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.factor_mul

/--
info: def Obelisk.Substrate.CliffordSign.word.{u_1} : {ι : Type u_1} →
  [Fintype ι] →
    [DecidableEq ι] →
      {d : ℕ} →
        (Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) →
          Obelisk.Substrate.CliffordSign.Mask d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (x : ℕ) (x_1 : Fin x → Obelisk.Substrate.CliffordCarrier.Mat ι)
    (x_2 : Obelisk.Substrate.CliffordSign.Mask x) =>
  Nat.brecOn (motive := fun (x : ℕ) =>
    (Fin x → Obelisk.Substrate.CliffordCarrier.Mat ι) →
      Obelisk.Substrate.CliffordSign.Mask x → Obelisk.Substrate.CliffordCarrier.Mat ι)
    x Obelisk.Substrate.CliffordSign.word._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.word

/--
info: def Obelisk.Substrate.CliffordSign.joint.{u_1} : {ι : Type u_1} →
  [Fintype ι] →
    [DecidableEq ι] →
      {d : ℕ} →
        (Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) →
          Obelisk.Substrate.CliffordSign.Mask d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (x : ℕ) (x_1 : Fin x → Obelisk.Substrate.CliffordCarrier.Mat ι)
    (x_2 : Obelisk.Substrate.CliffordSign.Mask x) =>
  Nat.brecOn (motive := fun (x : ℕ) =>
    (Fin x → Obelisk.Substrate.CliffordCarrier.Mat ι) →
      Obelisk.Substrate.CliffordSign.Mask x → Obelisk.Substrate.CliffordCarrier.Mat ι)
    x Obelisk.Substrate.CliffordSign.joint._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.joint

/--
info: 'Obelisk.Substrate.CliffordSign.joint_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_cons

/--
info: Obelisk.Substrate.CliffordSign.joint_cons.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin (d + 1) → Obelisk.Substrate.CliffordCarrier.Mat ι) (b : Bool) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.joint K (Fin.cons b s) =
    Obelisk.Substrate.CliffordSign.factor (K 0) b * Obelisk.Substrate.CliffordSign.joint (Fin.tail K) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_cons

/--
info: 'Obelisk.Substrate.CliffordSign.word_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_zero

/--
info: Obelisk.Substrate.CliffordSign.word_zero.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordSign.word K (Obelisk.Substrate.CliffordSign.zeroMask d) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_zero

/--
info: 'Obelisk.Substrate.CliffordSign.word_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_single

/--
info: Obelisk.Substrate.CliffordSign.word_single.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.word K (Obelisk.Substrate.CliffordSign.singletonMask i) = K i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_single

/--
info: 'Obelisk.Substrate.CliffordSign.commute_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.commute_joint

/--
info: Obelisk.Substrate.CliffordSign.commute_joint.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (s : Obelisk.Substrate.CliffordSign.Mask d)
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) (h : ∀ (i : Fin d), A * K i = K i * A) :
  A * Obelisk.Substrate.CliffordSign.joint K s = Obelisk.Substrate.CliffordSign.joint K s * A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.commute_joint

/--
info: 'Obelisk.Substrate.CliffordSign.head_factor_comm_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.head_factor_comm_tail

/--
info: Obelisk.Substrate.CliffordSign.head_factor_comm_tail.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin (d + 1) → Obelisk.Substrate.CliffordCarrier.Mat ι) (hc : ∀ (i j : Fin (d + 1)), K i * K j = K j * K i)
  (b : Bool) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.factor (K 0) b * Obelisk.Substrate.CliffordSign.joint (Fin.tail K) s =
    Obelisk.Substrate.CliffordSign.joint (Fin.tail K) s * Obelisk.Substrate.CliffordSign.factor (K 0) b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.head_factor_comm_tail

/--
info: 'Obelisk.Substrate.CliffordSign.joint_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_hermitian

/--
info: Obelisk.Substrate.CliffordSign.joint_hermitian.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (s : Obelisk.Substrate.CliffordSign.Mask d)
  (hc : ∀ (i j : Fin d), K i * K j = K j * K i) (hh : ∀ (i : Fin d), Matrix.conjTranspose (K i) = K i) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.joint K s) = Obelisk.Substrate.CliffordSign.joint K s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.mask_eq_of_head_tail' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.mask_eq_of_head_tail

/--
info: Obelisk.Substrate.CliffordSign.mask_eq_of_head_tail {d : ℕ} (s t : Obelisk.Substrate.CliffordSign.Mask (d + 1))
  (h : s 0 = t 0) (ht : Fin.tail s = Fin.tail t) : s = t
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.mask_eq_of_head_tail

/--
info: 'Obelisk.Substrate.CliffordSign.joint_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_mul

/--
info: Obelisk.Substrate.CliffordSign.joint_mul.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (s t : Obelisk.Substrate.CliffordSign.Mask d)
  (hc : ∀ (i j : Fin d), K i * K j = K j * K i) (hsq : ∀ (i : Fin d), K i * K i = 1) :
  Obelisk.Substrate.CliffordSign.joint K s * Obelisk.Substrate.CliffordSign.joint K t =
    if s = t then Obelisk.Substrate.CliffordSign.joint K s else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_mul

/--
info: 'Obelisk.Substrate.CliffordSign.joint_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_psd

/--
info: Obelisk.Substrate.CliffordSign.joint_psd.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (s : Obelisk.Substrate.CliffordSign.Mask d)
  (hc : ∀ (i j : Fin d), K i * K j = K j * K i) (hsq : ∀ (i : Fin d), K i * K i = 1)
  (hh : ∀ (i : Fin d), Matrix.conjTranspose (K i) = K i) : Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.joint K s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_psd

/--
info: 'Obelisk.Substrate.CliffordSign.joint_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_total

/--
info: Obelisk.Substrate.CliffordSign.joint_total.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.joint K s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_total

/--
info: 'Obelisk.Substrate.CliffordSign.word_from_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_from_joint

/--
info: Obelisk.Substrate.CliffordSign.word_from_joint.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      Obelisk.Substrate.CliffordSign.chi a s • Obelisk.Substrate.CliffordSign.joint K s =
    Obelisk.Substrate.CliffordSign.word K a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_from_joint

/--
info: 'Obelisk.Substrate.CliffordSign.joint_from_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.joint_from_word

/--
info: Obelisk.Substrate.CliffordSign.joint_from_word.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.joint K s =
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ •
      ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
        Obelisk.Substrate.CliffordSign.chi a s • Obelisk.Substrate.CliffordSign.word K a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.joint_from_word

/--
info: def Obelisk.Substrate.CliffordSign.matrixLaw.{u_1} : {ι : Type u_1} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) →
          (A : Obelisk.Substrate.CliffordCarrier.Mat ι) →
            (∀ (i j : Fin d), K i * K j = K j * K i) →
              (∀ (i : Fin d), K i * K i = 1) →
                (∀ (i : Fin d), Matrix.conjTranspose (K i) = K i) →
                  Matrix.PosSemidef A →
                    Obelisk.Substrate.CliffordCarrier.tr A = 1 → Obelisk.Substrate.CliffordSign.Law d :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ} (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι)
    (A : Obelisk.Substrate.CliffordCarrier.Mat ι) (hc : ∀ (i j : Fin d), K i * K j = K j * K i)
    (hsq : ∀ (i : Fin d), K i * K i = 1) (hh : ∀ (i : Fin d), Matrix.conjTranspose (K i) = K i)
    (hA : Matrix.PosSemidef A) (ht : Obelisk.Substrate.CliffordCarrier.tr A = 1) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.joint K s * A),
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.matrixLaw

/--
info: 'Obelisk.Substrate.CliffordSign.matrixLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.matrixLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.matrixLaw_moment.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (A : Obelisk.Substrate.CliffordCarrier.Mat ι)
  (hc : ∀ (i j : Fin d), K i * K j = K j * K i) (hsq : ∀ (i : Fin d), K i * K i = 1)
  (hh : ∀ (i : Fin d), Matrix.conjTranspose (K i) = K i) (hA : Matrix.PosSemidef A)
  (ht : Obelisk.Substrate.CliffordCarrier.tr A = 1) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.matrixLaw K A hc hsq hh hA ht).mass a =
    Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.word K a * A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.matrixLaw_moment

/--
info: def Obelisk.Substrate.CliffordSign.gen.{u_1} : {ι : Type u_1} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} → Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ} (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (i : Fin d) =>
  (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι)
    (Obelisk.Substrate.CliffordCarrier.axis i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.gen

/--
info: 'Obelisk.Substrate.CliffordSign.gen_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_hermitian

/--
info: Obelisk.Substrate.CliffordSign.gen_hermitian.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (i : Fin d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.gen D i) = Obelisk.Substrate.CliffordSign.gen D i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.gen_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_square

/--
info: Obelisk.Substrate.CliffordSign.gen_square.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.gen D i * Obelisk.Substrate.CliffordSign.gen D i = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_square

/--
info: 'Obelisk.Substrate.CliffordSign.gen_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_anticomm

/--
info: Obelisk.Substrate.CliffordSign.gen_anticomm.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {i j : Fin d} (h : i ≠ j) :
  Obelisk.Substrate.CliffordSign.gen D i * Obelisk.Substrate.CliffordSign.gen D j =
    -(Obelisk.Substrate.CliffordSign.gen D j * Obelisk.Substrate.CliffordSign.gen D i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_anticomm

/--
info: def Obelisk.Substrate.CliffordSign.doubled.{u_1} : {ι : Type u_1} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Fin d → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (i : Fin d) =>
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (Obelisk.Substrate.CliffordSign.gen D i))
    (Obelisk.Substrate.CliffordSign.gen F i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.doubled

/--
info: 'Obelisk.Substrate.CliffordSign.transpose_hermitian_of_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transpose_hermitian_of_hermitian

/--
info: Obelisk.Substrate.CliffordSign.transpose_hermitian_of_hermitian.{u_1} {ι : Type u_1}
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) (hA : Matrix.conjTranspose A = A) :
  (Matrix.transpose A).conjTranspose = Matrix.transpose A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transpose_hermitian_of_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.doubled_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubled_hermitian

/--
info: Obelisk.Substrate.CliffordSign.doubled_hermitian.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (i : Fin d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.doubled D F i) = Obelisk.Substrate.CliffordSign.doubled D F i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubled_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.doubled_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubled_square

/--
info: Obelisk.Substrate.CliffordSign.doubled_square.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.doubled D F i * Obelisk.Substrate.CliffordSign.doubled D F i = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubled_square

/--
info: 'Obelisk.Substrate.CliffordSign.neg_kron_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.neg_kron_neg

/--
info: Obelisk.Substrate.CliffordSign.neg_kron_neg.{u_1} {ι : Type u_1} (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (-A) (-B) = Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.neg_kron_neg

/--
info: 'Obelisk.Substrate.CliffordSign.doubled_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubled_commute

/--
info: Obelisk.Substrate.CliffordSign.doubled_commute.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (i j : Fin d) :
  Obelisk.Substrate.CliffordSign.doubled D F i * Obelisk.Substrate.CliffordSign.doubled D F j =
    Obelisk.Substrate.CliffordSign.doubled D F j * Obelisk.Substrate.CliffordSign.doubled D F i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubled_commute

/--
info: 'Obelisk.Substrate.CliffordSign.doubled_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubled_word

/--
info: Obelisk.Substrate.CliffordSign.doubled_word.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
      (Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) a)).transpose
      (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) a)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubled_word

/--
info: def Obelisk.Substrate.CliffordSign.doubledLaw.{u_1} : {ι : Type u_1} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) →
              Matrix.PosSemidef J → Obelisk.Substrate.CliffordCarrier.tr J = 1 → Obelisk.Substrate.CliffordSign.Law d :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (hJ : Matrix.PosSemidef J)
    (htrace : Obelisk.Substrate.CliffordCarrier.tr J = 1) =>
  Obelisk.Substrate.CliffordSign.matrixLaw (Obelisk.Substrate.CliffordSign.doubled D F) J ⋯ ⋯ ⋯ hJ htrace
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.doubledLaw

/--
info: 'Obelisk.Substrate.CliffordSign.doubledLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.doubledLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.doubledLaw_moment.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι))
  (hJ : Matrix.PosSemidef J) (htrace : Obelisk.Substrate.CliffordCarrier.tr J = 1)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.doubledLaw D F J hJ htrace).mass a =
    Obelisk.Substrate.CliffordCarrier.tr
      (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
          (Matrix.conjTranspose
              (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) a)).transpose
          (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) a) *
        J)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.doubledLaw_moment
