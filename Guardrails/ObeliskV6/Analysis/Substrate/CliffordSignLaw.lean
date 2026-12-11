import ObeliskV6.Analysis.Substrate.CliffordSignLaw

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordSignLaw`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordSignLaw — `ObeliskV6/Analysis/Substrate/CliffordSignLaw.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.Mask : ℕ → Type :=
fun (d : ℕ) => Fin d → Bool
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Mask

/--
info: def Obelisk.Substrate.CliffordSign.sign : Bool → ℝ :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.sign

/--
info: def Obelisk.Substrate.CliffordSign.zeroMask : (d : ℕ) → Obelisk.Substrate.CliffordSign.Mask d :=
fun (d : ℕ) (x : Fin d) => false
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.zeroMask

/--
info: def Obelisk.Substrate.CliffordSign.fullMask : (d : ℕ) → Obelisk.Substrate.CliffordSign.Mask d :=
fun (d : ℕ) (x : Fin d) => true
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.fullMask

/--
info: def Obelisk.Substrate.CliffordSign.singletonMask : {d : ℕ} → Fin d → Obelisk.Substrate.CliffordSign.Mask d :=
fun {d : ℕ} (i j : Fin d) => decide (j = i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.singletonMask

/--
info: def Obelisk.Substrate.CliffordSign.xorMask : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Mask d →
    Obelisk.Substrate.CliffordSign.Mask d → Obelisk.Substrate.CliffordSign.Mask d :=
fun {d : ℕ} (a b : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d) => a i ^^ b i
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.xorMask

/--
info: def Obelisk.Substrate.CliffordSign.chi : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Mask d → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (a s : Obelisk.Substrate.CliffordSign.Mask d) =>
  ∏ i : Fin d, if a i = true then Obelisk.Substrate.CliffordSign.sign (s i) else 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.chi

/--
info: def Obelisk.Substrate.CliffordSign.scale : ℕ → ℝ :=
fun (d : ℕ) => 2 ^ d
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.scale

/--
info: 'Obelisk.Substrate.CliffordSign.sign_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_false

/--
info: Obelisk.Substrate.CliffordSign.sign_false : Obelisk.Substrate.CliffordSign.sign false = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_false

/--
info: 'Obelisk.Substrate.CliffordSign.sign_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_true

/--
info: Obelisk.Substrate.CliffordSign.sign_true : Obelisk.Substrate.CliffordSign.sign true = -1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_true

/--
info: 'Obelisk.Substrate.CliffordSign.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.scale_pos

/--
info: Obelisk.Substrate.CliffordSign.scale_pos (d : ℕ) : 0 < Obelisk.Substrate.CliffordSign.scale d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.scale_pos

/--
info: 'Obelisk.Substrate.CliffordSign.sign_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_mul

/--
info: Obelisk.Substrate.CliffordSign.sign_mul (a b : Bool) :
  Obelisk.Substrate.CliffordSign.sign (a ^^ b) =
    Obelisk.Substrate.CliffordSign.sign a * Obelisk.Substrate.CliffordSign.sign b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_mul

/--
info: 'Obelisk.Substrate.CliffordSign.sign_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_le_one

/--
info: Obelisk.Substrate.CliffordSign.sign_le_one (a : Bool) : Obelisk.Substrate.CliffordSign.sign a ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_le_one

/--
info: 'Obelisk.Substrate.CliffordSign.neg_one_le_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.neg_one_le_sign

/--
info: Obelisk.Substrate.CliffordSign.neg_one_le_sign (a : Bool) : -1 ≤ Obelisk.Substrate.CliffordSign.sign a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.neg_one_le_sign

/--
info: 'Obelisk.Substrate.CliffordSign.xor_self' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.xor_self

/--
info: Obelisk.Substrate.CliffordSign.xor_self {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.xorMask s s = Obelisk.Substrate.CliffordSign.zeroMask d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.xor_self

/--
info: 'Obelisk.Substrate.CliffordSign.xor_cancel' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.xor_cancel

/--
info: Obelisk.Substrate.CliffordSign.xor_cancel {d : ℕ} (a b : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.xorMask a (Obelisk.Substrate.CliffordSign.xorMask a b) = b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.xor_cancel

/--
info: 'Obelisk.Substrate.CliffordSign.xor_eq_zero_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.xor_eq_zero_iff

/--
info: Obelisk.Substrate.CliffordSign.xor_eq_zero_iff {d : ℕ} (a b : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.xorMask a b = Obelisk.Substrate.CliffordSign.zeroMask d ↔ a = b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.xor_eq_zero_iff

/--
info: def Obelisk.Substrate.CliffordSign.xorEquiv : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Mask d →
    Obelisk.Substrate.CliffordSign.Mask d ≃ Obelisk.Substrate.CliffordSign.Mask d :=
fun {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  { toFun := Obelisk.Substrate.CliffordSign.xorMask s, invFun := Obelisk.Substrate.CliffordSign.xorMask s,
    left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.xorEquiv

/--
info: 'Obelisk.Substrate.CliffordSign.singleton_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.singleton_self

/--
info: Obelisk.Substrate.CliffordSign.singleton_self {d : ℕ} (i : Fin d) :
  Obelisk.Substrate.CliffordSign.singletonMask i i = true
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.singleton_self

/--
info: 'Obelisk.Substrate.CliffordSign.singleton_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.singleton_ne_zero

/--
info: Obelisk.Substrate.CliffordSign.singleton_ne_zero {d : ℕ} (i : Fin d) :
  Obelisk.Substrate.CliffordSign.singletonMask i ≠ Obelisk.Substrate.CliffordSign.zeroMask d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.singleton_ne_zero

/--
info: 'Obelisk.Substrate.CliffordSign.singleton_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.singleton_injective

/--
info: Obelisk.Substrate.CliffordSign.singleton_injective (d : ℕ) :
  Function.Injective Obelisk.Substrate.CliffordSign.singletonMask
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.singleton_injective

/--
info: 'Obelisk.Substrate.CliffordSign.chi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_zero

/--
info: Obelisk.Substrate.CliffordSign.chi_zero {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.zeroMask d) s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_zero

/--
info: 'Obelisk.Substrate.CliffordSign.chi_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_at_zero

/--
info: Obelisk.Substrate.CliffordSign.chi_at_zero {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi a (Obelisk.Substrate.CliffordSign.zeroMask d) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_at_zero

/--
info: 'Obelisk.Substrate.CliffordSign.chi_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_symm

/--
info: Obelisk.Substrate.CliffordSign.chi_symm {d : ℕ} (a s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi a s = Obelisk.Substrate.CliffordSign.chi s a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_symm

/--
info: 'Obelisk.Substrate.CliffordSign.chi_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_xor

/--
info: Obelisk.Substrate.CliffordSign.chi_xor {d : ℕ} (a s t : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi a (Obelisk.Substrate.CliffordSign.xorMask s t) =
    Obelisk.Substrate.CliffordSign.chi a s * Obelisk.Substrate.CliffordSign.chi a t
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_xor

/--
info: 'Obelisk.Substrate.CliffordSign.chi_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_single

/--
info: Obelisk.Substrate.CliffordSign.chi_single {d : ℕ} (i : Fin d) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.singletonMask i) s =
    Obelisk.Substrate.CliffordSign.sign (s i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_single

/--
info: 'Obelisk.Substrate.CliffordSign.chi_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_square

/--
info: Obelisk.Substrate.CliffordSign.chi_square {d : ℕ} (a s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi a s * Obelisk.Substrate.CliffordSign.chi a s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_square

/--
info: 'Obelisk.Substrate.CliffordSign.chi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_bounds

/--
info: Obelisk.Substrate.CliffordSign.chi_bounds {d : ℕ} (a s : Obelisk.Substrate.CliffordSign.Mask d) :
  -1 ≤ Obelisk.Substrate.CliffordSign.chi a s ∧ Obelisk.Substrate.CliffordSign.chi a s ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_bounds

/--
info: 'Obelisk.Substrate.CliffordSign.chi_cons_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_cons_right

/--
info: Obelisk.Substrate.CliffordSign.chi_cons_right {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask (d + 1)) (b : Bool)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi a (Fin.cons b s) =
    (if a 0 = true then Obelisk.Substrate.CliffordSign.sign b else 1) *
      Obelisk.Substrate.CliffordSign.chi (Fin.tail a) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_cons_right

/--
info: 'Obelisk.Substrate.CliffordSign.sum_masks_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_masks_succ

/--
info: Obelisk.Substrate.CliffordSign.sum_masks_succ.{u_1} {A : Type u_1} [AddCommMonoid A] {d : ℕ}
  (f : Obelisk.Substrate.CliffordSign.Mask (d + 1) → A) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask (d + 1), f s =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d, f (Fin.cons false s) +
      ∑ s : Obelisk.Substrate.CliffordSign.Mask d, f (Fin.cons true s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_masks_succ

/--
info: 'Obelisk.Substrate.CliffordSign.sum_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_chi

/--
info: Obelisk.Substrate.CliffordSign.sum_chi {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.chi a s =
    if a = Obelisk.Substrate.CliffordSign.zeroMask d then Obelisk.Substrate.CliffordSign.scale d else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_chi

/--
info: 'Obelisk.Substrate.CliffordSign.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.orthogonal

/--
info: Obelisk.Substrate.CliffordSign.orthogonal {d : ℕ} (s t : Obelisk.Substrate.CliffordSign.Mask d) :
  ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
      Obelisk.Substrate.CliffordSign.chi a s * Obelisk.Substrate.CliffordSign.chi a t =
    if s = t then Obelisk.Substrate.CliffordSign.scale d else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.orthogonal

/--
info: 'Obelisk.Substrate.CliffordSign.walsh_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.walsh_inversion

/--
info: Obelisk.Substrate.CliffordSign.walsh_inversion.{u_1} {d : ℕ} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (f : Obelisk.Substrate.CliffordSign.Mask d → E) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.scale d)⁻¹ •
      ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
        Obelisk.Substrate.CliffordSign.chi a s •
          ∑ t : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.chi a t • f t =
    f s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.walsh_inversion

/--
info: def Obelisk.Substrate.CliffordSign.moment : {d : ℕ} →
  (Obelisk.Substrate.CliffordSign.Mask d → ℝ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ) (a : Obelisk.Substrate.CliffordSign.Mask d) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.chi a s * mass s
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.moment

/--
info: def Obelisk.Substrate.CliffordSign.inverse : {d : ℕ} →
  (Obelisk.Substrate.CliffordSign.Mask d → ℝ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  (Obelisk.Substrate.CliffordSign.scale d)⁻¹ *
    ∑ a : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.chi a s * c a
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.inverse

/--
info: 'Obelisk.Substrate.CliffordSign.inverse_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.inverse_moment

/--
info: Obelisk.Substrate.CliffordSign.inverse_moment {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.inverse (Obelisk.Substrate.CliffordSign.moment mass) s = mass s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.inverse_moment

/--
info: 'Obelisk.Substrate.CliffordSign.moment_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.moment_inverse

/--
info: Obelisk.Substrate.CliffordSign.moment_inverse {d : ℕ} (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.inverse c) a = c a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.moment_inverse

/--
info: structure Obelisk.Substrate.CliffordSign.Law (d : ℕ) : Type
number of parameters: 1
fields:
  Obelisk.Substrate.CliffordSign.Law.mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ
  Obelisk.Substrate.CliffordSign.Law.nonneg : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ self.mass s
  Obelisk.Substrate.CliffordSign.Law.total : ∑ s : Obelisk.Substrate.CliffordSign.Mask d, self.mass s = 1
constructor:
  Obelisk.Substrate.CliffordSign.Law.mk {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
    (nonneg : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ mass s)
    (total : ∑ s : Obelisk.Substrate.CliffordSign.Mask d, mass s = 1) : Obelisk.Substrate.CliffordSign.Law d
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Law

/--
info: 'Obelisk.Substrate.CliffordSign.Law.moment_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Law.moment_zero

/--
info: Obelisk.Substrate.CliffordSign.Law.moment_zero {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.zeroMask d) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Law.moment_zero

/--
info: 'Obelisk.Substrate.CliffordSign.Law.moment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.Law.moment_bounds

/--
info: Obelisk.Substrate.CliffordSign.Law.moment_bounds {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  -1 ≤ Obelisk.Substrate.CliffordSign.moment μ.mass a ∧ Obelisk.Substrate.CliffordSign.moment μ.mass a ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.Law.moment_bounds

/--
info: 'Obelisk.Substrate.CliffordSign.exists_law_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.exists_law_iff

/--
info: Obelisk.Substrate.CliffordSign.exists_law_iff {d : ℕ} (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  (∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
      ∀ (a : Obelisk.Substrate.CliffordSign.Mask d), Obelisk.Substrate.CliffordSign.moment μ.mass a = c a) ↔
    c (Obelisk.Substrate.CliffordSign.zeroMask d) = 1 ∧
      ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ Obelisk.Substrate.CliffordSign.inverse c s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.exists_law_iff

/--
info: def Obelisk.Substrate.CliffordSign.firstTable : {d : ℕ} → (Fin d → ℝ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (v : Fin d → ℝ) (a : Obelisk.Substrate.CliffordSign.Mask d) =>
  (if a = Obelisk.Substrate.CliffordSign.zeroMask d then 1 else 0) +
    ∑ i : Fin d, if a = Obelisk.Substrate.CliffordSign.singletonMask i then v i else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.firstTable

/--
info: 'Obelisk.Substrate.CliffordSign.firstTable_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstTable_zero

/--
info: Obelisk.Substrate.CliffordSign.firstTable_zero {d : ℕ} (v : Fin d → ℝ) :
  Obelisk.Substrate.CliffordSign.firstTable v (Obelisk.Substrate.CliffordSign.zeroMask d) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstTable_zero

/--
info: 'Obelisk.Substrate.CliffordSign.firstTable_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstTable_single

/--
info: Obelisk.Substrate.CliffordSign.firstTable_single {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.firstTable v (Obelisk.Substrate.CliffordSign.singletonMask i) = v i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstTable_single

/--
info: def Obelisk.Substrate.CliffordSign.Higher : {d : ℕ} → Obelisk.Substrate.CliffordSign.Mask d → Prop :=
fun {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) =>
  a ≠ Obelisk.Substrate.CliffordSign.zeroMask d ∧ ∀ (i : Fin d), a ≠ Obelisk.Substrate.CliffordSign.singletonMask i
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Higher

/--
info: 'Obelisk.Substrate.CliffordSign.firstTable_higher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstTable_higher

/--
info: Obelisk.Substrate.CliffordSign.firstTable_higher {d : ℕ} (v : Fin d → ℝ) (a : Obelisk.Substrate.CliffordSign.Mask d)
  (h : Obelisk.Substrate.CliffordSign.Higher a) : Obelisk.Substrate.CliffordSign.firstTable v a = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstTable_higher

/--
info: 'Obelisk.Substrate.CliffordSign.inverse_firstTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.inverse_firstTable

/--
info: Obelisk.Substrate.CliffordSign.inverse_firstTable {d : ℕ} (v : Fin d → ℝ) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.inverse (Obelisk.Substrate.CliffordSign.firstTable v) s =
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * (1 + ∑ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i) * v i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.inverse_firstTable

/--
info: 'Obelisk.Substrate.CliffordSign.linear_density_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.linear_density_nonneg_iff

/--
info: Obelisk.Substrate.CliffordSign.linear_density_nonneg_iff {d : ℕ} (v : Fin d → ℝ) :
  (∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
      0 ≤ 1 + ∑ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i) * v i) ↔
    ∑ i : Fin d, |v i| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.linear_density_nonneg_iff

/--
info: 'Obelisk.Substrate.CliffordSign.exists_first_order_law_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.exists_first_order_law_iff

/--
info: Obelisk.Substrate.CliffordSign.exists_first_order_law_iff {d : ℕ} (v : Fin d → ℝ) :
  (∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
      ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
        Obelisk.Substrate.CliffordSign.moment μ.mass a = Obelisk.Substrate.CliffordSign.firstTable v a) ↔
    ∑ i : Fin d, |v i| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.exists_first_order_law_iff

/--
info: 'Obelisk.Substrate.CliffordSign.first_order_forgetting_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.first_order_forgetting_iff

/--
info: Obelisk.Substrate.CliffordSign.first_order_forgetting_iff {d : ℕ} (v : Fin d → ℝ) :
  (∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
      (∀ (i : Fin d),
          Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) = v i) ∧
        ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
          Obelisk.Substrate.CliffordSign.Higher a → Obelisk.Substrate.CliffordSign.moment μ.mass a = 0) ↔
    ∑ i : Fin d, |v i| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.first_order_forgetting_iff

/--
info: 'Obelisk.Substrate.CliffordSign.no_lossless_first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.no_lossless_first_order

/--
info: Obelisk.Substrate.CliffordSign.no_lossless_first_order {d : ℕ} (hd : 2 ≤ d) (μ : Obelisk.Substrate.CliffordSign.Law d)
  (hfix :
    ∀ (i : Fin d), Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) = 1)
  (herase :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      Obelisk.Substrate.CliffordSign.Higher a → Obelisk.Substrate.CliffordSign.moment μ.mass a = 0) :
  False
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.no_lossless_first_order

/--
info: def Obelisk.Substrate.CliffordSign.convolutionMass : {d : ℕ} →
  (Obelisk.Substrate.CliffordSign.Mask d → ℝ) →
    (Obelisk.Substrate.CliffordSign.Mask d → ℝ) → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (μ ν : Obelisk.Substrate.CliffordSign.Mask d → ℝ) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
    ∑ b : Obelisk.Substrate.CliffordSign.Mask d, if Obelisk.Substrate.CliffordSign.xorMask a b = s then μ a * ν b else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.convolutionMass

/--
info: 'Obelisk.Substrate.CliffordSign.convolution_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.convolution_expect

/--
info: Obelisk.Substrate.CliffordSign.convolution_expect {d : ℕ} (μ ν f : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, f s * Obelisk.Substrate.CliffordSign.convolutionMass μ ν s =
    ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
      ∑ b : Obelisk.Substrate.CliffordSign.Mask d, f (Obelisk.Substrate.CliffordSign.xorMask a b) * (μ a * ν b)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.convolution_expect

/--
info: def Obelisk.Substrate.CliffordSign.convolution : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordSign.Law d :=
fun {d : ℕ} (μ ν : Obelisk.Substrate.CliffordSign.Law d) =>
  { mass := Obelisk.Substrate.CliffordSign.convolutionMass μ.mass ν.mass, nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.convolution

/--
info: 'Obelisk.Substrate.CliffordSign.moment_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.moment_convolution

/--
info: Obelisk.Substrate.CliffordSign.moment_convolution {d : ℕ} (μ ν : Obelisk.Substrate.CliffordSign.Law d)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.convolution μ ν).mass a =
    Obelisk.Substrate.CliffordSign.moment μ.mass a * Obelisk.Substrate.CliffordSign.moment ν.mass a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.moment_convolution

/--
info: 'Obelisk.Substrate.CliffordSign.parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.parseval

/--
info: Obelisk.Substrate.CliffordSign.parseval {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  ∑ a : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.moment mass a ^ 2 =
    Obelisk.Substrate.CliffordSign.scale d * ∑ s : Obelisk.Substrate.CliffordSign.Mask d, mass s ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.parseval

/--
info: 'Obelisk.Substrate.CliffordSign.pair_moment_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pair_moment_lower

/--
info: Obelisk.Substrate.CliffordSign.pair_moment_lower {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i j : Fin d) :
  Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) +
        Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask j) -
      1 ≤
    Obelisk.Substrate.CliffordSign.moment μ.mass
      (Obelisk.Substrate.CliffordSign.xorMask (Obelisk.Substrate.CliffordSign.singletonMask i)
        (Obelisk.Substrate.CliffordSign.singletonMask j))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pair_moment_lower

/--
info: def Obelisk.Substrate.CliffordSign.degree : {d : ℕ} → Obelisk.Substrate.CliffordSign.Mask d → ℕ :=
fun {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) => {i : Fin d | a i = true}.card
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.degree

/--
info: def Obelisk.Substrate.CliffordSign.RetentionFeasible : ℕ → ℕ → ℝ → Prop :=
fun (d k : ℕ) (p : ℝ) =>
  ∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
    (∀ (i : Fin d), Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) = p) ∧
      ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
        k < Obelisk.Substrate.CliffordSign.degree a → Obelisk.Substrate.CliffordSign.moment μ.mass a = 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.RetentionFeasible
