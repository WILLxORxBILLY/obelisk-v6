import ObeliskV6.Analysis.Substrate.CliffordCarrier

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordCarrier`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordCarrier — `ObeliskV6/Analysis/Substrate/CliffordCarrier.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Contrast : ℕ → Type :=
fun (d : ℕ) => Fin d → ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Contrast

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Boundary : ℕ → Type :=
fun (d : ℕ) => ℝ × Obelisk.Substrate.CliffordCarrier.Contrast d
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Boundary

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Mat.{u_1} : Type u_1 → Type u_1 :=
fun (ι : Type u_1) => Matrix ι ι ℂ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Mat

/--
info: def Obelisk.Substrate.CliffordCarrier.dot : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Contrast d → ℝ :=
fun {d : ℕ} (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) => ∑ i : Fin d, x i * y i
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.dot

/--
info: def Obelisk.Substrate.CliffordCarrier.axis : {d : ℕ} → Fin d → Obelisk.Substrate.CliffordCarrier.Contrast d :=
fun {d : ℕ} (i : Fin d) => Pi.single i 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.axis

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_comm

/--
info: Obelisk.Substrate.CliffordCarrier.dot_comm {d : ℕ} (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot x y = Obelisk.Substrate.CliffordCarrier.dot y x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_comm

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_zero_left

/--
info: Obelisk.Substrate.CliffordCarrier.dot_zero_left {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot 0 x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_zero_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_zero_right

/--
info: Obelisk.Substrate.CliffordCarrier.dot_zero_right {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot x 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_zero_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_add_left

/--
info: Obelisk.Substrate.CliffordCarrier.dot_add_left {d : ℕ} (x y z : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot (x + y) z =
    Obelisk.Substrate.CliffordCarrier.dot x z + Obelisk.Substrate.CliffordCarrier.dot y z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_add_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_add_right

/--
info: Obelisk.Substrate.CliffordCarrier.dot_add_right {d : ℕ} (x y z : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot x (y + z) =
    Obelisk.Substrate.CliffordCarrier.dot x y + Obelisk.Substrate.CliffordCarrier.dot x z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_add_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_smul_left

/--
info: Obelisk.Substrate.CliffordCarrier.dot_smul_left {d : ℕ} (s : ℝ) (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot (s • x) y = s * Obelisk.Substrate.CliffordCarrier.dot x y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_smul_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_smul_right

/--
info: Obelisk.Substrate.CliffordCarrier.dot_smul_right {d : ℕ} (s : ℝ) (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot x (s • y) = s * Obelisk.Substrate.CliffordCarrier.dot x y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_smul_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_axis_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_axis_right

/--
info: Obelisk.Substrate.CliffordCarrier.dot_axis_right {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (i : Fin d) : Obelisk.Substrate.CliffordCarrier.dot x (Obelisk.Substrate.CliffordCarrier.axis i) = x i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_axis_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_axis_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_axis_left

/--
info: Obelisk.Substrate.CliffordCarrier.dot_axis_left {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d) (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.dot (Obelisk.Substrate.CliffordCarrier.axis i) x = x i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_axis_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.sum_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.sum_axes

/--
info: Obelisk.Substrate.CliffordCarrier.sum_axes {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  ∑ i : Fin d, x i • Obelisk.Substrate.CliffordCarrier.axis i = x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.sum_axes

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_self_nonneg

/--
info: Obelisk.Substrate.CliffordCarrier.dot_self_nonneg {d : ℕ} (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  0 ≤ Obelisk.Substrate.CliffordCarrier.dot x x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_self_nonneg

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_self_eq_zero

/--
info: Obelisk.Substrate.CliffordCarrier.dot_self_eq_zero {d : ℕ} {x : Obelisk.Substrate.CliffordCarrier.Contrast d}
  (h : Obelisk.Substrate.CliffordCarrier.dot x x = 0) : x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_self_eq_zero

/--
info: 'Obelisk.Substrate.CliffordCarrier.dot_neg_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.dot_neg_neg

/--
info: Obelisk.Substrate.CliffordCarrier.dot_neg_neg {d : ℕ} (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot (-x) (-y) = Obelisk.Substrate.CliffordCarrier.dot x y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.dot_neg_neg

/--
info: structure Obelisk.Substrate.CliffordCarrier.BalancedData.{u_2} (d : ℕ) (ι : Type u_2) [Fintype ι] [DecidableEq ι] :
  Type u_2
number of parameters: 4
fields:
  Obelisk.Substrate.CliffordCarrier.BalancedData.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d →ₗ[ℝ]
      Obelisk.Substrate.CliffordCarrier.Mat ι
  Obelisk.Substrate.CliffordCarrier.BalancedData.hermitian : ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
      Matrix.conjTranspose
          ((self.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
        (self.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x
  Obelisk.Substrate.CliffordCarrier.BalancedData.square : ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
      (self.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
          (self.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x =
        Obelisk.Substrate.CliffordCarrier.dot x x • 1
  Obelisk.Substrate.CliffordCarrier.BalancedData.trace_zero : ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
      Matrix.trace
          ((self.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
        0
constructor:
  Obelisk.Substrate.CliffordCarrier.BalancedData.mk.{u_2} {d : ℕ} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
    (gamma : Obelisk.Substrate.CliffordCarrier.Contrast d →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Mat ι)
    (hermitian :
      ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
        Matrix.conjTranspose
            ((gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
          (gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x)
    (square :
      ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
        (gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
            (gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x =
          Obelisk.Substrate.CliffordCarrier.dot x x • 1)
    (trace_zero :
      ∀ (x : Obelisk.Substrate.CliffordCarrier.Contrast d),
        Matrix.trace
            ((gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
          0) :
    Obelisk.Substrate.CliffordCarrier.BalancedData d ι
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData

/--
info: def Obelisk.Substrate.CliffordCarrier.tr.{u_1} : {ι : Type u_1} →
  [Fintype ι] → Obelisk.Substrate.CliffordCarrier.Mat ι → ℝ :=
fun {ι : Type u_1} [Fintype ι] (A : Obelisk.Substrate.CliffordCarrier.Mat ι) => (Matrix.trace A).re
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.tr

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_add

/--
info: Obelisk.Substrate.CliffordCarrier.tr_add.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (A + B) =
    Obelisk.Substrate.CliffordCarrier.tr A + Obelisk.Substrate.CliffordCarrier.tr B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_add

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_sub

/--
info: Obelisk.Substrate.CliffordCarrier.tr_sub.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (A - B) =
    Obelisk.Substrate.CliffordCarrier.tr A - Obelisk.Substrate.CliffordCarrier.tr B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_sub

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_smul

/--
info: Obelisk.Substrate.CliffordCarrier.tr_smul.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (a : ℝ)
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (a • A) = a * Obelisk.Substrate.CliffordCarrier.tr A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_smul

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_one

/--
info: Obelisk.Substrate.CliffordCarrier.tr_one.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] :
  Obelisk.Substrate.CliffordCarrier.tr 1 = (↑(Fintype.card ι) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_one

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_mul_comm

/--
info: Obelisk.Substrate.CliffordCarrier.tr_mul_comm.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (A * B) = Obelisk.Substrate.CliffordCarrier.tr (B * A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_mul_comm

/--
info: 'Obelisk.Substrate.CliffordCarrier.tr_mul_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.tr_mul_cycle

/--
info: Obelisk.Substrate.CliffordCarrier.tr_mul_cycle.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B C : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (A * B * C) = Obelisk.Substrate.CliffordCarrier.tr (C * A * B)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.tr_mul_cycle

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.tr_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.tr_gamma

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.tr_gamma.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.tr
      ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.tr_gamma

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.anticomm

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.anticomm.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
        (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) y +
      (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) y *
        (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x =
    (2 * Obelisk.Substrate.CliffordCarrier.dot x y) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.anticomm

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.trace_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.trace_pair

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.trace_pair.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.tr
      ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
        (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) y) =
    (↑(Fintype.card ι) : ℝ) * Obelisk.Substrate.CliffordCarrier.dot x y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.trace_pair

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.Phi.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  (↑(Fintype.card ι) : ℝ)⁻¹ •
    (z.1 • 1 + (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) z.2)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.Phi

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.moment.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Contrast d → ℝ :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (A : Obelisk.Substrate.CliffordCarrier.Mat ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  Obelisk.Substrate.CliffordCarrier.tr
    (A * (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) v)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.moment

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.q.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Boundary d :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
  (Obelisk.Substrate.CliffordCarrier.tr A, fun (i : Fin d) => D.moment A (Obelisk.Substrate.CliffordCarrier.axis i))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.q

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.momentLinear.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Contrast d →ₗ[ℝ] ℝ :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
  { toFun := D.moment A, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.momentLinear

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.moment_eq_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.moment_eq_dot

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.moment_eq_dot.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (A : Obelisk.Substrate.CliffordCarrier.Mat ι)
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) : D.moment A v = Obelisk.Substrate.CliffordCarrier.dot (D.q A).2 v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.moment_eq_dot

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.card_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.card_pos

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.card_pos.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
  0 < (↑(Fintype.card ι) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.card_pos

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.tr_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.tr_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.tr_Phi.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) : Obelisk.Substrate.CliffordCarrier.tr (D.Phi z) = z.1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.tr_Phi

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.moment_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.moment_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.moment_Phi.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) (v : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  D.moment (D.Phi z) v = Obelisk.Substrate.CliffordCarrier.dot z.2 v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.moment_Phi

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.q_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.q_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.q_Phi.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) : D.q (D.Phi z) = z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.q_Phi

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_injective

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_injective.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] : Function.Injective D.Phi
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.Phi_injective

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Boundary d → ℝ :=
fun {d : ℕ} (e z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  e.1 * z.1 + Obelisk.Substrate.CliffordCarrier.dot z.2 e.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.effectMatrix.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (e : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  e.1 • 1 + (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) e.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.effectMatrix

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.carrierObserve.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Mat ι → ℝ :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (e : Obelisk.Substrate.CliffordCarrier.Boundary d) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
  Obelisk.Substrate.CliffordCarrier.tr (A * D.effectMatrix e)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.carrierObserve

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.observe_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.observe_q

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.observe_q.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (e : Obelisk.Substrate.CliffordCarrier.Boundary d) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  D.carrierObserve e A = Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve e (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.observe_q

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.observe_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.observe_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.observe_Phi.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (e z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  D.carrierObserve e (D.Phi z) = Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve e z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.observe_Phi
