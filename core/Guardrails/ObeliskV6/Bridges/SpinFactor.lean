import ObeliskV6.Bridges.SpinFactor

/-! # Guard entries for `ObeliskV6.Bridges.SpinFactor`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SpinFactor — `core/ObeliskV6/Bridges/SpinFactor.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.SpinFactor.Vec : Type → Nat → Type :=
fun (α : Type) (n : Nat) => Fin n → α
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.Vec

/--
info: def ObeliskV6.Bridges.SpinFactor.tail : {α : Type} →
  {n : Nat} → ObeliskV6.Bridges.SpinFactor.Vec α (n + 1) → ObeliskV6.Bridges.SpinFactor.Vec α n :=
fun {α : Type} {n : Nat} (x : ObeliskV6.Bridges.SpinFactor.Vec α (n + 1)) (i : Fin n) => x i.succ
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.tail

/--
info: def ObeliskV6.Bridges.SpinFactor.dot : {α : Type} →
  [Lean.Grind.CommRing α] →
    (n : Nat) → ObeliskV6.Bridges.SpinFactor.Vec α n → ObeliskV6.Bridges.SpinFactor.Vec α n → α :=
fun {α : Type} [Lean.Grind.CommRing α] (x : Nat) (x_1 x_2 : ObeliskV6.Bridges.SpinFactor.Vec α x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    ObeliskV6.Bridges.SpinFactor.Vec α x → ObeliskV6.Bridges.SpinFactor.Vec α x → α) x
    ObeliskV6.Bridges.SpinFactor.dot._f x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.dot

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_comm

/--
info: ObeliskV6.Bridges.SpinFactor.dot_comm {α : Type} [Lean.Grind.CommRing α] (n : Nat)
  (u v : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n u v = ObeliskV6.Bridges.SpinFactor.dot n v u
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_comm

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_lin

/--
info: ObeliskV6.Bridges.SpinFactor.dot_lin {α : Type} [Lean.Grind.CommRing α] (n : Nat) (a b : α)
  (u v w : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n (fun (i : Fin n) => a * u i + b * v i) w =
    a * ObeliskV6.Bridges.SpinFactor.dot n u w + b * ObeliskV6.Bridges.SpinFactor.dot n v w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_lin

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_lin_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_lin_right

/--
info: ObeliskV6.Bridges.SpinFactor.dot_lin_right {α : Type} [Lean.Grind.CommRing α] (n : Nat) (a b : α)
  (u v w : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  (ObeliskV6.Bridges.SpinFactor.dot n w fun (i : Fin n) => a * u i + b * v i) =
    a * ObeliskV6.Bridges.SpinFactor.dot n w u + b * ObeliskV6.Bridges.SpinFactor.dot n w v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_lin_right

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_smul

/--
info: ObeliskV6.Bridges.SpinFactor.dot_smul {α : Type} [Lean.Grind.CommRing α] (n : Nat) (a : α)
  (u w : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n (fun (i : Fin n) => a * u i) w = a * ObeliskV6.Bridges.SpinFactor.dot n u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_smul

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_zero_left

/--
info: ObeliskV6.Bridges.SpinFactor.dot_zero_left {α : Type} [Lean.Grind.CommRing α] (n : Nat)
  (w : ObeliskV6.Bridges.SpinFactor.Vec α n) : ObeliskV6.Bridges.SpinFactor.dot n (fun (x : Fin n) => 0) w = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_zero_left

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_zero_of

/--
info: ObeliskV6.Bridges.SpinFactor.dot_zero_of {α : Type} [Lean.Grind.CommRing α] (n : Nat)
  (u w : ObeliskV6.Bridges.SpinFactor.Vec α n) (h : ∀ (i : Fin n), u i = 0) : ObeliskV6.Bridges.SpinFactor.dot n u w = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_zero_of

/--
info: def ObeliskV6.Bridges.SpinFactor.basis : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → Fin n → ObeliskV6.Bridges.SpinFactor.Vec α n :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i j : Fin n) => if j = i then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.basis

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_basis

/--
info: ObeliskV6.Bridges.SpinFactor.dot_basis {α : Type} [Lean.Grind.CommRing α] (n : Nat) (i : Fin n)
  (w : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n (ObeliskV6.Bridges.SpinFactor.basis i) w = w i
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_basis

/--
info: 'ObeliskV6.Bridges.SpinFactor.basis_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.basis_self

/--
info: ObeliskV6.Bridges.SpinFactor.basis_self {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i : Fin n) :
  ObeliskV6.Bridges.SpinFactor.basis i i = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.basis_self

/--
info: structure ObeliskV6.Bridges.SpinFactor.SF (α : Type) (n : Nat) : Type
number of parameters: 2
fields:
  ObeliskV6.Bridges.SpinFactor.SF.t : α
  ObeliskV6.Bridges.SpinFactor.SF.v : ObeliskV6.Bridges.SpinFactor.Vec α n
constructor:
  ObeliskV6.Bridges.SpinFactor.SF.mk {α : Type} {n : Nat} (t : α) (v : ObeliskV6.Bridges.SpinFactor.Vec α n) :
    ObeliskV6.Bridges.SpinFactor.SF α n
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.SF

/--
info: 'ObeliskV6.Bridges.SpinFactor.SF.ext'' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.SF.ext'

/--
info: ObeliskV6.Bridges.SpinFactor.SF.ext' {α : Type} {n : Nat} {a b : ObeliskV6.Bridges.SpinFactor.SF α n} (h1 : a.t = b.t)
  (h2 : ∀ (i : Fin n), a.v i = b.v i) : a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.SF.ext'

/--
info: def ObeliskV6.Bridges.SpinFactor.jmul : {α : Type} →
  [Lean.Grind.CommRing α] →
    {n : Nat} →
      ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  { t := a.t * b.t + ObeliskV6.Bridges.SpinFactor.dot n a.v b.v, v := fun (i : Fin n) => a.t * b.v i + b.t * a.v i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.jmul

/--
info: def ObeliskV6.Bridges.SpinFactor.one : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} => { t := 1, v := fun (x : Fin n) => 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.one

/--
info: def ObeliskV6.Bridges.SpinFactor.gamma : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → Fin n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i : Fin n) => { t := 0, v := ObeliskV6.Bridges.SpinFactor.basis i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.gamma

/--
info: def ObeliskV6.Bridges.SpinFactor.norm : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  a.t * a.t - ObeliskV6.Bridges.SpinFactor.dot n a.v a.v
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.norm

/--
info: def ObeliskV6.Bridges.SpinFactor.pair : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  a.t * b.t + ObeliskV6.Bridges.SpinFactor.dot n a.v b.v
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.pair

/--
info: 'ObeliskV6.Bridges.SpinFactor.jmul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.jmul_comm

/--
info: ObeliskV6.Bridges.SpinFactor.jmul_comm {α : Type} [Lean.Grind.CommRing α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.jmul a b = ObeliskV6.Bridges.SpinFactor.jmul b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.jmul_comm

/--
info: 'ObeliskV6.Bridges.SpinFactor.one_jmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.one_jmul

/--
info: ObeliskV6.Bridges.SpinFactor.one_jmul {α : Type} [Lean.Grind.CommRing α] {n : Nat}
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) : ObeliskV6.Bridges.SpinFactor.jmul ObeliskV6.Bridges.SpinFactor.one a = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.one_jmul

/--
info: 'ObeliskV6.Bridges.SpinFactor.gamma_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.gamma_sq

/--
info: ObeliskV6.Bridges.SpinFactor.gamma_sq {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i : Fin n) :
  ObeliskV6.Bridges.SpinFactor.jmul (ObeliskV6.Bridges.SpinFactor.gamma i) (ObeliskV6.Bridges.SpinFactor.gamma i) =
    ObeliskV6.Bridges.SpinFactor.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.gamma_sq

/--
info: 'ObeliskV6.Bridges.SpinFactor.gamma_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.gamma_anti

/--
info: ObeliskV6.Bridges.SpinFactor.gamma_anti {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i j : Fin n) (h : i ≠ j) :
  ObeliskV6.Bridges.SpinFactor.jmul (ObeliskV6.Bridges.SpinFactor.gamma i) (ObeliskV6.Bridges.SpinFactor.gamma j) =
    { t := 0, v := fun (x : Fin n) => 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.gamma_anti

/--
info: 'ObeliskV6.Bridges.SpinFactor.jmul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.jmul_self

/--
info: ObeliskV6.Bridges.SpinFactor.jmul_self {α : Type} [Lean.Grind.CommRing α] {n : Nat}
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.jmul a a =
    { t := 2 * a.t * a.t - ObeliskV6.Bridges.SpinFactor.norm a,
      v := fun (i : Fin n) =>
        2 * a.t * a.v i - ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.one.v i }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.jmul_self

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_one

/--
info: ObeliskV6.Bridges.SpinFactor.norm_one {α : Type} [Lean.Grind.CommRing α] {n : Nat} :
  ObeliskV6.Bridges.SpinFactor.norm ObeliskV6.Bridges.SpinFactor.one = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_one

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_gamma

/--
info: ObeliskV6.Bridges.SpinFactor.norm_gamma {α : Type} [Lean.Grind.CommRing α] {n : Nat} (i : Fin n) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.gamma i) = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_gamma

/--
info: 'ObeliskV6.Bridges.SpinFactor.pair_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.pair_sq

/--
info: ObeliskV6.Bridges.SpinFactor.pair_sq {α : Type} [Lean.Grind.CommRing α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.pair a (ObeliskV6.Bridges.SpinFactor.jmul b b) =
    a.t * (b.t * b.t + ObeliskV6.Bridges.SpinFactor.dot n b.v b.v) +
      2 * b.t * ObeliskV6.Bridges.SpinFactor.dot n a.v b.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.pair_sq

/--
info: 'ObeliskV6.Bridges.SpinFactor.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.sq_nonneg'

/--
info: ObeliskV6.Bridges.SpinFactor.sq_nonneg' {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a : α) : 0 ≤ a * a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.sq_nonneg'

/--
info: 'ObeliskV6.Bridges.SpinFactor.le_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.le_cases

/--
info: ObeliskV6.Bridges.SpinFactor.le_cases {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (h : a ≤ b) : a < b ∨ a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.le_cases

/--
info: 'ObeliskV6.Bridges.SpinFactor.mul_pos''' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.mul_pos''

/--
info: ObeliskV6.Bridges.SpinFactor.mul_pos'' {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 < a) (hb : 0 < b) : 0 < a * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.mul_pos''

/--
info: 'ObeliskV6.Bridges.SpinFactor.mul_nonneg''' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.mul_nonneg''

/--
info: ObeliskV6.Bridges.SpinFactor.mul_nonneg'' {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.mul_nonneg''

/--
info: 'ObeliskV6.Bridges.SpinFactor.pos_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.pos_scale

/--
info: ObeliskV6.Bridges.SpinFactor.pos_scale {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k X : α) (hk : 0 < k) :
  (0 < k * X ↔ 0 < X) ∧ (0 ≤ k * X ↔ 0 ≤ X) ∧ (k * X = 0 ↔ X = 0) ∧ (k * X ≤ 0 ↔ X ≤ 0) ∧ (k * X < 0 ↔ X < 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.pos_scale

/--
info: 'ObeliskV6.Bridges.SpinFactor.lt_iff_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.lt_iff_sq

/--
info: ObeliskV6.Bridges.SpinFactor.lt_iff_sq {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.lt_iff_sq

/--
info: 'ObeliskV6.Bridges.SpinFactor.eq_iff_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.eq_iff_sq

/--
info: ObeliskV6.Bridges.SpinFactor.eq_iff_sq {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a * a = b * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.eq_iff_sq

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_self_nonneg

/--
info: ObeliskV6.Bridges.SpinFactor.dot_self_nonneg {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (n : Nat) (x : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  0 ≤ ObeliskV6.Bridges.SpinFactor.dot n x x
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_self_nonneg

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_self_eq_zero

/--
info: ObeliskV6.Bridges.SpinFactor.dot_self_eq_zero {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (n : Nat) (x : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (h : ObeliskV6.Bridges.SpinFactor.dot n x x = 0) (i : Fin n) : x i = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_self_eq_zero

/--
info: def ObeliskV6.Bridges.SpinFactor.PSD : {α : Type} →
  [Lean.Grind.Field α] → [LE α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → Prop :=
fun {α : Type} [Lean.Grind.Field α] [LE α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  0 ≤ a.t ∧ 0 ≤ ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.PSD

/--
info: def ObeliskV6.Bridges.SpinFactor.PosDef : {α : Type} →
  [Lean.Grind.Field α] → [LT α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → Prop :=
fun {α : Type} [Lean.Grind.Field α] [LT α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  0 < a.t ∧ 0 < ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.PosDef

/--
info: def ObeliskV6.Bridges.SpinFactor.IsZero : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → Prop :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  a.t = 0 ∧ ∀ (i : Fin n), a.v i = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.IsZero

/--
info: 'ObeliskV6.Bridges.SpinFactor.psd_iff_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.psd_iff_dual

/--
info: ObeliskV6.Bridges.SpinFactor.psd_iff_dual {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.PSD a ↔
    ∀ (b : ObeliskV6.Bridges.SpinFactor.SF α n),
      0 ≤ ObeliskV6.Bridges.SpinFactor.pair a (ObeliskV6.Bridges.SpinFactor.jmul b b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.psd_iff_dual

/--
info: def ObeliskV6.Bridges.SpinFactor.Reads : {α : Type} →
  [Lean.Grind.Field α] →
    [LE α] → {n : Nat} → {Θ : Type} → Obelisk.Pt α Θ → ObeliskV6.Bridges.SpinFactor.Vec α n → Prop :=
fun {α : Type} [Lean.Grind.Field α] [LE α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ)
    (x : ObeliskV6.Bridges.SpinFactor.Vec α n) =>
  0 ≤ p.r ∧ p.r * p.r = ObeliskV6.Bridges.SpinFactor.dot n x x
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.Reads

/--
info: def ObeliskV6.Bridges.SpinFactor.rho : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → α → ObeliskV6.Bridges.SpinFactor.Vec α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (c : α) (x : ObeliskV6.Bridges.SpinFactor.Vec α n) =>
  { t := c, v := fun (i : Fin n) => c * x i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.rho

/--
info: def ObeliskV6.Bridges.SpinFactor.omega : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → α → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (c : α) => { t := c, v := fun (x : Fin n) => 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.omega

/--
info: def ObeliskV6.Bridges.SpinFactor.remainder : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} → α → ObeliskV6.Bridges.SpinFactor.Vec α n → α → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (c : α) (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (h : α) =>
  { t := c * (1 - h), v := fun (i : Fin n) => c * x i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.remainder

/--
info: 'ObeliskV6.Bridges.SpinFactor.remainder_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.remainder_eq

/--
info: ObeliskV6.Bridges.SpinFactor.remainder_eq {α : Type} [Lean.Grind.Field α] {n : Nat} (c : α)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (h : α) :
  ObeliskV6.Bridges.SpinFactor.remainder c x h =
    { t := (ObeliskV6.Bridges.SpinFactor.rho c x).t - h * (ObeliskV6.Bridges.SpinFactor.omega c).t,
      v := fun (i : Fin n) =>
        (ObeliskV6.Bridges.SpinFactor.rho c x).v i - h * (ObeliskV6.Bridges.SpinFactor.omega c).v i }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.remainder_eq

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_remainder

/--
info: ObeliskV6.Bridges.SpinFactor.norm_remainder {α : Type} [Lean.Grind.Field α] {n : Nat} (c : α)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (h : α) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x h) =
    c * c * ((1 - h) * (1 - h) - ObeliskV6.Bridges.SpinFactor.dot n x x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_remainder

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_remainder_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_remainder_one

/--
info: ObeliskV6.Bridges.SpinFactor.norm_remainder_one {α : Type} [Lean.Grind.Field α] [LE α] {n : Nat} {Θ : Type}
  (p : Obelisk.Pt α Θ) (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder 1 x p.h) = (1 - p.h) * (1 - p.h) - p.r * p.r
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_remainder_one

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_at

/--
info: ObeliskV6.Bridges.SpinFactor.norm_at {α : Type} [Lean.Grind.Field α] [LE α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ)
  (c : α) (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x p.h) =
    c * c * ((1 - p.h) * (1 - p.h) - p.r * p.r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_at

/--
info: 'ObeliskV6.Bridges.SpinFactor.pointA_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.pointA_iff

/--
info: ObeliskV6.Bridges.SpinFactor.pointA_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  p.r = 0 ∧ p.h = 1 ↔ ObeliskV6.Bridges.SpinFactor.IsZero (ObeliskV6.Bridges.SpinFactor.remainder c x p.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.pointA_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.interior_iff

/--
info: ObeliskV6.Bridges.SpinFactor.interior_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  Obelisk.InInterior p ↔ 0 ≤ p.h ∧ ObeliskV6.Bridges.SpinFactor.PosDef (ObeliskV6.Bridges.SpinFactor.remainder c x p.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.interior_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.interface_iff

/--
info: ObeliskV6.Bridges.SpinFactor.interface_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  Obelisk.OnLateralInterface p ↔
    0 ≤ p.h ∧
      p.h ≤ 1 ∧
        ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x p.h) = 0 ∧
          ¬ObeliskV6.Bridges.SpinFactor.IsZero (ObeliskV6.Bridges.SpinFactor.remainder c x p.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.interface_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.exterior_iff

/--
info: ObeliskV6.Bridges.SpinFactor.exterior_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  Obelisk.IsExteriorSite p ↔
    0 ≤ p.h ∧ p.h < 1 ∧ ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x p.h) ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.exterior_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.strict_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.strict_exterior_iff

/--
info: ObeliskV6.Bridges.SpinFactor.strict_exterior_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) (h1 : p.h ≤ 1) :
  1 - p.h < p.r ↔ ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x p.h) < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.strict_exterior_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.psd_iff_hmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.psd_iff_hmax

/--
info: ObeliskV6.Bridges.SpinFactor.psd_iff_hmax {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) (h : α) :
  ObeliskV6.Bridges.SpinFactor.PSD (ObeliskV6.Bridges.SpinFactor.remainder c x h) ↔ h ≤ 1 - p.r
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.psd_iff_hmax

/--
info: 'ObeliskV6.Bridges.SpinFactor.inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.inCone_iff

/--
info: ObeliskV6.Bridges.SpinFactor.inCone_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  Obelisk.InCone p ↔
    0 ≤ p.h ∧ p.h ≤ 1 ∧ ObeliskV6.Bridges.SpinFactor.PSD (ObeliskV6.Bridges.SpinFactor.remainder c x p.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.inCone_iff

/--
info: 'ObeliskV6.Bridges.SpinFactor.isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.isCell_iff

/--
info: ObeliskV6.Bridges.SpinFactor.isCell_iff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} {Θ : Type} (p : Obelisk.Pt α Θ) (c : α) (hc : 0 < c)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (hv : ObeliskV6.Bridges.SpinFactor.Reads p x) :
  Obelisk.IsCell p ↔
    0 ≤ p.h ∧
      p.h < 1 ∧
        ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.remainder c x p.h) ≤ 0 ∧
          ObeliskV6.Bridges.SpinFactor.PSD (ObeliskV6.Bridges.SpinFactor.rho c x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.isCell_iff

/--
info: def ObeliskV6.Bridges.SpinFactor.refl : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} →
      ObeliskV6.Bridges.SpinFactor.Vec α n →
        ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
    (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  { t := a.t,
    v := fun (i : Fin n) =>
      1 * a.v i + -(2 * ObeliskV6.Bridges.SpinFactor.dot n u a.v / ObeliskV6.Bridges.SpinFactor.dot n u u) * u i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.refl

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_refl

/--
info: ObeliskV6.Bridges.SpinFactor.dot_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (v : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  (ObeliskV6.Bridges.SpinFactor.dot n
      (fun (i : Fin n) =>
        1 * v i + -(2 * ObeliskV6.Bridges.SpinFactor.dot n u v / ObeliskV6.Bridges.SpinFactor.dot n u u) * u i)
      fun (i : Fin n) =>
      1 * v i + -(2 * ObeliskV6.Bridges.SpinFactor.dot n u v / ObeliskV6.Bridges.SpinFactor.dot n u u) * u i) =
    ObeliskV6.Bridges.SpinFactor.dot n v v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_refl

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_refl

/--
info: ObeliskV6.Bridges.SpinFactor.norm_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.refl u a) = ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_refl

/--
info: 'ObeliskV6.Bridges.SpinFactor.psd_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.psd_refl

/--
info: ObeliskV6.Bridges.SpinFactor.psd_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.PSD (ObeliskV6.Bridges.SpinFactor.refl u a) ↔ ObeliskV6.Bridges.SpinFactor.PSD a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.psd_refl

/--
info: 'ObeliskV6.Bridges.SpinFactor.posDef_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.posDef_refl

/--
info: ObeliskV6.Bridges.SpinFactor.posDef_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.PosDef (ObeliskV6.Bridges.SpinFactor.refl u a) ↔ ObeliskV6.Bridges.SpinFactor.PosDef a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.posDef_refl

/--
info: 'ObeliskV6.Bridges.SpinFactor.refl_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.refl_refl

/--
info: ObeliskV6.Bridges.SpinFactor.refl_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.refl u (ObeliskV6.Bridges.SpinFactor.refl u a) = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.refl_refl

/--
info: def ObeliskV6.Bridges.SpinFactor.boost : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} → α → α → Fin n → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (C S : α) (i : Fin n) (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  { t := C * a.t + S * a.v i,
    v := fun (j : Fin n) => a.v j + (S * a.t + (C - 1) * a.v i) * ObeliskV6.Bridges.SpinFactor.basis i j }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.boost

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_boost

/--
info: ObeliskV6.Bridges.SpinFactor.dot_boost {α : Type} [Lean.Grind.Field α] {n : Nat} (C S : α) (i : Fin n) (t : α)
  (v : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  (ObeliskV6.Bridges.SpinFactor.dot n
      (fun (j : Fin n) => v j + (S * t + (C - 1) * v i) * ObeliskV6.Bridges.SpinFactor.basis i j) fun (j : Fin n) =>
      v j + (S * t + (C - 1) * v i) * ObeliskV6.Bridges.SpinFactor.basis i j) =
    ObeliskV6.Bridges.SpinFactor.dot n v v + ((S * t + C * v i) * (S * t + C * v i) - v i * v i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_boost

/--
info: 'ObeliskV6.Bridges.SpinFactor.norm_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.norm_boost

/--
info: ObeliskV6.Bridges.SpinFactor.norm_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1) (i : Fin n)
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.boost C S i a) = ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.norm_boost

/--
info: 'ObeliskV6.Bridges.SpinFactor.coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.coord_le

/--
info: ObeliskV6.Bridges.SpinFactor.coord_le {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (n : Nat) (v : ObeliskV6.Bridges.SpinFactor.Vec α n) (i : Fin n) :
  v i * v i ≤ ObeliskV6.Bridges.SpinFactor.dot n v v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.coord_le

/--
info: 'ObeliskV6.Bridges.SpinFactor.boost_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.boost_time

/--
info: ObeliskV6.Bridges.SpinFactor.boost_time {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1)
  (i : Fin n) (a : ObeliskV6.Bridges.SpinFactor.SF α n) (ha : ObeliskV6.Bridges.SpinFactor.PSD a) :
  0 ≤ C * a.t + S * a.v i
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.boost_time

/--
info: 'ObeliskV6.Bridges.SpinFactor.psd_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.psd_boost

/--
info: ObeliskV6.Bridges.SpinFactor.psd_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1)
  (i : Fin n) (a : ObeliskV6.Bridges.SpinFactor.SF α n) (ha : ObeliskV6.Bridges.SpinFactor.PSD a) :
  ObeliskV6.Bridges.SpinFactor.PSD (ObeliskV6.Bridges.SpinFactor.boost C S i a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.psd_boost

/--
info: 'ObeliskV6.Bridges.SpinFactor.posDef_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.posDef_boost

/--
info: ObeliskV6.Bridges.SpinFactor.posDef_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1)
  (i : Fin n) (a : ObeliskV6.Bridges.SpinFactor.SF α n) (ha : ObeliskV6.Bridges.SpinFactor.PosDef a) :
  ObeliskV6.Bridges.SpinFactor.PosDef (ObeliskV6.Bridges.SpinFactor.boost C S i a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.posDef_boost

/--
info: 'ObeliskV6.Bridges.SpinFactor.boost_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.boost_inv

/--
info: ObeliskV6.Bridges.SpinFactor.boost_inv {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1) (i : Fin n)
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.boost C (-S) i (ObeliskV6.Bridges.SpinFactor.boost C S i a) = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.boost_inv

/--
info: def ObeliskV6.Bridges.SpinFactor.ray : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.Vec α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n) => { t := 1, v := u }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.ray

/--
info: 'ObeliskV6.Bridges.SpinFactor.ray_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.ray_null

/--
info: ObeliskV6.Bridges.SpinFactor.ray_null {α : Type} [Lean.Grind.Field α] {n : Nat}
  (u : ObeliskV6.Bridges.SpinFactor.Vec α n) (hu : ObeliskV6.Bridges.SpinFactor.dot n u u = 1) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.ray u) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.ray_null

/--
info: def ObeliskV6.Bridges.SpinFactor.center : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.Vec α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (D : ObeliskV6.Bridges.SpinFactor.SF α n) (i : Fin n) =>
  -(D.t / ObeliskV6.Bridges.SpinFactor.dot n D.v D.v) * D.v i
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.center

/--
info: 'ObeliskV6.Bridges.SpinFactor.center_in_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.center_in_plane

/--
info: ObeliskV6.Bridges.SpinFactor.center_in_plane {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (D : ObeliskV6.Bridges.SpinFactor.SF α n)
  (hq : ObeliskV6.Bridges.SpinFactor.dot n D.v D.v ≠ 0) :
  ObeliskV6.Bridges.SpinFactor.dot n D.v (ObeliskV6.Bridges.SpinFactor.center D) = -D.t
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.center_in_plane

/--
info: 'ObeliskV6.Bridges.SpinFactor.isotropic_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.isotropic_sphere

/--
info: ObeliskV6.Bridges.SpinFactor.isotropic_sphere {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (D : ObeliskV6.Bridges.SpinFactor.SF α n)
  (hq : ObeliskV6.Bridges.SpinFactor.dot n D.v D.v ≠ 0) (u : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n u u = 1 ∧
      ObeliskV6.Bridges.SpinFactor.pair D (ObeliskV6.Bridges.SpinFactor.ray u) = 0 ↔
    ObeliskV6.Bridges.SpinFactor.dot n D.v u = -D.t ∧
      (ObeliskV6.Bridges.SpinFactor.dot n (fun (i : Fin n) => 1 * u i + -1 * ObeliskV6.Bridges.SpinFactor.center D i)
          fun (i : Fin n) => 1 * u i + -1 * ObeliskV6.Bridges.SpinFactor.center D i) =
        -ObeliskV6.Bridges.SpinFactor.norm D / ObeliskV6.Bridges.SpinFactor.dot n D.v D.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.isotropic_sphere

/--
info: 'ObeliskV6.Bridges.SpinFactor.isotropic_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.isotropic_interior

/--
info: ObeliskV6.Bridges.SpinFactor.isotropic_interior {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (D : ObeliskV6.Bridges.SpinFactor.SF α n)
  (hN : 0 < ObeliskV6.Bridges.SpinFactor.norm D) (u : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ¬(ObeliskV6.Bridges.SpinFactor.dot n u u = 1 ∧
      ObeliskV6.Bridges.SpinFactor.pair D (ObeliskV6.Bridges.SpinFactor.ray u) = 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.isotropic_interior

/--
info: 'ObeliskV6.Bridges.SpinFactor.isotropic_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.isotropic_boundary

/--
info: ObeliskV6.Bridges.SpinFactor.isotropic_boundary {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (D : ObeliskV6.Bridges.SpinFactor.SF α n)
  (hq : ObeliskV6.Bridges.SpinFactor.dot n D.v D.v ≠ 0) (hN : ObeliskV6.Bridges.SpinFactor.norm D = 0)
  (u : ObeliskV6.Bridges.SpinFactor.Vec α n) :
  ObeliskV6.Bridges.SpinFactor.dot n u u = 1 ∧
      ObeliskV6.Bridges.SpinFactor.pair D (ObeliskV6.Bridges.SpinFactor.ray u) = 0 ↔
    ∀ (i : Fin n), u i = ObeliskV6.Bridges.SpinFactor.center D i
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.isotropic_boundary

/--
info: def ObeliskV6.Bridges.SpinFactor.actF : {α : Type} →
  [Lean.Grind.Field α] →
    (n : Nat) →
      ObeliskV6.Bridges.SpinFactor.Vec α n → Obelisk.CliffordCube.State α n → Obelisk.CliffordCube.State α n :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 : ObeliskV6.Bridges.SpinFactor.Vec α x)
    (x_2 : Obelisk.CliffordCube.State α x) (x_3 : Obelisk.CliffordCube.Word x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    ObeliskV6.Bridges.SpinFactor.Vec α x → Obelisk.CliffordCube.State α x → Obelisk.CliffordCube.Word x → α) x
    ObeliskV6.Bridges.SpinFactor.actF._f x_1 x_2 x_3
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.actF

/--
info: 'ObeliskV6.Bridges.SpinFactor.action_eq_actF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.action_eq_actF

/--
info: ObeliskV6.Bridges.SpinFactor.action_eq_actF {α : Type} [Lean.Grind.Field α] (v : List α) :
  Obelisk.CliffordCube.action v = ObeliskV6.Bridges.SpinFactor.actF v.length fun (i : Fin v.length) => v.get i
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.action_eq_actF

/--
info: 'ObeliskV6.Bridges.SpinFactor.actF_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.actF_linear

/--
info: ObeliskV6.Bridges.SpinFactor.actF_linear {α : Type} [Lean.Grind.Field α] (n : Nat)
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (a b : α) (f g : Obelisk.CliffordCube.State α n) :
  ObeliskV6.Bridges.SpinFactor.actF n x (Obelisk.CliffordCube.combine a f b g) =
    Obelisk.CliffordCube.combine a (ObeliskV6.Bridges.SpinFactor.actF n x f) b (ObeliskV6.Bridges.SpinFactor.actF n x g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.actF_linear

/--
info: 'ObeliskV6.Bridges.SpinFactor.actF_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.actF_anticomm

/--
info: ObeliskV6.Bridges.SpinFactor.actF_anticomm {α : Type} [Lean.Grind.Field α] (n : Nat)
  (x y : ObeliskV6.Bridges.SpinFactor.Vec α n) (f : Obelisk.CliffordCube.State α n) (w : Obelisk.CliffordCube.Word n) :
  ObeliskV6.Bridges.SpinFactor.actF n x (ObeliskV6.Bridges.SpinFactor.actF n y f) w +
      ObeliskV6.Bridges.SpinFactor.actF n y (ObeliskV6.Bridges.SpinFactor.actF n x f) w =
    2 * ObeliskV6.Bridges.SpinFactor.dot n x y * f w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.actF_anticomm

/--
info: 'ObeliskV6.Bridges.SpinFactor.actF_vlin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.actF_vlin

/--
info: ObeliskV6.Bridges.SpinFactor.actF_vlin {α : Type} [Lean.Grind.Field α] (n : Nat) (a b : α)
  (x y : ObeliskV6.Bridges.SpinFactor.Vec α n) (f : Obelisk.CliffordCube.State α n) (w : Obelisk.CliffordCube.Word n) :
  ObeliskV6.Bridges.SpinFactor.actF n (fun (i : Fin n) => a * x i + b * y i) f w =
    a * ObeliskV6.Bridges.SpinFactor.actF n x f w + b * ObeliskV6.Bridges.SpinFactor.actF n y f w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.actF_vlin

/--
info: def ObeliskV6.Bridges.SpinFactor.realise : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → Obelisk.CliffordCube.State α n → Obelisk.CliffordCube.State α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a : ObeliskV6.Bridges.SpinFactor.SF α n)
    (f : Obelisk.CliffordCube.State α n) (w : Obelisk.CliffordCube.Word n) =>
  a.t * f w + ObeliskV6.Bridges.SpinFactor.actF n a.v f w
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.realise

/--
info: 'ObeliskV6.Bridges.SpinFactor.realise_jordan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.realise_jordan

/--
info: ObeliskV6.Bridges.SpinFactor.realise_jordan {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (f : Obelisk.CliffordCube.State α n) (w : Obelisk.CliffordCube.Word n) :
  ObeliskV6.Bridges.SpinFactor.realise a (ObeliskV6.Bridges.SpinFactor.realise b f) w +
      ObeliskV6.Bridges.SpinFactor.realise b (ObeliskV6.Bridges.SpinFactor.realise a f) w =
    2 * ObeliskV6.Bridges.SpinFactor.realise (ObeliskV6.Bridges.SpinFactor.jmul a b) f w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.realise_jordan

/--
info: def ObeliskV6.Bridges.SpinFactor.vec2 : Rat → Rat → ObeliskV6.Bridges.SpinFactor.Vec Rat 2 :=
fun (x z : Rat) (i : Fin 2) => if i = 0 then x else z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.vec2

/--
info: def ObeliskV6.Bridges.SpinFactor.vec3 : Rat → Rat → Rat → ObeliskV6.Bridges.SpinFactor.Vec Rat 3 :=
fun (x y z : Rat) (i : Fin 3) => if i = 0 then x else if i = 1 then y else z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.vec3

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_two

/--
info: ObeliskV6.Bridges.SpinFactor.dot_two (u v : ObeliskV6.Bridges.SpinFactor.Vec Rat 2) :
  ObeliskV6.Bridges.SpinFactor.dot 2 u v = u 0 * v 0 + u 1 * v 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_two

/--
info: 'ObeliskV6.Bridges.SpinFactor.dot_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.dot_three

/--
info: ObeliskV6.Bridges.SpinFactor.dot_three (u v : ObeliskV6.Bridges.SpinFactor.Vec Rat 3) :
  ObeliskV6.Bridges.SpinFactor.dot 3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.dot_three

/--
info: def ObeliskV6.Bridges.SpinFactor.toForm : ObeliskV6.Bridges.SpinFactor.SF Rat 2 → ObeliskV6.Forms.BinaryForm.Form :=
fun (a : ObeliskV6.Bridges.SpinFactor.SF Rat 2) => { t := a.t, x := a.v 0, z := a.v 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.toForm

/--
info: 'ObeliskV6.Bridges.SpinFactor.form_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.form_two

/--
info: ObeliskV6.Bridges.SpinFactor.form_two (x z h : Rat) :
  ObeliskV6.Bridges.SpinFactor.toForm
        (ObeliskV6.Bridges.SpinFactor.remainder (1 / 2) (ObeliskV6.Bridges.SpinFactor.vec2 x z) h) =
      ObeliskV6.Forms.BinaryForm.remainder x z h ∧
    ∀ (a : ObeliskV6.Bridges.SpinFactor.SF Rat 2),
      ObeliskV6.Bridges.SpinFactor.norm a = (ObeliskV6.Bridges.SpinFactor.toForm a).det ∧
        (ObeliskV6.Bridges.SpinFactor.PSD a ↔ (ObeliskV6.Bridges.SpinFactor.toForm a).PSD) ∧
          (ObeliskV6.Bridges.SpinFactor.PosDef a ↔ (ObeliskV6.Bridges.SpinFactor.toForm a).PosDef)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.form_two

/--
info: def ObeliskV6.Bridges.SpinFactor.toHerm : ObeliskV6.Bridges.SpinFactor.SF Rat 3 → ObeliskV6.Forms.Hermitian.MC :=
fun (a : ObeliskV6.Bridges.SpinFactor.SF Rat 3) => ObeliskV6.Forms.Hermitian.herm a.t (a.v 0) (a.v 1) (a.v 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.toHerm

/--
info: 'ObeliskV6.Bridges.SpinFactor.herm_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.herm_three

/--
info: ObeliskV6.Bridges.SpinFactor.herm_three (x y z h : Rat) :
  ObeliskV6.Bridges.SpinFactor.toHerm
        (ObeliskV6.Bridges.SpinFactor.remainder (1 / 2) (ObeliskV6.Bridges.SpinFactor.vec3 x y z) h) =
      ObeliskV6.Bridges.HermitianBoundary.remainderH x y z h ∧
    ∀ (a : ObeliskV6.Bridges.SpinFactor.SF Rat 3),
      ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.SpinFactor.toHerm a) =
          ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Bridges.SpinFactor.norm a) ∧
        (ObeliskV6.Bridges.SpinFactor.PSD a ↔ ObeliskV6.Forms.Hermitian.PSD a.t (a.v 0) (a.v 1) (a.v 2))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.herm_three

/--
info: def ObeliskV6.Bridges.SpinFactor.bloch : Rat → Rat → Rat → Rat → ObeliskV6.Bridges.SpinFactor.SF Rat 3 :=
fun (p q r s : Rat) =>
  { t := p * p + q * q + r * r + s * s,
    v := ObeliskV6.Bridges.SpinFactor.vec3 (2 * (p * r + q * s)) (2 * (p * s - q * r)) (p * p + q * q - r * r - s * s) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinFactor.bloch

/--
info: 'ObeliskV6.Bridges.SpinFactor.bloch_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.bloch_null

/--
info: ObeliskV6.Bridges.SpinFactor.bloch_null (p q r s : Rat) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.SpinFactor.bloch p q r s) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.bloch_null

/--
info: 'ObeliskV6.Bridges.SpinFactor.hval_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.hval_eq_pair

/--
info: ObeliskV6.Bridges.SpinFactor.hval_eq_pair (t x y z p q r s : Rat) :
  ObeliskV6.Forms.Hermitian.hval t x y z p q r s =
    ObeliskV6.Bridges.SpinFactor.pair { t := t, v := ObeliskV6.Bridges.SpinFactor.vec3 x y z }
      (ObeliskV6.Bridges.SpinFactor.bloch p q r s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.hval_eq_pair

/--
info: 'ObeliskV6.Bridges.SpinFactor.Z_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinFactor.Z_sphere

/--
info: ObeliskV6.Bridges.SpinFactor.Z_sphere (u : ObeliskV6.Bridges.SpinFactor.Vec Rat 3) (a b : Rat) :
  (ObeliskV6.Bridges.SpinFactor.dot 3 u u = 1 ∧
        ObeliskV6.Bridges.SpinFactor.pair { t := 0, v := ObeliskV6.Bridges.SpinFactor.vec3 0 0 1 }
            (ObeliskV6.Bridges.SpinFactor.ray u) =
          0 ↔
      u 2 = 0 ∧ u 0 * u 0 + u 1 * u 1 = 1) ∧
    (ObeliskV6.Bridges.SpinFactor.pair { t := 0, v := ObeliskV6.Bridges.SpinFactor.vec3 0 0 1 }
          (ObeliskV6.Bridges.SpinFactor.bloch 1 0 a b) =
        0 ↔
      a * a + b * b = 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinFactor.Z_sphere
