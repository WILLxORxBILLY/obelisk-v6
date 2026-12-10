import Obelisk.Readings.ConeReductions

/-! # Guard entries for `Obelisk.Readings.ConeReductions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ConeReductions — `Obelisk/Readings/ConeReductions.lean` -/

/--
info: def Obelisk.Readings.ConeReductions.sumToG : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x Obelisk.Readings.ConeReductions.sumToG._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sumToG

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_succ

/--
info: Obelisk.Readings.ConeReductions.sumToG_succ {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α) :
  Obelisk.Readings.ConeReductions.sumToG (n + 1) f = Obelisk.Readings.ConeReductions.sumToG n f + f n
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_succ

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_congr

/--
info: Obelisk.Readings.ConeReductions.sumToG_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → α)
  (h : ∀ (i : Nat), i < n → f i = g i) :
  Obelisk.Readings.ConeReductions.sumToG n f = Obelisk.Readings.ConeReductions.sumToG n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_congr

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_zero

/--
info: Obelisk.Readings.ConeReductions.sumToG_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α)
  (h : ∀ (i : Nat), i < n → f i = 0) : Obelisk.Readings.ConeReductions.sumToG n f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_zero

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_add

/--
info: Obelisk.Readings.ConeReductions.sumToG_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => f i + g i) =
    Obelisk.Readings.ConeReductions.sumToG n f + Obelisk.Readings.ConeReductions.sumToG n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_add

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_sub

/--
info: Obelisk.Readings.ConeReductions.sumToG_sub {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => f i - g i) =
    Obelisk.Readings.ConeReductions.sumToG n f - Obelisk.Readings.ConeReductions.sumToG n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_sub

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_neg

/--
info: Obelisk.Readings.ConeReductions.sumToG_neg {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => -f i) = -Obelisk.Readings.ConeReductions.sumToG n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_neg

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_mul_left

/--
info: Obelisk.Readings.ConeReductions.sumToG_mul_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (c : α) (f : Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => c * f i) = c * Obelisk.Readings.ConeReductions.sumToG n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_mul_left

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_mul_right

/--
info: Obelisk.Readings.ConeReductions.sumToG_mul_right {α : Type} [Lean.Grind.CommRing α] (n : Nat) (c : α) (f : Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => f i * c) = Obelisk.Readings.ConeReductions.sumToG n f * c
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_mul_right

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_single

/--
info: Obelisk.Readings.ConeReductions.sumToG_single {α : Type} [Lean.Grind.CommRing α] (n k : Nat) (f : Nat → α) (hk : k < n)
  (hz : ∀ (j : Nat), j < n → j ≠ k → f j = 0) : Obelisk.Readings.ConeReductions.sumToG n f = f k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_single

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_comm

/--
info: Obelisk.Readings.ConeReductions.sumToG_comm {α : Type} [Lean.Grind.CommRing α] (n m : Nat) (f : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) =>
      Obelisk.Readings.ConeReductions.sumToG m fun (j : Nat) => f i j) =
    Obelisk.Readings.ConeReductions.sumToG m fun (j : Nat) =>
      Obelisk.Readings.ConeReductions.sumToG n fun (i : Nat) => f i j
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_comm

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_shift

/--
info: Obelisk.Readings.ConeReductions.sumToG_shift {α : Type} [Lean.Grind.CommRing α] (m : Nat) (f : Nat → α) :
  Obelisk.Readings.ConeReductions.sumToG (m + 1) f =
    f 0 + Obelisk.Readings.ConeReductions.sumToG m fun (i : Nat) => f (i + 1)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_shift

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_split_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_split_last

/--
info: Obelisk.Readings.ConeReductions.sumToG_split_last {α : Type} [Lean.Grind.CommRing α] (n : Nat) (hn : 1 ≤ n)
  (f : Nat → α) :
  Obelisk.Readings.ConeReductions.sumToG n f = Obelisk.Readings.ConeReductions.sumToG (n - 1) f + f (n - 1)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_split_last

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_eq_sumTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_eq_sumTo

/--
info: Obelisk.Readings.ConeReductions.sumToG_eq_sumTo (n : Nat) (f : Nat → Rat) :
  Obelisk.Readings.ConeReductions.sumToG n f = Obelisk.sumTo n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_eq_sumTo

/--
info: def Obelisk.Readings.ConeReductions.PO : {α : Type} → [Lean.Grind.CommRing α] → α → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n k j : Nat) =>
  if k < n ∧ j < n then if k + 1 = n then if j + 1 = n then 1 else half else if k = j then half else 0 else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.PO

/--
info: def Obelisk.Readings.ConeReductions.POInv : {α : Type} → [Lean.Grind.CommRing α] → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n j k : Nat) =>
  if j < n ∧ k < n then if j + 1 = n then if k + 1 = n then 1 else -1 else if j = k then 2 else 0 else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.POInv

/--
info: def Obelisk.Readings.ConeReductions.POApply : {α : Type} → [Lean.Grind.CommRing α] → α → Nat → (Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (v : Nat → α) (k : Nat) =>
  if k < n then
    Obelisk.Readings.ConeReductions.sumToG n fun (j : Nat) => Obelisk.Readings.ConeReductions.PO half n k j * v j
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.POApply

/--
info: def Obelisk.Readings.ConeReductions.POInvApply : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (y : Nat → α) (j : Nat) =>
  if j < n then
    Obelisk.Readings.ConeReductions.sumToG n fun (k : Nat) => Obelisk.Readings.ConeReductions.POInv n j k * y k
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.POInvApply

/--
info: 'Obelisk.Readings.ConeReductions.PO_eq_half_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.PO_eq_half_indicator

/--
info: Obelisk.Readings.ConeReductions.PO_eq_half_indicator {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n k j : Nat) (hk : k < n) (hj : j < n) :
  Obelisk.Readings.ConeReductions.PO half n k j = half * ((if k + 1 = n then 1 else 0) + if k = j then 1 else 0)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.PO_eq_half_indicator

/--
info: 'Obelisk.Readings.ConeReductions.POApply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POApply_eq

/--
info: Obelisk.Readings.ConeReductions.POApply_eq {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (hn : 1 ≤ n)
  (v : Nat → α) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ConeReductions.POApply half n v k =
    if k + 1 = n then (Obelisk.Readings.ConeReductions.sumToG (n - 1) fun (j : Nat) => half * v j) + v (n - 1)
    else half * v k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POApply_eq

/--
info: 'Obelisk.Readings.ConeReductions.POInvApply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POInvApply_eq

/--
info: Obelisk.Readings.ConeReductions.POInvApply_eq {α : Type} [Lean.Grind.CommRing α] (n : Nat) (hn : 1 ≤ n) (y : Nat → α)
  (j : Nat) (hj : j < n) :
  Obelisk.Readings.ConeReductions.POInvApply n y j =
    if j + 1 = n then y (n - 1) - Obelisk.Readings.ConeReductions.sumToG (n - 1) y else 2 * y j
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POInvApply_eq

/--
info: 'Obelisk.Readings.ConeReductions.PO_mul_POInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.PO_mul_POInv

/--
info: Obelisk.Readings.ConeReductions.PO_mul_POInv {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (k l : Nat) (hk : k < n) (hl : l < n) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (j : Nat) =>
      Obelisk.Readings.ConeReductions.PO half n k j * Obelisk.Readings.ConeReductions.POInv n j l) =
    if k = l then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.PO_mul_POInv

/--
info: 'Obelisk.Readings.ConeReductions.POInv_mul_PO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POInv_mul_PO

/--
info: Obelisk.Readings.ConeReductions.POInv_mul_PO {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (j l : Nat) (hj : j < n) (hl : l < n) :
  (Obelisk.Readings.ConeReductions.sumToG n fun (k : Nat) =>
      Obelisk.Readings.ConeReductions.POInv n j k * Obelisk.Readings.ConeReductions.PO half n k l) =
    if j = l then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POInv_mul_PO

/--
info: 'Obelisk.Readings.ConeReductions.POApply_POInvApply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POApply_POInvApply

/--
info: Obelisk.Readings.ConeReductions.POApply_POInvApply {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (y : Nat → α) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ConeReductions.POApply half n (Obelisk.Readings.ConeReductions.POInvApply n y) k = y k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POApply_POInvApply

/--
info: 'Obelisk.Readings.ConeReductions.POInvApply_POApply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POInvApply_POApply

/--
info: Obelisk.Readings.ConeReductions.POInvApply_POApply {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (v : Nat → α) (j : Nat) (hj : j < n) :
  Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.POApply half n v) j = v j
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POInvApply_POApply

/--
info: 'Obelisk.Readings.ConeReductions.POApply_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POApply_eq_zero_iff

/--
info: Obelisk.Readings.ConeReductions.POApply_eq_zero_iff {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (v : Nat → α) :
  (∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.POApply half n v k = 0) ↔ ∀ (j : Nat), j < n → v j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POApply_eq_zero_iff

/--
info: def Obelisk.Readings.ConeReductions.inTri : Nat → Nat → Nat → Prop :=
fun (n p q : Nat) => q ≤ p ∧ p < n
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.inTri

/--
info: def Obelisk.Readings.ConeReductions.inIntTri : Nat → Nat → Nat → Prop :=
fun (n p q : Nat) => q ≤ p ∧ p + 1 < n
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.inIntTri

/--
info: def Obelisk.Readings.ConeReductions.inOuterTri : Nat → Nat → Nat → Prop :=
fun (n p q : Nat) => q ≤ p ∧ p + 1 = n
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.inOuterTri

/--
info: def Obelisk.Readings.ConeReductions.sumTri : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → Nat → α) =>
  Obelisk.Readings.ConeReductions.sumToG n fun (p : Nat) =>
    Obelisk.Readings.ConeReductions.sumToG (p + 1) fun (q : Nat) => f p q
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sumTri

/--
info: def Obelisk.Readings.ConeReductions.sumIntTri : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → Nat → α) =>
  Obelisk.Readings.ConeReductions.sumToG (n - 1) fun (p : Nat) =>
    Obelisk.Readings.ConeReductions.sumToG (p + 1) fun (q : Nat) => f p q
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sumIntTri

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_congr

/--
info: Obelisk.Readings.ConeReductions.sumTri_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → Nat → α)
  (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → f p q = g p q) :
  Obelisk.Readings.ConeReductions.sumTri n f = Obelisk.Readings.ConeReductions.sumTri n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_congr

/--
info: 'Obelisk.Readings.ConeReductions.sumIntTri_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumIntTri_congr

/--
info: Obelisk.Readings.ConeReductions.sumIntTri_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → Nat → α)
  (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inIntTri n p q → f p q = g p q) :
  Obelisk.Readings.ConeReductions.sumIntTri n f = Obelisk.Readings.ConeReductions.sumIntTri n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumIntTri_congr

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_zero

/--
info: Obelisk.Readings.ConeReductions.sumTri_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → Nat → α)
  (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → f p q = 0) :
  Obelisk.Readings.ConeReductions.sumTri n f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_zero

/--
info: 'Obelisk.Readings.ConeReductions.sumIntTri_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumIntTri_zero

/--
info: Obelisk.Readings.ConeReductions.sumIntTri_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → Nat → α)
  (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inIntTri n p q → f p q = 0) :
  Obelisk.Readings.ConeReductions.sumIntTri n f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumIntTri_zero

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_add

/--
info: Obelisk.Readings.ConeReductions.sumTri_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) => f p q + g p q) =
    Obelisk.Readings.ConeReductions.sumTri n f + Obelisk.Readings.ConeReductions.sumTri n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_add

/--
info: 'Obelisk.Readings.ConeReductions.sumIntTri_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumIntTri_add

/--
info: Obelisk.Readings.ConeReductions.sumIntTri_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumIntTri n fun (p q : Nat) => f p q + g p q) =
    Obelisk.Readings.ConeReductions.sumIntTri n f + Obelisk.Readings.ConeReductions.sumIntTri n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumIntTri_add

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_sub

/--
info: Obelisk.Readings.ConeReductions.sumTri_sub {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f g : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) => f p q - g p q) =
    Obelisk.Readings.ConeReductions.sumTri n f - Obelisk.Readings.ConeReductions.sumTri n g
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_sub

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_mul_left

/--
info: Obelisk.Readings.ConeReductions.sumTri_mul_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (c : α)
  (f : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) => c * f p q) =
    c * Obelisk.Readings.ConeReductions.sumTri n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_mul_left

/--
info: 'Obelisk.Readings.ConeReductions.sumIntTri_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumIntTri_mul_left

/--
info: Obelisk.Readings.ConeReductions.sumIntTri_mul_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (c : α)
  (f : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumIntTri n fun (p q : Nat) => c * f p q) =
    c * Obelisk.Readings.ConeReductions.sumIntTri n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumIntTri_mul_left

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_split_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_split_outer

/--
info: Obelisk.Readings.ConeReductions.sumTri_split_outer {α : Type} [Lean.Grind.CommRing α] (n : Nat) (hn : 1 ≤ n)
  (f : Nat → Nat → α) :
  Obelisk.Readings.ConeReductions.sumTri n f =
    Obelisk.Readings.ConeReductions.sumIntTri n f +
      Obelisk.Readings.ConeReductions.sumToG n fun (q : Nat) => f (n - 1) q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_split_outer

/--
info: def Obelisk.Readings.ConeReductions.triP : {α : Type} → [Lean.Grind.CommRing α] → α → Nat → (Nat → Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) =>
  if k < n then
    half *
      Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        ((if p = k then 1 else 0) + if q = k then 1 else 0) * u p q
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.triP

/--
info: def Obelisk.Readings.ConeReductions.triPI : {α : Type} →
  [Lean.Grind.CommRing α] → α → Nat → (Nat → Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) =>
  if k < n then
    half *
      Obelisk.Readings.ConeReductions.sumIntTri n fun (p q : Nat) =>
        ((if p = k then 1 else 0) + if q = k then 1 else 0) * u p q
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.triPI

/--
info: def Obelisk.Readings.ConeReductions.triPO : {α : Type} →
  [Lean.Grind.CommRing α] → α → Nat → (Nat → Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) =>
  Obelisk.Readings.ConeReductions.POApply half n (fun (j : Nat) => u (n - 1) j) k
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.triPO

/--
info: 'Obelisk.Readings.ConeReductions.triP_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_congr

/--
info: Obelisk.Readings.ConeReductions.triP_congr {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (u v : Nat → Nat → α)
  (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → u p q = v p q) (k : Nat) :
  Obelisk.Readings.ConeReductions.triP half n u k = Obelisk.Readings.ConeReductions.triP half n v k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_congr

/--
info: 'Obelisk.Readings.ConeReductions.triPI_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triPI_congr

/--
info: Obelisk.Readings.ConeReductions.triPI_congr {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
  (u v : Nat → Nat → α) (h : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inIntTri n p q → u p q = v p q) (k : Nat) :
  Obelisk.Readings.ConeReductions.triPI half n u k = Obelisk.Readings.ConeReductions.triPI half n v k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triPI_congr

/--
info: 'Obelisk.Readings.ConeReductions.triPI_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triPI_add

/--
info: Obelisk.Readings.ConeReductions.triPI_add {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (u v : Nat → Nat → α)
  (k : Nat) :
  Obelisk.Readings.ConeReductions.triPI half n (fun (p q : Nat) => u p q + v p q) k =
    Obelisk.Readings.ConeReductions.triPI half n u k + Obelisk.Readings.ConeReductions.triPI half n v k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triPI_add

/--
info: 'Obelisk.Readings.ConeReductions.triPI_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triPI_scale

/--
info: Obelisk.Readings.ConeReductions.triPI_scale {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (c : α)
  (u : Nat → Nat → α) (k : Nat) :
  Obelisk.Readings.ConeReductions.triPI half n (fun (p q : Nat) => c * u p q) k =
    c * Obelisk.Readings.ConeReductions.triPI half n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triPI_scale

/--
info: 'Obelisk.Readings.ConeReductions.triP_eq_triPI_add_triPO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_eq_triPI_add_triPO

/--
info: Obelisk.Readings.ConeReductions.triP_eq_triPI_add_triPO {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → α) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ConeReductions.triP half n u k =
    Obelisk.Readings.ConeReductions.triPI half n u k + Obelisk.Readings.ConeReductions.triPO half n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_eq_triPI_add_triPO

/--
info: 'Obelisk.Readings.ConeReductions.triPI_last_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triPI_last_zero

/--
info: Obelisk.Readings.ConeReductions.triPI_last_zero {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (hn : 1 ≤ n)
  (u : Nat → Nat → α) : Obelisk.Readings.ConeReductions.triPI half n u (n - 1) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triPI_last_zero

/--
info: 'Obelisk.Readings.ConeReductions.sumToG_triPI_eq_sumIntTri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumToG_triPI_eq_sumIntTri

/--
info: Obelisk.Readings.ConeReductions.sumToG_triPI_eq_sumIntTri {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.sumToG (n - 1) fun (k : Nat) => Obelisk.Readings.ConeReductions.triPI half n u k) =
    Obelisk.Readings.ConeReductions.sumIntTri n u
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumToG_triPI_eq_sumIntTri

/--
info: 'Obelisk.Readings.ConeReductions.POInvApply_triPI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.POInvApply_triPI_eq

/--
info: Obelisk.Readings.ConeReductions.POInvApply_triPI_eq {α : Type} [Lean.Grind.CommRing α] (half : α) (hhalf : 2 * half = 1)
  (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → α) (j : Nat) (hj : j < n) :
  Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.triPI half n u) j =
    if j + 1 = n then -Obelisk.Readings.ConeReductions.sumIntTri n u
    else 2 * Obelisk.Readings.ConeReductions.triPI half n u j
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.POInvApply_triPI_eq

/--
info: def Obelisk.Readings.ConeReductions.triOp : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → (Nat → Nat → Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (C : Nat → Nat → Nat → Nat → α) (v : Nat → Nat → α) (p q : Nat) =>
  Obelisk.Readings.ConeReductions.sumTri n fun (a b : Nat) => C p q a b * v a b
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.triOp

/--
info: def Obelisk.Readings.ConeReductions.schurOp : {α : Type} →
  [Lean.Grind.CommRing α] → α → Nat → (Nat → Nat → Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat) (C : Nat → Nat → Nat → Nat → α) (vI : Nat → Nat → α)
    (p q : Nat) =>
  (Obelisk.Readings.ConeReductions.sumIntTri n fun (a b : Nat) => C p q a b * vI a b) -
    Obelisk.Readings.ConeReductions.sumToG n fun (j : Nat) =>
      C p q (n - 1) j * Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.triPI half n vI) j
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.schurOp

/--
info: 'Obelisk.Readings.ConeReductions.triOp_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triOp_congr

/--
info: Obelisk.Readings.ConeReductions.triOp_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (C : Nat → Nat → Nat → Nat → α)
  (u v : Nat → Nat → α) (h : ∀ (a b : Nat), Obelisk.Readings.ConeReductions.inTri n a b → u a b = v a b) (p q : Nat) :
  Obelisk.Readings.ConeReductions.triOp n C u p q = Obelisk.Readings.ConeReductions.triOp n C v p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triOp_congr

/--
info: 'Obelisk.Readings.ConeReductions.triOp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triOp_add

/--
info: Obelisk.Readings.ConeReductions.triOp_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (C : Nat → Nat → Nat → Nat → α)
  (u v : Nat → Nat → α) (p q : Nat) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : Nat) => u a b + v a b) p q =
    Obelisk.Readings.ConeReductions.triOp n C u p q + Obelisk.Readings.ConeReductions.triOp n C v p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triOp_add

/--
info: 'Obelisk.Readings.ConeReductions.triOp_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triOp_scale

/--
info: Obelisk.Readings.ConeReductions.triOp_scale {α : Type} [Lean.Grind.CommRing α] (n : Nat) (C : Nat → Nat → Nat → Nat → α)
  (c : α) (u : Nat → Nat → α) (p q : Nat) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : Nat) => c * u a b) p q =
    c * Obelisk.Readings.ConeReductions.triOp n C u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triOp_scale

/--
info: 'Obelisk.Readings.ConeReductions.schurOp_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schurOp_congr

/--
info: Obelisk.Readings.ConeReductions.schurOp_congr {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
  (C : Nat → Nat → Nat → Nat → α) (u v : Nat → Nat → α)
  (h : ∀ (a b : Nat), Obelisk.Readings.ConeReductions.inIntTri n a b → u a b = v a b) (p q : Nat) :
  Obelisk.Readings.ConeReductions.schurOp half n C u p q = Obelisk.Readings.ConeReductions.schurOp half n C v p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schurOp_congr

/--
info: 'Obelisk.Readings.ConeReductions.schurOp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schurOp_add

/--
info: Obelisk.Readings.ConeReductions.schurOp_add {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
  (C : Nat → Nat → Nat → Nat → α) (u v : Nat → Nat → α) (p q : Nat) :
  Obelisk.Readings.ConeReductions.schurOp half n C (fun (a b : Nat) => u a b + v a b) p q =
    Obelisk.Readings.ConeReductions.schurOp half n C u p q + Obelisk.Readings.ConeReductions.schurOp half n C v p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schurOp_add

/--
info: 'Obelisk.Readings.ConeReductions.schurOp_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schurOp_scale

/--
info: Obelisk.Readings.ConeReductions.schurOp_scale {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
  (C : Nat → Nat → Nat → Nat → α) (c : α) (u : Nat → Nat → α) (p q : Nat) :
  Obelisk.Readings.ConeReductions.schurOp half n C (fun (a b : Nat) => c * u a b) p q =
    c * Obelisk.Readings.ConeReductions.schurOp half n C u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schurOp_scale

/--
info: 'Obelisk.Readings.ConeReductions.schur_eigen_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schur_eigen_reduction

/--
info: Obelisk.Readings.ConeReductions.schur_eigen_reduction {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n) (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.triOp n C v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP half n v k = 0) :
  (∀ (j : Nat),
      j < n →
        v (n - 1) j =
          -Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.triPI half n v) j) ∧
    (∀ (p q : Nat),
        Obelisk.Readings.ConeReductions.inIntTri n p q →
          Obelisk.Readings.ConeReductions.schurOp half n C v p q = lam * v p q) ∧
      ((∀ (uI : Nat → Nat → α),
          (∀ (p q : Nat),
              Obelisk.Readings.ConeReductions.inIntTri n p q →
                Obelisk.Readings.ConeReductions.schurOp half n C uI p q = lam * uI p q) →
            ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inIntTri n p q → uI p q = 0) →
        ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schur_eigen_reduction

/--
info: @[reducible] def Obelisk.Readings.ConeReductions.RingPoly : Type → Type :=
fun (α : Type) => List α
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.RingPoly

/--
info: def Obelisk.Readings.ConeReductions.polyCoeff : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Readings.ConeReductions.RingPoly α → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Readings.ConeReductions.RingPoly α) (k : Nat) =>
  List.brecOn (motive := fun (p : Obelisk.Readings.ConeReductions.RingPoly α) => Nat → α) p
    Obelisk.Readings.ConeReductions.polyCoeff._f k
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyCoeff

/--
info: def Obelisk.Readings.ConeReductions.polyAdd : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeReductions.RingPoly α →
      Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (x x_1 : Obelisk.Readings.ConeReductions.RingPoly α) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.ConeReductions.RingPoly α) =>
    Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α) x
    Obelisk.Readings.ConeReductions.polyAdd._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyAdd

/--
info: def Obelisk.Readings.ConeReductions.polyNeg : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Readings.ConeReductions.RingPoly α) =>
  List.map (fun (a : α) => -a) p
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyNeg

/--
info: def Obelisk.Readings.ConeReductions.polySub : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeReductions.RingPoly α →
      Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Readings.ConeReductions.RingPoly α) =>
  Obelisk.Readings.ConeReductions.polyAdd p (Obelisk.Readings.ConeReductions.polyNeg q)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polySub

/--
info: def Obelisk.Readings.ConeReductions.polyScale : {α : Type} →
  [Lean.Grind.CommRing α] →
    α → Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Readings.ConeReductions.RingPoly α) =>
  List.map (fun (a : α) => c * a) p
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyScale

/--
info: def Obelisk.Readings.ConeReductions.polyMulX : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Readings.ConeReductions.RingPoly α) => 0 :: p
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyMulX

/--
info: def Obelisk.Readings.ConeReductions.polyMul : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeReductions.RingPoly α →
      Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α :=
fun {α : Type} [Lean.Grind.CommRing α] (x x_1 : Obelisk.Readings.ConeReductions.RingPoly α) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.ConeReductions.RingPoly α) =>
    Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α) x
    Obelisk.Readings.ConeReductions.polyMul._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyMul

/--
info: def Obelisk.Readings.ConeReductions.polyEval : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Readings.ConeReductions.RingPoly α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Readings.ConeReductions.RingPoly α) (x : α) =>
  List.brecOn p (Obelisk.Readings.ConeReductions.polyEval._f x)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyEval

/--
info: def Obelisk.Readings.ConeReductions.polyEq : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeReductions.RingPoly α → Obelisk.Readings.ConeReductions.RingPoly α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Readings.ConeReductions.RingPoly α) =>
  ∀ (k : Nat), Obelisk.Readings.ConeReductions.polyCoeff p k = Obelisk.Readings.ConeReductions.polyCoeff q k
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.polyEq

/--
info: 'Obelisk.Readings.ConeReductions.polyEval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyEval_add

/--
info: Obelisk.Readings.ConeReductions.polyEval_add {α : Type} [Lean.Grind.CommRing α]
  (p q : Obelisk.Readings.ConeReductions.RingPoly α) (x : α) :
  Obelisk.Readings.ConeReductions.polyEval (Obelisk.Readings.ConeReductions.polyAdd p q) x =
    Obelisk.Readings.ConeReductions.polyEval p x + Obelisk.Readings.ConeReductions.polyEval q x
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyEval_add

/--
info: 'Obelisk.Readings.ConeReductions.polyEval_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyEval_scale

/--
info: Obelisk.Readings.ConeReductions.polyEval_scale {α : Type} [Lean.Grind.CommRing α] (c : α)
  (p : Obelisk.Readings.ConeReductions.RingPoly α) (x : α) :
  Obelisk.Readings.ConeReductions.polyEval (Obelisk.Readings.ConeReductions.polyScale c p) x =
    c * Obelisk.Readings.ConeReductions.polyEval p x
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyEval_scale

/--
info: 'Obelisk.Readings.ConeReductions.polyEval_mulX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyEval_mulX

/--
info: Obelisk.Readings.ConeReductions.polyEval_mulX {α : Type} [Lean.Grind.CommRing α]
  (p : Obelisk.Readings.ConeReductions.RingPoly α) (x : α) :
  Obelisk.Readings.ConeReductions.polyEval (Obelisk.Readings.ConeReductions.polyMulX p) x =
    x * Obelisk.Readings.ConeReductions.polyEval p x
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyEval_mulX

/--
info: 'Obelisk.Readings.ConeReductions.polyEval_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyEval_mul

/--
info: Obelisk.Readings.ConeReductions.polyEval_mul {α : Type} [Lean.Grind.CommRing α]
  (p q : Obelisk.Readings.ConeReductions.RingPoly α) (x : α) :
  Obelisk.Readings.ConeReductions.polyEval (Obelisk.Readings.ConeReductions.polyMul p q) x =
    Obelisk.Readings.ConeReductions.polyEval p x * Obelisk.Readings.ConeReductions.polyEval q x
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyEval_mul

/--
info: 'Obelisk.Readings.ConeReductions.polyCoeff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyCoeff_add

/--
info: Obelisk.Readings.ConeReductions.polyCoeff_add {α : Type} [Lean.Grind.CommRing α]
  (p q : Obelisk.Readings.ConeReductions.RingPoly α) (k : Nat) :
  Obelisk.Readings.ConeReductions.polyCoeff (Obelisk.Readings.ConeReductions.polyAdd p q) k =
    Obelisk.Readings.ConeReductions.polyCoeff p k + Obelisk.Readings.ConeReductions.polyCoeff q k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyCoeff_add

/--
info: 'Obelisk.Readings.ConeReductions.polyCoeff_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyCoeff_scale

/--
info: Obelisk.Readings.ConeReductions.polyCoeff_scale {α : Type} [Lean.Grind.CommRing α] (c : α)
  (p : Obelisk.Readings.ConeReductions.RingPoly α) (k : Nat) :
  Obelisk.Readings.ConeReductions.polyCoeff (Obelisk.Readings.ConeReductions.polyScale c p) k =
    c * Obelisk.Readings.ConeReductions.polyCoeff p k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyCoeff_scale

/--
info: 'Obelisk.Readings.ConeReductions.polyCoeff_beyond' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyCoeff_beyond

/--
info: Obelisk.Readings.ConeReductions.polyCoeff_beyond {α : Type} [Lean.Grind.CommRing α]
  (p : Obelisk.Readings.ConeReductions.RingPoly α) (k : Nat) (hk : List.length p ≤ k) :
  Obelisk.Readings.ConeReductions.polyCoeff p k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyCoeff_beyond

/--
info: 'Obelisk.Readings.ConeReductions.polyEval_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.polyEval_congr

/--
info: Obelisk.Readings.ConeReductions.polyEval_congr {α : Type} [Lean.Grind.CommRing α]
  (p q : Obelisk.Readings.ConeReductions.RingPoly α) (h : Obelisk.Readings.ConeReductions.polyEq p q) (x : α) :
  Obelisk.Readings.ConeReductions.polyEval p x = Obelisk.Readings.ConeReductions.polyEval q x
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.polyEval_congr

/--
info: def Obelisk.Readings.ConeReductions.evalMat2 : {α : Type} →
  [Lean.Grind.CommRing α] →
    ((Nat → Nat → α) → Nat → Nat → α) → Obelisk.Readings.ConeReductions.RingPoly α → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (T : (Nat → Nat → α) → Nat → Nat → α)
    (x : Obelisk.Readings.ConeReductions.RingPoly α) (x_1 : Nat → Nat → α) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.ConeReductions.RingPoly α) => (Nat → Nat → α) → Nat → Nat → α) x
    (Obelisk.Readings.ConeReductions.evalMat2._f T) x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.evalMat2

/--
info: 'Obelisk.Readings.ConeReductions.evalMat2_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.evalMat2_eigen

/--
info: Obelisk.Readings.ConeReductions.evalMat2_eigen {α : Type} [Lean.Grind.CommRing α] (dom : Nat → Nat → Prop)
  (T : (Nat → Nat → α) → Nat → Nat → α)
  (hT_congr :
    ∀ (u v : Nat → Nat → α), (∀ (a b : Nat), dom a b → u a b = v a b) → ∀ (p q : Nat), dom p q → T u p q = T v p q)
  (hT_scale : ∀ (c : α) (u : Nat → Nat → α) (p q : Nat), dom p q → T (fun (a b : Nat) => c * u a b) p q = c * T u p q)
  (lam : α) (v : Nat → Nat → α) (heig : ∀ (p q : Nat), dom p q → T v p q = lam * v p q)
  (f : Obelisk.Readings.ConeReductions.RingPoly α) (p q : Nat) :
  dom p q → Obelisk.Readings.ConeReductions.evalMat2 T f v p q = Obelisk.Readings.ConeReductions.polyEval f lam * v p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.evalMat2_eigen

/--
info: 'Obelisk.Readings.ConeReductions.tri_eq_zero_of_int_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.tri_eq_zero_of_int_zero

/--
info: Obelisk.Readings.ConeReductions.tri_eq_zero_of_int_zero {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
  (v : Nat → Nat → α)
  (hvO :
    ∀ (j : Nat),
      j < n →
        v (n - 1) j = -Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.triPI half n v) j)
  (hvI : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inIntTri n p q → v p q = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.tri_eq_zero_of_int_zero

/--
info: 'Obelisk.Readings.ConeReductions.schur_coprime_excludes_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schur_coprime_excludes_root

/--
info: Obelisk.Readings.ConeReductions.schur_coprime_excludes_root {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n) (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.triOp n C v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP half n v k = 0)
  (f h U V : Obelisk.Readings.ConeReductions.RingPoly α) (hroot : Obelisk.Readings.ConeReductions.polyEval f lam = 0)
  (hh :
    ∀ (uI : Nat → Nat → α) (p q : Nat),
      Obelisk.Readings.ConeReductions.inIntTri n p q →
        Obelisk.Readings.ConeReductions.evalMat2 (Obelisk.Readings.ConeReductions.schurOp half n C) h uI p q = 0)
  (hbez :
    Obelisk.Readings.ConeReductions.polyEq
      (Obelisk.Readings.ConeReductions.polyAdd (Obelisk.Readings.ConeReductions.polyMul U f)
        (Obelisk.Readings.ConeReductions.polyMul V h))
      [1])
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schur_coprime_excludes_root

/--
info: 'Obelisk.Readings.ConeReductions.schur_coprime_excludes_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schur_coprime_excludes_eigenvector

/--
info: Obelisk.Readings.ConeReductions.schur_coprime_excludes_eigenvector {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n) (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.triOp n C v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP half n v k = 0)
  (f h U V : Obelisk.Readings.ConeReductions.RingPoly α)
  (hf :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.evalMat2 (Obelisk.Readings.ConeReductions.triOp n C) f v p q = 0)
  (hh :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inIntTri n p q →
        Obelisk.Readings.ConeReductions.evalMat2 (Obelisk.Readings.ConeReductions.schurOp half n C) h v p q = 0)
  (hbez :
    Obelisk.Readings.ConeReductions.polyEq
      (Obelisk.Readings.ConeReductions.polyAdd (Obelisk.Readings.ConeReductions.polyMul U f)
        (Obelisk.Readings.ConeReductions.polyMul V h))
      [1])
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schur_coprime_excludes_eigenvector

/--
info: 'Obelisk.Readings.ConeReductions.schur_coprime_excludes_nonzero_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.schur_coprime_excludes_nonzero_eigenvector

/--
info: Obelisk.Readings.ConeReductions.schur_coprime_excludes_nonzero_eigenvector {α : Type} [Lean.Grind.CommRing α] (half : α)
  (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n) (C : Nat → Nat → Nat → Nat → α) (lam : α)
  (hlam : ∀ (x : α), lam * x = 0 → x = 0) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.triOp n C v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP half n v k = 0)
  (f h U V : Obelisk.Readings.ConeReductions.RingPoly α)
  (hf :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.evalMat2 (Obelisk.Readings.ConeReductions.triOp n C)
            (Obelisk.Readings.ConeReductions.polyMulX f) v p q =
          0)
  (hh :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inIntTri n p q →
        Obelisk.Readings.ConeReductions.evalMat2 (Obelisk.Readings.ConeReductions.schurOp half n C) h v p q = 0)
  (hbez :
    Obelisk.Readings.ConeReductions.polyEq
      (Obelisk.Readings.ConeReductions.polyAdd (Obelisk.Readings.ConeReductions.polyMul U f)
        (Obelisk.Readings.ConeReductions.polyMul V h))
      [1])
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.schur_coprime_excludes_nonzero_eigenvector

/--
info: def Obelisk.Readings.ConeReductions.coneR : Nat → Nat → Rat :=
fun (n p : Nat) => (↑(2 * p + 1) : Rat) / (↑(2 * n) : Rat)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.coneR

/--
info: def Obelisk.Readings.ConeReductions.coneRH : Nat → Nat → Rat :=
fun (n p : Nat) => (↑(p + 1) : Rat) / (↑n : Rat)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.coneRH

/--
info: def Obelisk.Readings.ConeReductions.volE : Nat → Nat → Nat → Rat :=
fun (n p q : Nat) =>
  if p = q then Obelisk.Readings.ConeReductions.coneR n p / 2 else Obelisk.Readings.ConeReductions.coneR n p
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.volE

/--
info: def Obelisk.Readings.ConeReductions.volIT : Nat → Nat → Nat → Rat :=
fun (n p q : Nat) =>
  if p = q then Obelisk.Readings.ConeReductions.coneR n q / 2 else Obelisk.Readings.ConeReductions.coneR n q
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.volIT

/--
info: def Obelisk.Readings.ConeReductions.sheetLE : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) =>
  if q ≤ p ∧ p < n then
    (((if p + 1 < n then
            Obelisk.Readings.ConeReductions.coneRH n p *
              (u (p + 1) q / Obelisk.Readings.ConeReductions.volE n (p + 1) q -
                u p q / Obelisk.Readings.ConeReductions.volE n p q)
          else 0) +
          if q < p then
            Obelisk.Readings.ConeReductions.coneRH n (p - 1) *
              (u (p - 1) q / Obelisk.Readings.ConeReductions.volE n (p - 1) q -
                u p q / Obelisk.Readings.ConeReductions.volE n p q)
          else 0) +
        if q + 1 ≤ p then
          Obelisk.Readings.ConeReductions.coneR n p *
            (u p (q + 1) / Obelisk.Readings.ConeReductions.volE n p (q + 1) -
              u p q / Obelisk.Readings.ConeReductions.volE n p q)
        else 0) +
      if 0 < q then
        Obelisk.Readings.ConeReductions.coneR n p *
          (u p (q - 1) / Obelisk.Readings.ConeReductions.volE n p (q - 1) -
            u p q / Obelisk.Readings.ConeReductions.volE n p q)
      else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sheetLE

/--
info: def Obelisk.Readings.ConeReductions.sheetLIT : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) =>
  if q ≤ p ∧ p < n then
    (((if p + 1 < n then
            Obelisk.Readings.ConeReductions.coneR n q *
              (u (p + 1) q / Obelisk.Readings.ConeReductions.volIT n (p + 1) q -
                u p q / Obelisk.Readings.ConeReductions.volIT n p q)
          else 0) +
          if q < p then
            Obelisk.Readings.ConeReductions.coneR n q *
              (u (p - 1) q / Obelisk.Readings.ConeReductions.volIT n (p - 1) q -
                u p q / Obelisk.Readings.ConeReductions.volIT n p q)
          else 0) +
        if q + 1 ≤ p then
          Obelisk.Readings.ConeReductions.coneRH n q *
            (u p (q + 1) / Obelisk.Readings.ConeReductions.volIT n p (q + 1) -
              u p q / Obelisk.Readings.ConeReductions.volIT n p q)
        else 0) +
      if 0 < q then
        Obelisk.Readings.ConeReductions.coneRH n (q - 1) *
          (u p (q - 1) / Obelisk.Readings.ConeReductions.volIT n p (q - 1) -
            u p q / Obelisk.Readings.ConeReductions.volIT n p q)
      else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sheetLIT

/--
info: def Obelisk.Readings.ConeReductions.sheetLEKernel : Nat → Nat → Nat → Nat → Nat → Rat :=
fun (n p q a b : Nat) =>
  Obelisk.Readings.ConeReductions.sheetLE n (fun (x y : Nat) => if x = a ∧ y = b then 1 else 0) p q
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sheetLEKernel

/--
info: def Obelisk.Readings.ConeReductions.sheetLITKernel : Nat → Nat → Nat → Nat → Nat → Rat :=
fun (n p q a b : Nat) =>
  Obelisk.Readings.ConeReductions.sheetLIT n (fun (x y : Nat) => if x = a ∧ y = b then 1 else 0) p q
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.sheetLITKernel

/--
info: def Obelisk.Readings.ConeReductions.liftKernel : {α : Type} →
  (Rat → α) → (Nat → Nat → Nat → Nat → Rat) → Nat → Nat → Nat → Nat → α :=
fun {α : Type} (φ : Rat → α) (C : Nat → Nat → Nat → Nat → Rat) (p q a b : Nat) => φ (C p q a b)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.liftKernel

/--
info: 'Obelisk.Readings.ConeReductions.coneR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.coneR_pos

/--
info: Obelisk.Readings.ConeReductions.coneR_pos (n p : Nat) (hn : 1 ≤ n) : 0 < Obelisk.Readings.ConeReductions.coneR n p
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.coneR_pos

/--
info: 'Obelisk.Readings.ConeReductions.coneRH_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.coneRH_pos

/--
info: Obelisk.Readings.ConeReductions.coneRH_pos (n p : Nat) (hn : 1 ≤ n) : 0 < Obelisk.Readings.ConeReductions.coneRH n p
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.coneRH_pos

/--
info: 'Obelisk.Readings.ConeReductions.volE_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.volE_pos

/--
info: Obelisk.Readings.ConeReductions.volE_pos (n p q : Nat) (hn : 1 ≤ n) : 0 < Obelisk.Readings.ConeReductions.volE n p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.volE_pos

/--
info: 'Obelisk.Readings.ConeReductions.volIT_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.volIT_pos

/--
info: Obelisk.Readings.ConeReductions.volIT_pos (n p q : Nat) (hn : 1 ≤ n) : 0 < Obelisk.Readings.ConeReductions.volIT n p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.volIT_pos

/--
info: 'Obelisk.Readings.ConeReductions.sumSites_E_eq_sumTri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumSites_E_eq_sumTri

/--
info: Obelisk.Readings.ConeReductions.sumSites_E_eq_sumTri (n : Nat) (f : Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      match s with
      | Obelisk.Readings.ProductChannel.Side.E => f i j
      | Obelisk.Readings.ProductChannel.Side.I => 0) =
    Obelisk.Readings.ConeReductions.sumTri n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumSites_E_eq_sumTri

/--
info: 'Obelisk.Readings.ConeReductions.sumSites_I_eq_sumTri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumSites_I_eq_sumTri

/--
info: Obelisk.Readings.ConeReductions.sumSites_I_eq_sumTri (n : Nat) (f : Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      match s with
      | Obelisk.Readings.ProductChannel.Side.E => 0
      | Obelisk.Readings.ProductChannel.Side.I => f j i) =
    Obelisk.Readings.ConeReductions.sumTri n f
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumSites_I_eq_sumTri

/--
info: 'Obelisk.Readings.ConeReductions.sumTri_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sumTri_single

/--
info: Obelisk.Readings.ConeReductions.sumTri_single {α : Type} [Lean.Grind.CommRing α] (n a₀ b₀ : Nat) (f : Nat → Nat → α)
  (ha₀ : a₀ < n) (hb₀ : b₀ ≤ a₀)
  (hz : ∀ (a b : Nat), Obelisk.Readings.ConeReductions.inTri n a b → ¬(a = a₀ ∧ b = b₀) → f a b = 0) :
  Obelisk.Readings.ConeReductions.sumTri n f = f a₀ b₀
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sumTri_single

/--
info: 'Obelisk.Readings.ConeReductions.sheetLE_eq_triOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLE_eq_triOp

/--
info: Obelisk.Readings.ConeReductions.sheetLE_eq_triOp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (p q : Nat)
  (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ConeReductions.sheetLE n u p q =
    Obelisk.Readings.ConeReductions.triOp n (Obelisk.Readings.ConeReductions.sheetLEKernel n) u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLE_eq_triOp

/--
info: 'Obelisk.Readings.ConeReductions.sheetLIT_eq_triOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLIT_eq_triOp

/--
info: Obelisk.Readings.ConeReductions.sheetLIT_eq_triOp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (p q : Nat)
  (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ConeReductions.sheetLIT n u p q =
    Obelisk.Readings.ConeReductions.triOp n (Obelisk.Readings.ConeReductions.sheetLITKernel n) u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLIT_eq_triOp

/--
info: 'Obelisk.Readings.ConeReductions.L0_E_eq_sheetLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.L0_E_eq_sheetLE

/--
info: Obelisk.Readings.ConeReductions.L0_E_eq_sheetLE (n : Nat) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec)
  (p q : Nat) (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ProductChannel.L0 true n v Obelisk.Readings.ProductChannel.Side.E p q =
    Obelisk.Readings.ConeReductions.sheetLE n (fun (a b : Nat) => v Obelisk.Readings.ProductChannel.Side.E a b) p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.L0_E_eq_sheetLE

/--
info: 'Obelisk.Readings.ConeReductions.L0_I_eq_sheetLIT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.L0_I_eq_sheetLIT

/--
info: Obelisk.Readings.ConeReductions.L0_I_eq_sheetLIT (n : Nat) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec)
  (p q : Nat) (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ProductChannel.L0 true n v Obelisk.Readings.ProductChannel.Side.I q p =
    Obelisk.Readings.ConeReductions.sheetLIT n (fun (a b : Nat) => v Obelisk.Readings.ProductChannel.Side.I b a) p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.L0_I_eq_sheetLIT

/--
info: 'Obelisk.Readings.ConeReductions.finePooled_eq_triP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.finePooled_eq_triP

/--
info: Obelisk.Readings.ConeReductions.finePooled_eq_triP (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n v k =
    Obelisk.Readings.ConeReductions.triP (1 / 2) n (fun (a b : Nat) => v Obelisk.Readings.ProductChannel.Side.E a b) k +
      Obelisk.Readings.ConeReductions.triP (1 / 2) n (fun (a b : Nat) => v Obelisk.Readings.ProductChannel.Side.I b a) k
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.finePooled_eq_triP

/--
info: 'Obelisk.Readings.ConeReductions.sheetLE_dirichlet_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLE_dirichlet_energy

/--
info: Obelisk.Readings.ConeReductions.sheetLE_dirichlet_energy (n : Nat) (u : Nat → Nat → Rat) :
  have x := fun (p q : Nat) => u p q / Obelisk.Readings.ConeReductions.volE n p q;
  (-Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        x p q * Obelisk.Readings.ConeReductions.sheetLE n u p q) =
    (Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        if p + 1 < n then Obelisk.Readings.ConeReductions.coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) +
      Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        if q + 1 ≤ p then Obelisk.Readings.ConeReductions.coneR n p * (x p (q + 1) - x p q) ^ 2 else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLE_dirichlet_energy

/--
info: 'Obelisk.Readings.ConeReductions.sheetLIT_dirichlet_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLIT_dirichlet_energy

/--
info: Obelisk.Readings.ConeReductions.sheetLIT_dirichlet_energy (n : Nat) (u : Nat → Nat → Rat) :
  have y := fun (p q : Nat) => u p q / Obelisk.Readings.ConeReductions.volIT n p q;
  (-Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        y p q * Obelisk.Readings.ConeReductions.sheetLIT n u p q) =
    (Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        if p + 1 < n then Obelisk.Readings.ConeReductions.coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) +
      Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) =>
        if q + 1 ≤ p then Obelisk.Readings.ConeReductions.coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLIT_dirichlet_energy

/--
info: 'Obelisk.Readings.ConeReductions.sheetLE_ker_eq_span_volE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLE_ker_eq_span_volE

/--
info: Obelisk.Readings.ConeReductions.sheetLE_ker_eq_span_volE (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
  (hker :
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLE n u p q = 0) :
  ∃ (c : Rat),
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → u p q = c * Obelisk.Readings.ConeReductions.volE n p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLE_ker_eq_span_volE

/--
info: 'Obelisk.Readings.ConeReductions.sheetLIT_ker_eq_span_volIT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLIT_ker_eq_span_volIT

/--
info: Obelisk.Readings.ConeReductions.sheetLIT_ker_eq_span_volIT (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
  (hker :
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLIT n u p q = 0) :
  ∃ (c : Rat),
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → u p q = c * Obelisk.Readings.ConeReductions.volIT n p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLIT_ker_eq_span_volIT

/--
info: 'Obelisk.Readings.ConeReductions.triP_volE_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_volE_zero

/--
info: Obelisk.Readings.ConeReductions.triP_volE_zero (n : Nat) (hn : 1 ≤ n) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.volE n) 0 = (↑n : Rat) / 4
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_volE_zero

/--
info: 'Obelisk.Readings.ConeReductions.triP_volIT_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_volIT_zero

/--
info: Obelisk.Readings.ConeReductions.triP_volIT_zero (n : Nat) (hn : 1 ≤ n) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.volIT n) 0 = 1 / 4
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_volIT_zero

/--
info: 'Obelisk.Readings.ConeReductions.triP_volE_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_volE_last

/--
info: Obelisk.Readings.ConeReductions.triP_volE_last (n : Nat) (hn : 1 ≤ n) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.volE n) (n - 1) =
    (2 * (↑n : Rat) - 1) / 4
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_volE_last

/--
info: 'Obelisk.Readings.ConeReductions.triP_volIT_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.triP_volIT_last

/--
info: Obelisk.Readings.ConeReductions.triP_volIT_last (n : Nat) (hn : 1 ≤ n) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.volIT n) (n - 1) = (↑n : Rat) / 4
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.triP_volIT_last

/--
info: 'Obelisk.Readings.ConeReductions.sheetLE_zero_mode_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLE_zero_mode_visible

/--
info: Obelisk.Readings.ConeReductions.sheetLE_zero_mode_visible (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
  (hker :
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLE n u p q = 0)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n u k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → u p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLE_zero_mode_visible

/--
info: 'Obelisk.Readings.ConeReductions.sheetLIT_zero_mode_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.sheetLIT_zero_mode_visible

/--
info: Obelisk.Readings.ConeReductions.sheetLIT_zero_mode_visible (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
  (hker :
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLIT n u p q = 0)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n u k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → u p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.sheetLIT_zero_mode_visible

/--
info: 'Obelisk.Readings.ConeReductions.cone_L0_ker_cap_finePooled_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_L0_ker_cap_finePooled_eq_zero

/--
info: Obelisk.Readings.ConeReductions.cone_L0_ker_cap_finePooled_eq_zero (n : Nat) (hn : 2 ≤ n)
  (v : Obelisk.Readings.ProductChannel.Vec)
  (hker :
    ∀ (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat),
      Obelisk.Readings.ProductChannel.validSite n s i j → Obelisk.Readings.ProductChannel.L0 true n v s i j = 0)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ProductChannel.finePooled n v k = 0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_L0_ker_cap_finePooled_eq_zero

/--
info: def Obelisk.Readings.ConeReductions.iterFn : {V : Type} → (V → V) → Nat → V → V :=
fun {V : Type} (T : V → V) (x : Nat) (x_1 : V) =>
  Nat.brecOn (motive := fun (x : Nat) => V → V) x (Obelisk.Readings.ConeReductions.iterFn._f T) x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.iterFn

/--
info: def Obelisk.Readings.ConeReductions.iterFnK : {α : Type} → ((Nat → α) → Nat → α) → Nat → (Nat → α) → Nat → α :=
fun {α : Type} (K : (Nat → α) → Nat → α) (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → Nat → α) x (Obelisk.Readings.ConeReductions.iterFnK._f K) x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.iterFnK

/--
info: def Obelisk.Readings.ConeReductions.defectOp : {α : Type} →
  [Lean.Grind.CommRing α] → {V : Type} → (V → Nat → α) → (V → V) → ((Nat → α) → Nat → α) → V → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α) (L : V → V) (K : (Nat → α) → Nat → α) (v : V)
    (m : Nat) =>
  R (L v) m - K (R v) m
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.defectOp

/--
info: 'Obelisk.Readings.ConeReductions.iterFn_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFn_zero

/--
info: Obelisk.Readings.ConeReductions.iterFn_zero {V : Type} (T : V → V) (v : V) :
  Obelisk.Readings.ConeReductions.iterFn T 0 v = v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFn_zero

/--
info: 'Obelisk.Readings.ConeReductions.iterFn_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFn_succ

/--
info: Obelisk.Readings.ConeReductions.iterFn_succ {V : Type} (T : V → V) (j : Nat) (v : V) :
  Obelisk.Readings.ConeReductions.iterFn T (j + 1) v = T (Obelisk.Readings.ConeReductions.iterFn T j v)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFn_succ

/--
info: 'Obelisk.Readings.ConeReductions.iterFn_succ_apply' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFn_succ_apply

/--
info: Obelisk.Readings.ConeReductions.iterFn_succ_apply {V : Type} (T : V → V) (j : Nat) (v : V) :
  Obelisk.Readings.ConeReductions.iterFn T j (T v) = Obelisk.Readings.ConeReductions.iterFn T (j + 1) v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFn_succ_apply

/--
info: 'Obelisk.Readings.ConeReductions.iterFnK_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFnK_zero

/--
info: Obelisk.Readings.ConeReductions.iterFnK_zero {α : Type} [Lean.Grind.CommRing α] (K : (Nat → α) → Nat → α)
  (a : Nat → α) : Obelisk.Readings.ConeReductions.iterFnK K 0 a = a
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFnK_zero

/--
info: 'Obelisk.Readings.ConeReductions.iterFnK_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFnK_succ

/--
info: Obelisk.Readings.ConeReductions.iterFnK_succ {α : Type} [Lean.Grind.CommRing α] (K : (Nat → α) → Nat → α) (j : Nat)
  (a : Nat → α) :
  Obelisk.Readings.ConeReductions.iterFnK K (j + 1) a = K (Obelisk.Readings.ConeReductions.iterFnK K j a)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFnK_succ

/--
info: 'Obelisk.Readings.ConeReductions.iterFnK_congr' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFnK_congr

/--
info: Obelisk.Readings.ConeReductions.iterFnK_congr {α : Type} [Lean.Grind.CommRing α] (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_congr : ∀ (a b : Nat → α), (∀ (r : Nat), r < n → a r = b r) → ∀ (m : Nat), m < n → K a m = K b m) (j : Nat)
  (a b : Nat → α) (hab : ∀ (r : Nat), r < n → a r = b r) (m : Nat) :
  m < n → Obelisk.Readings.ConeReductions.iterFnK K j a m = Obelisk.Readings.ConeReductions.iterFnK K j b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFnK_congr

/--
info: 'Obelisk.Readings.ConeReductions.iterFnK_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFnK_add

/--
info: Obelisk.Readings.ConeReductions.iterFnK_add {α : Type} [Lean.Grind.CommRing α] (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_congr : ∀ (a b : Nat → α), (∀ (r : Nat), r < n → a r = b r) → ∀ (m : Nat), m < n → K a m = K b m)
  (hK_add : ∀ (a b : Nat → α) (m : Nat), m < n → K (fun (r : Nat) => a r + b r) m = K a m + K b m) (j : Nat)
  (a b : Nat → α) (m : Nat) :
  m < n →
    Obelisk.Readings.ConeReductions.iterFnK K j (fun (r : Nat) => a r + b r) m =
      Obelisk.Readings.ConeReductions.iterFnK K j a m + Obelisk.Readings.ConeReductions.iterFnK K j b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFnK_add

/--
info: 'Obelisk.Readings.ConeReductions.iterFnK_zero_of_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFnK_zero_of_zero

/--
info: Obelisk.Readings.ConeReductions.iterFnK_zero_of_zero {α : Type} [Lean.Grind.CommRing α] (K : (Nat → α) → Nat → α)
  (n : Nat) (hK_zero : ∀ (a : Nat → α), (∀ (r : Nat), r < n → a r = 0) → ∀ (m : Nat), m < n → K a m = 0) (j : Nat)
  (a : Nat → α) (ha : ∀ (r : Nat), r < n → a r = 0) (m : Nat) :
  m < n → Obelisk.Readings.ConeReductions.iterFnK K j a m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFnK_zero_of_zero

/--
info: 'Obelisk.Readings.ConeReductions.iter_R_L_recur' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iter_R_L_recur

/--
info: Obelisk.Readings.ConeReductions.iter_R_L_recur {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (K : (Nat → α) → Nat → α) (v : V) (j m : Nat) :
  R (Obelisk.Readings.ConeReductions.iterFn L (j + 1) v) m =
    K (R (Obelisk.Readings.ConeReductions.iterFn L j v)) m +
      Obelisk.Readings.ConeReductions.defectOp R L K (Obelisk.Readings.ConeReductions.iterFn L j v) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iter_R_L_recur

/--
info: 'Obelisk.Readings.ConeReductions.iter_R_L_recur_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iter_R_L_recur_two

/--
info: Obelisk.Readings.ConeReductions.iter_R_L_recur_two {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_congr : ∀ (a b : Nat → α), (∀ (r : Nat), r < n → a r = b r) → ∀ (m : Nat), m < n → K a m = K b m)
  (hK_add : ∀ (a b : Nat → α) (m : Nat), m < n → K (fun (r : Nat) => a r + b r) m = K a m + K b m) (v : V) (j m : Nat)
  (hm : m < n) :
  R (Obelisk.Readings.ConeReductions.iterFn L (j + 2) v) m =
    K (K (R (Obelisk.Readings.ConeReductions.iterFn L j v))) m +
        K (Obelisk.Readings.ConeReductions.defectOp R L K (Obelisk.Readings.ConeReductions.iterFn L j v)) m +
      Obelisk.Readings.ConeReductions.defectOp R L K (Obelisk.Readings.ConeReductions.iterFn L (j + 1) v) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iter_R_L_recur_two

/--
info: def Obelisk.Readings.ConeReductions.InBlindFlag : {α : Type} →
  [Lean.Grind.CommRing α] → {V : Type} → (V → Nat → α) → (V → V) → Nat → Nat → V → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α) (L : V → V) (n k : Nat) (v : V) =>
  ∀ (j : Nat), j ≤ k → ∀ (m : Nat), m < n → R (Obelisk.Readings.ConeReductions.iterFn L j v) m = 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.InBlindFlag

/--
info: 'Obelisk.Readings.ConeReductions.R_L_eq_D_of_ker_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.R_L_eq_D_of_ker_R

/--
info: Obelisk.Readings.ConeReductions.R_L_eq_D_of_ker_R {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_zero : ∀ (a : Nat → α), (∀ (r : Nat), r < n → a r = 0) → ∀ (m : Nat), m < n → K a m = 0) (v : V)
  (hv : ∀ (m : Nat), m < n → R v m = 0) (m : Nat) :
  m < n → R (L v) m = Obelisk.Readings.ConeReductions.defectOp R L K v m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.R_L_eq_D_of_ker_R

/--
info: 'Obelisk.Readings.ConeReductions.blind_ker_D_step1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.blind_ker_D_step1

/--
info: Obelisk.Readings.ConeReductions.blind_ker_D_step1 {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_zero : ∀ (a : Nat → α), (∀ (r : Nat), r < n → a r = 0) → ∀ (m : Nat), m < n → K a m = 0) (v : V)
  (hv : Obelisk.Readings.ConeReductions.InBlindFlag R L n 1 v) (m : Nat) :
  m < n → Obelisk.Readings.ConeReductions.defectOp R L K v m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.blind_ker_D_step1

/--
info: 'Obelisk.Readings.ConeReductions.blind_ker_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.blind_ker_D

/--
info: Obelisk.Readings.ConeReductions.blind_ker_D {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α) (L : V → V)
  (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_zero : ∀ (a : Nat → α), (∀ (r : Nat), r < n → a r = 0) → ∀ (m : Nat), m < n → K a m = 0) (k : Nat) (v : V)
  (hv : Obelisk.Readings.ConeReductions.InBlindFlag R L n k v) (j : Nat) :
  j < k →
    ∀ (m : Nat),
      m < n → Obelisk.Readings.ConeReductions.defectOp R L K (Obelisk.Readings.ConeReductions.iterFn L j v) m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.blind_ker_D

/--
info: 'Obelisk.Readings.ConeReductions.blindFlag_step_L' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.blindFlag_step_L

/--
info: Obelisk.Readings.ConeReductions.blindFlag_step_L {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (n k : Nat) (hk : 1 ≤ k) (v : V) (hv : Obelisk.Readings.ConeReductions.InBlindFlag R L n k v) :
  Obelisk.Readings.ConeReductions.InBlindFlag R L n (k - 1) (L v)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.blindFlag_step_L

/--
info: 'Obelisk.Readings.ConeReductions.blindFlag_iff_R_and_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.blindFlag_iff_R_and_D

/--
info: Obelisk.Readings.ConeReductions.blindFlag_iff_R_and_D {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (K : (Nat → α) → Nat → α) (n : Nat)
  (hK_zero : ∀ (a : Nat → α), (∀ (r : Nat), r < n → a r = 0) → ∀ (m : Nat), m < n → K a m = 0) (k : Nat) (v : V) :
  Obelisk.Readings.ConeReductions.InBlindFlag R L n k v ↔
    (∀ (m : Nat), m < n → R v m = 0) ∧
      ∀ (j : Nat),
        j < k →
          ∀ (m : Nat),
            m < n → Obelisk.Readings.ConeReductions.defectOp R L K (Obelisk.Readings.ConeReductions.iterFn L j v) m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.blindFlag_iff_R_and_D

/--
info: def Obelisk.Readings.ConeReductions.matVecG : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → (Nat → Nat → α) → (Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α) (a : Nat → α) (m : Nat) =>
  Obelisk.Readings.ConeReductions.sumToG n fun (r : Nat) => M m r * a r
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.matVecG

/--
info: def Obelisk.Readings.ConeReductions.KT : {α : Type} → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} (M : Nat → Nat → α) (r m : Nat) => M m r
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.KT

/--
info: def Obelisk.Readings.ConeReductions.iterMatG : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → (Nat → Nat → α) → Nat → (Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α) (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → Nat → α) x (Obelisk.Readings.ConeReductions.iterMatG._f n M) x_1
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.iterMatG

/--
info: def Obelisk.Readings.ConeReductions.dotG : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → α) → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (u w : Nat → α) =>
  Obelisk.Readings.ConeReductions.sumToG n fun (r : Nat) => u r * w r
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.dotG

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_congr

/--
info: Obelisk.Readings.ConeReductions.matVecG_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a b : Nat → α) (hab : ∀ (r : Nat), r < n → a r = b r) (m : Nat) :
  Obelisk.Readings.ConeReductions.matVecG n M a m = Obelisk.Readings.ConeReductions.matVecG n M b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_congr

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_add

/--
info: Obelisk.Readings.ConeReductions.matVecG_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a b : Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.matVecG n M (fun (r : Nat) => a r + b r) m =
    Obelisk.Readings.ConeReductions.matVecG n M a m + Obelisk.Readings.ConeReductions.matVecG n M b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_add

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_sub

/--
info: Obelisk.Readings.ConeReductions.matVecG_sub {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a b : Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.matVecG n M (fun (r : Nat) => a r - b r) m =
    Obelisk.Readings.ConeReductions.matVecG n M a m - Obelisk.Readings.ConeReductions.matVecG n M b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_sub

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_zero

/--
info: Obelisk.Readings.ConeReductions.matVecG_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a : Nat → α) (ha : ∀ (r : Nat), r < n → a r = 0) (m : Nat) : Obelisk.Readings.ConeReductions.matVecG n M a m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_zero

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_sumToG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_sumToG

/--
info: Obelisk.Readings.ConeReductions.matVecG_sumToG {α : Type} [Lean.Grind.CommRing α] (n k : Nat) (M F : Nat → Nat → α)
  (m : Nat) :
  Obelisk.Readings.ConeReductions.matVecG n M
      (fun (r : Nat) => Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => F i r) m =
    Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => Obelisk.Readings.ConeReductions.matVecG n M (F i) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_sumToG

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_zero

/--
info: Obelisk.Readings.ConeReductions.iterMatG_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a : Nat → α) : Obelisk.Readings.ConeReductions.iterMatG n M 0 a = a
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_zero

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_succ

/--
info: Obelisk.Readings.ConeReductions.iterMatG_succ {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α) (p : Nat)
  (a : Nat → α) :
  Obelisk.Readings.ConeReductions.iterMatG n M (p + 1) a =
    Obelisk.Readings.ConeReductions.matVecG n M (Obelisk.Readings.ConeReductions.iterMatG n M p a)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_succ

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_succ_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_succ_apply

/--
info: Obelisk.Readings.ConeReductions.iterMatG_succ_apply {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (p : Nat) (a : Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.iterMatG n M p (Obelisk.Readings.ConeReductions.matVecG n M a) m =
    Obelisk.Readings.ConeReductions.iterMatG n M (p + 1) a m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_succ_apply

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_congr

/--
info: Obelisk.Readings.ConeReductions.iterMatG_congr {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (p : Nat) (a b : Nat → α) (hab : ∀ (r : Nat), r < n → a r = b r) (m : Nat) :
  m < n → Obelisk.Readings.ConeReductions.iterMatG n M p a m = Obelisk.Readings.ConeReductions.iterMatG n M p b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_congr

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_add

/--
info: Obelisk.Readings.ConeReductions.iterMatG_add {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α) (p : Nat)
  (a b : Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.iterMatG n M p (fun (r : Nat) => a r + b r) m =
    Obelisk.Readings.ConeReductions.iterMatG n M p a m + Obelisk.Readings.ConeReductions.iterMatG n M p b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_add

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_sub

/--
info: Obelisk.Readings.ConeReductions.iterMatG_sub {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α) (p : Nat)
  (a b : Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.iterMatG n M p (fun (r : Nat) => a r - b r) m =
    Obelisk.Readings.ConeReductions.iterMatG n M p a m - Obelisk.Readings.ConeReductions.iterMatG n M p b m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_sub

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_zero_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_zero_of_zero

/--
info: Obelisk.Readings.ConeReductions.iterMatG_zero_of_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (p : Nat) (a : Nat → α) (ha : ∀ (r : Nat), r < n → a r = 0) (m : Nat) :
  m < n → Obelisk.Readings.ConeReductions.iterMatG n M p a m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_zero_of_zero

/--
info: 'Obelisk.Readings.ConeReductions.iterMatG_sumToG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterMatG_sumToG

/--
info: Obelisk.Readings.ConeReductions.iterMatG_sumToG {α : Type} [Lean.Grind.CommRing α] (n k : Nat) (M : Nat → Nat → α)
  (p : Nat) (F : Nat → Nat → α) (m : Nat) :
  Obelisk.Readings.ConeReductions.iterMatG n M p
      (fun (r : Nat) => Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => F i r) m =
    Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => Obelisk.Readings.ConeReductions.iterMatG n M p (F i) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterMatG_sumToG

/--
info: 'Obelisk.Readings.ConeReductions.dotG_congr_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_congr_left

/--
info: Obelisk.Readings.ConeReductions.dotG_congr_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (u₁ u₂ w : Nat → α)
  (h : ∀ (r : Nat), r < n → u₁ r = u₂ r) :
  Obelisk.Readings.ConeReductions.dotG n u₁ w = Obelisk.Readings.ConeReductions.dotG n u₂ w
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_congr_left

/--
info: 'Obelisk.Readings.ConeReductions.dotG_congr_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_congr_right

/--
info: Obelisk.Readings.ConeReductions.dotG_congr_right {α : Type} [Lean.Grind.CommRing α] (n : Nat) (u w₁ w₂ : Nat → α)
  (h : ∀ (r : Nat), r < n → w₁ r = w₂ r) :
  Obelisk.Readings.ConeReductions.dotG n u w₁ = Obelisk.Readings.ConeReductions.dotG n u w₂
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_congr_right

/--
info: 'Obelisk.Readings.ConeReductions.dotG_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_add_left

/--
info: Obelisk.Readings.ConeReductions.dotG_add_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (u₁ u₂ w : Nat → α) :
  Obelisk.Readings.ConeReductions.dotG n (fun (r : Nat) => u₁ r + u₂ r) w =
    Obelisk.Readings.ConeReductions.dotG n u₁ w + Obelisk.Readings.ConeReductions.dotG n u₂ w
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_add_left

/--
info: 'Obelisk.Readings.ConeReductions.dotG_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_sub_left

/--
info: Obelisk.Readings.ConeReductions.dotG_sub_left {α : Type} [Lean.Grind.CommRing α] (n : Nat) (u₁ u₂ w : Nat → α) :
  Obelisk.Readings.ConeReductions.dotG n (fun (r : Nat) => u₁ r - u₂ r) w =
    Obelisk.Readings.ConeReductions.dotG n u₁ w - Obelisk.Readings.ConeReductions.dotG n u₂ w
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_sub_left

/--
info: 'Obelisk.Readings.ConeReductions.dotG_sumToG_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_sumToG_left

/--
info: Obelisk.Readings.ConeReductions.dotG_sumToG_left {α : Type} [Lean.Grind.CommRing α] (n k : Nat) (F : Nat → Nat → α)
  (w : Nat → α) :
  Obelisk.Readings.ConeReductions.dotG n
      (fun (r : Nat) => Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => F i r) w =
    Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => Obelisk.Readings.ConeReductions.dotG n (F i) w
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_sumToG_left

/--
info: 'Obelisk.Readings.ConeReductions.dotG_sumToG_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_sumToG_right

/--
info: Obelisk.Readings.ConeReductions.dotG_sumToG_right {α : Type} [Lean.Grind.CommRing α] (n k : Nat) (u : Nat → α)
  (F : Nat → Nat → α) :
  (Obelisk.Readings.ConeReductions.dotG n u fun (r : Nat) =>
      Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => F i r) =
    Obelisk.Readings.ConeReductions.sumToG k fun (i : Nat) => Obelisk.Readings.ConeReductions.dotG n u (F i)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_sumToG_right

/--
info: 'Obelisk.Readings.ConeReductions.dotG_matVecG_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_matVecG_adjoint

/--
info: Obelisk.Readings.ConeReductions.dotG_matVecG_adjoint {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (a w : Nat → α) :
  Obelisk.Readings.ConeReductions.dotG n (Obelisk.Readings.ConeReductions.matVecG n M a) w =
    Obelisk.Readings.ConeReductions.dotG n a
      (Obelisk.Readings.ConeReductions.matVecG n (Obelisk.Readings.ConeReductions.KT M) w)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_matVecG_adjoint

/--
info: 'Obelisk.Readings.ConeReductions.dotG_iterMatG_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.dotG_iterMatG_adjoint

/--
info: Obelisk.Readings.ConeReductions.dotG_iterMatG_adjoint {α : Type} [Lean.Grind.CommRing α] (n : Nat) (M : Nat → Nat → α)
  (p : Nat) (a w : Nat → α) :
  Obelisk.Readings.ConeReductions.dotG n (Obelisk.Readings.ConeReductions.iterMatG n M p a) w =
    Obelisk.Readings.ConeReductions.dotG n a
      (Obelisk.Readings.ConeReductions.iterMatG n (Obelisk.Readings.ConeReductions.KT M) p w)
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.dotG_iterMatG_adjoint

/--
info: 'Obelisk.Readings.ConeReductions.iter_R_L_expand_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iter_R_L_expand_mat

/--
info: Obelisk.Readings.ConeReductions.iter_R_L_expand_mat {α : Type} [Lean.Grind.CommRing α] {V : Type} (R : V → Nat → α)
  (L : V → V) (n : Nat) (Kmat : Nat → Nat → α) (v : V) (t m : Nat) :
  R (Obelisk.Readings.ConeReductions.iterFn L t v) m =
    Obelisk.Readings.ConeReductions.iterMatG n Kmat t (R v) m +
      Obelisk.Readings.ConeReductions.sumToG t fun (j : Nat) =>
        Obelisk.Readings.ConeReductions.iterMatG n Kmat (t - 1 - j)
          (Obelisk.Readings.ConeReductions.defectOp R L (Obelisk.Readings.ConeReductions.matVecG n Kmat)
            (Obelisk.Readings.ConeReductions.iterFn L j v))
          m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iter_R_L_expand_mat

/--
info: def Obelisk.Readings.ConeReductions.evalKrylov : {α : Type} →
  [Lean.Grind.CommRing α] → {V : Type} → Nat → Nat → (V → Nat → α) → (V → V) → (Nat → Nat → α) → V → α :=
fun {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat) (R : V → Nat → α) (L : V → V) (w : Nat → Nat → α)
    (v : V) =>
  Obelisk.Readings.ConeReductions.sumToG (k + 1) fun (t : Nat) =>
    Obelisk.Readings.ConeReductions.dotG n (R (Obelisk.Readings.ConeReductions.iterFn L t v)) (w t)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.evalKrylov

/--
info: def Obelisk.Readings.ConeReductions.evalRD : {α : Type} →
  [Lean.Grind.CommRing α] →
    {V : Type} → Nat → Nat → (V → Nat → α) → (V → V) → (Nat → Nat → α) → (Nat → α) → (Nat → Nat → α) → V → α :=
fun {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat) (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α)
    (w0 : Nat → α) (u : Nat → Nat → α) (v : V) =>
  Obelisk.Readings.ConeReductions.dotG n (R v) w0 +
    Obelisk.Readings.ConeReductions.sumToG k fun (j : Nat) =>
      Obelisk.Readings.ConeReductions.dotG n
        (Obelisk.Readings.ConeReductions.defectOp R L (Obelisk.Readings.ConeReductions.matVecG n Kmat)
          (Obelisk.Readings.ConeReductions.iterFn L j v))
        (u j)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.evalRD

/--
info: def Obelisk.Readings.ConeReductions.w0OfKrylov : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (k n : Nat) (Kmat w : Nat → Nat → α) (r : Nat) =>
  Obelisk.Readings.ConeReductions.sumToG (k + 1) fun (t : Nat) =>
    Obelisk.Readings.ConeReductions.iterMatG n (Obelisk.Readings.ConeReductions.KT Kmat) t (w t) r
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.w0OfKrylov

/--
info: def Obelisk.Readings.ConeReductions.uOfKrylov : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (k n : Nat) (Kmat w : Nat → Nat → α) (j r : Nat) =>
  Obelisk.Readings.ConeReductions.sumToG (k - j) fun (s : Nat) =>
    Obelisk.Readings.ConeReductions.iterMatG n (Obelisk.Readings.ConeReductions.KT Kmat) s (w (j + 1 + s)) r
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.uOfKrylov

/--
info: def Obelisk.Readings.ConeReductions.wOfRD : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → Nat → (Nat → Nat → α) → (Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (k n : Nat) (Kmat : Nat → Nat → α) (w0 : Nat → α) (u : Nat → Nat → α)
    (t r : Nat) =>
  if k = 0 then if t = 0 then w0 r else 0
  else
    if t = 0 then w0 r - Obelisk.Readings.ConeReductions.matVecG n (Obelisk.Readings.ConeReductions.KT Kmat) (u 0) r
    else
      if t < k then
        u (t - 1) r - Obelisk.Readings.ConeReductions.matVecG n (Obelisk.Readings.ConeReductions.KT Kmat) (u t) r
      else if t = k then u (k - 1) r else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.wOfRD

/--
info: 'Obelisk.Readings.ConeReductions.krylov_span_in_RD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.krylov_span_in_RD

/--
info: Obelisk.Readings.ConeReductions.krylov_span_in_RD {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat)
  (R : V → Nat → α) (L : V → V) (Kmat w : Nat → Nat → α) (v : V) :
  Obelisk.Readings.ConeReductions.evalKrylov k n R L w v =
    Obelisk.Readings.ConeReductions.evalRD k n R L Kmat (Obelisk.Readings.ConeReductions.w0OfKrylov k n Kmat w)
      (Obelisk.Readings.ConeReductions.uOfKrylov k n Kmat w) v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.krylov_span_in_RD

/--
info: 'Obelisk.Readings.ConeReductions.RD_span_in_krylov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.RD_span_in_krylov

/--
info: Obelisk.Readings.ConeReductions.RD_span_in_krylov {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat)
  (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α) (w0 : Nat → α) (u : Nat → Nat → α) (v : V) :
  Obelisk.Readings.ConeReductions.evalRD k n R L Kmat w0 u v =
    Obelisk.Readings.ConeReductions.evalKrylov k n R L (Obelisk.Readings.ConeReductions.wOfRD k n Kmat w0 u) v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.RD_span_in_krylov

/--
info: 'Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_u

/--
info: Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_u {α : Type} [Lean.Grind.CommRing α] (k n : Nat)
  (Kmat : Nat → Nat → α) (w0 : Nat → α) (u : Nat → Nat → α) (j : Nat) :
  j < k →
    ∀ (r : Nat),
      r < n →
        Obelisk.Readings.ConeReductions.uOfKrylov k n Kmat (Obelisk.Readings.ConeReductions.wOfRD k n Kmat w0 u) j r =
          u j r
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_u

/--
info: 'Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_w0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_w0

/--
info: Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_w0 {α : Type} [Lean.Grind.CommRing α] (k n : Nat)
  (Kmat : Nat → Nat → α) (w0 : Nat → α) (u : Nat → Nat → α) (r : Nat) :
  r < n →
    Obelisk.Readings.ConeReductions.w0OfKrylov k n Kmat (Obelisk.Readings.ConeReductions.wOfRD k n Kmat w0 u) r = w0 r
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.krylovToRD_rdToKrylov_w0

/--
info: 'Obelisk.Readings.ConeReductions.rdToKrylov_krylovToRD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.rdToKrylov_krylovToRD

/--
info: Obelisk.Readings.ConeReductions.rdToKrylov_krylovToRD {α : Type} [Lean.Grind.CommRing α] (k n : Nat)
  (Kmat w : Nat → Nat → α) (t : Nat) :
  t ≤ k →
    ∀ (r : Nat),
      r < n →
        Obelisk.Readings.ConeReductions.wOfRD k n Kmat (Obelisk.Readings.ConeReductions.w0OfKrylov k n Kmat w)
            (Obelisk.Readings.ConeReductions.uOfKrylov k n Kmat w) t r =
          w t r
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.rdToKrylov_krylovToRD

/--
info: 'Obelisk.Readings.ConeReductions.krylov_rowSpace_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.krylov_rowSpace_equiv

/--
info: Obelisk.Readings.ConeReductions.krylov_rowSpace_equiv {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat)
  (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α) (Φ : V → α) :
  (∃ (w : Nat → Nat → α), ∀ (v : V), Φ v = Obelisk.Readings.ConeReductions.evalKrylov k n R L w v) ↔
    ∃ (w0 : Nat → α), ∃ (u : Nat → Nat → α), ∀ (v : V), Φ v = Obelisk.Readings.ConeReductions.evalRD k n R L Kmat w0 u v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.krylov_rowSpace_equiv

/--
info: 'Obelisk.Readings.ConeReductions.krylov_linear_indep_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.krylov_linear_indep_equiv

/--
info: Obelisk.Readings.ConeReductions.krylov_linear_indep_equiv {α : Type} [Lean.Grind.CommRing α] {V : Type} (k n : Nat)
  (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α) :
  (∃ (w : Nat → Nat → α),
      (∃ (t : Nat), ∃ (r : Nat), t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ (v : V), Obelisk.Readings.ConeReductions.evalKrylov k n R L w v = 0) ↔
    ∃ (w0 : Nat → α),
      ∃ (u : Nat → Nat → α),
        ((∃ (r : Nat), r < n ∧ w0 r ≠ 0) ∨ ∃ (j : Nat), ∃ (r : Nat), j < k ∧ r < n ∧ u j r ≠ 0) ∧
          ∀ (v : V), Obelisk.Readings.ConeReductions.evalRD k n R L Kmat w0 u v = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.krylov_linear_indep_equiv

/--
info: def Obelisk.Readings.ConeReductions.coneKmat : Nat → Nat → Nat → Rat :=
fun (n m r : Nat) => Obelisk.Readings.ProductChannel.colK1D false n r m
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.coneKmat

/--
info: 'Obelisk.Readings.ConeReductions.matVecG_coneKmat_eq_K1D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.matVecG_coneKmat_eq_K1D

/--
info: Obelisk.Readings.ConeReductions.matVecG_coneKmat_eq_K1D (n : Nat) (a : Nat → Rat) (m : Nat) (hm : m < n) :
  Obelisk.Readings.ConeReductions.matVecG n (Obelisk.Readings.ConeReductions.coneKmat n) a m =
    Obelisk.Readings.ProductChannel.K1D false n a m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.matVecG_coneKmat_eq_K1D

/--
info: 'Obelisk.Readings.ConeReductions.defectOp_cone_eq_coneD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.defectOp_cone_eq_coneD

/--
info: Obelisk.Readings.ConeReductions.defectOp_cone_eq_coneD (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (m : Nat)
  (hm : m < n) :
  Obelisk.Readings.ConeReductions.defectOp (Obelisk.Readings.ProductChannel.finePooled n)
      (Obelisk.Readings.ProductChannel.L0 true n)
      (Obelisk.Readings.ConeReductions.matVecG n (Obelisk.Readings.ConeReductions.coneKmat n)) v m =
    Obelisk.Readings.Observability.coneD n v m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.defectOp_cone_eq_coneD

/--
info: 'Obelisk.Readings.ConeReductions.iterFn_L0_eq_iterOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.iterFn_L0_eq_iterOp

/--
info: Obelisk.Readings.ConeReductions.iterFn_L0_eq_iterOp (n j : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.iterFn (Obelisk.Readings.ProductChannel.L0 true n) j v =
    Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.iterFn_L0_eq_iterOp

/--
info: 'Obelisk.Readings.ConeReductions.cone_iter_R_L_recur' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_iter_R_L_recur

/--
info: Obelisk.Readings.ConeReductions.cone_iter_R_L_recur (n j : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (m : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) (j + 1) v) m =
    Obelisk.Readings.ProductChannel.K1D false n
        (Obelisk.Readings.ProductChannel.finePooled n
          (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v))
        m +
      Obelisk.Readings.Observability.coneD n
        (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_iter_R_L_recur

/--
info: 'Obelisk.Readings.ConeReductions.cone_iter_R_L_recur_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_iter_R_L_recur_two

/--
info: Obelisk.Readings.ConeReductions.cone_iter_R_L_recur_two (n j : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (m : Nat)
  (hm : m < n) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) (j + 2) v) m =
    Obelisk.Readings.ProductChannel.K1D false n
          (Obelisk.Readings.ProductChannel.K1D false n
            (Obelisk.Readings.ProductChannel.finePooled n
              (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v)))
          m +
        Obelisk.Readings.ProductChannel.K1D false n
          (Obelisk.Readings.Observability.coneD n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v))
          m +
      Obelisk.Readings.Observability.coneD n
        (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) (j + 1) v) m
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_iter_R_L_recur_two

/--
info: def Obelisk.Readings.ConeReductions.ConeBlindFlag : Nat → Nat → Obelisk.Readings.ProductChannel.Vec → Prop :=
fun (n k : Nat) (v : Obelisk.Readings.ProductChannel.Vec) =>
  ∀ (j : Nat),
    j ≤ k →
      ∀ (m : Nat),
        m < n →
          Obelisk.Readings.ProductChannel.finePooled n
              (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v) m =
            0
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.ConeBlindFlag

/--
info: 'Obelisk.Readings.ConeReductions.cone_blind_ker_D_step1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_blind_ker_D_step1

/--
info: Obelisk.Readings.ConeReductions.cone_blind_ker_D_step1 (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (hv : Obelisk.Readings.ConeReductions.ConeBlindFlag n 1 v) (m : Nat) :
  m < n → Obelisk.Readings.Observability.coneD n v m = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_blind_ker_D_step1

/--
info: 'Obelisk.Readings.ConeReductions.cone_blind_ker_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_blind_ker_D

/--
info: Obelisk.Readings.ConeReductions.cone_blind_ker_D (n k : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (hv : Obelisk.Readings.ConeReductions.ConeBlindFlag n k v) (j : Nat) :
  j < k →
    ∀ (m : Nat),
      m < n →
        Obelisk.Readings.Observability.coneD n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v) m =
          0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_blind_ker_D

/--
info: 'Obelisk.Readings.ConeReductions.cone_blindFlag_iff_R_and_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_blindFlag_iff_R_and_D

/--
info: Obelisk.Readings.ConeReductions.cone_blindFlag_iff_R_and_D (n k : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.ConeBlindFlag n k v ↔
    (∀ (m : Nat), m < n → Obelisk.Readings.ProductChannel.finePooled n v m = 0) ∧
      ∀ (j : Nat),
        j < k →
          ∀ (m : Nat),
            m < n →
              Obelisk.Readings.Observability.coneD n
                  (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v) m =
                0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_blindFlag_iff_R_and_D

/--
info: def Obelisk.Readings.ConeReductions.evalConeKrylov : Nat →
  Nat → (Nat → Nat → Rat) → Obelisk.Readings.ProductChannel.Vec → Rat :=
fun (k n : Nat) (w : Nat → Nat → Rat) (v : Obelisk.Readings.ProductChannel.Vec) =>
  Obelisk.Readings.ConeReductions.sumToG (k + 1) fun (t : Nat) =>
    Obelisk.Readings.ConeReductions.dotG n
      (Obelisk.Readings.ProductChannel.finePooled n
        (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) t v))
      (w t)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.evalConeKrylov

/--
info: def Obelisk.Readings.ConeReductions.evalConeRD : Nat →
  Nat → (Nat → Rat) → (Nat → Nat → Rat) → Obelisk.Readings.ProductChannel.Vec → Rat :=
fun (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat) (v : Obelisk.Readings.ProductChannel.Vec) =>
  Obelisk.Readings.ConeReductions.dotG n (Obelisk.Readings.ProductChannel.finePooled n v) w0 +
    Obelisk.Readings.ConeReductions.sumToG k fun (j : Nat) =>
      Obelisk.Readings.ConeReductions.dotG n
        (Obelisk.Readings.Observability.coneD n
          (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) j v))
        (u j)
-/
#guard_msgs in
#print Obelisk.Readings.ConeReductions.evalConeRD

/--
info: 'Obelisk.Readings.ConeReductions.evalConeKrylov_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.evalConeKrylov_eq

/--
info: Obelisk.Readings.ConeReductions.evalConeKrylov_eq (k n : Nat) (w : Nat → Nat → Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.evalConeKrylov k n w v =
    Obelisk.Readings.ConeReductions.evalKrylov k n (Obelisk.Readings.ProductChannel.finePooled n)
      (Obelisk.Readings.ProductChannel.L0 true n) w v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.evalConeKrylov_eq

/--
info: 'Obelisk.Readings.ConeReductions.evalConeRD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.evalConeRD_eq

/--
info: Obelisk.Readings.ConeReductions.evalConeRD_eq (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.evalConeRD k n w0 u v =
    Obelisk.Readings.ConeReductions.evalRD k n (Obelisk.Readings.ProductChannel.finePooled n)
      (Obelisk.Readings.ProductChannel.L0 true n) (Obelisk.Readings.ConeReductions.coneKmat n) w0 u v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.evalConeRD_eq

/--
info: 'Obelisk.Readings.ConeReductions.cone_krylov_span_in_RD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_krylov_span_in_RD

/--
info: Obelisk.Readings.ConeReductions.cone_krylov_span_in_RD (k n : Nat) (w : Nat → Nat → Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.evalConeKrylov k n w v =
    Obelisk.Readings.ConeReductions.evalConeRD k n
      (Obelisk.Readings.ConeReductions.w0OfKrylov k n (Obelisk.Readings.ConeReductions.coneKmat n) w)
      (Obelisk.Readings.ConeReductions.uOfKrylov k n (Obelisk.Readings.ConeReductions.coneKmat n) w) v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_krylov_span_in_RD

/--
info: 'Obelisk.Readings.ConeReductions.cone_RD_span_in_krylov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_RD_span_in_krylov

/--
info: Obelisk.Readings.ConeReductions.cone_RD_span_in_krylov (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ConeReductions.evalConeRD k n w0 u v =
    Obelisk.Readings.ConeReductions.evalConeKrylov k n
      (Obelisk.Readings.ConeReductions.wOfRD k n (Obelisk.Readings.ConeReductions.coneKmat n) w0 u) v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_RD_span_in_krylov

/--
info: 'Obelisk.Readings.ConeReductions.cone_krylov_rowSpace_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_krylov_rowSpace_equiv

/--
info: Obelisk.Readings.ConeReductions.cone_krylov_rowSpace_equiv (k n : Nat) (Φ : Obelisk.Readings.ProductChannel.Vec → Rat) :
  (∃ (w : Nat → Nat → Rat),
      ∀ (v : Obelisk.Readings.ProductChannel.Vec), Φ v = Obelisk.Readings.ConeReductions.evalConeKrylov k n w v) ↔
    ∃ (w0 : Nat → Rat),
      ∃ (u : Nat → Nat → Rat),
        ∀ (v : Obelisk.Readings.ProductChannel.Vec), Φ v = Obelisk.Readings.ConeReductions.evalConeRD k n w0 u v
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_krylov_rowSpace_equiv

/--
info: 'Obelisk.Readings.ConeReductions.cone_krylov_linear_indep_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeReductions.cone_krylov_linear_indep_equiv

/--
info: Obelisk.Readings.ConeReductions.cone_krylov_linear_indep_equiv (k n : Nat) :
  (∃ (w : Nat → Nat → Rat),
      (∃ (t : Nat), ∃ (r : Nat), t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ (v : Obelisk.Readings.ProductChannel.Vec), Obelisk.Readings.ConeReductions.evalConeKrylov k n w v = 0) ↔
    ∃ (w0 : Nat → Rat),
      ∃ (u : Nat → Nat → Rat),
        ((∃ (r : Nat), r < n ∧ w0 r ≠ 0) ∨ ∃ (j : Nat), ∃ (r : Nat), j < k ∧ r < n ∧ u j r ≠ 0) ∧
          ∀ (v : Obelisk.Readings.ProductChannel.Vec), Obelisk.Readings.ConeReductions.evalConeRD k n w0 u v = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeReductions.cone_krylov_linear_indep_equiv
