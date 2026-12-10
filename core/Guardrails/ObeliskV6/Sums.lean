import ObeliskV6.Sums

/-! # Guard entries for `ObeliskV6.Sums`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Sums — `ObeliskV6/Sums.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Sums.S.eq_1 : ∀ {α : Type} [inst : Lean.Grind.CommRing α] (x : Nat → α),
  ObeliskV6.Sums.S 0 x = 0
@[backward_defeq] theorem ObeliskV6.Sums.S.eq_2 : ∀ {α : Type} [inst : Lean.Grind.CommRing α] (x : Nat → α) (k : Nat),
  ObeliskV6.Sums.S k.succ x = ObeliskV6.Sums.S k x + x k
-/
#guard_msgs in
#print equations ObeliskV6.Sums.S

/--
info: def ObeliskV6.Sums.lift : {α : Type} → [Lean.Grind.CommRing α] → (n : Nat) → (Fin n → α) → Nat → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Fin n → α) (i : Nat) => if h : i < n then f ⟨i, h⟩ else 0
-/
#guard_msgs in
#print ObeliskV6.Sums.lift

/--
info: def ObeliskV6.Sums.fsum : {α : Type} → [Lean.Grind.CommRing α] → (n : Nat) → (Fin n → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Fin n → α) => ObeliskV6.Sums.S n (ObeliskV6.Sums.lift n f)
-/
#guard_msgs in
#print ObeliskV6.Sums.fsum

/--
info: 'ObeliskV6.Sums.S_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_rot

/--
info: ObeliskV6.Sums.S_rot {α : Type} [Lean.Grind.CommRing α] (n : Nat) (hn : 0 < n) (f : Nat → α) (k : Nat) :
  (ObeliskV6.Sums.S n fun (i : Nat) => f ((i + k) % n)) = ObeliskV6.Sums.S n f
-/
#guard_msgs in
#check ObeliskV6.Sums.S_rot

/--
info: 'ObeliskV6.Sums.fsum_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_shift

/--
info: ObeliskV6.Sums.fsum_shift {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f : Fin n → α) (k : Fin n) :
  (ObeliskV6.Sums.fsum n fun (b : Fin n) => f (b + k)) = ObeliskV6.Sums.fsum n f
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_shift

/--
info: 'ObeliskV6.Sums.fsum_dvd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_dvd

/--
info: ObeliskV6.Sums.fsum_dvd {n : Nat} (k : Int) (f : Fin n → Int) (hf : ∀ (b : Fin n), k ∣ f b) :
  k ∣ ObeliskV6.Sums.fsum n f
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_dvd

/--
info: 'ObeliskV6.Sums.fsum_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_cast

/--
info: ObeliskV6.Sums.fsum_cast {n : Nat} (f : Fin n → Int) :
  (↑(ObeliskV6.Sums.fsum n f) : Rat) = ObeliskV6.Sums.fsum n fun (b : Fin n) => (↑(f b) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_cast

/-! ## ObeliskV6.Sums — `ObeliskV6/Sums.lean` -/

/--
info: def ObeliskV6.Sums.S : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x ObeliskV6.Sums.S._f x_1
-/
#guard_msgs in
#print ObeliskV6.Sums.S

/--
info: 'ObeliskV6.Sums.S_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_succ

/--
info: ObeliskV6.Sums.S_succ {α : Type} [Lean.Grind.CommRing α] (k : Nat) (f : Nat → α) :
  ObeliskV6.Sums.S (k + 1) f = ObeliskV6.Sums.S k f + f k
-/
#guard_msgs in
#check ObeliskV6.Sums.S_succ

/--
info: 'ObeliskV6.Sums.S_ext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_ext

/--
info: ObeliskV6.Sums.S_ext {α : Type} [Lean.Grind.CommRing α] {k : Nat} {f g : Nat → α} (h : ∀ (i : Nat), i < k → f i = g i) :
  ObeliskV6.Sums.S k f = ObeliskV6.Sums.S k g
-/
#guard_msgs in
#check ObeliskV6.Sums.S_ext

/--
info: 'ObeliskV6.Sums.S_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_add

/--
info: ObeliskV6.Sums.S_add {α : Type} [Lean.Grind.CommRing α] (k : Nat) (f g : Nat → α) :
  (ObeliskV6.Sums.S k fun (i : Nat) => f i + g i) = ObeliskV6.Sums.S k f + ObeliskV6.Sums.S k g
-/
#guard_msgs in
#check ObeliskV6.Sums.S_add

/--
info: 'ObeliskV6.Sums.S_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_sub

/--
info: ObeliskV6.Sums.S_sub {α : Type} [Lean.Grind.CommRing α] (k : Nat) (f g : Nat → α) :
  (ObeliskV6.Sums.S k fun (i : Nat) => f i - g i) = ObeliskV6.Sums.S k f - ObeliskV6.Sums.S k g
-/
#guard_msgs in
#check ObeliskV6.Sums.S_sub

/--
info: 'ObeliskV6.Sums.S_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_mul

/--
info: ObeliskV6.Sums.S_mul {α : Type} [Lean.Grind.CommRing α] (k : Nat) (c : α) (f : Nat → α) :
  (ObeliskV6.Sums.S k fun (i : Nat) => c * f i) = c * ObeliskV6.Sums.S k f
-/
#guard_msgs in
#check ObeliskV6.Sums.S_mul

/--
info: 'ObeliskV6.Sums.S_succ_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_succ_left

/--
info: ObeliskV6.Sums.S_succ_left {α : Type} [Lean.Grind.CommRing α] (m : Nat) (f : Nat → α) :
  ObeliskV6.Sums.S (m + 1) f = f 0 + ObeliskV6.Sums.S m fun (i : Nat) => f (i + 1)
-/
#guard_msgs in
#check ObeliskV6.Sums.S_succ_left

/--
info: 'ObeliskV6.Sums.S_rot1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.S_rot1

/--
info: ObeliskV6.Sums.S_rot1 {α : Type} [Lean.Grind.CommRing α] (m : Nat) (f : Nat → α) :
  (ObeliskV6.Sums.S (m + 1) fun (i : Nat) => f ((i + 1) % (m + 1))) = ObeliskV6.Sums.S (m + 1) f
-/
#guard_msgs in
#check ObeliskV6.Sums.S_rot1

/--
info: 'ObeliskV6.Sums.lift_pt' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.lift_pt

/--
info: ObeliskV6.Sums.lift_pt {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
  ObeliskV6.Sums.lift n f i = f ⟨i, hi⟩
-/
#guard_msgs in
#check ObeliskV6.Sums.lift_pt

/--
info: 'ObeliskV6.Sums.fsum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_add

/--
info: ObeliskV6.Sums.fsum_add {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f g : Fin n → α) :
  (ObeliskV6.Sums.fsum n fun (b : Fin n) => f b + g b) = ObeliskV6.Sums.fsum n f + ObeliskV6.Sums.fsum n g
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_add

/--
info: 'ObeliskV6.Sums.fsum_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_sub

/--
info: ObeliskV6.Sums.fsum_sub {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f g : Fin n → α) :
  (ObeliskV6.Sums.fsum n fun (b : Fin n) => f b - g b) = ObeliskV6.Sums.fsum n f - ObeliskV6.Sums.fsum n g
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_sub

/--
info: 'ObeliskV6.Sums.fsum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fsum_mul

/--
info: ObeliskV6.Sums.fsum_mul {α : Type} [Lean.Grind.CommRing α] {n : Nat} (c : α) (f : Fin n → α) :
  (ObeliskV6.Sums.fsum n fun (b : Fin n) => c * f b) = c * ObeliskV6.Sums.fsum n f
-/
#guard_msgs in
#check ObeliskV6.Sums.fsum_mul

/--
info: 'ObeliskV6.Sums.fadd_comm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Sums.fadd_comm

/--
info: ObeliskV6.Sums.fadd_comm {n : Nat} (a b : Fin n) : a + b = b + a
-/
#guard_msgs in
#check ObeliskV6.Sums.fadd_comm
