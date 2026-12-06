import ObeliskV6.Sums

/-! # Guardrails for the layer `Sums`. See `Guardrails.lean` for the rules. -/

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
