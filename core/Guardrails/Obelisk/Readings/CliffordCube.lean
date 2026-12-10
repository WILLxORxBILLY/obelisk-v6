import Obelisk.Readings.CliffordCube

/-! # Guard entries for `Obelisk.Readings.CliffordCube`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/CliffordCube.lean` -/

/--
info: def Obelisk.CliffordCube.Word : Nat → Type :=
fun (x : Nat) => Nat.brecOn x Obelisk.CliffordCube.Word._f
-/
#guard_msgs in
#print Obelisk.CliffordCube.Word

/--
info: @[reducible] def Obelisk.CliffordCube.State : Type → Nat → Type :=
fun (α : Type) (n : Nat) => Obelisk.CliffordCube.Word n → α
-/
#guard_msgs in
#print Obelisk.CliffordCube.State

/--
info: def Obelisk.CliffordCube.combine : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} →
      α → Obelisk.CliffordCube.State α n → α → Obelisk.CliffordCube.State α n → Obelisk.CliffordCube.State α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a : α) (f : Obelisk.CliffordCube.State α n) (b : α)
    (g : Obelisk.CliffordCube.State α n) (x : Obelisk.CliffordCube.Word n) =>
  a * f x + b * g x
-/
#guard_msgs in
#print Obelisk.CliffordCube.combine

/--
info: def Obelisk.CliffordCube.part : {α : Type} →
  {n : Nat} → Obelisk.CliffordCube.State α (n + 1) → Bool → Obelisk.CliffordCube.State α n :=
fun {α : Type} {n : Nat} (f : Obelisk.CliffordCube.State α (n + 1)) (bit : Bool) (x : Obelisk.CliffordCube.Word n) =>
  f (bit, x)
-/
#guard_msgs in
#print Obelisk.CliffordCube.part

/--
info: def Obelisk.CliffordCube.dot : {α : Type} →
  [Lean.Grind.Field α] → (n : Nat) → Obelisk.CliffordCube.State α n → Obelisk.CliffordCube.State α n → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 x_2 : Obelisk.CliffordCube.State α x) =>
  Nat.brecOn (motive := fun (x : Nat) => Obelisk.CliffordCube.State α x → Obelisk.CliffordCube.State α x → α) x
    Obelisk.CliffordCube.dot._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.CliffordCube.dot

/--
info: def Obelisk.CliffordCube.normSq : {α : Type} → [Lean.Grind.Field α] → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (x : List α) => List.brecOn x Obelisk.CliffordCube.normSq._f
-/
#guard_msgs in
#print Obelisk.CliffordCube.normSq

/--
info: def Obelisk.CliffordCube.action : {α : Type} →
  [Lean.Grind.Field α] → (v : List α) → Obelisk.CliffordCube.State α v.length → Obelisk.CliffordCube.State α v.length :=
fun {α : Type} [Lean.Grind.Field α] (x : List α) (x_1 : Obelisk.CliffordCube.State α x.length)
    (x_2 : Obelisk.CliffordCube.Word x.length) =>
  List.brecOn (motive := fun (x : List α) =>
    Obelisk.CliffordCube.State α x.length → Obelisk.CliffordCube.Word x.length → α) x Obelisk.CliffordCube.action._f x_1
    x_2
-/
#guard_msgs in
#print Obelisk.CliffordCube.action

/--
info: 'Obelisk.CliffordCube.action_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.CliffordCube.action_linear

/--
info: Obelisk.CliffordCube.action_linear {α : Type} [Lean.Grind.Field α] (v : List α) (a b : α)
  (f g : Obelisk.CliffordCube.State α v.length) :
  Obelisk.CliffordCube.action v (Obelisk.CliffordCube.combine a f b g) =
    Obelisk.CliffordCube.combine a (Obelisk.CliffordCube.action v f) b (Obelisk.CliffordCube.action v g)
-/
#guard_msgs in
#check Obelisk.CliffordCube.action_linear

/--
info: 'Obelisk.CliffordCube.action_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.CliffordCube.action_square

/--
info: Obelisk.CliffordCube.action_square {α : Type} [Lean.Grind.Field α] (v : List α)
  (f : Obelisk.CliffordCube.State α v.length) (x : Obelisk.CliffordCube.Word v.length) :
  Obelisk.CliffordCube.action v (Obelisk.CliffordCube.action v f) x = Obelisk.CliffordCube.normSq v * f x
-/
#guard_msgs in
#check Obelisk.CliffordCube.action_square

/--
info: 'Obelisk.CliffordCube.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.CliffordCube.dot_comm

/--
info: Obelisk.CliffordCube.dot_comm {α : Type} [Lean.Grind.Field α] (n : Nat) (f g : Obelisk.CliffordCube.State α n) :
  Obelisk.CliffordCube.dot n f g = Obelisk.CliffordCube.dot n g f
-/
#guard_msgs in
#check Obelisk.CliffordCube.dot_comm

/--
info: 'Obelisk.CliffordCube.dot_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.CliffordCube.dot_combine

/--
info: Obelisk.CliffordCube.dot_combine {α : Type} [Lean.Grind.Field α] (n : Nat) (f g h : Obelisk.CliffordCube.State α n)
  (a b : α) :
  Obelisk.CliffordCube.dot n (Obelisk.CliffordCube.combine a f b g) h =
    a * Obelisk.CliffordCube.dot n f h + b * Obelisk.CliffordCube.dot n g h
-/
#guard_msgs in
#check Obelisk.CliffordCube.dot_combine

/--
info: 'Obelisk.CliffordCube.action_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.CliffordCube.action_symmetric

/--
info: Obelisk.CliffordCube.action_symmetric {α : Type} [Lean.Grind.Field α] (v : List α)
  (f g : Obelisk.CliffordCube.State α v.length) :
  Obelisk.CliffordCube.dot v.length (Obelisk.CliffordCube.action v f) g =
    Obelisk.CliffordCube.dot v.length (Obelisk.CliffordCube.action v g) f
-/
#guard_msgs in
#check Obelisk.CliffordCube.action_symmetric
