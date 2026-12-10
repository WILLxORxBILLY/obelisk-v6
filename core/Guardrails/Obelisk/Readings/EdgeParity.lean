import Obelisk.Readings.EdgeParity

/-! # Guard entries for `Obelisk.Readings.EdgeParity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/EdgeParity.lean` -/

/--
info: def Obelisk.EdgeParity.Walk : {V : Type} → (V → V → Prop) → Nat → V → V → Prop :=
fun {V : Type} (edge : V → V → Prop) (x : Nat) (x_1 x_2 : V) =>
  Nat.brecOn (motive := fun (x : Nat) => V → V → Prop) x (Obelisk.EdgeParity.Walk._f edge) x_1 x_2
-/
#guard_msgs in
#print Obelisk.EdgeParity.Walk

/--
info: 'Obelisk.EdgeParity.walk_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EdgeParity.walk_parity

/--
info: Obelisk.EdgeParity.walk_parity {V : Type} {edge : V → V → Prop} (side : V → Prop)
  (switches : ∀ (x y : V), edge x y → (side y ↔ ¬side x)) {m : Nat} {x y : V} (w : Obelisk.EdgeParity.Walk edge m x y) :
  (side y ↔ side x) ↔ m % 2 = 0
-/
#guard_msgs in
#check Obelisk.EdgeParity.walk_parity

/--
info: @[reducible] def Obelisk.EdgeParity.Bits : Nat → Type :=
fun (n : Nat) => { l : List Bool // l.length = n }
-/
#guard_msgs in
#print Obelisk.EdgeParity.Bits

/--
info: def Obelisk.EdgeParity.CubeEdge : {n : Nat} → Obelisk.EdgeParity.Bits n → Obelisk.EdgeParity.Bits n → Prop :=
fun {n : Nat} (x y : Obelisk.EdgeParity.Bits n) =>
  ∃ (pre : List Bool), ∃ (post : List Bool), ∃ (b : Bool), x.val = pre ++ b :: post ∧ y.val = pre ++ (!b) :: post
-/
#guard_msgs in
#print Obelisk.EdgeParity.CubeEdge

/--
info: def Obelisk.EdgeParity.OddWeight : {n : Nat} → Obelisk.EdgeParity.Bits n → Prop :=
fun {n : Nat} (x : Obelisk.EdgeParity.Bits n) => List.count true x.val % 2 = 1
-/
#guard_msgs in
#print Obelisk.EdgeParity.OddWeight

/--
info: 'Obelisk.EdgeParity.cube_walk_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EdgeParity.cube_walk_parity

/--
info: Obelisk.EdgeParity.cube_walk_parity {n m : Nat} {x y : Obelisk.EdgeParity.Bits n}
  (w : Obelisk.EdgeParity.Walk Obelisk.EdgeParity.CubeEdge m x y) :
  (Obelisk.EdgeParity.OddWeight y ↔ Obelisk.EdgeParity.OddWeight x) ↔ m % 2 = 0
-/
#guard_msgs in
#check Obelisk.EdgeParity.cube_walk_parity

/--
info: def Obelisk.EdgeParity.MirrorEdge : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p q : Obelisk.Pt α Θ) =>
  (Obelisk.InStrictExterior p ∨ Obelisk.InStrictInterior p) ∧ q = Obelisk.swap p
-/
#guard_msgs in
#print Obelisk.EdgeParity.MirrorEdge

/--
info: 'Obelisk.EdgeParity.mirror_walk_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EdgeParity.mirror_walk_parity

/--
info: Obelisk.EdgeParity.mirror_walk_parity {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {m : Nat} {p q : Obelisk.Pt α Θ}
  (w : Obelisk.EdgeParity.Walk Obelisk.EdgeParity.MirrorEdge m p q) :
  (Obelisk.InStrictExterior q ↔ Obelisk.InStrictExterior p) ↔ m % 2 = 0
-/
#guard_msgs in
#check Obelisk.EdgeParity.mirror_walk_parity

/--
info: 'Obelisk.EdgeParity.interface_obstructs_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EdgeParity.interface_obstructs_flip

/--
info: Obelisk.EdgeParity.interface_obstructs_flip {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (label : Obelisk.Pt α Θ → Bool) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.OnLateralInterface p) : label (Obelisk.swap p) ≠ !label p
-/
#guard_msgs in
#check Obelisk.EdgeParity.interface_obstructs_flip
