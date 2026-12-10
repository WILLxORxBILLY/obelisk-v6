import Obelisk.Readings.CellTouching

/-! # Guard entries for `Obelisk.Readings.CellTouching`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: which cells touch, and what the commutator cone then says — `Obelisk/Readings/CellTouching.lean` -/

/--
info: def Obelisk.Readings.CellTouching.withDepths : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) => { r := v, θ := θ, h := 1 - u }
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.withDepths

/--
info: 'Obelisk.Readings.CellTouching.x_withDepths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.x_withDepths

/--
info: Obelisk.Readings.CellTouching.x_withDepths {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) :
  Obelisk.ThreeOrders.x (Obelisk.Readings.CellTouching.withDepths u v θ) = u
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.x_withDepths

/--
info: 'Obelisk.Readings.CellTouching.y_withDepths' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.y_withDepths

/--
info: Obelisk.Readings.CellTouching.y_withDepths {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) :
  Obelisk.ThreeOrders.y (Obelisk.Readings.CellTouching.withDepths u v θ) = v
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.y_withDepths

/--
info: def Obelisk.Readings.CellTouching.Overlap : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y q ∧ Obelisk.ThreeOrders.x q ≤ Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.Overlap

/--
info: def Obelisk.Readings.CellTouching.ShareLevel : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      (Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.x q ∨ Obelisk.ThreeOrders.y p = Obelisk.ThreeOrders.y q)
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.ShareLevel

/--
info: 'Obelisk.Readings.CellTouching.withDepths_isCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.withDepths_isCell

/--
info: Obelisk.Readings.CellTouching.withDepths_isCell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (θ : Θ) :
  Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths u v θ) ↔ 0 < u ∧ u ≤ v ∧ v ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.withDepths_isCell

/--
info: 'Obelisk.Readings.CellTouching.overlap_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_two_steps

/--
info: Obelisk.Readings.CellTouching.overlap_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (hq : Obelisk.IsCell q) :
  ∃ (r : Obelisk.Pt α Θ), Obelisk.Readings.CellTouching.Overlap p r ∧ Obelisk.Readings.CellTouching.Overlap r q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_two_steps

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_two_steps

/--
info: Obelisk.Readings.CellTouching.shareLevel_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (hq : Obelisk.IsCell q) :
  ∃ (r : Obelisk.Pt α Θ), Obelisk.Readings.CellTouching.ShareLevel p r ∧ Obelisk.Readings.CellTouching.ShareLevel r q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_two_steps

/--
info: 'Obelisk.Readings.CellTouching.ball_two_of_two_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.ball_two_of_two_steps

/--
info: Obelisk.Readings.CellTouching.ball_two_of_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  (adj : Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop)
  (two : ∀ (p q : Obelisk.Pt α Θ), Obelisk.IsCell p → Obelisk.IsCell q → ∃ (r : Obelisk.Pt α Θ), adj p r ∧ adj r q)
  (X : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ)
  (hq : Obelisk.IsCell q) : Obelisk.Readings.Locality.ball adj 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.ball_two_of_two_steps

/--
info: 'Obelisk.Readings.CellTouching.overlap_ball_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_ball_two

/--
info: Obelisk.Readings.CellTouching.overlap_ball_two {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p)
  (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ) (hq : Obelisk.IsCell q) :
  Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.Overlap 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_ball_two

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_ball_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_ball_two

/--
info: Obelisk.Readings.CellTouching.shareLevel_ball_two {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X : Obelisk.Pt α Θ → Prop)
  (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ) (hq : Obelisk.IsCell q) :
  Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.ShareLevel 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_ball_two

/--
info: 'Obelisk.Readings.CellTouching.no_cone_of_two_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.no_cone_of_two_steps

/--
info: Obelisk.Readings.CellTouching.no_cone_of_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  (adj : Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop)
  (two : ∀ (p q : Obelisk.Pt α Θ), Obelisk.IsCell p → Obelisk.IsCell q → ∃ (r : Obelisk.Pt α Θ), adj p r ∧ adj r q)
  (X Y : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar : ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball adj k X s ∧ Y s)) (q : Obelisk.Pt α Θ) :
  Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.no_cone_of_two_steps

/--
info: 'Obelisk.Readings.CellTouching.overlap_no_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_no_cone

/--
info: Obelisk.Readings.CellTouching.overlap_no_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X Y : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p)
  (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar : ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.Overlap k X s ∧ Y s))
  (q : Obelisk.Pt α Θ) : Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_no_cone

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_no_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_no_cone

/--
info: Obelisk.Readings.CellTouching.shareLevel_no_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X Y : Obelisk.Pt α Θ → Prop)
  (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar :
    ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.ShareLevel k X s ∧ Y s))
  (q : Obelisk.Pt α Θ) : Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_no_cone

/--
info: 'Obelisk.Readings.CellTouching.overlap_not_one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_not_one_step

/--
info: Obelisk.Readings.CellTouching.overlap_not_one_step :
  Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ()) ∧
    Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ()) ∧
      ¬Obelisk.Readings.CellTouching.Overlap (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ())
          (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_not_one_step

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_not_one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_not_one_step

/--
info: Obelisk.Readings.CellTouching.shareLevel_not_one_step :
  ¬Obelisk.Readings.CellTouching.ShareLevel (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ())
      (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_not_one_step

/--
info: def Obelisk.Readings.CellTouching.GridNear : Nat × Nat → Nat × Nat → Prop :=
fun (u v : Nat × Nat) => u.fst ≤ v.fst + 1 ∧ v.fst ≤ u.fst + 1 ∧ u.snd ≤ v.snd + 1 ∧ v.snd ≤ u.snd + 1
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.GridNear

/--
info: 'Obelisk.Readings.CellTouching.grid_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.grid_ball

/--
info: Obelisk.Readings.CellTouching.grid_ball (u : Nat × Nat) (k : Nat) (v : Nat × Nat)
  (h : Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.GridNear k (fun (x : Nat × Nat) => x = u) v) :
  v.fst ≤ u.fst + k ∧ u.fst ≤ v.fst + k ∧ v.snd ≤ u.snd + k ∧ u.snd ≤ v.snd + k
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.grid_ball

/--
info: 'Obelisk.Readings.CellTouching.grid_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.grid_cone_commutes

/--
info: Obelisk.Readings.CellTouching.grid_cone_commutes {Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra (Nat × Nat) Op)
  (H : List (Op × (Nat × Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat × Nat → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal Obelisk.Readings.CellTouching.GridNear t.snd)
  (a b : Op) (u : Nat × Nat) (Y : Nat × Nat → Prop) (ha : A.SuppIn a fun (x : Nat × Nat) => x = u) (hb : A.SuppIn b Y)
  (k : Nat)
  (hfar : ∀ (v : Nat × Nat), Y v → u.fst + k < v.fst ∨ v.fst + k < u.fst ∨ u.snd + k < v.snd ∨ v.snd + k < u.snd) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.grid_cone_commutes
