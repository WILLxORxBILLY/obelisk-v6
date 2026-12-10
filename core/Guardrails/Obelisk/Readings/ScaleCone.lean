import Obelisk.Readings.ScaleCone

/-! # Guard entries for `Obelisk.Readings.ScaleCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: a cone in scale, from a touching ratio — `Obelisk/Readings/ScaleCone.lean` -/

/--
info: def Obelisk.Readings.ScaleCone.RatioNear : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (ρ : α) (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      Obelisk.ThreeOrders.x p ≤ ρ * Obelisk.ThreeOrders.x q ∧
        Obelisk.ThreeOrders.x q ≤ ρ * Obelisk.ThreeOrders.x p ∧
          Obelisk.ThreeOrders.y p ≤ ρ * Obelisk.ThreeOrders.y q ∧ Obelisk.ThreeOrders.y q ≤ ρ * Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#print Obelisk.Readings.ScaleCone.RatioNear

/--
info: 'Obelisk.Readings.ScaleCone.x_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.x_contract

/--
info: Obelisk.Readings.ScaleCone.x_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.x (Obelisk.contract c p) = c * Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.x_contract

/--
info: 'Obelisk.Readings.ScaleCone.y_contract' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.y_contract

/--
info: Obelisk.Readings.ScaleCone.y_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.y (Obelisk.contract c p) = c * Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.y_contract

/--
info: 'Obelisk.Readings.ScaleCone.ratioNear_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratioNear_contract

/--
info: Obelisk.Readings.ScaleCone.ratioNear_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ c : α) (c0 : 0 < c) (p q : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell (Obelisk.contract c p)) (hq : Obelisk.IsCell (Obelisk.contract c q))
  (h : Obelisk.Readings.ScaleCone.RatioNear ρ p q) :
  Obelisk.Readings.ScaleCone.RatioNear ρ (Obelisk.contract c p) (Obelisk.contract c q)
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratioNear_contract

/--
info: def Obelisk.Readings.ScaleCone.Within : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (f : α) (p q : Obelisk.Pt α Θ) =>
  Obelisk.ThreeOrders.x q ≤ f * Obelisk.ThreeOrders.x p ∧
    Obelisk.ThreeOrders.x p ≤ f * Obelisk.ThreeOrders.x q ∧
      Obelisk.ThreeOrders.y q ≤ f * Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p ≤ f * Obelisk.ThreeOrders.y q
-/
#guard_msgs in
#print Obelisk.Readings.ScaleCone.Within

/--
info: 'Obelisk.Readings.ScaleCone.ball_cells' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ball_cells

/--
info: Obelisk.Readings.ScaleCone.ball_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (ρ : α) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell p) (k : Nat) (q : Obelisk.Pt α Θ)
  (h :
    Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q) :
  Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ball_cells

/--
info: 'Obelisk.Readings.ScaleCone.ratio_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_ball

/--
info: Obelisk.Readings.ScaleCone.ratio_ball {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ : α) (hρ : 1 ≤ ρ) (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (k : Nat) (q : Obelisk.Pt α Θ)
  (h :
    Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q) :
  Obelisk.Readings.ScaleCone.Within (ρ ^ k) p q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_ball

/--
info: 'Obelisk.Readings.ScaleCone.ratio_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_cone_commutes

/--
info: Obelisk.Readings.ScaleCone.ratio_cone_commutes {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {Op : Type} (ρ : α) (hρ : 1 ≤ ρ)
  (A : Obelisk.Readings.Locality.LocalAlgebra (Obelisk.Pt α Θ) Op) (H : List (Op × (Obelisk.Pt α Θ → Prop)))
  (hH :
    ∀ (t : Op × (Obelisk.Pt α Θ → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal (Obelisk.Readings.ScaleCone.RatioNear ρ) t.snd)
  (a b : Op) (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) (Y : Obelisk.Pt α Θ → Prop)
  (ha : A.SuppIn a fun (x : Obelisk.Pt α Θ) => x = p) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (q : Obelisk.Pt α Θ), Y q → ¬Obelisk.Readings.ScaleCone.Within (ρ ^ k) p q) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_cone_commutes

/--
info: 'Obelisk.Readings.ScaleCone.ratio_apex_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_apex_unreachable

/--
info: Obelisk.Readings.ScaleCone.ratio_apex_unreachable {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ : α) (hρ : 1 ≤ ρ) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell p) (k : Nat) (q : Obelisk.Pt α Θ)
  (hq : ρ ^ k * Obelisk.ThreeOrders.x q < Obelisk.ThreeOrders.x p) :
  ¬Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_apex_unreachable

/--
info: 'Obelisk.Readings.ScaleCone.ratio_two_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_two_far

/--
info: Obelisk.Readings.ScaleCone.ratio_two_far :
  ¬Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear 2) 2
      (fun (x : Obelisk.Pt Rat Unit) => x = Obelisk.Readings.CellTouching.withDepths (1 / 2) 1 ())
      (Obelisk.Readings.CellTouching.withDepths (1 / 16) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_two_far
