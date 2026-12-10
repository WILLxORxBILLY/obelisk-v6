import Obelisk.SlopeFamily

/-! # Guard entries for `Obelisk.SlopeFamily`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The cone at every slope — `Obelisk/SlopeFamily.lean` -/

/--
info: def Obelisk.Slope.radial : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m : α) (p : Obelisk.Pt α Θ) => { r := m * (1 - p.h), θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.Slope.radial

/--
info: def Obelisk.Slope.vertical : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (k : α) (p : Obelisk.Pt α Θ) => { r := p.r, θ := p.θ, h := 1 - k * p.r }
-/
#guard_msgs in
#print Obelisk.Slope.vertical

/--
info: def Obelisk.Slope.cone : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.cone

/--
info: def Obelisk.Slope.cell : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m k : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧
    p.h < 1 ∧
      m * (1 - p.h) ≤ p.r ∧
        Obelisk.Slope.cone m (Obelisk.Slope.radial m p) ∧ Obelisk.Slope.cone m (Obelisk.Slope.vertical k p)
-/
#guard_msgs in
#print Obelisk.Slope.cell

/--
info: def Obelisk.Slope.slopeSwap : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (p : Obelisk.Pt α Θ) =>
  { r := m * (1 - p.h), θ := p.θ, h := 1 - k * p.r }
-/
#guard_msgs in
#print Obelisk.Slope.slopeSwap

/--
info: def Obelisk.Slope.fromDepths : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m x y : α) (θ : Θ) => { r := m * y, θ := θ, h := 1 - x }
-/
#guard_msgs in
#print Obelisk.Slope.fromDepths

/--
info: 'Obelisk.Slope.cell_depths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cell_depths

/--
info: Obelisk.Slope.cell_depths {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cell m k p ↔ 0 < 1 - p.h ∧ 1 - p.h ≤ k * p.r ∧ k * p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.Slope.cell_depths

/--
info: 'Obelisk.Slope.pair_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.pair_bijection

/--
info: Obelisk.Slope.pair_bijection {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) (x y : α) (θ : Θ) :
  Obelisk.Slope.fromDepths m (1 - p.h) (k * p.r) p.θ = p ∧
    (1 - (Obelisk.Slope.fromDepths m x y θ).h, k * (Obelisk.Slope.fromDepths m x y θ).r,
        (Obelisk.Slope.fromDepths m x y θ).θ) =
      (x, y, θ)
-/
#guard_msgs in
#check Obelisk.Slope.pair_bijection

/--
info: 'Obelisk.Slope.slopeSwap_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_involution

/--
info: Obelisk.Slope.slopeSwap_involution {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) : Obelisk.Slope.slopeSwap m k (Obelisk.Slope.slopeSwap m k p) = p
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_involution

/--
info: 'Obelisk.Slope.arm_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.arm_ratio

/--
info: Obelisk.Slope.arm_ratio {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  p.r - (Obelisk.Slope.radial m p).r = m * (p.h - (Obelisk.Slope.vertical k p).h)
-/
#guard_msgs in
#check Obelisk.Slope.arm_ratio

/--
info: 'Obelisk.Slope.cancel_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cancel_positive

/--
info: Obelisk.Slope.cancel_positive {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (hb : 0 < b) (zero : a * b = 0) : a = 0
-/
#guard_msgs in
#check Obelisk.Slope.cancel_positive

/--
info: 'Obelisk.Slope.equal_arms_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.equal_arms_iff

/--
info: Obelisk.Slope.equal_arms_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ),
      Obelisk.Slope.cell m k p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical k p).h) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.equal_arms_iff

/--
info: 'Obelisk.Slope.canonical_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.canonical_cells_iff

/--
info: Obelisk.Slope.canonical_cells_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.cell m k p ↔ Obelisk.IsCell p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.canonical_cells_iff

/--
info: 'Obelisk.Slope.slopeSwap_depths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_depths

/--
info: Obelisk.Slope.slopeSwap_depths {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  1 - (Obelisk.Slope.slopeSwap m k p).h = k * p.r ∧ k * (Obelisk.Slope.slopeSwap m k p).r = 1 - p.h
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_depths

/--
info: 'Obelisk.Slope.equal_arms_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.equal_arms_rational

/--
info: Obelisk.Slope.equal_arms_rational {Θ : Type} (m : Rat) (hm : 0 < m) (θ : Θ) :
  (∀ (p : Obelisk.Pt Rat Θ),
      Obelisk.Slope.cell m m⁻¹ p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical m⁻¹ p).h) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.equal_arms_rational

/--
info: def Obelisk.Slope.strictOuter : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m k : α) (p : Obelisk.Pt α Θ) =>
  Obelisk.Slope.cell m k p ∧ m * (1 - p.h) < p.r
-/
#guard_msgs in
#print Obelisk.Slope.strictOuter

/--
info: def Obelisk.Slope.strictInner : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.strictInner

/--
info: 'Obelisk.Slope.slopeSwap_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_exchanges

/--
info: Obelisk.Slope.slopeSwap_exchanges {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  (Obelisk.Slope.strictOuter m k p ↔ Obelisk.Slope.strictInner m (Obelisk.Slope.slopeSwap m k p)) ∧
    (Obelisk.Slope.strictInner m p ↔ Obelisk.Slope.strictOuter m k (Obelisk.Slope.slopeSwap m k p))
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_exchanges
