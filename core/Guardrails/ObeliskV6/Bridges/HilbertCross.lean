import ObeliskV6.Bridges.HilbertCross

/-! # Guard entries for `ObeliskV6.Bridges.HilbertCross`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.HilbertCross — `core/ObeliskV6/Bridges/HilbertCross.lean` -/

/--
info: def ObeliskV6.Bridges.HilbertCross.lor : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n → α :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  a.t * b.t - ObeliskV6.Bridges.SpinFactor.dot n a.v b.v
-/
#guard_msgs in
#print ObeliskV6.Bridges.HilbertCross.lor

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_self

/--
info: ObeliskV6.Bridges.HilbertCross.lor_self {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.lor a a = ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_self

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_comm

/--
info: ObeliskV6.Bridges.HilbertCross.lor_comm {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.lor a b = ObeliskV6.Bridges.HilbertCross.lor b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_comm

/--
info: def ObeliskV6.Bridges.HilbertCross.line : {α : Type} →
  [Lean.Grind.Field α] →
    {n : Nat} →
      ObeliskV6.Bridges.SpinFactor.SF α n →
        ObeliskV6.Bridges.SpinFactor.SF α n → α → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) =>
  { t := a.t + l * b.t, v := fun (i : Fin n) => a.v i + l * b.v i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.HilbertCross.line

/--
info: 'ObeliskV6.Bridges.HilbertCross.norm_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.norm_line

/--
info: ObeliskV6.Bridges.HilbertCross.norm_line {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l) =
    ObeliskV6.Bridges.SpinFactor.norm a + 2 * l * ObeliskV6.Bridges.HilbertCross.lor a b +
      l * l * ObeliskV6.Bridges.SpinFactor.norm b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.norm_line

/--
info: 'ObeliskV6.Bridges.HilbertCross.crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.crossings

/--
info: ObeliskV6.Bridges.HilbertCross.crossings {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l₁ l₂ : α) (h12 : l₁ ≠ l₂)
  (h1 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₁) = 0)
  (h2 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₂) = 0) :
  l₁ * l₂ * ObeliskV6.Bridges.SpinFactor.norm b = ObeliskV6.Bridges.SpinFactor.norm a ∧
    (l₁ + l₂) * ObeliskV6.Bridges.SpinFactor.norm b = -2 * ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.crossings

/--
info: def ObeliskV6.Bridges.HilbertCross.hc : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n → α :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  4 * ObeliskV6.Bridges.HilbertCross.lor a b * ObeliskV6.Bridges.HilbertCross.lor a b /
    (ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.norm b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.HilbertCross.hc

/--
info: 'ObeliskV6.Bridges.HilbertCross.cross_ratio_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.cross_ratio_law

/--
info: ObeliskV6.Bridges.HilbertCross.cross_ratio_law {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l₁ l₂ : α) (ha : ObeliskV6.Bridges.SpinFactor.norm a ≠ 0)
  (hb : ObeliskV6.Bridges.SpinFactor.norm b ≠ 0) (h12 : l₁ ≠ l₂)
  (h1 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₁) = 0)
  (h2 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₂) = 0) :
  (l₁ / l₂ + l₂ / l₁ + 2) * (ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.norm b) =
    4 * ObeliskV6.Bridges.HilbertCross.lor a b * ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.cross_ratio_law

/--
info: 'ObeliskV6.Bridges.HilbertCross.hc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.hc_eq

/--
info: ObeliskV6.Bridges.HilbertCross.hc_eq {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l₁ l₂ : α) (ha : ObeliskV6.Bridges.SpinFactor.norm a ≠ 0)
  (hb : ObeliskV6.Bridges.SpinFactor.norm b ≠ 0) (h12 : l₁ ≠ l₂)
  (h1 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₁) = 0)
  (h2 : ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l₂) = 0) :
  ObeliskV6.Bridges.HilbertCross.hc a b = l₁ / l₂ + l₂ / l₁ + 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.hc_eq

/--
info: 'ObeliskV6.Bridges.HilbertCross.boost_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.boost_line

/--
info: ObeliskV6.Bridges.HilbertCross.boost_line {α : Type} [Lean.Grind.Field α] {n : Nat} (C S : α) (i : Fin n)
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) :
  ObeliskV6.Bridges.SpinFactor.boost C S i (ObeliskV6.Bridges.HilbertCross.line a b l) =
    ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.SpinFactor.boost C S i a)
      (ObeliskV6.Bridges.SpinFactor.boost C S i b) l
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.boost_line

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_polar

/--
info: ObeliskV6.Bridges.HilbertCross.lor_polar {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  2 * ObeliskV6.Bridges.HilbertCross.lor a b =
    ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b 1) -
        ObeliskV6.Bridges.SpinFactor.norm a -
      ObeliskV6.Bridges.SpinFactor.norm b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_polar

/--
info: 'ObeliskV6.Bridges.HilbertCross.boost_one_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.boost_one_t

/--
info: ObeliskV6.Bridges.HilbertCross.boost_one_t {α : Type} [Lean.Grind.Field α] {n : Nat} (C S : α) (i : Fin n) :
  (ObeliskV6.Bridges.SpinFactor.boost C S i ObeliskV6.Bridges.SpinFactor.one).t = C
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.boost_one_t

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_one_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_one_boost

/--
info: ObeliskV6.Bridges.HilbertCross.lor_one_boost {α : Type} [Lean.Grind.Field α] {n : Nat} (C S : α) (i : Fin n) :
  ObeliskV6.Bridges.HilbertCross.lor ObeliskV6.Bridges.SpinFactor.one
      (ObeliskV6.Bridges.SpinFactor.boost C S i ObeliskV6.Bridges.SpinFactor.one) =
    C
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_one_boost

/--
info: 'ObeliskV6.Bridges.HilbertCross.boost_compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.boost_compose

/--
info: ObeliskV6.Bridges.HilbertCross.boost_compose {α : Type} [Lean.Grind.Field α] {n : Nat} (C₁ S₁ C₂ S₂ : α) (i : Fin n)
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.boost C₁ S₁ i (ObeliskV6.Bridges.SpinFactor.boost C₂ S₂ i a) =
      ObeliskV6.Bridges.SpinFactor.boost (C₁ * C₂ + S₁ * S₂) (C₁ * S₂ + S₁ * C₂) i a ∧
    C₁ * C₂ + S₁ * S₂ + (C₁ * S₂ + S₁ * C₂) = (C₁ + S₁) * (C₂ + S₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.boost_compose

/--
info: 'ObeliskV6.Bridges.HilbertCross.boost_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.boost_cross_ratio

/--
info: ObeliskV6.Bridges.HilbertCross.boost_cross_ratio {α : Type} [Lean.Grind.Field α] (C S : α) (hCS : C * C - S * S = 1) :
  -(C + S) / -(C - S) = (C + S) * (C + S)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.boost_cross_ratio

/--
info: 'ObeliskV6.Bridges.HilbertCross.center_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.center_crossings

/--
info: ObeliskV6.Bridges.HilbertCross.center_crossings {α : Type} [Lean.Grind.Field α] {n : Nat}
  (x : ObeliskV6.Bridges.SpinFactor.Vec α n) (r : α) (hr : ObeliskV6.Bridges.SpinFactor.dot n x x = r * r)
  (h1 : 1 - r ≠ 0) (h2 : 1 + r ≠ 0) :
  ObeliskV6.Bridges.SpinFactor.norm
        (ObeliskV6.Bridges.HilbertCross.line ObeliskV6.Bridges.SpinFactor.one (ObeliskV6.Bridges.SpinFactor.ray x)
          (-(1 - r)⁻¹)) =
      0 ∧
    ObeliskV6.Bridges.SpinFactor.norm
        (ObeliskV6.Bridges.HilbertCross.line ObeliskV6.Bridges.SpinFactor.one (ObeliskV6.Bridges.SpinFactor.ray x)
          (-(1 + r)⁻¹)) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.center_crossings

/--
info: 'ObeliskV6.Bridges.HilbertCross.center_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.center_cross_ratio

/--
info: ObeliskV6.Bridges.HilbertCross.center_cross_ratio {α : Type} [Lean.Grind.Field α] (r : α) (h1 : 1 - r ≠ 0)
  (h2 : 1 + r ≠ 0) : -(1 - r)⁻¹ / -(1 + r)⁻¹ = (1 + r) / (1 - r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.center_cross_ratio

/--
info: 'ObeliskV6.Bridges.HilbertCross.two_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.two_ne

/--
info: ObeliskV6.Bridges.HilbertCross.two_ne {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] : 2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.two_ne

/--
info: 'ObeliskV6.Bridges.HilbertCross.cancel_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.cancel_two

/--
info: ObeliskV6.Bridges.HilbertCross.cancel_two {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y : α) (h : 2 * x = 2 * y) : x = y
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.cancel_two

/--
info: 'ObeliskV6.Bridges.HilbertCross.refl_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.refl_line

/--
info: ObeliskV6.Bridges.HilbertCross.refl_line {α : Type} [Lean.Grind.Field α] {n : Nat}
  (u : ObeliskV6.Bridges.SpinFactor.Vec α n) (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) :
  ObeliskV6.Bridges.SpinFactor.refl u (ObeliskV6.Bridges.HilbertCross.line a b l) =
    ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.SpinFactor.refl u a) (ObeliskV6.Bridges.SpinFactor.refl u b)
      l
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.refl_line

/--
info: 'ObeliskV6.Bridges.HilbertCross.norm_line_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.norm_line_refl

/--
info: ObeliskV6.Bridges.HilbertCross.norm_line_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) :
  ObeliskV6.Bridges.SpinFactor.norm
      (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.SpinFactor.refl u a)
        (ObeliskV6.Bridges.SpinFactor.refl u b) l) =
    ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.norm_line_refl

/--
info: 'ObeliskV6.Bridges.HilbertCross.norm_line_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.norm_line_boost

/--
info: ObeliskV6.Bridges.HilbertCross.norm_line_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1) (i : Fin n)
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (l : α) :
  ObeliskV6.Bridges.SpinFactor.norm
      (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.SpinFactor.boost C S i a)
        (ObeliskV6.Bridges.SpinFactor.boost C S i b) l) =
    ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.line a b l)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.norm_line_boost

/--
info: 'ObeliskV6.Bridges.HilbertCross.boost_center_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.boost_center_crossings

/--
info: ObeliskV6.Bridges.HilbertCross.boost_center_crossings {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1)
  (i : Fin n) :
  ObeliskV6.Bridges.SpinFactor.norm
        (ObeliskV6.Bridges.HilbertCross.line ObeliskV6.Bridges.SpinFactor.one
          (ObeliskV6.Bridges.SpinFactor.boost C S i ObeliskV6.Bridges.SpinFactor.one) (-(C + S))) =
      0 ∧
    ObeliskV6.Bridges.SpinFactor.norm
        (ObeliskV6.Bridges.HilbertCross.line ObeliskV6.Bridges.SpinFactor.one
          (ObeliskV6.Bridges.SpinFactor.boost C S i ObeliskV6.Bridges.SpinFactor.one) (-(C - S))) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.boost_center_crossings

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_boost

/--
info: ObeliskV6.Bridges.HilbertCross.lor_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1) (i : Fin n)
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.lor (ObeliskV6.Bridges.SpinFactor.boost C S i a)
      (ObeliskV6.Bridges.SpinFactor.boost C S i b) =
    ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_boost

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_refl

/--
info: ObeliskV6.Bridges.HilbertCross.lor_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.lor (ObeliskV6.Bridges.SpinFactor.refl u a) (ObeliskV6.Bridges.SpinFactor.refl u b) =
    ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_refl

/--
info: 'ObeliskV6.Bridges.HilbertCross.hc_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.hc_boost

/--
info: ObeliskV6.Bridges.HilbertCross.hc_boost {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (C S : α) (hCS : C * C - S * S = 1) (i : Fin n)
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.hc (ObeliskV6.Bridges.SpinFactor.boost C S i a)
      (ObeliskV6.Bridges.SpinFactor.boost C S i b) =
    ObeliskV6.Bridges.HilbertCross.hc a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.hc_boost

/--
info: 'ObeliskV6.Bridges.HilbertCross.hc_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.hc_refl

/--
info: ObeliskV6.Bridges.HilbertCross.hc_refl {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (u : ObeliskV6.Bridges.SpinFactor.Vec α n)
  (hu : ObeliskV6.Bridges.SpinFactor.dot n u u ≠ 0) (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.hc (ObeliskV6.Bridges.SpinFactor.refl u a) (ObeliskV6.Bridges.SpinFactor.refl u b) =
    ObeliskV6.Bridges.HilbertCross.hc a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.hc_refl

/--
info: def ObeliskV6.Bridges.HilbertCross.sc : {α : Type} →
  [Lean.Grind.Field α] → {n : Nat} → α → ObeliskV6.Bridges.SpinFactor.SF α n → ObeliskV6.Bridges.SpinFactor.SF α n :=
fun {α : Type} [Lean.Grind.Field α] {n : Nat} (k : α) (a : ObeliskV6.Bridges.SpinFactor.SF α n) =>
  { t := k * a.t, v := fun (i : Fin n) => k * a.v i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.HilbertCross.sc

/--
info: 'ObeliskV6.Bridges.HilbertCross.norm_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.norm_sc

/--
info: ObeliskV6.Bridges.HilbertCross.norm_sc {α : Type} [Lean.Grind.Field α] {n : Nat} (k : α)
  (a : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.norm (ObeliskV6.Bridges.HilbertCross.sc k a) =
    k * k * ObeliskV6.Bridges.SpinFactor.norm a
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.norm_sc

/--
info: 'ObeliskV6.Bridges.HilbertCross.lor_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.lor_sc

/--
info: ObeliskV6.Bridges.HilbertCross.lor_sc {α : Type} [Lean.Grind.Field α] {n : Nat} (k : α)
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.HilbertCross.lor (ObeliskV6.Bridges.HilbertCross.sc k a) b =
    k * ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.lor_sc

/--
info: 'ObeliskV6.Bridges.HilbertCross.slice_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.slice_norm

/--
info: ObeliskV6.Bridges.HilbertCross.slice_norm {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  ObeliskV6.Bridges.SpinFactor.norm
      (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.HilbertCross.sc b.t a) b (-a.t)) =
    -ObeliskV6.Bridges.SpinFactor.dot n
        (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.HilbertCross.sc b.t a) b (-a.t)).v
        (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.HilbertCross.sc b.t a) b (-a.t)).v
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.slice_norm

/--
info: 'ObeliskV6.Bridges.HilbertCross.slice_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.slice_Q

/--
info: ObeliskV6.Bridges.HilbertCross.slice_Q {α : Type} [Lean.Grind.Field α] {n : Nat}
  (a b : ObeliskV6.Bridges.SpinFactor.SF α n) :
  b.t * b.t * ObeliskV6.Bridges.SpinFactor.norm a - 2 * a.t * b.t * ObeliskV6.Bridges.HilbertCross.lor a b +
      a.t * a.t * ObeliskV6.Bridges.SpinFactor.norm b =
    -ObeliskV6.Bridges.SpinFactor.dot n
        (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.HilbertCross.sc b.t a) b (-a.t)).v
        (ObeliskV6.Bridges.HilbertCross.line (ObeliskV6.Bridges.HilbertCross.sc b.t a) b (-a.t)).v
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.slice_Q

/--
info: 'ObeliskV6.Bridges.HilbertCross.reverse_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.reverse_cs

/--
info: ObeliskV6.Bridges.HilbertCross.reverse_cs {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n)
  (ha : ObeliskV6.Bridges.SpinFactor.PosDef a) (hb : ObeliskV6.Bridges.SpinFactor.PosDef b) :
  ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.norm b ≤
      ObeliskV6.Bridges.HilbertCross.lor a b * ObeliskV6.Bridges.HilbertCross.lor a b ∧
    0 < ObeliskV6.Bridges.HilbertCross.lor a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.reverse_cs

/--
info: 'ObeliskV6.Bridges.HilbertCross.same_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.same_ray

/--
info: ObeliskV6.Bridges.HilbertCross.same_ray {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n)
  (ha : ObeliskV6.Bridges.SpinFactor.PosDef a) (hb : ObeliskV6.Bridges.SpinFactor.PosDef b)
  (h :
    ObeliskV6.Bridges.HilbertCross.lor a b * ObeliskV6.Bridges.HilbertCross.lor a b =
      ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.norm b)
  (i : Fin n) : b.t * a.v i = a.t * b.v i
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.same_ray

/--
info: 'ObeliskV6.Bridges.HilbertCross.same_ray_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.same_ray_eq

/--
info: ObeliskV6.Bridges.HilbertCross.same_ray_eq {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {n : Nat} (a b : ObeliskV6.Bridges.SpinFactor.SF α n) (hbt : b.t ≠ 0)
  (h : ∀ (i : Fin n), b.t * a.v i = a.t * b.v i) :
  ObeliskV6.Bridges.HilbertCross.lor a b * ObeliskV6.Bridges.HilbertCross.lor a b =
    ObeliskV6.Bridges.SpinFactor.norm a * ObeliskV6.Bridges.SpinFactor.norm b
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.same_ray_eq

/--
info: 'ObeliskV6.Bridges.HilbertCross.odds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.odds_eq

/--
info: ObeliskV6.Bridges.HilbertCross.odds_eq {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (r : α) : (1 + r) / 2 / (1 - (1 + r) / 2) = (1 + r) / (1 - r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.odds_eq

/--
info: 'ObeliskV6.Bridges.HilbertCross.square_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HilbertCross.square_odds

/--
info: ObeliskV6.Bridges.HilbertCross.square_odds {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x : α) :
  (1 + (x * x - 1) / (x * x + 1)) / (1 - (x * x - 1) / (x * x + 1)) = x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.HilbertCross.square_odds
