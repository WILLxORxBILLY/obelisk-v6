import ObeliskV6.Bridges.Meridian

/-! # Guard entries for `ObeliskV6.Bridges.Meridian`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Bridges: a grid of setpoint levels on one meridian (joins `Obelisk` to `Tables`) — `ObeliskV6/Bridges/Meridian.lean` -/

/--
info: structure ObeliskV6.Bridges.Meridian.Levels {α : Type} [Lean.Grind.CommRing α] [LT α] (x : Nat → α) (n : Nat) : Prop
number of parameters: 5
fields:
  ObeliskV6.Bridges.Meridian.Levels.pos : 0 < n
  ObeliskV6.Bridges.Meridian.Levels.mono : ∀ (i j : Nat), i < j → j < n → x i < x j
  ObeliskV6.Bridges.Meridian.Levels.first : 0 < x 0
  ObeliskV6.Bridges.Meridian.Levels.top : x (n - 1) = 1
constructor:
  ObeliskV6.Bridges.Meridian.Levels.mk {α : Type} [Lean.Grind.CommRing α] [LT α] {x : Nat → α} {n : Nat} (pos : 0 < n)
    (mono : ∀ (i j : Nat), i < j → j < n → x i < x j) (first : 0 < x 0) (top : x (n - 1) = 1) :
    ObeliskV6.Bridges.Meridian.Levels x n
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.Levels

/--
info: def ObeliskV6.Bridges.Meridian.gridPt : {α Θ : Type} →
  [Lean.Grind.CommRing α] → (Nat → α) → Θ → Nat → Nat → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (a b : Nat) => { r := x b, θ := θ, h := 1 - x a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.gridPt

/--
info: 'ObeliskV6.Bridges.Meridian.swap_gridPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.swap_gridPt

/--
info: ObeliskV6.Bridges.Meridian.swap_gridPt {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (a b : Nat) :
  Obelisk.swap (ObeliskV6.Bridges.Meridian.gridPt x θ a b) = ObeliskV6.Bridges.Meridian.gridPt x θ b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.swap_gridPt

/--
info: 'ObeliskV6.Bridges.Meridian.lastColumn_r' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.lastColumn_r

/--
info: ObeliskV6.Bridges.Meridian.lastColumn_r {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (n a : Nat)
  (htop : x (n - 1) = 1) : (ObeliskV6.Bridges.Meridian.gridPt x θ a (n - 1)).r = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.lastColumn_r

/--
info: 'ObeliskV6.Bridges.Meridian.Levels.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.Levels.le_iff

/--
info: ObeliskV6.Bridges.Meridian.Levels.le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  {a b : Nat} (ha : a < n) (hb : b < n) : x a ≤ x b ↔ a ≤ b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.Levels.le_iff

/--
info: 'ObeliskV6.Bridges.Meridian.Levels.eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.Levels.eq_iff

/--
info: ObeliskV6.Bridges.Meridian.Levels.eq_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  {a b : Nat} (ha : a < n) (hb : b < n) : x a = x b ↔ a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.Levels.eq_iff

/--
info: 'ObeliskV6.Bridges.Meridian.Levels.lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.Levels.lt_iff

/--
info: ObeliskV6.Bridges.Meridian.Levels.lt_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  {a b : Nat} (ha : a < n) (hb : b < n) : x a < x b ↔ a < b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.Levels.lt_iff

/--
info: 'ObeliskV6.Bridges.Meridian.Levels.pos_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.Levels.pos_at

/--
info: ObeliskV6.Bridges.Meridian.Levels.pos_at {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  {a : Nat} (ha : a < n) : 0 < x a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.Levels.pos_at

/--
info: 'ObeliskV6.Bridges.Meridian.Levels.le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.Levels.le_one

/--
info: ObeliskV6.Bridges.Meridian.Levels.le_one {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  {a : Nat} (ha : a < n) : x a ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.Levels.le_one

/--
info: 'ObeliskV6.Bridges.Meridian.gridPt_isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.gridPt_isCell_iff

/--
info: ObeliskV6.Bridges.Meridian.gridPt_isCell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) : Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a ≤ b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.gridPt_isCell_iff

/--
info: 'ObeliskV6.Bridges.Meridian.gridPt_onInterface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.gridPt_onInterface_iff

/--
info: ObeliskV6.Bridges.Meridian.gridPt_onInterface_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat}
  (L : ObeliskV6.Bridges.Meridian.Levels x n) (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) :
  Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.gridPt_onInterface_iff

/--
info: 'ObeliskV6.Bridges.Meridian.gridPt_interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.gridPt_interior_iff

/--
info: ObeliskV6.Bridges.Meridian.gridPt_interior_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) : Obelisk.InInterior (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ b < a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.gridPt_interior_iff

/--
info: 'ObeliskV6.Bridges.Meridian.gridPt_strictInterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.gridPt_strictInterior_iff

/--
info: ObeliskV6.Bridges.Meridian.gridPt_strictInterior_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat}
  (L : ObeliskV6.Bridges.Meridian.Levels x n) (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) :
  Obelisk.InStrictInterior (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ b < a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.gridPt_strictInterior_iff

/--
info: 'ObeliskV6.Bridges.Meridian.gridPt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.gridPt_trichotomy

/--
info: ObeliskV6.Bridges.Meridian.gridPt_trichotomy {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) :
  (Obelisk.InInterior (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ b < a) ∧
    (Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a = b) ∧
      (Obelisk.InStrictExterior (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a < b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.gridPt_trichotomy

/--
info: 'ObeliskV6.Bridges.Meridian.lastColumn_isCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.lastColumn_isCell

/--
info: ObeliskV6.Bridges.Meridian.lastColumn_isCell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a : Nat} (ha : a < n) : Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a (n - 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.lastColumn_isCell

/--
info: 'ObeliskV6.Bridges.Meridian.corner_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.corner_rim

/--
info: ObeliskV6.Bridges.Meridian.corner_rim {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) :
  Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ (n - 1) (n - 1)) ∧
    (ObeliskV6.Bridges.Meridian.gridPt x θ (n - 1) (n - 1)).r = 1 ∧
      (ObeliskV6.Bridges.Meridian.gridPt x θ (n - 1) (n - 1)).h = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.corner_rim

/--
info: 'ObeliskV6.Bridges.Meridian.sq_at_corner' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.sq_at_corner

/--
info: ObeliskV6.Bridges.Meridian.sq_at_corner (m i j : Nat) (hi : i < m) (hj : j < m) : ObeliskV6.Tables.sq m i j m m = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.sq_at_corner

/--
info: def ObeliskV6.Bridges.Meridian.lv2 : Nat → Rat :=
fun (k : Nat) => if k = 0 then 1 / 2 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.lv2

/--
info: def ObeliskV6.Bridges.Meridian.lv4 : Nat → Rat :=
fun (k : Nat) => ((↑k : Rat) + 1) / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.lv4

/--
info: 'ObeliskV6.Bridges.Meridian.levels_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.levels_witness

/--
info: ObeliskV6.Bridges.Meridian.levels_witness :
  ObeliskV6.Bridges.Meridian.Levels ObeliskV6.Bridges.Meridian.lv2 2 ∧
    ObeliskV6.Bridges.Meridian.Levels ObeliskV6.Bridges.Meridian.lv4 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.levels_witness

/--
info: def ObeliskV6.Bridges.Meridian.sample : {α Θ : Type} →
  [Lean.Grind.CommRing α] → (Nat → α) → Θ → (Obelisk.Pt α Θ → Int) → Nat → Nat → Int :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (f : Obelisk.Pt α Θ → Int) (a b : Nat) =>
  f (ObeliskV6.Bridges.Meridian.gridPt x θ a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.sample

/--
info: def ObeliskV6.Bridges.Meridian.hiddenPart : Nat → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (t : Nat → Nat → Int) (a b : Nat) =>
  (↑n : Int) * t a b - ObeliskV6.Tables.totals (ObeliskV6.Tables.rowSum n t) (ObeliskV6.Tables.colSum n t) a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Meridian.hiddenPart

/--
info: 'ObeliskV6.Bridges.Meridian.meridian_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.meridian_split

/--
info: ObeliskV6.Bridges.Meridian.meridian_split {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int)
  (h0 :
    (ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ f) a) = 0) :
  ObeliskV6.Tables.Hidden n (ObeliskV6.Bridges.Meridian.hiddenPart n (ObeliskV6.Bridges.Meridian.sample x θ f)) ∧
    ∀ (a b : Nat),
      (↑n : Int) * ObeliskV6.Bridges.Meridian.sample x θ f a b =
        ObeliskV6.Tables.totals (ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ f))
            (ObeliskV6.Tables.colSum n (ObeliskV6.Bridges.Meridian.sample x θ f)) a b +
          ObeliskV6.Bridges.Meridian.hiddenPart n (ObeliskV6.Bridges.Meridian.sample x θ f) a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.meridian_split

/--
info: 'ObeliskV6.Bridges.Meridian.sample_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.sample_swap

/--
info: ObeliskV6.Bridges.Meridian.sample_swap {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int) (a b : Nat) :
  ObeliskV6.Bridges.Meridian.sample x θ (fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)) a b =
    ObeliskV6.Bridges.Meridian.sample x θ f b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.sample_swap

/--
info: 'ObeliskV6.Bridges.Meridian.rowSum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.rowSum_swap

/--
info: ObeliskV6.Bridges.Meridian.rowSum_swap {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int) (a : Nat) :
  ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)) a =
    ObeliskV6.Tables.colSum n (ObeliskV6.Bridges.Meridian.sample x θ f) a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.rowSum_swap

/--
info: 'ObeliskV6.Bridges.Meridian.colSum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.colSum_swap

/--
info: ObeliskV6.Bridges.Meridian.colSum_swap {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int) (b : Nat) :
  ObeliskV6.Tables.colSum n (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)) b =
    ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ f) b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.colSum_swap

/--
info: 'ObeliskV6.Bridges.Meridian.hidden_swap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.hidden_swap_iff

/--
info: ObeliskV6.Bridges.Meridian.hidden_swap_iff {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int) :
  ObeliskV6.Tables.Hidden n (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)) ↔
    ObeliskV6.Tables.Hidden n (ObeliskV6.Bridges.Meridian.sample x θ f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.hidden_swap_iff

/--
info: 'ObeliskV6.Bridges.Meridian.split_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.split_swap

/--
info: ObeliskV6.Bridges.Meridian.split_swap {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int) (a b : Nat) :
  ObeliskV6.Bridges.Meridian.hiddenPart n
        (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)) a b =
      ObeliskV6.Bridges.Meridian.hiddenPart n (ObeliskV6.Bridges.Meridian.sample x θ f) b a ∧
    ObeliskV6.Tables.totals
        (ObeliskV6.Tables.rowSum n
          (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)))
        (ObeliskV6.Tables.colSum n
          (ObeliskV6.Bridges.Meridian.sample x θ fun (p : Obelisk.Pt α Θ) => f (Obelisk.swap p)))
        a b =
      ObeliskV6.Tables.totals (ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ f))
        (ObeliskV6.Tables.colSum n (ObeliskV6.Bridges.Meridian.sample x θ f)) b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.split_swap

/--
info: 'ObeliskV6.Bridges.Meridian.symmetric_field_totals' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Meridian.symmetric_field_totals

/--
info: ObeliskV6.Bridges.Meridian.symmetric_field_totals {α Θ : Type} [Lean.Grind.CommRing α] (n : Nat) (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Int)
  (hsym : ∀ (a b : Nat), ObeliskV6.Bridges.Meridian.sample x θ f b a = ObeliskV6.Bridges.Meridian.sample x θ f a b)
  (a : Nat) :
  ObeliskV6.Tables.rowSum n (ObeliskV6.Bridges.Meridian.sample x θ f) a =
    ObeliskV6.Tables.colSum n (ObeliskV6.Bridges.Meridian.sample x θ f) a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Meridian.symmetric_field_totals
