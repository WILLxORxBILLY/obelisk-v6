import ObeliskV6.Bridges.IsingExchange
import ObeliskV6.Bridges.Meridian
import ObeliskV6.Bridges.Exchange
import ObeliskV6.Bridges.CellKernel
import ObeliskV6.Bridges.PermanentBridge

/-! # Guardrails for the layer `Bridges`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Bridges: the grade-1 component of the Ising ring sits at the exchange (Lemma 3, part 5) — `ObeliskV6/Bridges/IsingExchange.lean` -/

/--
info: 'ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange

/--
info: ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange (c1 : (Nat × Nat) × Nat × Nat)
  (h : ObeliskV6.Cited.ENO.GradeOneClass c1 (ObeliskV6.Fusion.Ising.grade true).length) :
  c1 = ObeliskV6.Forms.Orthogonal.exchangeRel
-/
#guard_msgs in
#check ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange

/--
info: 'ObeliskV6.Bridges.IsingExchange.exchange_satisfies' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.IsingExchange.exchange_satisfies

/--
info: ObeliskV6.Bridges.IsingExchange.exchange_satisfies :
  ObeliskV6.Cited.ENO.GradeOneClass ObeliskV6.Forms.Orthogonal.exchangeRel (ObeliskV6.Fusion.Ising.grade true).length
-/
#guard_msgs in
#check ObeliskV6.Bridges.IsingExchange.exchange_satisfies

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

/-! ## Bridges: the exchange of `Forms.Orthogonal` and the swap of the two setpoints (joins `Obelisk` to `Forms`) — `ObeliskV6/Bridges/Exchange.lean` -/

/--
info: 'ObeliskV6.Bridges.Exchange.iota_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.iota_injective

/--
info: ObeliskV6.Bridges.Exchange.iota_injective {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b a' b' : Nat} (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
  (h : ObeliskV6.Bridges.Meridian.gridPt x θ a b = ObeliskV6.Bridges.Meridian.gridPt x θ a' b') : a = a' ∧ b = b'
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.iota_injective

/--
info: 'ObeliskV6.Bridges.Exchange.exch_is_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.exch_is_swap

/--
info: ObeliskV6.Bridges.Exchange.exch_is_swap {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (v : Nat × Nat) :
  Obelisk.swap (ObeliskV6.Bridges.Meridian.gridPt x θ v.fst v.snd) =
    ObeliskV6.Bridges.Meridian.gridPt x θ (ObeliskV6.Forms.Orthogonal.exch v).fst
      (ObeliskV6.Forms.Orthogonal.exch v).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.exch_is_swap

/--
info: 'ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary

/--
info: ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat}
  (L : ObeliskV6.Bridges.Meridian.Levels x n) (θ : Θ) (v : Nat × Nat) (h1 : v.fst < n) (h2 : v.snd < n) :
  ObeliskV6.Forms.Orthogonal.exch v = v ↔ Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ v.fst v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary

/--
info: 'ObeliskV6.Bridges.Exchange.boundary_is_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.boundary_is_diagonal

/--
info: ObeliskV6.Bridges.Exchange.boundary_is_diagonal {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) :
  Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.boundary_is_diagonal

/--
info: 'ObeliskV6.Bridges.Exchange.lagrangians_on_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.lagrangians_on_meridian

/--
info: ObeliskV6.Bridges.Exchange.lagrangians_on_meridian {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α}
  (L : ObeliskV6.Bridges.Meridian.Levels x 2) (θ : Θ) :
  ObeliskV6.Forms.Hyperbolic.lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]] ∧
    Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 0 0) ∧
      Obelisk.InStrictExterior (ObeliskV6.Bridges.Meridian.gridPt x θ 0 1) ∧
        Obelisk.InStrictInterior (ObeliskV6.Bridges.Meridian.gridPt x θ 1 0) ∧
          ¬Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 0 1) ∧
            ¬Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 1 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.lagrangians_on_meridian

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian

/--
info: ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian :
  List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2) = [(0, 0), (1, 1)] ∧
    [(0, 0), (1, 1)] ∈ ObeliskV6.Forms.Bilinear.bilinearIsotropic2 ∧
      ¬[(0, 0), (1, 1)] ∈ ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧ ObeliskV6.Forms.isoQ 2 (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_closed

/--
info: ObeliskV6.Bridges.Exchange.diagonal_closed (n a b : Nat) :
  ObeliskV6.Forms.addP n (a, a) (b, b) = ((a + b) % n, (a + b) % n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_closed

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_not_isotropic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_not_isotropic

/--
info: ObeliskV6.Bridges.Exchange.diagonal_not_isotropic (n : Nat) (hn : 2 ≤ n) : ObeliskV6.Forms.isoQ n (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_not_isotropic

/--
info: 'ObeliskV6.Bridges.Exchange.swap_Ld' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_Ld

/--
info: ObeliskV6.Bridges.Exchange.swap_Ld (n d : Nat) (hn : 0 < n) (hd : d ∣ n) (v : Nat × Nat) :
  ObeliskV6.Forms.Hyperbolic.inL n d (ObeliskV6.Forms.Orthogonal.exch v) ↔ ObeliskV6.Forms.Hyperbolic.inL n (n / d) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_Ld

/--
info: 'ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff

/--
info: ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
  (∀ (v : Nat × Nat),
      v.fst < n →
        v.snd < n →
          (ObeliskV6.Forms.Hyperbolic.inL n d (ObeliskV6.Forms.Orthogonal.exch v) ↔
            ObeliskV6.Forms.Hyperbolic.inL n d v)) ↔
    d = n / d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff

/--
info: 'ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two

/--
info: ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two (d : Nat) (hd : d ∣ 2) : d ≠ 2 / d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two

/--
info: 'ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian

/--
info: ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian :
  List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2) = [(0, 0), (1, 1)] ∧
    ObeliskV6.Forms.Bilinear.spinLagrangians 2 =
      [List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian

/-! ## Bridges: what the totals at the two setpoints cannot see, on the cells of a meridian grid (joins `Obelisk` to the grid) — `ObeliskV6/Bridges/CellKernel.lean` -/

/--
info: 'ObeliskV6.Bridges.CellKernel.x_gridPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.x_gridPt

/--
info: ObeliskV6.Bridges.CellKernel.x_gridPt {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (a b : Nat) :
  Obelisk.ThreeOrders.x (ObeliskV6.Bridges.Meridian.gridPt x θ a b) = x a
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.x_gridPt

/--
info: 'ObeliskV6.Bridges.CellKernel.y_gridPt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.y_gridPt

/--
info: ObeliskV6.Bridges.CellKernel.y_gridPt {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (a b : Nat) :
  Obelisk.ThreeOrders.y (ObeliskV6.Bridges.Meridian.gridPt x θ a b) = x b
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.y_gridPt

/--
info: def ObeliskV6.Bridges.CellKernel.cellSample : {α Θ : Type} →
  [Lean.Grind.CommRing α] → (Nat → α) → Θ → (Obelisk.Pt α Θ → Rat) → Obelisk.EndpointKernel.Grid :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (f : Obelisk.Pt α Θ → Rat) (a b : Nat) =>
  if a ≤ b then f (ObeliskV6.Bridges.Meridian.gridPt x θ a b) else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CellKernel.cellSample

/--
info: 'ObeliskV6.Bridges.CellKernel.cellSample_below' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cellSample_below

/--
info: ObeliskV6.Bridges.CellKernel.cellSample_below {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Rat) (i j : Nat) : j < i → ObeliskV6.Bridges.CellKernel.cellSample x θ f i j = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cellSample_below

/--
info: 'ObeliskV6.Bridges.CellKernel.cellSample_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cellSample_sub

/--
info: ObeliskV6.Bridges.CellKernel.cellSample_sub {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ)
  (f g : Obelisk.Pt α Θ → Rat) (a b : Nat) :
  ObeliskV6.Bridges.CellKernel.cellSample x θ (fun (p : Obelisk.Pt α Θ) => f p - g p) a b =
    ObeliskV6.Bridges.CellKernel.cellSample x θ f a b - ObeliskV6.Bridges.CellKernel.cellSample x θ g a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cellSample_sub

/--
info: 'ObeliskV6.Bridges.CellKernel.cellSample_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cellSample_of_cell

/--
info: ObeliskV6.Bridges.CellKernel.cellSample_of_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) (f : Obelisk.Pt α Θ → Rat) {a b : Nat} (ha : a < n) (hb : b < n)
  (hc : Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a b)) :
  ObeliskV6.Bridges.CellKernel.cellSample x θ f a b = f (ObeliskV6.Bridges.Meridian.gridPt x θ a b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cellSample_of_cell

/--
info: 'ObeliskV6.Bridges.CellKernel.cellSample_of_not_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cellSample_of_not_cell

/--
info: ObeliskV6.Bridges.CellKernel.cellSample_of_not_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat}
  (L : ObeliskV6.Bridges.Meridian.Levels x n) (θ : Θ) (f : Obelisk.Pt α Θ → Rat) {a b : Nat} (ha : a < n) (hb : b < n)
  (hc : ¬Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a b)) :
  ObeliskV6.Bridges.CellKernel.cellSample x θ f a b = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cellSample_of_not_cell

/--
info: 'ObeliskV6.Bridges.CellKernel.square_on_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.square_on_cells

/--
info: ObeliskV6.Bridges.CellKernel.square_on_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : 0 < a) (hab : a < b) (hb : b < n) :
  Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ (a - 1) (b - 1)) ∧
    Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ∧
      Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ (a - 1) b) ∧
        Obelisk.IsCell (ObeliskV6.Bridges.Meridian.gridPt x θ a (b - 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.square_on_cells

/--
info: 'ObeliskV6.Bridges.CellKernel.cell_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cell_kernel

/--
info: ObeliskV6.Bridges.CellKernel.cell_kernel {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ)
  (f : Obelisk.Pt α Θ → Rat) (n : Nat) :
  Obelisk.EndpointKernel.zeroMargins n (ObeliskV6.Bridges.CellKernel.cellSample x θ f) ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat),
          i < n → j < n → ObeliskV6.Bridges.CellKernel.cellSample x θ f i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cell_kernel

/--
info: 'ObeliskV6.Bridges.CellKernel.same_totals_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.same_totals_iff

/--
info: ObeliskV6.Bridges.CellKernel.same_totals_iff {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ)
  (f g : Obelisk.Pt α Θ → Rat) (n : Nat) :
  ((∀ (i : Nat),
        i < n →
          Obelisk.sumTo n (ObeliskV6.Bridges.CellKernel.cellSample x θ f i) =
            Obelisk.sumTo n (ObeliskV6.Bridges.CellKernel.cellSample x θ g i)) ∧
      ∀ (j : Nat),
        j < n →
          (Obelisk.sumTo n fun (i : Nat) => ObeliskV6.Bridges.CellKernel.cellSample x θ f i j) =
            Obelisk.sumTo n fun (i : Nat) => ObeliskV6.Bridges.CellKernel.cellSample x θ g i j) ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat),
          i < n →
            j < n →
              ObeliskV6.Bridges.CellKernel.cellSample x θ f i j - ObeliskV6.Bridges.CellKernel.cellSample x θ g i j =
                Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.same_totals_iff

/--
info: 'ObeliskV6.Bridges.CellKernel.cell_kernel_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CellKernel.cell_kernel_count

/--
info: ObeliskV6.Bridges.CellKernel.cell_kernel_count (n : Nat) :
  (∀ (a b : Nat), (a, b) ∈ Obelisk.EndpointKernel.corners n ↔ 0 < a ∧ a < b ∧ b < n) ∧
    2 * (Obelisk.EndpointKernel.corners n).length = (n - 1) * (n - 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CellKernel.cell_kernel_count

/-! ## ObeliskV6.Bridges.PermanentBridge — `ObeliskV6/Bridges/PermanentBridge.lean` -/

/--
info: 'ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact

/--
info: ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact (n : Nat) :
  Obelisk.Readings.NullPermanent.factRat n = (↑(ObeliskV6.Tables.fact n) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact

/--
info: 'ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm

/--
info: ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm (n : Nat) (t : Nat → Nat → Int) :
  (Obelisk.Readings.NullPermanent.permLap n fun (r c : Nat) => (↑(t r c) : Rat)) = (↑(ObeliskV6.Tables.perm n t) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm

/--
info: 'ObeliskV6.Bridges.PermanentBridge.perm_border_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.perm_border_tables

/--
info: ObeliskV6.Bridges.PermanentBridge.perm_border_tables (m : Nat) (T : Nat → Nat → Int)
  (hsupp : ∀ (a b : Nat), 0 < a → a < m + 2 → b < m + 1 → T a b = 0) :
  (↑(ObeliskV6.Tables.perm (m + 2) fun (a b : Nat) => 1 + T a b) : Rat) =
    (↑(ObeliskV6.Tables.fact (m + 2)) : Rat) +
        (↑((ObeliskV6.Tables.S (m + 1) fun (j : Nat) => T 0 j) + T 0 (m + 1) +
                ObeliskV6.Tables.S (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) :
            Rat) *
          (↑(ObeliskV6.Tables.fact (m + 1)) : Rat) +
      (↑(ObeliskV6.Tables.S (m + 1) fun (j : Nat) => T 0 j) : Rat) *
          (↑(ObeliskV6.Tables.S (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) : Rat) *
        (↑(ObeliskV6.Tables.fact m) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.perm_border_tables
