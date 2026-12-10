import ObeliskV6.Bridges.IsingExchange
import ObeliskV6.Bridges.Meridian
import ObeliskV6.Bridges.Exchange
import ObeliskV6.Bridges.CellKernel
import ObeliskV6.Bridges.PermanentBridge
import ObeliskV6.Bridges.MirrorFusion
import ObeliskV6.Bridges.FusionRings
import ObeliskV6.Bridges.KramersWannierSeams
import ObeliskV6.Bridges.TwoCategory
import ObeliskV6.Bridges.DefectShadow
import ObeliskV6.Bridges.TwoCategoryDatum
import ObeliskV6.Bridges.Information.ChiSquare
import ObeliskV6.Bridges.Information.EntropicOrder
import ObeliskV6.Bridges.PlanarCode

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

/-! ## ObeliskV6.Bridges.MirrorFusion — `ObeliskV6/Bridges/MirrorFusion.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorFusion.T : Obelisk.MeridianSymmetry.Sym →
  (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (g : Obelisk.MeridianSymmetry.Sym) (f : Obelisk.MeridianSymmetry.Plane → Int)
    (p : Obelisk.MeridianSymmetry.Plane) =>
  f (Obelisk.MeridianSymmetry.act g p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.T

/--
info: def ObeliskV6.Bridges.MirrorFusion.HalfTurnEven : (Obelisk.MeridianSymmetry.Plane → Int) → Prop :=
fun (f : Obelisk.MeridianSymmetry.Plane → Int) =>
  ∀ (p : Obelisk.MeridianSymmetry.Plane), f (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sy p) = f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.HalfTurnEven

/--
info: def ObeliskV6.Bridges.MirrorFusion.L : (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (f : Obelisk.MeridianSymmetry.Plane → Int) (p : Obelisk.MeridianSymmetry.Plane) =>
  f (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 p) +
    f (Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.L

/--
info: 'ObeliskV6.Bridges.MirrorFusion.L_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.L_apply

/--
info: ObeliskV6.Bridges.MirrorFusion.L_apply (f : Obelisk.MeridianSymmetry.Plane → Int) (x y : Int) :
  ObeliskV6.Bridges.MirrorFusion.L f { x := x, y := y } = f { x := y, y := x } + f { x := -y, y := x }
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.L_apply

/--
info: 'ObeliskV6.Bridges.MirrorFusion.even_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.even_apply

/--
info: ObeliskV6.Bridges.MirrorFusion.even_apply {f : Obelisk.MeridianSymmetry.Plane → Int}
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (a b : Int) : f { x := a, y := -b } = f { x := a, y := b }
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.even_apply

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_square' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_square

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_square (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) :
  ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.L f) p =
    2 * (f p + ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_square

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_absorbs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_absorbs

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_absorbs (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) :
  ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx (ObeliskV6.Bridges.MirrorFusion.L f) p =
      ObeliskV6.Bridges.MirrorFusion.L f p ∧
    ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f) p =
      ObeliskV6.Bridges.MirrorFusion.L f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_absorbs

/--
info: def ObeliskV6.Bridges.MirrorFusion.rho : Nat →
  (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (x : Nat) =>
  match (motive := Nat → (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int) x with
  | 0 => fun (f : Obelisk.MeridianSymmetry.Plane → Int) => f
  | 1 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx
  | 2 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sy
  | 3 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.c
  | x => ObeliskV6.Bridges.MirrorFusion.L
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.rho

/--
info: def ObeliskV6.Bridges.MirrorFusion.fuse : Nat →
  Nat → (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (i j : Nat) (f : Obelisk.MeridianSymmetry.Plane → Int) (p : Obelisk.MeridianSymmetry.Plane) =>
  (↑(ObeliskV6.Fusion.tyKlein.N i j 0) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 0 f p +
          (↑(ObeliskV6.Fusion.tyKlein.N i j 1) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 1 f p +
        (↑(ObeliskV6.Fusion.tyKlein.N i j 2) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 2 f p +
      (↑(ObeliskV6.Fusion.tyKlein.N i j 3) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 3 f p +
    (↑(ObeliskV6.Fusion.tyKlein.N i j 4) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 4 f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.fuse

/--
info: 'ObeliskV6.Bridges.MirrorFusion.rho_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.rho_even

/--
info: ObeliskV6.Bridges.MirrorFusion.rho_even (i : Nat) (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) :
  ObeliskV6.Bridges.MirrorFusion.HalfTurnEven (ObeliskV6.Bridges.MirrorFusion.rho i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.rho_even

/--
info: 'ObeliskV6.Bridges.MirrorFusion.rep_D4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.rep_D4

/--
info: ObeliskV6.Bridges.MirrorFusion.rep_D4 (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) (i : Nat) :
  i < 5 →
    ∀ (j : Nat),
      j < 5 →
        ObeliskV6.Bridges.MirrorFusion.rho i (ObeliskV6.Bridges.MirrorFusion.rho j f) p =
          ObeliskV6.Bridges.MirrorFusion.fuse i j f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.rep_D4

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible :
  ¬ObeliskV6.Fusion.tyKlein.Invertible 4 ∧ ObeliskV6.Fusion.tyKlein.outcomes 4 4 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible

/--
info: 'ObeliskV6.Bridges.MirrorFusion.one_branch_below_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.one_branch_below_A

/--
info: ObeliskV6.Bridges.MirrorFusion.one_branch_below_A (x y : Int) (hy : y ≠ 0) :
  (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y }).x > 0 ∧
      ¬(Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy)
              { x := x, y := y }).x >
          0 ∨
    ¬(Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y }).x > 0 ∧
      (Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy)
            { x := x, y := y }).x >
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.one_branch_below_A

/-! ## ObeliskV6.Bridges.FusionRings — `ObeliskV6/Bridges/FusionRings.lean` -/

/--
info: def ObeliskV6.Bridges.FusionRings.toRules : ObeliskV6.Fusion.FusionRing → Obelisk.Sandwich.FusionRules :=
fun (F : ObeliskV6.Fusion.FusionRing) => { rank := F.size - 1, N := F.N, dual := F.dual, unit_once := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionRings.toRules

/--
info: 'ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo

/--
info: ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo (g : Nat → Nat) (m : Nat) :
  Obelisk.Sandwich.sumBelow g m = ObeliskV6.Fusion.sumTo g m
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo

/--
info: 'ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible

/--
info: ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible (F : ObeliskV6.Fusion.FusionRing) {a : Nat}
  (ha : a < F.size) : (ObeliskV6.Bridges.FusionRings.toRules F).pairingDim a = 1 ↔ F.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible

/--
info: def ObeliskV6.Bridges.FusionRings.swapLabel : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 1 => 2
  | 2 => 1
  | a => a
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionRings.swapLabel

/--
info: 'ObeliskV6.Bridges.FusionRings.ising_two_encodings' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.ising_two_encodings

/--
info: ObeliskV6.Bridges.FusionRings.ising_two_encodings (a : Nat) :
  a < 3 →
    ∀ (b : Nat),
      b < 3 →
        ∀ (c : Nat),
          c < 3 →
            Obelisk.Sandwich.ising.N a b c =
              ObeliskV6.Fusion.ising.N (ObeliskV6.Bridges.FusionRings.swapLabel a)
                (ObeliskV6.Bridges.FusionRings.swapLabel b) (ObeliskV6.Bridges.FusionRings.swapLabel c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.ising_two_encodings

/-! ## ObeliskV6.Bridges.KramersWannierSeams — `ObeliskV6/Bridges/KramersWannierSeams.lean` -/

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.Z : (Nat → Bool) → Nat → Bool :=
fun (X : Nat → Bool) (x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.KramersWannierSeams.Z._f X)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.Z

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.U : (Nat → Bool) → Nat → Nat → Bool :=
fun (X : Nat → Bool) (a b : Nat) =>
  ObeliskV6.Bridges.KramersWannierSeams.Z X a ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X b
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.U

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary

/--
info: ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary (X : Nat → Bool) (i : Nat) :
  X i = (ObeliskV6.Bridges.KramersWannierSeams.Z X i ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.seamXor : (Nat → Bool) → Nat → Nat → Bool :=
fun (X : Nat → Bool) (a x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.KramersWannierSeams.seamXor._f X a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.seamXor

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints (X : Nat → Bool) (a m : Nat) :
  ObeliskV6.Bridges.KramersWannierSeams.seamXor X a m =
    (ObeliskV6.Bridges.KramersWannierSeams.Z X a ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X (a + m))
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat (X : Nat → Bool) (n i j k : Nat) :
  i < n →
    j < n →
      k < n →
        (ObeliskV6.Bridges.KramersWannierSeams.U X i j ^^ ObeliskV6.Bridges.KramersWannierSeams.U X j k ^^
            ObeliskV6.Bridges.KramersWannierSeams.U X k i) =
          false
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary (X : Nat → Bool) (n : Nat) :
  ∃ (v : Nat → Bool), ∀ (i j : Nat), i < n → j < n → ObeliskV6.Bridges.KramersWannierSeams.U X i j = (v i ^^ v j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix

/--
info: ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix (X Y : Nat → Bool)
  (h : ∀ (j : Nat), ObeliskV6.Bridges.KramersWannierSeams.Z X j = ObeliskV6.Bridges.KramersWannierSeams.Z Y j)
  (i : Nat) : X i = Y i
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.prefix_injective' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.prefix_injective

/--
info: ObeliskV6.Bridges.KramersWannierSeams.prefix_injective (X Y : Nat → Bool)
  (h : ObeliskV6.Bridges.KramersWannierSeams.Z X = ObeliskV6.Bridges.KramersWannierSeams.Z Y) : X = Y
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.prefix_injective

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective

/--
info: ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective (W : Nat → Bool) (h0 : W 0 = false) (j : Nat) :
  ObeliskV6.Bridges.KramersWannierSeams.Z (fun (i : Nat) => W i ^^ W (i + 1)) j = W j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.Xop : Nat → Nat → Nat → Int :=
fun (j s' s : Nat) => if s' = s ^^^ 2 ^ j then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.Xop

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.ZZop : Nat → Nat → Nat → Nat → Int :=
fun (N j s' s : Nat) =>
  if s' = s then
    if (ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2 = 0 then 1
    else -1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.ZZop

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.intertwine_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.intertwine_three

/--
info: ObeliskV6.Bridges.KramersWannierSeams.intertwine_three :
  ((List.range 3).all fun (j : Nat) =>
      ObeliskV6.Fusion.KramersWannier.allEq 8
        (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
          (ObeliskV6.Fusion.KramersWannier.D 3))
        (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
          (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.intertwine_three

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.intertwine_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.intertwine_four

/--
info: ObeliskV6.Bridges.KramersWannierSeams.intertwine_four :
  ((List.range 4).all fun (j : Nat) =>
      ObeliskV6.Fusion.KramersWannier.allEq 16
        (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
          (ObeliskV6.Fusion.KramersWannier.D 4))
        (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
          (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.intertwine_four

/-! ## ObeliskV6.Bridges.TwoCategory — `ObeliskV6/Bridges/TwoCategory.lean` -/

/--
info: def ObeliskV6.Bridges.TwoCategory.cosetLabels : List Obelisk.MeridianSymmetry.Coset :=
(List.map Obelisk.MeridianSymmetry.coset Obelisk.MeridianSymmetry.elts).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategory.cosetLabels

/--
info: 'ObeliskV6.Bridges.TwoCategory.double_coset_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.double_coset_count

/--
info: ObeliskV6.Bridges.TwoCategory.double_coset_count : ObeliskV6.Bridges.TwoCategory.cosetLabels.length = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.double_coset_count

/--
info: 'ObeliskV6.Bridges.TwoCategory.meridian_components' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.meridian_components

/--
info: ObeliskV6.Bridges.TwoCategory.meridian_components (components : Nat)
  (hE : ObeliskV6.Cited.FusionTwo.CorollaryE components ObeliskV6.Bridges.TwoCategory.cosetLabels.length) :
  components = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.meridian_components

/--
info: 'ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial

/--
info: ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial : ObeliskV6.Cited.FusionTwo.klein.Nontrivial
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial

/-! ## ObeliskV6.Bridges.DefectShadow — `ObeliskV6/Bridges/DefectShadow.lean` -/

/--
info: def ObeliskV6.Bridges.DefectShadow.checkTEq : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Bool :=
fun (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  (List.range n).all fun (i : Nat) => (List.range n).all fun (k : Nat) => A i k == B i k
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.checkTEq

/--
info: 'ObeliskV6.Bridges.DefectShadow.checkTEq_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.checkTEq_sound

/--
info: ObeliskV6.Bridges.DefectShadow.checkTEq_sound (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable)
  (h : ObeliskV6.Bridges.DefectShadow.checkTEq n A B = true) : Obelisk.Readings.Dynamics.TEq n A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.checkTEq_sound

/--
info: def ObeliskV6.Bridges.DefectShadow.shadow : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) =>
  (↑(ObeliskV6.Fusion.KramersWannier.D N i j * ObeliskV6.Fusion.KramersWannier.D N i j) : Rat) / 2 ^ N
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadow

/--
info: def ObeliskV6.Bridges.DefectShadow.DD : Nat → Nat → Nat → Int :=
fun (N i j : Nat) =>
  ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
    (ObeliskV6.Fusion.KramersWannier.D N) i j
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.DD

/--
info: def ObeliskV6.Bridges.DefectShadow.shadowTwice : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) =>
  (↑(ObeliskV6.Bridges.DefectShadow.DD N i j) : Rat) / 2 ^ N *
      ((↑(ObeliskV6.Bridges.DefectShadow.DD N i j) : Rat) / 2 ^ N) /
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadowTwice

/--
info: def ObeliskV6.Bridges.DefectShadow.shadowProcess : Nat → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N x : Nat) =>
  match x with
  | 0 => Obelisk.Readings.Dynamics.idT
  | 1 => ObeliskV6.Bridges.DefectShadow.shadow N
  | x => ObeliskV6.Bridges.DefectShadow.shadowTwice N
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadowProcess

/--
info: 'ObeliskV6.Bridges.DefectShadow.D_sq_three' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.D_sq_three

/--
info: ObeliskV6.Bridges.DefectShadow.D_sq_three (i : Nat) :
  i < 8 → ∀ (j : Nat), j < 8 → ObeliskV6.Fusion.KramersWannier.D 3 i j * ObeliskV6.Fusion.KramersWannier.D 3 i j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.D_sq_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.D_sq_four' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.D_sq_four

/--
info: ObeliskV6.Bridges.DefectShadow.D_sq_four (i : Nat) :
  i < 16 → ∀ (j : Nat), j < 16 → ObeliskV6.Fusion.KramersWannier.D 4 i j * ObeliskV6.Fusion.KramersWannier.D 4 i j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.D_sq_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_uniform_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_uniform_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_uniform_three (i j : Nat) (hi : i < 8) (hj : j < 8) :
  ObeliskV6.Bridges.DefectShadow.shadow 3 i j = 1 / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_uniform_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_uniform_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_uniform_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_uniform_four (i j : Nat) (hi : i < 16) (hj : j < 16) :
  ObeliskV6.Bridges.DefectShadow.shadow 4 i j = 1 / 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_uniform_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.shadow 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.shadow 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.shadowTwice 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.shadowTwice 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three :
  ObeliskV6.Bridges.DefectShadow.shadowTwice 3 0 0 ≠ ObeliskV6.Bridges.DefectShadow.shadowTwice 3 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four :
  ObeliskV6.Bridges.DefectShadow.shadowTwice 4 0 0 ≠ ObeliskV6.Bridges.DefectShadow.shadowTwice 4 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.no_join_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.no_join_three

/--
info: ObeliskV6.Bridges.DefectShadow.no_join_three :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 8 K (ObeliskV6.Bridges.DefectShadow.shadow 3)
        (ObeliskV6.Bridges.DefectShadow.shadowTwice 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.no_join_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.no_join_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.no_join_four

/--
info: ObeliskV6.Bridges.DefectShadow.no_join_four :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 16 K (ObeliskV6.Bridges.DefectShadow.shadow 4)
        (ObeliskV6.Bridges.DefectShadow.shadowTwice 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.no_join_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three

/--
info: ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three :
  Obelisk.Readings.Dynamics.Indivisible 8 (ObeliskV6.Bridges.DefectShadow.shadowProcess 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four

/--
info: ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four :
  Obelisk.Readings.Dynamics.Indivisible 16 (ObeliskV6.Bridges.DefectShadow.shadowProcess 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four

/--
info: def ObeliskV6.Bridges.DefectShadow.etaT : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) => (↑(ObeliskV6.Fusion.KramersWannier.eta N i j) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.etaT

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_squares_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_squares_three

/--
info: ObeliskV6.Bridges.DefectShadow.eta_squares_three :
  Obelisk.Readings.Dynamics.TEq 8
    (Obelisk.Readings.Dynamics.tmul 8 (ObeliskV6.Bridges.DefectShadow.etaT 3) (ObeliskV6.Bridges.DefectShadow.etaT 3))
    Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_squares_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_squares_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_squares_four

/--
info: ObeliskV6.Bridges.DefectShadow.eta_squares_four :
  Obelisk.Readings.Dynamics.TEq 16
    (Obelisk.Readings.Dynamics.tmul 16 (ObeliskV6.Bridges.DefectShadow.etaT 4) (ObeliskV6.Bridges.DefectShadow.etaT 4))
    Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_squares_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.etaT 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.etaT 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three

/--
info: ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three :
  Obelisk.Readings.Dynamics.DividesFrom 8 (ObeliskV6.Bridges.DefectShadow.etaT 3) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four

/--
info: ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four :
  Obelisk.Readings.Dynamics.DividesFrom 16 (ObeliskV6.Bridges.DefectShadow.etaT 4) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four

/-! ## ObeliskV6.Bridges.DefectShadow — `ObeliskV6/Bridges/DefectShadow.lean` -/

/--
info: 'ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three

/--
info: ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three :
  ((List.range 3).all fun (j : Nat) =>
      (List.range 8).all fun (i : Nat) =>
        (List.range 8).all fun (k : Nat) =>
          ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 3) i k *
                ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 3) i k ==
              1 &&
            ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j) i k *
                ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j) i k ==
              1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four

/--
info: ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four :
  ((List.range 4).all fun (j : Nat) =>
      (List.range 16).all fun (i : Nat) =>
        (List.range 16).all fun (k : Nat) =>
          ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 4) i k *
                ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 4) i k ==
              1 &&
            ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j) i k *
                ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j) i k ==
              1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible

/--
info: ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible :
  (∀ (f : Obelisk.MeridianSymmetry.Plane → Int),
      (∀ (p : Obelisk.MeridianSymmetry.Plane), 0 ≤ f p) →
        ∀ (p : Obelisk.MeridianSymmetry.Plane), 0 ≤ ObeliskV6.Bridges.MirrorFusion.L f p) ∧
    (∀ (c : Int) (p : Obelisk.MeridianSymmetry.Plane),
        ObeliskV6.Bridges.MirrorFusion.L (fun (x : Obelisk.MeridianSymmetry.Plane) => c) p = 2 * c) ∧
      ∀ (f : Obelisk.MeridianSymmetry.Plane → Int),
        ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f →
          ∀ (p : Obelisk.MeridianSymmetry.Plane),
            ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.L f) p =
              2 * (f p + ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible

/-! ## ObeliskV6.Bridges.TwoCategoryDatum — `ObeliskV6/Bridges/TwoCategoryDatum.lean` -/

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.sgn : Bool → Obelisk.MeridianSymmetry.Sign :=
fun (b : Bool) => if b = true then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.sgn

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.toSym : ObeliskV6.Cocycles.Z2xZ2.G → Obelisk.MeridianSymmetry.Sym :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  { swap := false, ex := ObeliskV6.Bridges.TwoCategoryDatum.sgn g.fst,
    ey := ObeliskV6.Bridges.TwoCategoryDatum.sgn g.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.toSym

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul (g h : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.TwoCategoryDatum.toSym (ObeliskV6.Cocycles.Z2xZ2.add g h) =
    (ObeliskV6.Bridges.TwoCategoryDatum.toSym g).mul (ObeliskV6.Bridges.TwoCategoryDatum.toSym h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  Obelisk.MeridianSymmetry.inKlein (ObeliskV6.Bridges.TwoCategoryDatum.toSym g) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective (g h : ObeliskV6.Cocycles.Z2xZ2.G)
  (e : ObeliskV6.Bridges.TwoCategoryDatum.toSym g = ObeliskV6.Bridges.TwoCategoryDatum.toSym h) : g = h
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein (s : Obelisk.MeridianSymmetry.Sym)
  (hs : Obelisk.MeridianSymmetry.inKlein s = true) :
  ∃ (g : ObeliskV6.Cocycles.Z2xZ2.G), ObeliskV6.Bridges.TwoCategoryDatum.toSym g = s
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_values

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_values :
  ObeliskV6.Bridges.TwoCategoryDatum.toSym (true, false) = Obelisk.MeridianSymmetry.sx ∧
    ObeliskV6.Bridges.TwoCategoryDatum.toSym (false, true) = Obelisk.MeridianSymmetry.sy ∧
      ObeliskV6.Bridges.TwoCategoryDatum.toSym (true, true) = Obelisk.MeridianSymmetry.c ∧
        ObeliskV6.Bridges.TwoCategoryDatum.toSym ObeliskV6.Cocycles.Z2xZ2.zero = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_values

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.inHG : ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => !g.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.inHG

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.TwoCategoryDatum.inHG g = true ↔
    Obelisk.MeridianSymmetry.inH (ObeliskV6.Bridges.TwoCategoryDatum.toSym g) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H (a b c d : ObeliskV6.Cocycles.Z2xZ2.G)
  (ha : ObeliskV6.Bridges.TwoCategoryDatum.inHG a = true) : ObeliskV6.Cocycles.Z2xZ2.pi a b c d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff (g g' : ObeliskV6.Cocycles.Z2xZ2.G) :
  (∃ (h1 : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (h2 : ObeliskV6.Cocycles.Z2xZ2.G),
        ObeliskV6.Bridges.TwoCategoryDatum.inHG h1 = true ∧
          ObeliskV6.Bridges.TwoCategoryDatum.inHG h2 = true ∧
            ObeliskV6.Cocycles.Z2xZ2.add h1 (ObeliskV6.Cocycles.Z2xZ2.add g h2) = g') ↔
    g.fst = g'.fst
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels : List Bool :=
(List.map (fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => g.fst) ObeliskV6.Cocycles.Z2xZ2.allG).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count : ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels.length = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.klein_components' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.klein_components

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.klein_components (components : Nat)
  (hE : ObeliskV6.Cited.FusionTwo.CorollaryE components ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels.length) :
  components = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.klein_components
/-! ## ObeliskV6.Bridges.Information.ChiSquare — `ObeliskV6/Bridges/Information/ChiSquare.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Information.ChiSquare.RS : Nat → (Nat → Rat) → Rat :=
fun (k : Nat) (f : Nat → Rat) => ObeliskV6.Sums.S k f
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.RS

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.rowM : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) (a : Nat) => ObeliskV6.Bridges.Information.ChiSquare.RS n fun (b : Nat) => p a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.rowM

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.colM : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) (b : Nat) => ObeliskV6.Bridges.Information.ChiSquare.RS n fun (a : Nat) => p a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.colM

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.chiSq : Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (p q : Nat → Nat → Rat) =>
  ObeliskV6.Bridges.Information.ChiSquare.RS n fun (a : Nat) =>
    ObeliskV6.Bridges.Information.ChiSquare.RS n fun (b : Nat) => (p a b - q a b) * (p a b - q a b) / q a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.chiSq

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.chiInfo : Nat → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) =>
  ObeliskV6.Bridges.Information.ChiSquare.chiSq n p fun (a b : Nat) =>
    ObeliskV6.Bridges.Information.ChiSquare.rowM n p a * ObeliskV6.Bridges.Information.ChiSquare.colM n p b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.chiInfo

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.law : Nat → Rat → (Nat → Nat → Int) → Nat → Nat → Rat :=
fun (n : Nat) (ε : Rat) (t : Nat → Nat → Int) (a b : Nat) => 1 / ((↑n : Rat) * (↑n : Rat)) + ε * (↑(t a b) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.law

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_zero

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_zero (k : Nat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_zero

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_ext

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_ext {k : Nat} {f g : Nat → Rat} (h : ∀ (i : Nat), i < k → f i = g i) :
  ObeliskV6.Bridges.Information.ChiSquare.RS k f = ObeliskV6.Bridges.Information.ChiSquare.RS k g
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_ext

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_add

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_add (k : Nat) (f g : Nat → Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => f i + g i) =
    ObeliskV6.Bridges.Information.ChiSquare.RS k f + ObeliskV6.Bridges.Information.ChiSquare.RS k g
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_add

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_mul

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_mul (k : Nat) (c : Rat) (f : Nat → Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => c * f i) =
    c * ObeliskV6.Bridges.Information.ChiSquare.RS k f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_mul

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_const

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_const (k : Nat) (c : Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (x : Nat) => c) = (↑k : Rat) * c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_const

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.cast_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.cast_S

/--
info: ObeliskV6.Bridges.Information.ChiSquare.cast_S (k : Nat) (f : Nat → Int) :
  (↑(ObeliskV6.Tables.S k f) : Rat) = ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => (↑(f i) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.cast_S

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'

/--
info: ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg' (e : Rat) : 0 ≤ e * e
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.law_rowM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.law_rowM

/--
info: ObeliskV6.Bridges.Information.ChiSquare.law_rowM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (a : Nat) :
  ObeliskV6.Bridges.Information.ChiSquare.rowM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) a =
    1 / (↑n : Rat) + ε * (↑(ObeliskV6.Tables.rowSum n t a) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.law_rowM

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.law_colM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.law_colM

/--
info: ObeliskV6.Bridges.Information.ChiSquare.law_colM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (b : Nat) :
  ObeliskV6.Bridges.Information.ChiSquare.colM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) b =
    1 / (↑n : Rat) + ε * (↑(ObeliskV6.Tables.colSum n t b) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.law_colM

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden

/--
info: ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
  (t : Nat → Nat → Int) :
  ((∀ (a : Nat),
        a < n →
          ObeliskV6.Bridges.Information.ChiSquare.rowM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) a =
            1 / (↑n : Rat)) ∧
      ∀ (b : Nat),
        b < n →
          ObeliskV6.Bridges.Information.ChiSquare.colM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) b =
            1 / (↑n : Rat)) ↔
    ObeliskV6.Tables.Hidden n t
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
  (ht : ObeliskV6.Tables.Hidden n t) :
  ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) =
    2 * ((↑n : Rat) * (↑n : Rat)) * (ε * ε) * (↑(ObeliskV6.Tables.Q n t) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
  (ht : ObeliskV6.Tables.Hidden n t) :
  0 ≤ ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
  (t : Nat → Nat → Int) (ht : ObeliskV6.Tables.Hidden n t) :
  ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) = 0 ↔
    ObeliskV6.Tables.Q n t = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.weighted : Nat → Nat → Rat :=
fun (a _b : Nat) => (if a = 0 then 1 / 2 else 1 / 4) * (1 / 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.weighted

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.weightedChi : (Nat → Nat → Int) → Rat :=
fun (t : Nat → Nat → Int) =>
  ObeliskV6.Bridges.Information.ChiSquare.chiSq 3
    (fun (a b : Nat) => ObeliskV6.Bridges.Information.ChiSquare.weighted a b + (↑(t a b) : Rat))
    ObeliskV6.Bridges.Information.ChiSquare.weighted
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.weightedChi

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break

/--
info: ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break :
  ObeliskV6.Tables.Q 3 (ObeliskV6.Tables.sq 2 0 0) = 2 ∧
    ObeliskV6.Tables.Q 3 (ObeliskV6.Tables.sq 2 1 1) = 2 ∧
      ObeliskV6.Bridges.Information.ChiSquare.weightedChi (ObeliskV6.Tables.sq 2 0 0) = 36 ∧
        ObeliskV6.Bridges.Information.ChiSquare.weightedChi (ObeliskV6.Tables.sq 2 1 1) = 48
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break

/-! ## ObeliskV6.Bridges.Information.EntropicOrder — `ObeliskV6/Bridges/Information/EntropicOrder.lean` -/

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.dim : Nat → (Nat → Nat) → Nat :=
fun (size : Nat) (dsq : Nat → Nat) => (List.map dsq (List.range size)).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.dim

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.le_dim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.le_dim

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.le_dim (dsq : Nat → Nat) {size a : Nat} (ha : a < size) :
  dsq a ≤ ObeliskV6.Bridges.Information.EntropicOrder.dim size dsq
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.le_dim

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one (dsq : Nat → Nat) (size : Nat)
  (h : ∀ (a : Nat), a < size → dsq a = 1) : ObeliskV6.Bridges.Information.EntropicOrder.dim size dsq = size
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one (size : Nat) (hs : 0 < size) (dsq : Nat → Nat)
  (h1 : dsq 0 = 1) (hpos : ∀ (a : Nat), a < size → 0 < dsq a) (e : Nat → Rat)
  (he : ObeliskV6.Cited.ZSMV.Eq_4_4 size dsq e) :
  (∀ (a : Nat), a < size → e a = e 0) ↔ ∀ (a : Nat), a < size → dsq a = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.pointed_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.pointed_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.pointed_values (size : Nat) (dsq : Nat → Nat)
  (h : ∀ (a : Nat), a < size → dsq a = 1) (e : Nat → Rat) (he : ObeliskV6.Cited.ZSMV.Eq_4_4 size dsq e) (a : Nat) :
  a < size → e a = (↑size : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.pointed_values

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.isingDsq : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 2 => 2
  | x => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.isingDsq

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees :
  ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 0 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.one ∧
    ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 1 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta ∧
      ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 2 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_values (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  e 0 = 4 ∧ e 1 = 4 ∧ e 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_values

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff (a : Nat) :
  a < ObeliskV6.Fusion.ising.size →
    (ObeliskV6.Bridges.Information.EntropicOrder.isingDsq a = 1 ↔ ObeliskV6.Fusion.ising.Invertible a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  (∀ (a : Nat), a < ObeliskV6.Fusion.ising.size → e a = e 0) ↔
    ∀ (a : Nat), a < ObeliskV6.Fusion.ising.size → ObeliskV6.Fusion.ising.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  e 2 ≠ e 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 2 => 4
  | x => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect (a : Nat) :
  a < 3 →
    ∀ (b : Nat),
      b < 3 →
        ((if a = 2 then 2 else 1) * if b = 2 then 2 else 1) =
          ObeliskV6.Fusion.sumTo (fun (c : Nat) => ObeliskV6.Fusion.repS3.N a b c * if c = 2 then 2 else 1) 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_values (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.repS3.size ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq e) :
  e 0 = 6 ∧ e 1 = 6 ∧ e 2 = 3 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_values

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff (a : Nat) :
  a < ObeliskV6.Fusion.repS3.size →
    (ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq a = 1 ↔ ObeliskV6.Fusion.repS3.Invertible a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.repS3.size ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq e) :
  (∀ (a : Nat), a < ObeliskV6.Fusion.repS3.size → e a = e 0) ↔
    ∀ (a : Nat), a < ObeliskV6.Fusion.repS3.size → ObeliskV6.Fusion.repS3.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible

/-! ## ObeliskV6.Bridges.PlanarCode — `ObeliskV6/Bridges/PlanarCode.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.PlanarCode.Edge : Type :=
Bool × Nat × Nat
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.Edge

/--
info: def ObeliskV6.Bridges.PlanarCode.hE : Nat → Nat → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) => (false, r, c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.hE

/--
info: def ObeliskV6.Bridges.PlanarCode.vE : Nat → Nat → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) => (true, r, c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.vE

/--
info: def ObeliskV6.Bridges.PlanarCode.xCheck : Nat → Nat → List ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) =>
  ([ObeliskV6.Bridges.PlanarCode.hE r c, ObeliskV6.Bridges.PlanarCode.hE r (c + 1)] ++
      if r > 0 then [ObeliskV6.Bridges.PlanarCode.vE (r - 1) c] else []) ++
    if r < 2 then [ObeliskV6.Bridges.PlanarCode.vE r c] else []
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xCheck

/--
info: def ObeliskV6.Bridges.PlanarCode.zCheck : Nat → Nat → List ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) =>
  ([ObeliskV6.Bridges.PlanarCode.hE r c, ObeliskV6.Bridges.PlanarCode.hE (r + 1) c] ++
      if c > 0 then [ObeliskV6.Bridges.PlanarCode.vE r (c - 1)] else []) ++
    if c < 2 then [ObeliskV6.Bridges.PlanarCode.vE r c] else []
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zCheck

/--
info: def ObeliskV6.Bridges.PlanarCode.xChecks : List (List ObeliskV6.Bridges.PlanarCode.Edge) :=
[ObeliskV6.Bridges.PlanarCode.xCheck 0 0, ObeliskV6.Bridges.PlanarCode.xCheck 0 1,
  ObeliskV6.Bridges.PlanarCode.xCheck 1 0, ObeliskV6.Bridges.PlanarCode.xCheck 1 1,
  ObeliskV6.Bridges.PlanarCode.xCheck 2 0, ObeliskV6.Bridges.PlanarCode.xCheck 2 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xChecks

/--
info: def ObeliskV6.Bridges.PlanarCode.zChecks : List (List ObeliskV6.Bridges.PlanarCode.Edge) :=
[ObeliskV6.Bridges.PlanarCode.zCheck 0 0, ObeliskV6.Bridges.PlanarCode.zCheck 0 1,
  ObeliskV6.Bridges.PlanarCode.zCheck 0 2, ObeliskV6.Bridges.PlanarCode.zCheck 1 0,
  ObeliskV6.Bridges.PlanarCode.zCheck 1 1, ObeliskV6.Bridges.PlanarCode.zCheck 1 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zChecks

/--
info: def ObeliskV6.Bridges.PlanarCode.zBar : List ObeliskV6.Bridges.PlanarCode.Edge :=
[ObeliskV6.Bridges.PlanarCode.hE 0 0, ObeliskV6.Bridges.PlanarCode.hE 0 1, ObeliskV6.Bridges.PlanarCode.hE 0 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zBar

/--
info: def ObeliskV6.Bridges.PlanarCode.xBar : List ObeliskV6.Bridges.PlanarCode.Edge :=
[ObeliskV6.Bridges.PlanarCode.hE 0 0, ObeliskV6.Bridges.PlanarCode.hE 1 0, ObeliskV6.Bridges.PlanarCode.hE 2 0]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xBar

/--
info: def ObeliskV6.Bridges.PlanarCode.phi : ObeliskV6.Bridges.PlanarCode.Edge → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => (e.fst, ObeliskV6.Forms.Orthogonal.exch e.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.phi

/--
info: def ObeliskV6.Bridges.PlanarCode.overlap : List ObeliskV6.Bridges.PlanarCode.Edge →
  List ObeliskV6.Bridges.PlanarCode.Edge → Nat :=
fun (s t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
  (List.filter (fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => t.contains e) s).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.overlap

/--
info: def ObeliskV6.Bridges.PlanarCode.sameSet : List ObeliskV6.Bridges.PlanarCode.Edge →
  List ObeliskV6.Bridges.PlanarCode.Edge → Bool :=
fun (s t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
  (s.all fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => t.contains e) &&
    t.all fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => s.contains e
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.sameSet

/--
info: 'ObeliskV6.Bridges.PlanarCode.css' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.css

/--
info: ObeliskV6.Bridges.PlanarCode.css :
  (ObeliskV6.Bridges.PlanarCode.xChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.zChecks.all fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.overlap s t % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.css

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_X_to_Z' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_X_to_Z

/--
info: ObeliskV6.Bridges.PlanarCode.phi_X_to_Z :
  (ObeliskV6.Bridges.PlanarCode.xChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.zChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi s) t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_X_to_Z

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_Z_to_X' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_Z_to_X

/--
info: ObeliskV6.Bridges.PlanarCode.phi_Z_to_X :
  (ObeliskV6.Bridges.PlanarCode.zChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.xChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi s) t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_Z_to_X

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_logicals' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_logicals

/--
info: ObeliskV6.Bridges.PlanarCode.phi_logicals :
  ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi ObeliskV6.Bridges.PlanarCode.zBar)
        ObeliskV6.Bridges.PlanarCode.xBar =
      true ∧
    ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi ObeliskV6.Bridges.PlanarCode.xBar)
        ObeliskV6.Bridges.PlanarCode.zBar =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_logicals

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry

/--
info: ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry :
  (ObeliskV6.Bridges.PlanarCode.zChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.overlap
            (List.map ObeliskV6.Bridges.PlanarCode.phi (ObeliskV6.Bridges.PlanarCode.xCheck 0 0)) t %
          2 ==
        1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry
