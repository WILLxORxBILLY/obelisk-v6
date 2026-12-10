import ObeliskV6.Bridges.CellKernel

/-! # Guard entries for `ObeliskV6.Bridges.CellKernel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
