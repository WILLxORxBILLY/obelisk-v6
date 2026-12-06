import ObeliskV6.Bridges.Meridian
import Obelisk.EndpointKernel
import Obelisk.ThreeOrders

/-!
# Bridge: what the totals at the two setpoints cannot see, on the cells of a meridian grid

Lean core only. Joins `Obelisk` (the primitives, `Obelisk.EndpointKernel`) to the grid of
`Bridges.Meridian`.

**The choice this file makes.** The same as `Bridges.Meridian`: one meridian `θ` and `n` levels
`0 < x 0 < … < x (n-1) = 1`, ordered only. A field `f` (rational values) is read at the grid
points that are cells and nowhere else (`cellSample`).

**Proved, for every `n` and any such levels:**
1. `x_gridPt`, `y_gridPt`: grid point `(a, b)` has its radial setpoint at depth `x a` and its
   vertical setpoint at depth `x b`. So row `a` of the sample is the cells whose radial
   setpoint is at level `a`, and column `b` the cells whose vertical setpoint is at level `b`.
   The row and column sums are the totals of the field at each setpoint level.
2. `cellSample_of_cell`, `cellSample_of_not_cell`: the sample is the field on cells and zero off
   them.
3. `square_on_cells`: for `0 < a < b < n` the four grid points `(a-1, b-1)`, `(a, b)`,
   `(a-1, b)`, `(a, b-1)` are all cells. A unit square there moves weight from the pairing
   `{(a-1, b-1), (a, b)}` to the pairing `{(a-1, b), (a, b-1)}` and changes no total.
4. `cell_kernel`: a field's totals at every setpoint level vanish exactly when its sample is a
   sum of such unit squares, one free coefficient per pair `0 < a < b < n`.
5. `same_totals_iff`: two fields have the same totals at every setpoint level exactly when their
   samples differ by such a sum.
6. `cell_kernel_count`: there are `(n - 1)(n - 2) / 2` such squares.

**Compare.** On the full `n × n` square, without the cell rule, the part the totals miss has
`(n - 1)²` free entries (`ObeliskV6.Tables`). The two-setpoint rule cuts it to
`(n - 1)(n - 2) / 2`.
-/
namespace ObeliskV6.Bridges.CellKernel

open Obelisk Obelisk.EndpointKernel ObeliskV6.Bridges.Meridian Lean.Grind

section Depths
variable {α : Type} {Θ : Type} [CommRing α]

/-- The radial setpoint of grid point `(a, b)` is at depth `x a`. -/
theorem x_gridPt (x : Nat → α) (θ : Θ) (a b : Nat) :
    ThreeOrders.x (gridPt x θ a b) = x a := by
  simp only [ThreeOrders.x, radialSetpoint, gridPt]; grind

/-- The vertical setpoint of grid point `(a, b)` is at depth `x b`. -/
theorem y_gridPt (x : Nat → α) (θ : Θ) (a b : Nat) :
    ThreeOrders.y (gridPt x θ a b) = x b := by
  simp only [ThreeOrders.y, verticalSetpoint, gridPt]

/-- A field read at the grid points that are cells (`a ≤ b`), zero elsewhere. -/
def cellSample (x : Nat → α) (θ : Θ) (f : Pt α Θ → Rat) : Grid :=
  fun a b => if a ≤ b then f (gridPt x θ a b) else 0

theorem cellSample_below (x : Nat → α) (θ : Θ) (f : Pt α Θ → Rat) :
    ∀ i j, j < i → cellSample x θ f i j = 0 := by
  intro i j h
  have : ¬ i ≤ j := by omega
  simp only [cellSample, this, ↓reduceIte]

theorem cellSample_sub (x : Nat → α) (θ : Θ) (f g : Pt α Θ → Rat) (a b : Nat) :
    cellSample x θ (fun p => f p - g p) a b = cellSample x θ f a b - cellSample x θ g a b := by
  simp only [cellSample]; split <;> grind

end Depths

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem cellSample_of_cell {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) (f : Pt α Θ → Rat)
    {a b : Nat} (ha : a < n) (hb : b < n) (hc : IsCell (gridPt x θ a b)) :
    cellSample x θ f a b = f (gridPt x θ a b) := by
  have : a ≤ b := (gridPt_isCell_iff L θ ha hb).1 hc
  simp only [cellSample, this, ↓reduceIte]

theorem cellSample_of_not_cell {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ)
    (f : Pt α Θ → Rat) {a b : Nat} (ha : a < n) (hb : b < n) (hc : ¬ IsCell (gridPt x θ a b)) :
    cellSample x θ f a b = 0 := by
  have : ¬ a ≤ b := fun h => hc ((gridPt_isCell_iff L θ ha hb).2 h)
  simp only [cellSample, this, ↓reduceIte]

/-- The four corners of a unit square at `0 < a < b < n` are all cells. -/
theorem square_on_cells {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : 0 < a) (hab : a < b) (hb : b < n) :
    IsCell (gridPt x θ (a - 1) (b - 1)) ∧ IsCell (gridPt x θ a b) ∧
    IsCell (gridPt x θ (a - 1) b) ∧ IsCell (gridPt x θ a (b - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (gridPt_isCell_iff L θ (by omega) (by omega)).2 (by omega)

end Order

section Kernel
variable {α : Type} {Θ : Type} [CommRing α]

/-- **The totals at both setpoints vanish ⇔ the cell sample is a sum of unit squares.** -/
theorem cell_kernel (x : Nat → α) (θ : Θ) (f : Pt α Θ → Rat) (n : Nat) :
    zeroMargins n (cellSample x θ f) ↔
      ∃ c : Grid, (∀ a b, ¬ (0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ i j, i < n → j < n → cellSample x θ f i j = squareSum c i j :=
  kernel_is_square_span _ n (cellSample_below x θ f)

/-- **Same totals at every setpoint level ⇔ the samples differ by a sum of unit squares.** -/
theorem same_totals_iff (x : Nat → α) (θ : Θ) (f g : Pt α Θ → Rat) (n : Nat) :
    ((∀ i, i < n → sumTo n (cellSample x θ f i) = sumTo n (cellSample x θ g i)) ∧
     (∀ j, j < n → sumTo n (fun i => cellSample x θ f i j) =
        sumTo n (fun i => cellSample x θ g i j))) ↔
      ∃ c : Grid, (∀ a b, ¬ (0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ i j, i < n → j < n →
          cellSample x θ f i j - cellSample x θ g i j = squareSum c i j := by
  have hd := cell_kernel x θ (fun p => f p - g p) n
  simp only [zeroMargins] at hd
  have row (i : Nat) : sumTo n (cellSample x θ (fun p => f p - g p) i) =
      sumTo n (cellSample x θ f i) - sumTo n (cellSample x θ g i) := by
    rw [sumTo_sub]; congr 1; funext j; exact cellSample_sub x θ f g i j
  have col (j : Nat) : sumTo n (fun i => cellSample x θ (fun p => f p - g p) i j) =
      sumTo n (fun i => cellSample x θ f i j) - sumTo n (fun i => cellSample x θ g i j) := by
    rw [sumTo_sub]; congr 1; funext i; exact cellSample_sub x θ f g i j
  constructor
  · intro ⟨hr, hc⟩
    obtain ⟨c, hs, hv⟩ := hd.1 ⟨fun i hi => by rw [row, hr i hi]; grind,
      fun j hj => by rw [col, hc j hj]; grind⟩
    exact ⟨c, hs, fun i j hi hj => by rw [← cellSample_sub]; exact hv i j hi hj⟩
  · intro ⟨c, hs, hv⟩
    have := hd.2 ⟨c, hs, fun i j hi hj => by rw [cellSample_sub]; exact hv i j hi hj⟩
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have h := this.1 i hi; rw [row] at h; grind
    · have h := this.2 j hj; rw [col] at h; grind

end Kernel

/-- **There are `(n - 1)(n - 2) / 2` unit squares on the cells.** -/
theorem cell_kernel_count (n : Nat) :
    (∀ a b, (a, b) ∈ corners n ↔ 0 < a ∧ a < b ∧ b < n) ∧
    2 * (corners n).length = (n - 1) * (n - 2) :=
  ⟨corner_membership n, twice_free_coordinate_count n⟩

end ObeliskV6.Bridges.CellKernel
