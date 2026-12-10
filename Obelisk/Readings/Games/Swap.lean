import Obelisk.SwapFields
import Obelisk.EndpointKernel
import Obelisk.Readings.Games.Tables

/-!
# A game between the two fields, and the swap

Lean core only. Reading: it adds a payoff to the primitives. Uses plus, minus and order.

The two fields each choose a setpoint depth: the radial field chooses `x` and the vertical field
chooses `y`. The play is then one point, `p` with `(x p, y p) = (x, y)` (`Obelisk.Pairs`). A payoff
is a field `F` in the sense of `Obelisk.SwapFields`: `F p` is what the radial field receives at the
play `p`. The game is symmetric in the two fields: the vertical field receives, at `p`, what the
radial field would receive at the exchanged play, `F (Φ p)`, where `Φ` is the swap of the two
setpoint depths. The plays with `x = y` are exactly the boundary.

* `zeroSum_iff_odd`, `commonInterest_iff_even`: the game is zero-sum between the two fields exactly
  when its payoff is odd under `Φ`, and of common interest exactly when its payoff is even.
* `split_game`: twice every payoff is a common-interest payoff plus a zero-sum payoff, the even and
  odd parts of `SwapFields.split`. `split_unique`: there is only one such split.
* `zeroSum_draw_on_boundary`: a zero-sum game between the two fields is a draw at every play on
  the boundary.
* `ofTable`, `odd_iff_zeroSum`, `even_iff_commonInterest`: a payoff that depends on the play only
  through the two depths is a game table on depths, and the field is odd (even) under `Φ` exactly
  when the table is zero-sum (common interest).
* `endpoint_sees_gradient` (**join with `Obelisk.EndpointKernel`**): a zero-sum table on setpoint
  bins `0, …, n−1` is fixed by its endpoint totals (`EndpointKernel.determined`) exactly when it is
  a gradient on those bins. The endpoint totals see the transitive part of the game; its cyclic
  part is what they lose.
-/
namespace Obelisk.Games
open Obelisk Obelisk.ThreeOrders Obelisk.SwapFields Lean.Grind

section FieldGames
variable {α Θ β : Type} [CommRing α] [CommRing β]

/-- The payoff to the vertical field at the play `p`, in a game symmetric in the two fields. -/
def verticalPayoff (F : Field α Θ β) : Field α Θ β := fun p => F (swap p)

/-- Zero-sum between the two fields. -/
def FieldZeroSum (F : Field α Θ β) : Prop := ∀ p, F p + verticalPayoff F p = 0

/-- Common interest between the two fields. -/
def FieldCommonInterest (F : Field α Θ β) : Prop := ∀ p, F p = verticalPayoff F p

theorem zeroSum_iff_odd (F : Field α Θ β) : FieldZeroSum F ↔ SwapFields.Odd F := by
  constructor
  · intro h p; have := h p; simp only [verticalPayoff] at this; grind
  · intro h p; have := h p; simp only [verticalPayoff]; grind

omit [CommRing β] in
theorem commonInterest_iff_even (F : Field α Θ β) :
    FieldCommonInterest F ↔ SwapFields.Even F := by
  constructor
  · intro h p; exact (h p).symm
  · intro h p; exact (h p).symm

/-- **The split.** Twice every payoff is a common-interest payoff plus a zero-sum payoff. -/
theorem split_game (F : Field α Θ β) :
    FieldCommonInterest (evenPart F) ∧ FieldZeroSum (oddPart F) ∧
      ∀ p, 2 * F p = evenPart F p + oddPart F p :=
  ⟨(commonInterest_iff_even _).2 (evenPart_even F), (zeroSum_iff_odd _).2 (oddPart_odd F),
    split F⟩

theorem split_unique [NoNatZeroDivisors β] (F E O : Field α Θ β) (hE : FieldCommonInterest E)
    (hO : FieldZeroSum O) (h : ∀ p, 2 * F p = E p + O p) (p : Pt α Θ) :
    E p = evenPart F p ∧ O p = oddPart F p := by
  have he := hE p
  have ho := hO p
  have h1 := h p
  have h2 := h (swap p)
  simp only [verticalPayoff] at he ho
  simp only [evenPart, oddPart]
  constructor <;> grind

/-- A zero-sum game between the two fields is a draw on the boundary. -/
theorem zeroSum_draw_on_boundary [NoNatZeroDivisors β] (F : Field α Θ β) (h : FieldZeroSum F)
    (p : Pt α Θ) (hp : x p = y p) : F p = 0 :=
  odd_vanishes_on_boundary F ((zeroSum_iff_odd F).1 h) p hp

/-- The payoff field of a table on depths: the radial field playing depth `x` against the vertical
field playing depth `y` receives `G x y`. -/
def ofTable (G : Table α β) : Field α Θ β := fun p => G (x p) (y p)

theorem x_ofPair (a b : α) (θ : Θ) : x (ofPair a b θ) = a := by
  simp only [x, ofPair, radialSetpoint]; grind

theorem y_ofPair (a b : α) (θ : Θ) : y (ofPair a b θ) = b := by
  simp only [y, ofPair, verticalSetpoint]

theorem odd_iff_zeroSum (G : Table α β) (θ : Θ) :
    SwapFields.Odd (ofTable (Θ := Θ) G) ↔ ZeroSum G := by
  constructor
  · intro h a b
    have := h (ofPair a b θ)
    simp only [ofTable, x_swap, y_swap, x_ofPair, y_ofPair] at this
    grind
  · intro h p
    have := h (x p) (y p)
    simp only [ofTable, x_swap, y_swap]
    grind

omit [CommRing β] in
theorem even_iff_commonInterest (G : Table α β) (θ : Θ) :
    SwapFields.Even (ofTable (Θ := Θ) G) ↔ CommonInterest G := by
  constructor
  · intro h a b
    have := h (ofPair b a θ)
    simp only [ofTable, x_swap, y_swap, x_ofPair, y_ofPair] at this
    exact this
  · intro h p
    simp only [ofTable, x_swap, y_swap]
    exact (h (x p) (y p)).symm

end FieldGames

/-! ## The endpoint totals see the transitive part -/

/-- **Join with `Obelisk.EndpointKernel`.** A zero-sum table on the setpoint bins `0, …, n−1` is
fixed by its endpoint totals exactly when it is a gradient on those bins. -/
theorem endpoint_sees_gradient (n : Nat) (G : EndpointKernel.Grid)
    (h : ∀ i j, G i j + G j i = 0) :
    EndpointKernel.determined n G ↔ ∃ r : Nat → Rat, ∀ i j, i < n → j < n → G i j = r i - r j := by
  rw [EndpointKernel.determined_iff_endpoint_sum]
  constructor
  · intro ⟨F, H, hF⟩
    refine ⟨F, fun i j hi hj => ?_⟩
    have hjj := hF j j (Nat.le_refl j) hj
    have hd := h j j
    by_cases hij : i ≤ j
    · have := hF i j hij hj; grind
    · have hji : j ≤ i := by omega
      have h1 := hF j i hji hi
      have hii := hF i i (Nat.le_refl i) hi
      have hdi := h i i
      have := h i j
      grind
  · intro ⟨r, hr⟩
    exact ⟨r, fun j => -r j, fun i j hij hj => by rw [hr i j (by omega) hj]; grind⟩

end Obelisk.Games
