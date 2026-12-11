import Obelisk.Pairs
import ObeliskV6.Sums
import ObeliskV6.Fusion.Rings
import ObeliskV6.Fusion.Convolution

/-!
# Join: the finite sums are one sum

Lean core only. Joins `Obelisk.Pairs` (`sumTo`, over `Rat`) to `Sums` (`S`, over any commutative
ring), `Fusion.Rings` (`sumTo`, over `Nat`) and `Fusion.Convolution` (`S`, over any type with `+`
and `0`).

**Proved.**
* `pairs_sumTo_eq`: `Obelisk.sumTo n f = Sums.S n f` over `Rat`.
* `fusion_sumTo_cast`: the cast to `Rat` of `Fusion.sumTo f n` is `Sums.S n` of the cast of `f`.
* `fusion_sumTo_cast_int`: the same cast to `Int`.
* `convolution_S_eq`: `Convolution.S n f = Sums.S n f` over any commutative ring.

There is no choice here: each statement is an equality of the same recursion.
-/

namespace ObeliskV6.Bridges.ThreeSums

/-- `Obelisk.sumTo` is `Sums.S` over `Rat`. -/
theorem pairs_sumTo_eq (n : Nat) (f : Nat → Rat) : Obelisk.sumTo n f = ObeliskV6.Sums.S n f := by
  induction n with
  | zero => rfl
  | succ n ih => show Obelisk.sumTo n f + f n = ObeliskV6.Sums.S n f + f n; rw [ih]

/-- `Fusion.sumTo`, cast to `Rat`, is `Sums.S` of the cast. -/
theorem fusion_sumTo_cast (f : Nat → Nat) (n : Nat) :
    ((ObeliskV6.Fusion.sumTo f n : Nat) : Rat) = ObeliskV6.Sums.S n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((ObeliskV6.Fusion.sumTo f n + f n : Nat) : Rat) = ObeliskV6.Sums.S n _ + (f n : Rat)
    rw [Rat.natCast_add, ih]

/-- `Fusion.sumTo`, cast to `Int`, is `Sums.S` of the cast. -/
theorem fusion_sumTo_cast_int (f : Nat → Nat) (n : Nat) :
    ((ObeliskV6.Fusion.sumTo f n : Nat) : Int) = ObeliskV6.Sums.S n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((ObeliskV6.Fusion.sumTo f n + f n : Nat) : Int) = ObeliskV6.Sums.S n _ + (f n : Int)
    rw [Int.natCast_add, ih]

/-- `Convolution.S` is `Sums.S` over any commutative ring. -/
theorem convolution_S_eq {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α) :
    ObeliskV6.Fusion.Convolution.S n f = ObeliskV6.Sums.S n f := by
  induction n with
  | zero => rfl
  | succ n ih => show ObeliskV6.Fusion.Convolution.S n f + f n = ObeliskV6.Sums.S n f + f n; rw [ih]

end ObeliskV6.Bridges.ThreeSums
