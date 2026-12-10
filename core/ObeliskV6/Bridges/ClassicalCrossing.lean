import Obelisk.SharedPorts
import ObeliskV6.Fusion.Crossing

/-!
# Join: at `A = 1` the crossing is the third pairing of four ports

Lean core only. Joins `Obelisk.ExteriorField` (ports and the bracket), `Obelisk.Distinctions` and
`Obelisk.SharedPorts` to `ObeliskV6.Fusion.Crossing` (the two-strand algebra and the crossing).

**The choice this file makes.** Four ports `p, q, r, s` stand at the four ends of two strands,
in order round the picture: `p, q` below, `r, s` above, `s` over `p`. A two-strand picture is
read on them by giving each strand the bracket of its two ends (`onPorts`): straight through
(`1`) joins `p` to `s` and `q` to `r`, so it reads `[q r][p s]`; turning back (`e`) joins `p` to
`q` and `r` to `s`, so it reads `[p q][r s]`. The third way to pair four ends, `p` to `r` and
`q` to `s`, is the one in which the two strands cross; it reads `[p r][q s]`.

**Proved.**
1. `classical_crossing`: at `A = B = 1` the crossing `1 + e` reads `[p r][q s]`: the crossed
   pairing. This is `ExteriorField.three_term`, rearranged. At `A = B = −1` it reads
   `−[p r][q s]` (`classical_crossing_neg`); at both values the loop is `−2`
   (`Fusion.Crossing.loop_boson`).
2. `deformed_crossing`: for any `A, B`, the crossing reads `A [p r][q s] + (B − A) [p q][r s]`.
   The deformation away from the crossed pairing is carried by one turn-back, with weight
   `B − A`.
3. `crossing_distinctions`: put the four distinctions at the four ends in their order on the line
   (`is`, `both`, `isNot`, `neither`). Then the classical crossing reads
   `[is isNot][both neither]`: the product of the brackets of the two pairs of distinctions,
   which `SharedPorts.distinctions_linked` proves are linked. Its value is `2`
   (`crossing_distinctions_value`), and the two pairings without a crossing read `1` each.
4. `crossing_linked`: both statements together, over any ordered ring: the classical crossing of
   the four distinctions is the pair `isPair`, `bothPair`, and that pair is linked.

So the linked pair of excitations in `Obelisk.SharedPorts` is the crossing at `A = 1`, and
`three_term` is the relation `σ = 1 + e` there. At that value `σ² = 1` and no knot can be told
from a circle (`Fusion.Crossing.cross_sq_eq_one_iff`, `trefoil_classical`,
`figure_eight_classical`); a value of `A` with `A⁴ ≠ 1` deforms the same relation into a braid
that sees them.

*Reading (not proved):* evaluating stacked pictures, not single ones, needs a rule for joining
an end of one picture to an end of the next (the inverse of the bracket on two directions); with
it, `1 + e` at `A = 1` is the classical exchange of two ends of `SL(2)` tensors and the loop value
`−2` is the bracket's own trace (Penrose's binor calculus). Not built here.
-/
namespace ObeliskV6.Bridges.ClassicalCrossing

open Lean.Grind Obelisk.ExteriorField Obelisk.Distinctions Obelisk.SharedPorts
open ObeliskV6.Fusion.Crossing

section Ring
variable {α : Type} [CommRing α]

/-- A two-strand picture read on four ports: each strand is the bracket of its two ends. -/
def onPorts (p q r s : Port α) (x : Two α) : α :=
  x.one * (bracket q r * bracket p s) + x.e * (bracket p q * bracket r s)

/-- **At `A = 1` the crossing is the crossed pairing** `[p r][q s]`. -/
theorem classical_crossing (p q r s : Port α) :
    onPorts p q r s (cross 1 1) = bracket p r * bracket q s := by
  have t := three_term p q r s
  simp only [onPorts, ObeliskV6.Fusion.Crossing.cross, bracket] at t ⊢; grind

/-- At `A = −1` the crossing is minus the crossed pairing. -/
theorem classical_crossing_neg (p q r s : Port α) :
    onPorts p q r s (cross (-1) (-1)) = -(bracket p r * bracket q s) := by
  have t := three_term p q r s
  simp only [onPorts, ObeliskV6.Fusion.Crossing.cross, bracket] at t ⊢; grind

/-- For any `A, B`: the crossing reads `A [p r][q s] + (B − A) [p q][r s]`. -/
theorem deformed_crossing (A B : α) (p q r s : Port α) :
    onPorts p q r s (cross A B)
      = A * (bracket p r * bracket q s) + (B - A) * (bracket p q * bracket r s) := by
  have t := three_term p q r s
  simp only [onPorts, ObeliskV6.Fusion.Crossing.cross, bracket] at t ⊢; grind

/-- The classical crossing of the four distinctions is the product of the brackets of the two
pairs of distinctions. -/
theorem crossing_distinctions :
    onPorts (is : Port α) both isNot neither (cross 1 1)
      = bracket (is : Port α) isNot * bracket (both : Port α) neither :=
  classical_crossing is both isNot neither

/-- Its value is `2`; each pairing without a crossing reads `1`. -/
theorem crossing_distinctions_value :
    onPorts (is : Port α) both isNot neither (cross 1 1) = 2 ∧
    bracket (both : Port α) isNot * bracket (is : Port α) neither = 1 ∧
    bracket (is : Port α) both * bracket (isNot : Port α) neither = 1 := by
  simp only [onPorts, ObeliskV6.Fusion.Crossing.cross, bracket, is, isNot, both, neither]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end Ring

section Order
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **The classical crossing of the four distinctions is a linked pair.** It reads the brackets
of `isPair` and `bothPair`, and those two excitations are linked. -/
theorem crossing_linked :
    onPorts (is : Port α) both isNot neither (cross 1 1)
      = bracket (isPair : Excitation α).p isPair.q * bracket (bothPair : Excitation α).p bothPair.q
    ∧ Linked (isPair : Excitation α) bothPair :=
  ⟨crossing_distinctions, distinctions_linked⟩

end Order

end ObeliskV6.Bridges.ClassicalCrossing
