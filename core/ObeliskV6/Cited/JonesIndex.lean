import Std
import Lean

/-!
# Cited Jones positivity restriction

V. F. R. Jones, "Index for subfactors", Inventiones mathematicae 72 (1983),
1-25, DOI: 10.1007/BF01389127, Theorem 4.1.1(iii), printed pp. 12-13.
Original scan: https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN356556735_0072/LOG_0007.pdf

Verbatim opening: "Let M be a von Neumann algebra with faithful normal
normalized trace tr."

For the projection tower and Markov trace specified in that theorem, part (iii)
gives tau <= 1/4 or tau = (1/4) sec^2(pi/n), n = 3, 4, ... . Here
tau = 1/d^2, so the corresponding index d^2 is at least four or equals
4 cos^2(pi/n). The normalization and the passage from positive loop Gram
forms, after quotienting their radicals, to the trace/GNS realization belong
to the cited external result used here; they are not proved in this file.

As in Cited.ENO, the external classification is a proposition supplied as an
explicit hypothesis. It is never introduced as an axiom.

The intended ordered field is the reals, `cosSq k` denotes cos(pi/k)^2, and
`positive d` denotes positivity of the canonical Temperley-Lieb loop Gram
forms at every finite size. The Bridges layer supplies that actual predicate.
Lean core has no analytic cosine; its values are declared data, with the two
exact special values used by the memory bridge exposed below. This file does
not construct real numbers, analytic cosine, von Neumann algebras, or prove
the analytic classification. In particular, an arbitrary `CosineSquares`
object alone does not assert that its entries are analytic cosine values.
-/

namespace ObeliskV6.Cited.JonesIndex

universe u

/-- The declared values cos(pi/k)^2 and their exact third and fourth levels. -/
structure CosineSquares (K : Type u) [Lean.Grind.Field K] where
  value : Nat → K
  at_three : value 3 = 1 / 4
  at_four : value 4 = 1 / 2

instance {K : Type u} [Lean.Grind.Field K] :
    CoeFun (CosineSquares K) (fun _ => Nat → K) := ⟨CosineSquares.value⟩

/-- The finite Jones index range, with `s` representing the loop weight squared. -/
def AllowedIndex {K : Type u} [Lean.Grind.Field K] [LE K]
    (cosSq : CosineSquares K) (s : K) : Prop :=
  4 ≤ s ∨ ∃ k : Nat, 3 ≤ k ∧ s = 4 * cosSq k

/-- The cited restriction in loop-Gram form. The concrete positivity predicate
and the declared analytic cosine values remain visible parameters. -/
def PositivityRestriction {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
    (positive : K → Prop) (cosSq : CosineSquares K) : Prop :=
  ∀ d : K, 0 < d → positive d → AllowedIndex cosSq (d * d)

end ObeliskV6.Cited.JonesIndex
