/-!
# Cited — when a pointed fusion 2-category is Morita equivalent to the untwisted one

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop`, never an
`axiom`; a theorem that uses it takes it as a hypothesis. Quotation read from the arXiv PDF on
2026-12-10 (2211.04917 v4).

## The quotation

**Décoppet, "Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories",
arXiv:2211.04917 (v4, Aug. 2024).** Proposition 5.3.9 states the bijection
`W(Rep(G)) ≅ W × H⁴(G; k×)`. Its proof, for `C₁ = 2Vect^{π₁}_{G₁} ⊠ Mod(B₁)` and
`C₂ = 2Vect^{π₂}_{G₂} ⊠ Mod(B₂)`, ends: "In particular, 2Vect^{π₁}_{G₁} and 2Vect^{π₂}_{G₂} are
Morita equivalent. As G₁ ≅ G₂, it follows readily from lemmas 4.2.1 and 3.2.1 that such a Morita
equivalence has to be implemented by an equivalence of fusion 2-categories
2Vect^{π₁}_{G₁} ≃ 2Vect^{π₂}_{G₂}, that is, there exists an isomorphism of groups f : G₁ ≅ G₂ such
that f*π₂ is cohomologous to π₁. Conversely, if there exists an isomorphism of groups
f : G₁ ≅ G₂ such that f*π₂ is cohomologous to π₁, and B₁ and B₂ are Witt equivalent, then C₁ and
C₂ are manifestly Morita equivalent."
Theorem 2.3.2: "Let C and D be Morita equivalent multifusion 2-categories, then there is an
equivalence Z(C) ≃ Z(D) of braided monoidal 2-categories." Remark 5.3.5 conjectures that the
Drinfeld centre determines the Morita class up to the Witt group `W`; so inequivalence of the
centres is not stated here.

## What is stated

Take `B₁ = B₂ = Vect` and `π₂ = 0`. Then `f*π₂ = 0` for every `f`, so the criterion reads:
`2Vect^π_G` is Morita equivalent to `2Vect_G` exactly when `π` is a coboundary. The group is a
subset `A` of a finite carrier `Fin n` closed under a product `mul`. Cochains take values in `ℚ`
and are read in `ℚ/ℤ ≅ U(1)` (coboundary up to integers).

* `cob3 mul η`: the coboundary of a 3-cochain, trivial action.
* `TrivialOn mul A π`: `π` restricted to `A` is `δη` up to integers, for some rational `η`.
* `PointedMoritaCriterion mul A morita`: `morita π ↔ TrivialOn mul A π`, where `morita π` is the
  (uninterpreted) statement "`2Vect^{π|A}_A` is Morita equivalent to `2Vect_A`". Lean has no
  fusion 2-categories here.
-/
namespace ObeliskV6.Cited.PointedMorita

variable {n : Nat}

/-- The coboundary of a 3-cochain, trivial action: `δη(g,h,k,l)`. -/
def cob3 (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Fin n → Rat)
    (g h k l : Fin n) : Rat :=
  η h k l - η (mul g h) k l + η g (mul h k) l - η g h (mul k l) + η g h k

/-- `π` restricted to `A` is a coboundary in `ℚ/ℤ`. -/
def TrivialOn (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
    (π : Fin n → Fin n → Fin n → Fin n → Rat) : Prop :=
  ∃ η : Fin n → Fin n → Fin n → Rat, ∀ g h k l : Fin n, A g = true → A h = true → A k = true →
    A l = true → ∃ m : Int, π g h k l - cob3 mul η g h k l = m

/-- Décoppet, arXiv:2211.04917, proof of Prop. 5.3.9, with `π₂ = 0`: `2Vect^{π|A}_A` is Morita
equivalent to `2Vect_A` (`morita π`) exactly when `π|A` is a coboundary. -/
def PointedMoritaCriterion (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
    (morita : (Fin n → Fin n → Fin n → Fin n → Rat) → Prop) : Prop :=
  ∀ π : Fin n → Fin n → Fin n → Fin n → Rat, morita π ↔ TrivialOn mul A π

end ObeliskV6.Cited.PointedMorita
