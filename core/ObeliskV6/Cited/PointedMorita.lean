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
and are read in `ℚ/ℤ` (the torsion subgroup of `U(1) ≅ ℝ/ℤ`; for a finite group `G`, the inclusion
`ℚ/ℤ ↪ ℝ/ℤ` induces `H^n(G; ℚ/ℤ) ≅ H^n(G; ℝ/ℤ)` for every `n > 0` because `H^n(G; ℝ/ℚ) = 0` by
averaging; coboundary is up to integers).

* `cob3 mul η`: the coboundary of a 3-cochain, trivial action.
* `TrivialOn mul A π`: `π` restricted to `A` is `δη` up to integers, for some rational `η`.
* `PointedMoritaCriterion mul A morita`: `morita π ↔ TrivialOn mul A π`, where `morita π` is the
  (uninterpreted) statement "`2Vect^{π|A}_A` is Morita equivalent to `2Vect_A`". Lean has no
  fusion 2-categories here.
* `CentreDetectsMorita centreEquiv morita`: Décoppet's conjecture (Rem. 5.3.5) that the Drinfeld
  centre determines the Morita class modulo the Witt group `W`, read for `2Vect^π_G` against
  `2Vect_G`: equal centres (`centreEquiv π`) give a Morita equivalence after a factor `Mod(B)`,
  and the proof of Prop. 5.3.9 removes that factor. A conjecture, cited as a hypothesis.
* `SpannedBy3 mul u v w`: every `ℚ/ℤ`-valued 4-cocycle is, up to a coboundary, a `{0,1}`
  combination of `u, v, w`. For `G = Q₈ × ℤ/2` this is the Künneth formula for integral
  cohomology (Hatcher, *Algebraic Topology*, §3.B), with `H*(Q₈; ℤ) = ℤ, 0, (ℤ/2)², 0, ℤ/8, …`
  (Cartan–Eilenberg, *Homological Algebra*, XII.7, periodicity of period `4`) and
  `H*(ℤ/2; ℤ) = ℤ, 0, ℤ/2, 0, ℤ/2, …`: `H⁴(G; U(1)) ≅ H⁵(G; ℤ) ≅ Tor(ℤ/8, ℤ/2) ⊕ Tor((ℤ/2)², ℤ/2)
  ≅ (ℤ/2)³`, so three independent classes of order `2` generate it.

The coboundary of a 4-cochain is `cob4`; `CocycleQZ` says a rational 4-cochain is a cocycle
modulo integers.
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

/-- The coboundary of a 4-cochain, trivial action. -/
def cob4 (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Fin n → Rat)
    (g h k l m : Fin n) : Rat :=
  f h k l m - f (mul g h) k l m + f g (mul h k) l m - f g h (mul k l) m + f g h k (mul l m) -
    f g h k l

/-- A rational 4-cochain that is a cocycle modulo integers: a class in `H⁴(G; ℚ/ℤ)`. -/
def CocycleQZ (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Fin n → Rat) : Prop :=
  ∀ g h k l m : Fin n, ∃ z : Int, cob4 mul f g h k l m = z

/-- Décoppet, arXiv:2211.04917, Rem. 5.3.5 (a conjecture), with the proof of Prop. 5.3.9: if the
Drinfeld centres of `2Vect^π_G` and `2Vect_G` are equivalent (`centreEquiv π`), then `2Vect^π_G`
is Morita equivalent to `2Vect_G` (`morita π`). -/
def CentreDetectsMorita (centreEquiv morita : (Fin n → Fin n → Fin n → Fin n → Rat) → Prop) :
    Prop :=
  ∀ π, centreEquiv π → morita π

/-- Künneth (with the cohomology of the factors): every class of `H⁴(G; ℚ/ℤ)` is a `{0,1}`
combination of `u, v, w` up to a coboundary. -/
def SpannedBy3 (mul : Fin n → Fin n → Fin n) (u v w : Fin n → Fin n → Fin n → Fin n → Rat) :
    Prop :=
  ∀ f, CocycleQZ mul f → ∃ a b c : Nat, a < 2 ∧ b < 2 ∧ c < 2 ∧
    TrivialOn mul (fun _ => true)
      (fun g h k l => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l)

end ObeliskV6.Cited.PointedMorita
