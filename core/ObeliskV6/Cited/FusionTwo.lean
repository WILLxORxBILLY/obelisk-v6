import ObeliskV6.Cocycles.Z2xZ2

/-!
# Cited — Décoppet, Huston, Johnson-Freyd, Nikshych, Penneys, Plavnik, Reutter, Yu, *The Classification of Fusion 2-Categories*, arXiv:2411.05907v1

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop`, never an
`axiom`; a theorem that uses it takes it as a hypothesis. The quotations below were read from the
paper (v1, dated 12 November 2024) on 2026-12-09.

## The quotations

**Theorem A (All bosons).** "Bosonic fusion 2-categories are parameterised by the following data:
• A nondegenerate braided fusion 1-category A; • An inclusion of finite groups ι : H ↪ G; • A
monoidal functor ρ : H → Aut^br(A), where Aut^br(A) denotes the 1-groupoid of braided
autoequivalences of A; • A class π ∈ H⁴(BG, ℂ×); and • A homotopy between the anomaly of ρ and
π|_H."

**Example 1.6.** "Let us consider the case when H is the trivial group in Theorem A. Then the only
non-trivial data is a nondegenerate braided fusion 1-category A, and a class π in H⁴(G; ℂ×). The
corresponding fusion 2-category is the 2-Deligne tensor product 2Vect^π_G ⊠ Mod(A)."

**Corollary E.** "The connected components of a fusion 2-categories whose corresponding inclusion
of finite (super)groups is H ↪ G are in bijective correspondence with the double cosets H\G/H.
Moreover, this correspondence is compatible with the fusion rules."

## What this module states

A *pointed datum* is the case `A = Vect`, `H = 1` of Theorem A: a finite group `G` and a class
`π ∈ H⁴(BG, ℂ×)`; by Example 1.6 it gives the fusion 2-category `2Vect^π_G`. Lean has no fusion
2-categories here. What is stated:
* `PointedDatum`: a 4-cochain on `G = ℤ/2 × ℤ/2` (values in units of `1/2`) that is a cocycle mod 2,
  with the cocycle condition checked over all quintuples, and `Nontrivial` its class: no rational
  3-cochain makes `π/2 − δβ` integer-valued.
* `klein`: the datum built from `Cocycles.Z2xZ2.pi`, and `klein_nontrivial`: its class is not
  zero (`Cocycles.Z2xZ2.pi_not_coboundary_Q`). So `2Vect^π_{ℤ/2×ℤ/2}` with this `π` is a fusion
  2-category that is not `2Vect_{ℤ/2×ℤ/2}`, by the citation.
* `Inclusion`: an inclusion of finite groups `H ↪ G`, given by the list of the elements of `G`, its
  product and membership in `H`. `Inclusion.doubleCosetCount` counts `H\G/H` from those data.
* `CorollaryE I components`: the counting part of Corollary E, as a hypothesis. A fusion 2-category
  whose inclusion is `I` has `components` connected components, and this number is the number of
  double cosets `H\G/H` computed from `I`. The double cosets are part of the statement, so a
  theorem using it must compute them from the group. Lean has no 2-category, so `components` is the
  number Corollary E assigns, and the bijection and its compatibility with fusion are not captured.

Not captured: the 2-categories themselves, the equivalence of `H⁴` classes with 2-categories up to
monoidal equivalence, the braided data `A`, `ρ` and the homotopy.
-/
namespace ObeliskV6.Cited.FusionTwo

open ObeliskV6.Cocycles.Z2xZ2

/-- A pointed datum on `ℤ/2 × ℤ/2`: a 4-cochain, in units of `1/2`, that is a cocycle mod 2. -/
structure PointedDatum where
  pi : G → G → G → G → Int
  cocycle : allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d =>
      allG.all fun e => d4 pi a b c d e % 2 == 0) = true

/-- The class of the datum in `H⁴(BG, ℚ/ℤ)` is not zero. -/
def PointedDatum.Nontrivial (D : PointedDatum) : Prop :=
  ¬ ∃ β : G → G → G → Rat, ∀ a b c d, ∃ m : Int, (D.pi a b c d : Rat) / 2 - cobQ β a b c d = m

/-- The datum of `Cocycles.Z2xZ2`: `π(a,b,c,d) = a₁ b₂ c₂ d₂`. -/
def klein : PointedDatum := ⟨pi, pi_cocycle⟩

theorem klein_nontrivial : klein.Nontrivial := pi_not_coboundary_Q

/-- An inclusion of finite groups `H ↪ G`: the elements of `G`, its product, membership in `H`. -/
structure Inclusion (α : Type) where
  elts : List α
  mul : α → α → α
  inH : α → Bool

/-- The double coset `H g H`, as the elements of `G` it contains, in the order of `elts`. -/
def Inclusion.doubleCoset {α : Type} [BEq α] (I : Inclusion α) (g : α) : List α :=
  I.elts.filter fun x => I.elts.any fun h₁ => I.inH h₁ &&
    I.elts.any fun h₂ => I.inH h₂ && I.mul (I.mul h₁ g) h₂ == x

/-- The number of double cosets `H\G/H`. -/
def Inclusion.doubleCosetCount {α : Type} [BEq α] (I : Inclusion α) : Nat :=
  (I.elts.map I.doubleCoset).eraseDups.length

/-- Corollary E, counting part: a fusion 2-category whose inclusion of finite groups is `I` has
`components` connected components, and they correspond to the double cosets `H\G/H` of `I`. -/
def CorollaryE {α : Type} [BEq α] (I : Inclusion α) (components : Nat) : Prop :=
  components = I.doubleCosetCount

end ObeliskV6.Cited.FusionTwo
