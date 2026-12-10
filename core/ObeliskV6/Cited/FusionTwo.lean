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
* `CorollaryE components doubleCosets`: the counting statement Corollary E gives, as a hypothesis:
  the number of connected components equals the number of double cosets. `Bridges` uses it with
  `MeridianSymmetry`'s three double cosets.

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

/-- Corollary E as a count: a fusion 2-category with inclusion `H ↪ G` has as many connected
components as there are double cosets `H\G/H`. -/
def CorollaryE (components doubleCosets : Nat) : Prop := components = doubleCosets

end ObeliskV6.Cited.FusionTwo
