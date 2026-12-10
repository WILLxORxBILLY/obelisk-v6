/-!
# Cited — pointed braided fusion categories, symmetry fractionalization, and the Maxwell SymTFT

Lean core only. Rules of the layer as in `Cited.ENO`. Quotations read from the arXiv HTML versions
on 2026-12-10 (0906.0620 v3; 1410.4540 v4; 2510.19551 v2).

## The quotations

**Drinfeld–Gelaki–Nikshych–Ostrik, arXiv:0906.0620, §2.11** (Joyal–Street). §2.11.1: "we define a
quadratic form on G with values in B to be a map q: G→B" [with the stated conditions]. Definition
2.38: "A pre-metric group is a pair (G,q) where G is a finite abelian group and q: G→k× is a
quadratic form." §2.11.4: with `𝒫ℬk` "the 1-categorical truncation of the 2-category of pointed
braided fusion categories", "By associating to 𝒞 the pre-metric group (G,q) one gets a functor"
`F : 𝒫ℬk → 𝒫ℳk`; Proposition 2.41: "The functor F is an equivalence." "This proposition is proved
in [JS, §3] using some results on the homology of Eilenberg - Mac Lane spaces." §1.6: "every
pre-metric group comes from a pointed braided fusion category".

**Barkeshli–Bonderson–Cheng–Wang, arXiv:1410.4540, §I.1.1.** "We show that symmetry
fractionalization is possible only when a certain object [O]∈H^3_[ρ](G,𝒜) vanishes." "When the
obstruction vanishes, it is possible to consistently fractionalize the symmetry in the system,"
"More precisely, the set of symmetry fractionalization classes form an H[ρ]2(G,𝒜) torsor".

**Arbalestrier–Argurio–Galati–Paznokas, arXiv:2510.19551, §5.1.1.** The 5d Symmetry TFT of 4d
Maxwell theory has "b,c" "real 2-form gauge fields", and its action "is invariant under SL(2,ℝ)
acting on the bulk gauge fields as" (their eq. (5.12)). This is the `SL(2, ℝ)` action on the
doublet of 2-forms of the Symmetry TFT; `Bridges.DualityResponse` uses the same matrices on the
boundary doublet `(F, H)`, which is its own definition.

## What is stated

* `PreMetricEquivalence`: Prop. 2.41 as a hypothesis: each pre-metric group comes from a pointed
  braided fusion category, unique up to braided equivalence (`fromGroup q` is the uninterpreted
  existence-and-uniqueness statement for the form `q`).
* `Fractionalization`: BBCW's statement as a hypothesis: if the obstruction group is zero then a
  fractionalization exists, and if the torsor group is zero it is unique.
* `MaxwellSL2R`: the bulk `SL(2, ℝ)` invariance, as an uninterpreted `Prop`.
-/
namespace ObeliskV6.Cited.PointedBraided

/-- DGNO Prop. 2.41 (Joyal–Street): every pre-metric group `(G, q)` comes from a pointed braided
fusion category, unique up to braided equivalence. -/
def PreMetricEquivalence {Q : Type} (isQuadratic : Q → Prop) (fromGroup : Q → Prop) : Prop :=
  ∀ q, isQuadratic q → fromGroup q

/-- BBCW §I.1.1: vanishing `H³_ρ` gives a fractionalization; vanishing `H²_ρ` makes it unique. -/
def Fractionalization (h3zero h2zero existsFrac uniqueFrac : Prop) : Prop :=
  (h3zero → existsFrac) ∧ (h3zero → h2zero → uniqueFrac)

/-- AAGP §5.1.1: the Maxwell Symmetry TFT is invariant under `SL(2, ℝ)` on its two 2-forms. -/
def MaxwellSL2R (invariant : Prop) : Prop := invariant

end ObeliskV6.Cited.PointedBraided
