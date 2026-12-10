/-!
# Cited — duality objects and condensation defects: when a non-invertible object can be added

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop` (or a
Boolean condition read off it), never an `axiom`; a theorem that uses it takes it as a
hypothesis. Quotations read from the arXiv HTML versions on 2026-12-10.

## The quotations

**Bhardwaj–Tachikawa, arXiv:1704.02330, §5.6 "Tambara-Yamagami categories".** "To construct a
Tambara-Yamagami category, we start from an Abelian group 𝒜." The fusion rules are (5.21):
`a ⊗ m = m`, `m ⊗ m = ⊕_{a∈𝒜} a`; and "any symmetry category with this fusion ring is given by
the choice of a symmetric nondegenerate bicharacter" `χ : 𝒜 × 𝒜 → U(1)` "and the choice of the
sign of τ = ±1/√|𝒜|". "Let us denote the resulting symmetry category by TY(𝒜,χ,τ)."

**Shao, arXiv:2308.00747, §6.2 "Gauging in half of the spacetime".** Half gauging a discrete
`q`-form symmetry `G^{(q)}` of a QFT `𝒯` in `d` dimensions gives "a topological interface 𝒟
between 𝒯 and its gauged version 𝒯/G(q)." "So far, 𝒟 is an interface between two systems, not a
defect in a single system, at least not yet." It becomes a defect in one system through the
isomorphism (6.7), `𝒯 ≃ 𝒯/ℤ_N^{(q)}` with `ℤ_N^{(q)} ≃ ℤ̂_N^{(d−q−2)}`, and "(6.7) is possible only
if" (6.8) `q = (d−2)/2`. Eq. (6.5): `𝒟(M) × 𝒟̄(M) = 𝒞(M)`, "where 𝒞 is the condensation defect
from higher gauging G(q) along the codimension-1 submanifold M".

**Roumpedakis–Seifnashri–Shao, arXiv:2204.02407.** §1.2: "Higher gauging is defined as gauging a
discrete q-form symmetry on a codimension-p manifold M(D−p) in spacetime." §2: "A q-form global
symmetry is called p-gaugeable, or p-condensable," [if it can be gauged on a codimension-`p`
manifold]; "Otherwise, it is p-anomalous." §2: "In particular, a 0-gaugeable symmetry is free of
't Hooft anomalies in the usual sense." Eq. (2.1): `p ≤ q + 1`.

## What is stated

* `TYClassification n`: the counting statement Bhardwaj–Tachikawa give for an abelian group of
  order `n`: a Tambara–Yamagami category with the fusion ring of `Fusion.ty`-type exists for each
  symmetric nondegenerate bicharacter and each sign of `τ`. Stated as a hypothesis on the data
  `(bicharacter is symmetric and nondegenerate) → (exists)`; Lean has no categories here, so the
  existence is a `Prop` parameter.
* `dualityDegreeOK d q`: Shao's condition (6.8), `2q + 2 = d`, for a half-gauging interface to
  be a defect in a single system. `zero_form_in_four`: for a 0-form symmetry in `d = 4` it fails;
  `one_form_in_four`: for a 1-form symmetry in `d = 4` it holds; `zero_form_in_two`: for a 0-form
  symmetry in `d = 2` it holds (the Kramers–Wannier case).
* `higherGaugingAllowed p q`: eq. (2.1), `p ≤ q + 1`.
-/
namespace ObeliskV6.Cited.HigherDefects

/-- Bhardwaj–Tachikawa §5.6, as a hypothesis: for an abelian group whose symmetric nondegenerate
bicharacter is `chiOK`, a Tambara–Yamagami category exists for each sign of `τ`. `exists_ ε` is
the (uninterpreted) statement that `TY(𝒜, χ, τ)` with `τ` of sign `ε` exists. -/
def TYClassification (chiOK : Prop) (exists_ : Bool → Prop) : Prop :=
  chiOK → ∀ ε : Bool, exists_ ε

/-- Shao (6.8): a half-gauging interface of a `q`-form symmetry in `d` dimensions can be a defect
in a single system only if `q = (d − 2)/2`. -/
def dualityDegreeOK (d q : Nat) : Bool := 2 * q + 2 == d

theorem zero_form_in_four : dualityDegreeOK 4 0 = false := rfl
theorem one_form_in_four : dualityDegreeOK 4 1 = true := rfl
theorem zero_form_in_two : dualityDegreeOK 2 0 = true := rfl

/-- Roumpedakis–Seifnashri–Shao (2.1): higher gauging on codimension `p` needs `p ≤ q + 1`. -/
def higherGaugingAllowed (p q : Nat) : Bool := decide (p ≤ q + 1)

theorem zero_form_on_codim_one : higherGaugingAllowed 1 0 = true := rfl

end ObeliskV6.Cited.HigherDefects
