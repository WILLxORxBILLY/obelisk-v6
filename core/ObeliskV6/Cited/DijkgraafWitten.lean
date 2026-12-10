/-!
# Cited — boundaries and twists of Dijkgraaf–Witten theory

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop`, never an
`axiom`; a theorem that uses it takes it as a hypothesis. Quotations read from the arXiv HTML
versions on 2026-12-10 (math/0202130 v2; hep-th/0001158 v2).

## The quotations

**Ostrik, "Module categories over the Drinfeld double of a finite group", arXiv:math/0202130
(IMRN 2003, no. 27, 1507–1520).** Example 2.1: "The indecomposable module categories over Vec^G_ω
are classified by the conjugacy classes of pairs (H,ψ)", "where H⊂G is a subgroup such that
ω|_H=1 and ψ∈H^2(H,ℂ^*)". At cochain level: "let ψ∈C^2(H,ℂ^*) be a 2-cochain such that
dψ=ω̲|_H". The module categories over the centre `D(G, ω)` (Theorem 3.2) are the gapped
boundaries of the Dijkgraaf–Witten theory, and those over `Vec^G_ω` are its boundary conditions relative to the
Dirichlet boundary.

**Coste–Gannon–Ruelle, "Finite group modular data", arXiv:hep-th/0001158 (Nucl. Phys. B 581
(2000) 679–717).** For a 3-cocycle `α`, Eq. (5.15):
"β_a(h,g) = α(a,h,g) α(h,h^{-1}ah,g)^{-1} α(h,g,(hg)^{-1}ahg)". The primary fields are the pairs
`(a, χ̃)` with `χ̃` an irreducible `β_a`-projective character of `C_G(a)`. When every `β_a` is a
coboundary, `β_a = δε_a`, Eq. (5.21) reads
"T^α_{(a,χ),(a′,χ′)} = δ_{a,a′} δ_{χ,χ′} (χ(a)/χ(e)) ε_a(a)",
against the untwisted Eq. (2.14), "T_{(a,χ),(a′,χ′)} = δ_{a,a′} δ_{χ,χ′} χ(a)/χ(e)". So the twist of
the sector `(a, ε_a χ)` is the untwisted twist of `(a, χ)` times `ε_a(a)`.

## What is stated

Cochains take values in `ℚ`, read modulo `ℤ` (`ℚ/ℤ ⊂ U(1)`); the group is `Fin n` with a product
and unit `0`.
* `TrivialOn mul α H`: some 2-cochain `ψ` has `dψ = α` modulo `ℤ` on the triples of `H`.
* `ModuleCategories mul α hasModule`: Ostrik's Example 2.1, read per subgroup. `Vec^G_α` has an
  indecomposable module category labelled by a pair `(H, ψ)` exactly when `α` is trivial on `H`.
  `hasModule H` is that (uninterpreted) statement, since Lean has no module categories here.
* `cgrBeta`: Eq. (5.15), written additively.

Eq. (5.21) is used as a reading, not as a hypothesis. A trivialization `ε_a` of `β_a` with `ε_a(a)`
an integer gives the same twists as without `α`.
-/
namespace ObeliskV6.Cited.DijkgraafWitten

variable {n : Nat}

/-- `α` is a coboundary, modulo `ℤ`, on the triples of `H`. -/
def TrivialOn (mul : Fin n → Fin n → Fin n) (α : Fin n → Fin n → Fin n → Rat)
    (H : Fin n → Bool) : Prop :=
  ∃ ψ : Fin n → Fin n → Rat, ∀ g h k : Fin n, H g = true → H h = true → H k = true →
    ∃ m : Int, α g h k - (ψ h k - ψ (mul g h) k + ψ g (mul h k) - ψ g h) = m

/-- `H` contains the unit `0` and is closed under the product. In a finite group, a subgroup. -/
def IsSubgroup (hn : 0 < n) (mul : Fin n → Fin n → Fin n) (H : Fin n → Bool) : Prop :=
  H ⟨0, hn⟩ = true ∧ ∀ a b : Fin n, H a = true → H b = true → H (mul a b) = true

/-- Ostrik, Example 2.1: `Vec^G_α` has an indecomposable module category labelled by `(H, ψ)`
exactly when `α|_H` is trivial. -/
def ModuleCategories (hn : 0 < n) (mul : Fin n → Fin n → Fin n) (α : Fin n → Fin n → Fin n → Rat)
    (hasModule : (Fin n → Bool) → Prop) : Prop :=
  ∀ H : Fin n → Bool, IsSubgroup hn mul H → (hasModule H ↔ TrivialOn mul α H)

/-- Coste–Gannon–Ruelle Eq. (5.15), additively:
`β_a(h, g) = α(a, h, g) − α(h, h⁻¹ a h, g) + α(h, g, (hg)⁻¹ a (hg))`. -/
def cgrBeta (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n)
    (α : Fin n → Fin n → Fin n → Rat) (a h g : Fin n) : Rat :=
  α a h g - α h (mul (inv h) (mul a h)) g + α h g (mul (inv (mul h g)) (mul a (mul h g)))

end ObeliskV6.Cited.DijkgraafWitten
