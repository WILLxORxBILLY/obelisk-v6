import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Forms.Orthogonal

/-!
# Cited — Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, arXiv:0909.3140v2

Lean core only. The layer `Cited` holds facts taken from papers, as Lean statements.

Rules of the layer:
* A cited fact is a `def … : Prop`. It is never an `axiom`, and no theorem here proves it for
  the general case. A theorem that uses it takes it as a hypothesis, so `#print axioms` of that
  theorem stays at the three standard axioms and the hypothesis is visible in its statement.
* Each `def` quotes its source with a location. The quotations in this module were read from
  the paper (v2, 29 Dec 2009) on 2026-12-06, not copied from another file.
* Each `def` says what the Lean statement does **not** capture. The paper speaks of fusion
  categories and bimodule categories. Lean has neither here. A `def` below is the counting
  statement that the cited result gives; the step from the category to the count is the
  citation.
* Where the kernel can check instances of a cited fact, a theorem here does that.

## The quotations

**§2.4** (definitions). "We will say that a quadratic form q is nondegenerate if the bilinear form
b_q is nondegenerate. In this case we say that (E, q) is a metric group. To every metric group
(E, q), one can attach its orthogonal group O(E, q), which is the group of automorphisms of E
preserving q. For example, if A is any finite abelian group then A ⊕ A* is a metric group, with
hyperbolic quadratic form q(a, f) := f(a)." "We say that a subgroup L of E is isotropic if
q(a) = 1 for any a ∈ L. […] We say that an isotropic subgroup L of E is Lagrangian if |L|² = |E|."
"A skew-symmetric bicharacter on E […] is a bicharacter b such that b(x, x) = 1."

**Corollary 1.2.** "If A is an abelian group and C = Vec_A then BrPic(C) = O(A ⊕ A*), the split
orthogonal group of A ⊕ A* (i.e. the group of automorphisms of A ⊕ A* preserving the hyperbolic
quadratic form q(a, f) = f(a))."

**§2.3.** "each C_g is a C_e-bimodule category. We will always assume that the grading is
faithful, i.e., C_g ≠ 0 for all g ∈ G."

**§1.1, on Section 6.** "In Section 6 we prove that homogeneous components of a fusion category
C = ⊕_{g∈G} C_g graded by a finite group G (i.e., a G-extension) are invertible bimodule categories
over the trivial component C_e."

**Theorem 1.3.** "Extensions of a fusion category C by a finite group G are parametrized by
triples (c, M, α), where c : G → BrPic(C) is a group homomorphism, […]".

**Example 9.4.** "D. Tambara and S. Yamagami classified all ℤ/2ℤ-graded fusion categories
C = C₊ ⊕ C₋ in which C₊ is a pointed category, and C₋ has a unique simple object." "Its trivial
component C₀ is a pointed fusion category. By Proposition 9.3(i), C₀ ≅ Vec_A, for some finite
abelian group A. The invertible Vec_A-bimodule category C₁ has order 2 in BrPic(Vec_A)."

**Proposition 10.3.** With "C(A) the set of pairs (H, ψ), where H ⊂ A is a subgroup, and ψ is a
skew-symmetric bicharacter of H" and "L(E, q) […] the set of Lagrangian subgroups of E":
"There is a natural bijection τ : C(A) → L(A ⊕ A*, q), where q is the standard hyperbolic
quadratic form of A ⊕ A* given by q(a, f) = f(a). This bijection is given by the formula
τ(H, ψ) = {(h, z) | z ∈ ψ(h)}, where ψ(h) ∈ H* = A*/H^⊥ is regarded as a coset of H^⊥ in A*."

**Proposition 10.8.** "Let g ∈ O(A ⊕ A*), and C_g be the corresponding invertible bimodule
category. Let P be the projection A ⊕ A* → A, and K be the kernel of P ∘ g|_{A*}. Then the number
of isomorphism classes of simple objects of C_g equals |K|."
-/
namespace ObeliskV6.Cited.ENO

open ObeliskV6.Forms ObeliskV6.Forms.Hyperbolic ObeliskV6.Forms.Orthogonal

/-- **ENO Prop. 10.3 for `A = ℤ/n`:** every Lagrangian subgroup of hyperbolic `ℤ/n ⊕ ℤ/n` is an
`L_d`, `d ∣ n`.

How it follows from the proposition (argued, not in Lean): a subgroup `H` of `ℤ/n` is `dℤ/n` for
one divisor `d`, and it is cyclic. A skew-symmetric bicharacter `ψ` of a cyclic group is trivial:
for a generator `x`, `ψ(ix, jx) = ψ(x, x)^{ij} = 1`. So `C(ℤ/n)` is the set of divisors of `n`,
and `τ(H, 1) = H ⊕ H^⊥ = dℤ/n ⊕ (n/d)ℤ/n = L_d`.

Not captured: nothing; for this fact both sides are finite sets that Lean enumerates. The
statement is decidable for each `n`. Originally cited only, it is now discharged unconditionally
for every `n : Nat` by `Prop_10_3_cyclic_all` via `ObeliskV6.Forms.Hyperbolic.all_are_Ld_all`. -/
def Prop_10_3_cyclic (n : Nat) : Prop :=
  (lagrangians n).all (fun L => (divisors n).any (fun d => Ldlist n d == L)) = true

instance (n : Nat) : Decidable (Prop_10_3_cyclic n) := by unfold Prop_10_3_cyclic; infer_instance

/-- The kernel checks the cited fact for `n = 1, …, 7`. -/
theorem Prop_10_3_cyclic_checked : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7], Prop_10_3_cyclic n := by
  decide +kernel

/-- **Discharged for all `n`:** `ObeliskV6.Forms.Hyperbolic.all_are_Ld_all` proves
`Prop_10_3_cyclic n` unconditionally in Lean core for every `n : Nat`. -/
theorem Prop_10_3_cyclic_all (n : Nat) : Prop_10_3_cyclic n :=
  all_are_Ld_all n

/-- **ENO Cor. 1.2, Section 6, Prop. 10.8, for a faithful `ℤ/2`-extension of `Vec_{ℤ/2}`.**
`c1` is the class of the grade-1 component `C₁`, and `k` is the number of simple objects of `C₁`.

* Section 6 (as §1.1 states it): `C₁` is an invertible `Vec_{ℤ/2}`-bimodule category.
* Cor. 1.2: its class is an element of `O(ℤ/2 ⊕ ℤ/2, q)`. Lean: `c1 ∈ symmetries`.
* Prop. 10.8: the number of simple objects of `C₁` is `|K|`. Lean: `kerCount c1 = k`.

Not captured: the fusion category, its grading, and `C₁` as a bimodule category. A user of this
`def` supplies `k` from a fusion ring; that the ring is the Grothendieck ring of such a category
is part of the citation. Which summand of `ℤ/2 ⊕ ℤ/2` is `A` and which is `A*` does not matter
for `kerCount` on the two elements of `symmetries`. -/
def GradeOneClass (c1 : (Nat × Nat) × (Nat × Nat)) (k : Nat) : Prop :=
  c1 ∈ symmetries ∧ kerCount c1 = k

end ObeliskV6.Cited.ENO
