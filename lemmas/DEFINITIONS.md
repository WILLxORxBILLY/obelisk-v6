# Definitions ledger for the Obelisk v6 lemmas (Skyfire, 2026-12-06)

**Scope.** The terms come from `.arkenos/v6-repo/README.md`, `lemmas/README.md`, the comment and docstring text of `lemmas/Lemma0.lean`–`Lemma11.lean`, a keyword grep across those files, and the list in the commission.

**Opened, not recalled.** I opened every source quoted below in this session. Quotes are verbatim from the text I extracted. PDF extraction loses typesetting, so subscripts, superscripts and arrows have been put back into plain notation. Where the extraction lost a symbol and I had to reconstruct it, the entry says so.

**Status key.**
- **SOURCED**: a defining sentence is quoted.
- **PARTIAL**: the term is used, or characterised by a theorem, but I quote no defining sentence.
- **UNSOURCED**: I opened no source that defines it.

## Sources

| id | Work | Version read | How read |
|---|---|---|---|
| EGNO | Etingof, Gelaki, Nikshych, Ostrik, *Tensor Categories* (AMS 2015), author's final version | math.mit.edu/~etingof/egnobookfinal.pdf | PDF text. "p." means the PDF page; the printed page is about 17 lower. |
| DGNO | Drinfeld, Gelaki, Nikshych, Ostrik, "On braided fusion categories I", arXiv:0906.0620 | v3 (25 Feb 2010, PDF header) | PDF text, pp. 1–100 |
| DMNO | Davydov, Müger, Nikshych, Ostrik, "The Witt group of non-degenerate braided fusion categories", arXiv:1009.2117 | v2 (6 Sep 2011, PDF header) | PDF text |
| ENO | Etingof, Nikshych, Ostrik (appendix by Meir), "Fusion categories and homotopy theory", arXiv:0909.3140 | latest is v2 (API); the ar5iv render was not version-checked | ar5iv |
| KS | Kapustin, Saulina, "Topological boundary conditions in abelian Chern-Simons theory", arXiv:1008.0654 | v2 (21 Sep 2010, PDF header) | PDF text |
| KK | Kitaev, Kong, "Models for gapped boundaries and domain walls", arXiv:1104.5047 | latest is v4 (API); render not checked | ar5iv |
| GK | Gaiotto, Kapustin, "Spin TQFTs and fermionic phases of matter", arXiv:1505.05856 | latest is v2 (API); render not checked | ar5iv |
| GKSW | Gaiotto, Kapustin, Seiberg, Willett, "Generalized Global Symmetries", arXiv:1412.5148 | latest is v2 (API); render not checked | ar5iv |
| RSS | Roumpedakis, Seifnashri, Shao, "Higher Gauging and Non-invertible Condensation Defects", arXiv:2204.02407 | latest is v3 (API); render not checked | ar5iv |
| FMT | Freed, Moore, Teleman, "Topological symmetry in quantum field theory", arXiv:2209.07471 | latest is v4 (API); render not checked | ar5iv |
| KOZ | Kaidi, Ohmori, Zheng, "Symmetry TFTs for Non-Invertible Defects", arXiv:2209.11062 | v3 (21 Oct 2023, PDF header) | PDF text and arXiv HTML |
| DHJF | Décoppet, Huston, Johnson-Freyd, Nikshych, Penneys, Plavnik, Reutter, Yu, "The Classification of Fusion 2-Categories", arXiv:2411.05907 | v1 (only version) | PDF text and ar5iv |
| BDSY | Bhardwaj, Décoppet, Schafer-Nameki, Yu, "Fusion 3-Categories for Duality Defects", arXiv:2408.13302 | v3 (PDF source line) | PDF text and arXiv HTML |
| BIT | Bhardwaj, Inamura, Tiwari, arXiv:2405.09754 | v2 | arXiv HTML |
| GKu | Gaiotto, Kulp, "Orbifold groupoids", arXiv:2008.05960 | v1 (only version) | ar5iv |
| ZLZHKT | Zhao, Lou, Zhang, Hung, Kong, Tian, "String Condensations in 3+1D and Lagrangian Algebras", arXiv:2208.07865 | v2 (6 Feb 2023, PDF header) | PDF text and ar5iv |
| W | Witten, "Anti De Sitter Space And Holography", arXiv:hep-th/9802150 | latest is v2 (API); render not checked | ar5iv |
| S | Strominger, "Lectures on the Infrared Structure of Gravity and Gauge Theory", arXiv:1703.05448 | latest is v2 (API); render not checked | ar5iv |
| ENO-§2.4 | (same as ENO) §2.4 "Quadratic forms, bicharacters, metric groups, Lagrangian subgroups" | as ENO | ar5iv (follow-up pass, 2026-12-06) |
| Ki | Kitaev, "Anyons in an exactly solved model and beyond", arXiv:cond-mat/0506438 (Ann. Phys. 321 (2006) 2–111) | latest is v3 (API); render not checked | ar5iv |
| EGNO-n | Etingof, Gelaki, Nikshych, Ostrik, *Tensor Categories* lecture notes, math.mit.edu/~etingof/tenscat1.pdf | undated PDF; first 100 of 121 pages extracted | PDF text |
| H | Hatcher, *Algebraic Topology*, chapter PDFs pi.math.cornell.edu/~hatcher/AT/ATch2.pdf and ATch3.pdf | current web edition, no version number; "p." = PDF page of the chapter file | PDF text |
| WP | Wikipedia: "Group cohomology", "Braided monoidal category", "Permanent (mathematics)", "Group ring", "Unit (ring theory)", "Zero divisor" | accessed 2026-12-06 | HTML. **Tertiary**: use only until a textbook page replaces it |

## Contents

**A. Categories and rings**
1. monoidal category, associator
2. pentagon axiom
3. simple, semisimple object
4. invertible object
5. fusion category (tensor, multifusion)
6. fusion ring (Z₊-ring, based ring)
7. fusion rules
8. Frobenius–Perron dimension
9. Ising fusion ring / Ising category
10. Tambara–Yamagami
11. grading, faithful grading
12. G-extension (G-graded extension)
13. invertible bimodule category
14. Brauer–Picard group

**B. Cohomology and groups**
15. 3-cocycle
16. Vec_G^ω, pointed fusion category
17. group cohomology Hⁿ(G, U(1))
18. coboundary, cohomologous
19. quadratic form on a finite abelian group
20. pre-metric group
21. metric group
22. isotropic subgroup
23. Lagrangian subgroup
24. discriminant group

**C. Braided structures**
25. braiding, braided fusion category, hexagon equations
26. symmetric braided category
27. Tannakian category
28. sVec (super vector spaces), super-Tannakian
29. non-degenerate braided fusion category
30. pre-modular and modular tensor category
31. Drinfeld center
32. étale algebra, connected
33. Lagrangian algebra, Lagrangian subcategory
34. Witt group

**D. Higher categories**
35. fusion 2-category
36. 2Vect_G^π
37. fermionic fusion 2-category (emergent fermion)
38. fusion 3-category; 3Vect(A[1])

**E. Field theory**
39. boundary condition of a TQFT; topological / gapped boundary
40. boundary associator, boundary (Wilson) line
41. domain wall
42. topological defect (line, surface); q-form symmetry
43. one-form symmetry
44. 't Hooft anomaly
45. condensation defect; higher gauging
46. duality defect / interface
47. symmetry TFT (SymTFT)
48. symmetry boundary vs physical boundary
49. Dirichlet / Neumann boundary
50. bulk
51. toric code (Z₂ gauge theory); e, m, f
52. electric–magnetic exchange; Kramers–Wannier duality
53. spin structure
54. spin TQFT
55. fermion; fermionic line
56. fermionic boundary condition
57. 3+1D Lagrangian algebra; string condensation
58. anyon
59. Wilson line

**F. Topology and combinatorics in the lemmas**
60. homology H₂(M₃, ℤ_N), Hom(H₁, ℤ_N), lens space L(p,q)
61. permanent
62. group ring, unit, zero divisor

**G. Will's words**
63. two fields
64. field boundary
65. interior
66. exterior
67. fermions (Will's usage)
68. asymptotic: conformal boundary, boundary at infinity, null infinity, asymptotic symmetry, asymptotic limit

---

## A. Categories and rings

### 1. Monoidal category; associator — SOURCED
> "A monoidal category is a quintuple (C, ⊗, a, 1, ι) where C is a category, ⊗ : C × C → C is a bifunctor called the tensor product bifunctor, a : (− ⊗ −) ⊗ − → − ⊗ (− ⊗ −) is a natural isomorphism: (2.1) a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z), X, Y, Z ∈ C called the associativity constraint (or associativity isomorphism), 1 ∈ C is an object of C, and ι : 1 ⊗ 1 → 1 is an isomorphism, subject to the following two axioms."

EGNO Def. 2.1.1 (p. 38–39).

*Note.* "Associator" is the physics name for the associativity constraint. In Lemmas 0 and 8 the "associator" `h : D³ → ℚ/ℤ` is the scalar that this isomorphism becomes in a pointed category (see 16). KS call it the "boundary associator" (40).

### 2. Pentagon axiom — SOURCED
> "1. The pentagon axiom. The diagram (2.2) ((W ⊗ X) ⊗ Y) ⊗ Z → … → W ⊗ (X ⊗ (Y ⊗ Z)) is commutative for all objects W, X, Y, Z in C."

EGNO Def. 2.1.1 (p. 39). The five arrows of the diagram are omitted here.

*Note.* For Vec_G^ω, the pentagon becomes the 3-cocycle equation (15). Lemma 0's "the pentagon holds for all 81 quadruples" is the cocycle equation checked pointwise.

### 3. Simple object; semisimple — SOURCED
> "A nonzero object X in C is called simple if 0 and X are its only subobjects. An object X in C is called semisimple if it is a direct sum of simple objects, and C is called semisimple if every object of C is semisimple."

EGNO Def. 1.5.1.

### 4. Invertible object — SOURCED
> "An object X in C is invertible if ev_X : X* ⊗ X → 1 and coev_X : 1 → X ⊗ X* are isomorphisms."

EGNO Def. 2.11.1 (p. 60–61). EGNO Ex. 2.11.2 adds: "The objects δ_g in Vec^ω_G … are invertible."

*Note.* The lemmas use "invertible" in two ways:
- for an object, as here (Lemma 3: "`η` is invertible");
- for a whole symmetry or category ("invertible, one rung below"), meaning all its simple objects are invertible, i.e. pointed (16).

The second usage is project shorthand, not a defined term in these sources.

### 5. Fusion category — SOURCED
> "Let C be a locally finite k-linear abelian rigid monoidal category. We will call C a multitensor category over k if the bifunctor ⊗ : C × C → C is bilinear on morphisms. … If in addition End_C(1) ≅ k then we will call C a tensor category. A multifusion category is a finite semisimple multitensor category. A fusion category is a multifusion category with End_C(1) ≅ k, i.e., a finite semisimple tensor category."

EGNO Def. 4.1.1.

### 6. Fusion ring — SOURCED
> "Let A be a ring which is free as a Z-module. (i) A Z₊-basis of A is a basis B = {b_i}_{i∈I} such that b_i b_j = Σ_{k∈I} c^k_{ij} b_k, where c^k_{ij} ∈ Z₊. (ii) A Z₊-ring is a ring with a fixed Z₊-basis and with identity 1 which is a non-negative linear combination of the basis elements. (iii) A unital Z₊-ring is a Z₊-ring such that 1 is a basis element."

EGNO Def. 3.1.1.

> "A Z₊-ring A with basis {b_i}_{i∈I} is called a based ring if there exists an involution i ↦ i* of I such that the induced map … is an anti-involution of the ring A, and (3.2) τ(b_i b_j) = 1 if i = j*, 0 if i ≠ j*."

EGNO Def. 3.1.3. In the extraction the second case reads "i = j*"; the "≠" is my reconstruction.

> "A multifusion ring is a based ring of finite rank. A fusion ring is a unital based ring of finite rank."

EGNO Def. 3.1.7.

*Note.* Lemma 3 proves "commutative, associative fusion ring with unit `1`". By EGNO the definition also needs the involution and the τ-condition (3.2). Whether Lemma 3 checks those is for the lemma's author to confirm against Def. 3.1.3.

### 7. Fusion rules — SOURCED
> "Gr(C) is called the Grothendieck ring of C."

EGNO Def. 4.5.2.

> "Formula (4.7) is called the fusion rule (or fusion rules) of C (a terminology coming from physics). We will see below that fusion rules do not determine the tensor category C (even when C is semisimple)."

EGNO Rem. 4.5.3.

*Note.* The second sentence matters for counting lemmas: a fusion-ring statement does not pin down the category.

### 8. Frobenius–Perron dimension — SOURCED
> "Let A be a transitive unital Z₊-ring of finite rank. Define a group homomorphism FPdim : A → C as follows. For X ∈ I, let FPdim(X) be the maximal non-negative eigenvalue of the matrix of left multiplication by X. It exists by the Frobenius-Perron theorem, since this matrix has non-negative entries. … Definition 3.3.3. The function FPdim is called the Frobenius-Perron dimension."

EGNO §3.3, Def. 3.3.3 (p. 70).

*Note.* Lemma 3's `d(N)² = 2` is FPdim(N) = √2. Lemma 3 calls it a "size"; that word is not EGNO's.

### 9. Ising fusion ring / Ising category — SOURCED
> "basis elements 1, χ, V with the multiplication rules χ² = 1, χV = Vχ = V, V² = 1 + χ and the identity involution. It arises in the Ising model of statistical mechanics. It is a special case of the Tambara-Yamagami fusion ring, see Example 4.10.5."

EGNO §3.1, example preceding §3.2 (p. 68).

> "We say that a fusion category I is an Ising category if FPdim(I) = 4 but I is not pointed. An Ising braided category is a braided fusion category which is Ising in the above sense. An Ising modular category is a modular category which is Ising as a fusion category."

DGNO Def. B.1 (p. 81).

*Variants.* Lemma 3 writes `1, η, N`. EGNO writes `1, χ, V`. "Elsewhere" is `1, ψ, σ`. These are the same ring.

### 10. Tambara–Yamagami — SOURCED (as a ring)
> "(Tambara-Yamagami fusion rings) Let G be a finite group, and TY_G be an extension of the unital based ring ZG: TY_G := ZG ⊕ ZX, where X is a new basis vector with gX = Xg = X, X² = Σ_{g∈G} g. This is a fusion ring with X* = X. It is easy to see that FPdim(g) = 1, FPdim(X) = |G|^{1/2}. It is possible to show that these rings are categorifiable if and only if G is abelian, and such categorifications are parametrized by symmetric isomorphisms G ≅ G^∨ and a choice of sign."

EGNO Ex. 4.10.5 (p. 96).

*Variant.* BDSY §1 describes the categories as "ℤ/2-graded extensions of the pointed fusion 1-categories Vect(A) for some finite abelian group A by Vect". "TY 3-category" (BDSY abstract: "(generalized) Tambara-Yamagami fusion 3-categories (3TY), in analogy to the TY fusion 1-categories") is a name by analogy, not this definition.

### 11. Grading; faithful grading — SOURCED (truncated)
> "A grading of a tensor category C by a group G is a decomposition C = ⊕_{g∈G} C_g, …"

EGNO Def. 4.14.1 (p. 100). My extract stops here; the conditions on C_g ⊗ C_h are not quoted.

> "The grading is called faithful if all the components B_g, g ∈ G, are nonempty."

EGNO §3.5, for rings.

> "We will always assume that the grading is faithful, i.e., C_g ≠ 0 for all g ∈ G."

ENO §2.3.

### 12. G-extension (G-graded extension) — SOURCED
> "A G-extension of a fusion category D is a G-graded fusion category C whose trivial component is equivalent to D."

ENO Def. 2.1.

### 13. Invertible bimodule category — PARTIAL
Used, not defined, in the quoted text:
> "the Brauer-Picard group BrPic(C) of C, which is the group of equivalence classes of invertible C-bimodule categories."

ENO §1.

ENO also states, in §2.3, that each component C_g of a graded fusion category "is a C_e-bimodule category". I did not quote ENO's definition of "invertible" (§4.1). Lemma 6 also relies on the 3-categorical analogue in BDSY (Lemma 4.2.4, opened earlier this session), which likewise was not quoted as a definition.

### 14. Brauer–Picard group — SOURCED
Defining quote as in 13: "the group of equivalence classes of invertible C-bimodule categories" (ENO §1).

Theorem used by Lemma 3:
> "If A is an abelian group and C = Vec_A then BrPic(C) = O(A ⊕ A*), the split orthogonal group of A ⊕ A* …"

ENO Cor. 1.2. My extract is truncated after "(i.e.".

---

## B. Cohomology and groups

### 15. 3-cocycle — SOURCED
> "Let G be a group, let A be an abelian group, and let ω be a 3-cocycle of G with values in A. This means that ω : G × G × G → A is a function satisfying the equation (2.18) ω(g₁g₂, g₃, g₄) ω(g₁, g₂, g₃g₄) = ω(g₁, g₂, g₃) ω(g₁, g₂g₃, g₄) ω(g₂, g₃, g₄), for all g₁, g₂, g₃, g₄ ∈ G."

EGNO Ex. 2.3.8 (p. 45).

*Note.* This is written multiplicatively. The lemmas write it additively in ℚ/ℤ. A 4-cocycle (Lemma 4) is not defined in any source I opened (see 17).

### 16. Vec_G^ω; pointed fusion category — SOURCED
> "The simplest example of a fusion category is a pointed category, i.e., such that all its simple objects are invertible. A pointed fusion category is equivalent to Vec^ω_G, i.e., the category of finite-dimensional G-graded vector spaces with the associativity constraint given by some cocycle ω ∈ Z³(G, k^×) (here G is a finite group)."

DGNO §1.1 (p. 2). The construction itself is EGNO Ex. 2.3.8.

> "The categorifications of ZG are Vec^ω_G, and they are parametrized by H³(G, k^×)."

EGNO Prop. 4.10.3 (p. 95).

### 17. Group cohomology Hⁿ(G, U(1)) — SOURCED (tertiary for the general definition)
> "For n≥0, let Cⁿ(G,M) be the group of all functions from Gⁿ to M (here G⁰ means id_G). This is an abelian group; its elements are called the (inhomogeneous) n-cochains. The coboundary homomorphisms are defined by (d^{n+1}φ)(g₁,…,g_{n+1}) = g₁φ(g₂,…,g_{n+1}) + Σ_{i=1}^{n} (−1)^i φ(g₁,…,g_{i−1}, g_i g_{i+1},…,g_{n+1}) + (−1)^{n+1} φ(g₁,…,g_n). One may check that d^{n+1}∘dⁿ = 0 … Hⁿ(G,M) = Zⁿ(G,M)/Bⁿ(G,M). Here the groups of n-cocycles, and n-coboundaries, respectively, are defined as Zⁿ(G,M) = ker(d^{n+1}), Bⁿ(G,M) = 0 (n = 0), im(dⁿ) (n ⩾ 1)."

WP "Group cohomology", section on the standard cochain complex. This is a tertiary source; Brown, *Cohomology of Groups*, was not opened. The 3-cocycle case is primary-sourced at EGNO Ex. 2.3.8 (entry 15).

*Coefficients.* The lemmas use U(1), ℂ^×, k^× and ℚ/ℤ. One primary passage covers cyclic groups:
> "Since Hⁱ(Z/nZ, C) = 0 for all i > 0, writing the long exact sequence of cohomology for the short exact sequence of coefficient groups 0 → Z → C → C^× = C/Z → 0, we obtain a natural isomorphism Hⁱ(Z/nZ, C^×) ≅ H^{i+1}(Z/nZ, Z)."

EGNO-n Ex. 1.7.4 (p. 18–19). The general statement for any finite G, and the identification of ℚ/ℤ with the torsion of U(1), are not quoted.

### 18. Coboundary; cohomologous — SOURCED
General formula: the WP quote in entry 17, with trivial action (g₁φ = φ).

Primary source in exactly the lemmas' additive ℚ/ℤ form:
> "It was shown in [5] that pairs (h, s) and (h′, s′) correspond to equivalent braided monoidal categories if their difference is a “coboundary”, i.e. (h′ − h)(X, Y, Z) = k(Y, Z) − k(X + Y, Z) + k(X, Y + Z) − k(X, Y), (37) (s′ − s)(X, Y) = −k(X, Y) + k(Y, X), (38) where k(X, Y) is an arbitrary C/Z-valued function on G × G."

KS App. A, eqs. (37)–(38) (p. 41).

> "(2.31) ω₁ = f*ω₂ · d₃(μ), i.e., ω₁ and f*ω₂ are cohomologous in Z³(G₁, A)." EGNO §2.6.

*Sign check against the lemmas (my comparison of the formulas, not a quote).*
- **Lemma 0** `cob`, `δβ(a,b,c) = β(b,c) − β(a+b,c) + β(a,b+c) − β(a,b)`: this is the n = 2 case of the WP formula with trivial action, and it is term for term KS eq. (37) with k = β. **Matches.**
- **Lemma 4** `cob` (3-cochain → 4-cochain), `β(b,c,d) − β(a+b,c,d) + β(a,b+c,d) − β(a,b,c+d) + β(a,b,c)`: the n = 3 case; last sign (−1)⁴ = +. **Matches.**
- **Lemma 4** `d4` (4-cochain → 5-cochain), `f(b,c,d,e) − f(a+b,c,d,e) + f(a,b+c,d,e) − f(a,b,c+d,e) + f(a,b,c,d+e) − f(a,b,c,d)`: the n = 4 case; last sign (−1)⁵ = −. **Matches.**

### 19. Quadratic form on a finite abelian group — SOURCED
> "So a function q : G → k^× is a quadratic form if q(−g) = q(g) and the function b(g₁, g₂) = q(g₁ + g₂) / (q(g₁) q(g₂)) is a bicharacter. These properties imply that q(ng) = q(g)^{n²}, n ∈ Z."

DGNO App. A (p. 71). The fraction bar and the exponent n² were lost in extraction; both are my reconstruction.

*Variant.* KS §1 use an additive form: "a Q/Z-valued quadratic form q on D". The lemmas use the additive ℚ/ℤ convention.

### 20. Pre-metric group — SOURCED
> "A pre-metric group is a pair (G, q) where G is a finite abelian group and q : G → k^× is a quadratic form."

DGNO Def. 2.38 (p. 17).

### 21. Metric group — SOURCED
> "A metric group is a pre-metric group (G, q) such that q is non-degenerate."

DGNO Def. 2.40 (p. 18).

> "A pre-metric group (A, q) is called metric group if the form q is non-degenerate (i.e., the associated bimultiplicative form b(x, y) is non-degenerate)."

DMNO §2 (restatement).

### 22. Isotropic subgroup — SOURCED
> "Let (G, q) be a pre-metric group. A subgroup H ⊂ G is said to be isotropic if q|_H = 1. In this case H ⊂ H^⊥, where H^⊥ is the orthogonal complement of H with respect to the bicharacter b : G × G → k^× associated to q."

DGNO §6.1 (p. 64).

### 23. Lagrangian subgroup — SOURCED
> "Let (E,q) be a metric group. We say that a subgroup L of E is isotropic if q(a)=1 for any a∈L. This implies that b_q(L)⊂(E/L)*, which implies that |L|²≤|E|. We say that an isotropic subgroup L of E is Lagrangian if |L|²=|E|."

ENO §2.4, last paragraph. **Megatron's quotation is verbatim.**

Context in the same subsection:
> "If b is nondegenerate, then N^⟂ is identified with E/N, so |N|⋅|N^⟂|=|E|."

> "For example, if A is any finite abelian group then A⊕A* is a metric group, with hyperbolic quadratic form q(a,f):=f(a)."

*Note.* ENO's definition requires (E,q) to be a metric group, i.e. q non-degenerate. Lemma 2's working definition ("`q = 0` on every element and `|L|² = |G|`", in additive ℚ/ℤ notation where q = 0 means ENO's q = 1) is ENO's, provided the bulk form is non-degenerate. Lemma 2's `count_Z2_bilinear` contrast uses a form that is not a quadratic form in ENO's sense, so ENO's definition does not apply there.

Other uses: DGNO remark after Thm. 4.66 (p. 57), "Lagrangian subcategories of C(G, q) bijectively correspond to Lagrangian subgroups of G"; KS §1, classical-level "isotropic and coisotropic". Both are now secondary to ENO §2.4.

### 24. Discriminant group — SOURCED (gloss)
> "the role of T is played by a certain finite abelian group D (the discriminant group), and the role of K is played by a Q/Z-valued quadratic form q on D."

KS §1.

KS abstract: "the finite abelian group classifying bulk line operators (the discriminant group)".

---

## C. Braided structures

### 25. Braiding; braided fusion category; hexagon equations — SOURCED (EGNO Def. 8.1.1 still not opened)
> "A fusion category is braided if it is equipped with a natural isomorphism c_{X,Y} : X ⊗ Y ≃ Y ⊗ X satisfying the hexagon axioms, see [JS, BK]."

DGNO §1.1 (p. 2). DGNO does not write the hexagons out.

**Hexagon equations, primary, with equation numbers (for Vec^h_G, i.e. an abelian 3-cocycle (h, s)):**
> "The braiding is an isomorphism W_X ⊗ W_Y → W_Y ⊗ W_X, X, Y ∈ D, satisfying a compatibility condition with the associator (the hexagon identities, see appendix A)." KS §1 (p. 6).

> "Consider again the monoidal category (Vect_G, h). A braiding on this category is a C*-valued function on G × G, c_{X,Y} = exp(2πi s(X, Y)), X, Y ∈ G and the hexagon identities become s(X, Y + Z) − s(X, Y) − s(X, Z) = h(Y, X, Z) − h(Y, Z, X) − h(X, Y, Z), (35) s(X + Y, Z) − s(Y, Z) − s(X, Z) = h(Z, X, Y) − h(X, Z, Y) + h(X, Y, Z). (36) Here we regard s(X, Y) as an C/Z-valued function."

KS App. A "Braided monoidal categories", eqs. (35)–(36) (p. 40–41). The two hexagon diagrams are drawn just before, on the same pages.

*Check against the lemmas (my term-by-term comparison).*
- **Lemma 10** `H1 c a b d = w b d a + c a (b+d) + w a b d − c a b − w b a d − c a d`. This is KS (35) with (X,Y,Z) = (a,b,d), s = c, h = w, written as LHS − RHS, which must be 0 in ℚ/ℤ, i.e. an integer.
- **Lemma 10** `H2 = −w d a b + c (a+b) d − w a b d − c a d + w a d b − c b d`. This is KS (36), same substitution.
- Lemma 5's `hexOK` has the same two expressions mod 8.
- **Correction for the lemma headers** (from Megatron's review, `megatron-review-rewrite.md` §3; I have not edited the lemmas). Lemma 10:12–13 cites "DGNO §2.11" for these equations, but DGNO contains no such equations. Replace the citation with **KS (arXiv:1008.0654v2) App. A, eqs. (35)–(36)**, which also fixes the coboundary convention (eq. 37) used in Lemmas 0 and 8.

Supporting, descriptive:
> "These relations can be expressed by two commutative diagrams called the hexagon equations" Ki App. E.3.

> "For 𝒞 along with the commutativity constraint γ to be called a braided monoidal category, the following hexagonal diagrams must commute for all objects A,B,C∈𝒞. Here α is the associativity isomorphism coming from the monoidal structure" WP "Braided monoidal category", §"The hexagon identities" (tertiary).

*Still open.* EGNO Def. 8.1.1 lies beyond the 100-page extraction limit in both the book PDF and the lecture notes (tenscat1), so it remains unopened. EGNO §8.4, on pre-metric groups, is in the same position.

### 26. Symmetric braided category — SOURCED
> "[A braided fusion category C is called sym]metric if C′ = C. Equivalently, c_{Y,X} c_{X,Y} = id_{X⊗Y} for all objects X, Y ∈ C; in this case the braiding c is called symmetric."

DGNO §2 (p. 19). The bracketed opening is reconstructed from a line break; C′ is Müger's centralizer.

### 27. Tannakian category — SOURCED
> "A symmetric fusion category C is said to be Tannakian if it satisfies the following equivalent conditions: (i) the spherical structure on C defined above is positive; (ii) C admits a fiber functor, i.e., a braided tensor functor C → Vec; (iii) the essential image of any super fiber functor F : C → sVec is contained in Vec ⊂ sVec; …"

DGNO Def. 2.47 (p. 20).

### 28. sVec (super vector spaces); super-Tannakian — PARTIAL
> "sVect, the symmetric fusion 1-category of super-vector spaces, corresponding to the supergroup (H, z) = (Z/2, −1)."

DHJF §1.1 (p. 3).

DGNO §2 (p. 19) describes the parity automorphism of a super fiber functor. I did not quote a stand-alone definition of "super-Tannakian".

### 29. Non-degenerate braided fusion category — SOURCED
> "A braided fusion category C is said to be non-degenerate if the corresponding matrix S̃ is non-degenerate."

DGNO Def. 2.28 (p. 13).

DGNO §1.6 adds that Prop. 3.7 gives equivalent conditions, one being "the triviality of Müger's center C′".

### 30. Pre-modular; modular tensor category — SOURCED
> "A pre-modular category is a braided fusion category equipped with a spherical structure."

DGNO Def. 2.29.

> "A pre-modular category C is said to be modular if its S-matrix is non-degenerate. Clearly, a pre-modular category is modular if and only if it is non-degenerate in the sense of Definition 2.28."

DGNO Def. 2.31 (p. 14).

*Variant.* Physics papers write "MTC" (GKu: "described by some standard MTC") without restating the definition.

### 31. Drinfeld center — SOURCED
> "[The] center Z(A) is defined as the category whose objects are pairs (X, γ_X), where X is an object of A and γ_X : V ⊗ X ≃ X ⊗ V, V ∈ A is a natural family of isomorphisms, satisfying a certain compatibility condition, see [JS1, Definition 3] or [Ka, Definition XIII.4.1]. It is known that Z(A) is a non-degenerate braided fusion category and that (8) dim(Z(C)) = dim(C)² …"

DMNO §2.3 (p. 5).

### 32. Étale algebra; connected — SOURCED
> "An algebra A ∈ C is said to be étale if it is both commutative and separable. We say that an étale algebra A ∈ C is connected if dim_k Hom_C(1, A) = 1."

DMNO Def. 3.1.

### 33. Lagrangian algebra; Lagrangian subcategory — SOURCED
> "A connected étale algebra in C will be called Lagrangian if FPdim(A)² = FPdim(C)."

DMNO §4, the definition immediately before Rem. 4.7.

> "A fusion subcategory L of a braided fusion category C is said to be Lagrangian if L is Tannakian and coincides with its centralizer."

DGNO §1.4.1 (p. 3).

*Variant.* In 3+1D, ZLZHKT use "Lagrangian algebras in the modular 2-category" (57). That is a higher-categorical analogue, not this definition.

### 34. Witt group — SOURCED
> "Non-degenerate braided fusion categories C₁ and C₂ are Witt equivalent if there exists a braided equivalence C₁ ⊠ Z(A₁) ≃ C₂ ⊠ Z(A₂), where A₁, A₂ are fusion categories."

DMNO Def. 5.1. The group is the set of Witt classes (DMNO §5).

---

## D. Higher categories

### 35. Fusion 2-category — PARTIAL
> "A multifusion 2-category is a rigid monoidal finite semisimple 2-category."

DHJF §2 (p. 13).

The preceding sentence describes the finite semisimple 2-category: "… C-linear 2-category all of whose endomorphism categories are multifusion, which has 2-categorical direct sums, and all of whose 2-idempotents split."

I found no sentence beginning "A fusion 2-category is …". The usual reading, a multifusion 2-category with simple monoidal unit, is my background knowledge and is not quoted.

### 36. 2Vect_G^π — SOURCED (as an example)
> "Then the only non-trivial data is a nondegenerate braided fusion 1-category A, and a class π in H⁴(G;ℂ^×). The corresponding fusion 2-category is the 2-Deligne tensor product 2Vect^π_G ⊠ Mod(A)."

DHJF Ex. 1.6.

### 37. Fermionic fusion 2-category ("emergent fermions") — SOURCED
> "A fusion 2-category C is said to be fermionic if Z₂(ΩC) is super-Tannakian."

DHJF Def. 1.3. It precedes "Theorem B (Emergent Fermions)".

### 38. Fusion 3-category; 3Vect(A[1]) — UNSOURCED (definition)
BDSY use the term without a definition I could find:
> "the fusion 3-category 3Vect(A[1]) for some finite abelian group A, which is the symmetry category associated to a (3+1)d theory with 1-form symmetry A."

BDSY abstract.

> "This fusion 3-category is connected so that its structure is completely determined by the associated braided fusion 2-category Ω 3Vect(A[1]) = 2Vect(A[0]) of A-graded 2-vector spaces."

BDSY §1 (p. 4).

---

## E. Field theory

### 39. Boundary condition of a TQFT; topological / gapped boundary — PARTIAL
No opened source gives a stand-alone definition. The sources give characterisations:

> "We argue that boundary conditions correspond to Lagrangian subgroups in the finite abelian group classifying bulk line operators (the discriminant group)."

KS abstract. This is a result about abelian Chern–Simons theory, not a definition.

> "The bulk part is constructed using a unitary tensor category C as in the Levin-Wen model, whereas the boundary is associated with a module category over C."

KK abstract.

KK also warn: "one might erroneously conclude that the bulk-boundary correspondence is one-to-one."

*Disagreement in kind.* KS characterise boundaries by Lagrangian subgroups (abelian, 2+1D). KK characterise them by module categories (Levin–Wen lattice models). Lemma 2's "a gapped boundary is a Lagrangian subgroup" adopts the KS characterisation as a definition.

### 40. Boundary associator; boundary (Wilson) line — SOURCED (usage)
> "We describe properties of boundary line operators; in particular we compute the boundary associator."

KS abstract.

KS §5.3, quoted in Lemma 0 and checked in an earlier review, gives the formula. The constituent definition ("we define a boundary Wilson line W_a with charge a = a₁v₁ + … + a_n v_n as the ordered product of boundary Wilson lines") is KS p. 20.

### 41. Domain wall — PARTIAL
> "We also consider domain walls (or defect lines) between different bulk phases. A domain wall is transparent to bulk excitations if the corresponding unitary tensor categories are Morita equivalent."

KK abstract.

### 42. Topological defect (line, surface); q-form symmetry — SOURCED
> "Here and throughout we define a q-form symmetry to be a symmetry generated by a codimension-(q+1) topological operator, rather than by the requirement that it acts on q-dimensional objects."

RSS §1, footnote 7.

> "by a 0-form global symmetry, we mean a global symmetry generated by a codimension-1 topological operator U(M^{(D−1)})"

RSS §1.

*Variant.* GKSW define the symmetry by what it acts on:
> "for q > 0 the symmetry group G must be Abelian. The charged objects are operators supported on q-dimensional manifolds V(C^q)."

GKSW §1.

The RSS footnote explicitly departs from that "acts on" definition.

### 43. One-form symmetry — SOURCED
This is the case q = 1 of 42, from RSS footnote 7 and GKSW §1. KOZ §1.3 uses it for (3+1)d: "the SymTFT for Z_N^(1) one-form symmetry in (3+1)d, which is again simply a Z_N^(1) gauge theory".

### 44. 't Hooft anomaly — PARTIAL
> "They can also have ’t Hooft anomalies, which prevent us from gauging them, but lead to ’t Hooft anomaly matching conditions."

GKSW abstract.

This describes what anomalies do; it is not a definition. Lemma 10's "anomaly" is used in this sense.

### 45. Condensation defect; higher gauging — SOURCED
> "We discuss invertible and non-invertible topological condensation defects arising from gauging a discrete higher-form symmetry on a higher codimensional manifold in spacetime, which we define as higher gauging. A q-form symmetry is called p-gaugeable if it can be gauged on a codimension-p manifold in spacetime."

RSS abstract.

> "The right-hand side is the condensation defect [24] associated with 1-gauging of the Z_N^(1) one-form symmetry on a codimension-one submanifold M₃."

KOZ §5.2, after eq. (5.13). This is the use cited in Lemmas 7 and 11.

### 46. Duality defect / interface — PARTIAL
> "Such defects have been realized physically by half-space gauging in theories with one-form symmetries A[1] for an abelian group A"

BDSY abstract, of "self-duality defects".

> "We proceed to discuss the fusion rules of the duality interface 𝒩 defined in Section 5.1. In particular, we will find that 𝒩 is non-invertible."

KOZ §5.2.

KOZ §5.1, "Duality interfaces from half-space gauging", is the constructive definition. I read its equations (5.5)–(5.6) earlier this session but did not quote a one-sentence definition.

### 47. Symmetry TFT (SymTFT) — SOURCED
> "Given any symmetry acting on a d-dimensional quantum field theory, there is an associated (d+1)-dimensional topological field theory known as the Symmetry TFT (SymTFT)."

KOZ abstract.

> "the action of a “symmetry algebra” on an n-dimensional field theory F expresses F as a sandwich ρ ⊗_σ F̃ in which σ is an (n+1)-dimensional topological field theory; ρ is a topological right boundary theory of σ, often assumed to be regular or Dirichlet; and F̃ is a left boundary theory of σ, which typically is not topological."

FMT introduction.

> "An n-dimensional quiche is a pair (σ, ρ), where σ: Bord_{n+1}(F) → C is …"

FMT Def. 3.1. My extract is truncated here.

*Variant names.* KOZ: "SymTFT". FMT: "quiche" and "sandwich". BIT §III cites the condensed-matter names "symmetry topological order" and "topological holography", and notes the SymTFT "was originally called a categorical symmetry".

### 48. Symmetry boundary vs physical boundary — PARTIAL
> "ρ is a topological right boundary theory of σ … and F̃ is a left boundary theory of σ, which typically is not topological."

FMT introduction.

> "The (d+1)-dimensional SymTFT is placed on an interval, where the right boundary is endowed with non-topological “enriched Neumann” boundary conditions capturing the dynamics of X, whereas the left boundary condition is topological."

KOZ §1.1.

> "the symmetry TFTs for fermionic symmetries remain bosonic, while their symmetry boundaries are taken to be fermionic."

BIT §III.

*Disagreement in convention.* FMT put the topological boundary on the right; KOZ put it on the left. The literal pair of names "symmetry boundary / physical boundary" does not occur in FMT or KOZ (KOZ has 0 hits for both phrases). BIT uses "symmetry boundaries". Lemma 3's "physical boundary" quote is from Zhang–Sierra–Molina, which I did not open in this session.

### 49. Dirichlet / Neumann boundary — PARTIAL
> "The map in the opposite direction employs a second reference topological “Dirichlet” boundary condition D, which fixes the restriction α_∂ of α at the boundary to equal some 2d background G connection."

GKu §2.1.

No opened source defines "Neumann" beyond KOZ's usage "enriched Neumann" (48).

### 50. Bulk — UNSOURCED (as a defined term)
It is used everywhere and defined nowhere I looked. Examples: FMT Fig. 2, "(σ,ρ)-defects D₂ (in the bulk)"; KK, "bulk excitations"; KS, "bulk line operators".

### 51. Toric code (ℤ₂ gauge theory); e, m, f — SOURCED (description)
> "The simplest example occurs already in the toric code, aka topological Z₂ gauge theory. There are two non-trivial anyons e, m of topological spin +1 and one anyon f of topological spin −1."

GKu §3, introduction.

### 52. Electric–magnetic exchange; Kramers–Wannier duality — SOURCED
> "This is immediately familiar, it maps Z₁ ↦ Z₁ and Z_f ↦ Z_f, but swaps Z_e and Z_m. We see the famous statement that the Kramers-Wannier duality in 2d implements the 3d electric-magnetic duality and vice-versa."

GKu, directly after eq. (2.14).

### 53. Spin structure — UNSOURCED (definition)
GK use the term throughout without defining it in the text I read: "a topological field theory defined on manifolds which can be equipped with a spin structure" (GK §1.2).

### 54. Spin TQFT — SOURCED
> "In unitary quantum field theory, fermions are naturally spinors and thus the low energy physics of a gapped fermionic theory is a spin-TQFT: a topological field theory defined on manifolds which can be equipped with a spin structure, whose correlation functions possibly depend on the choice of spin structure."

GK §1.2.

### 55. Fermion; fermionic line — SOURCED (in TQFT sense)
"one anyon f of topological spin −1" (GKu §3; see 51).

> "Superselection sectors: 1 (vacuum), ε (fermion), σ (vortex). Quantum dimension: d₁ = 1, d_ε = 1, d_σ = √2; Topological spin: θ₁ = 1, θ_ε = −1, θ_σ = θ = exp(πiν/8)"

Ki §8 "Non-Abelian anyons", Table 1 (the Ising-type theory).

**Twist in a pointed category (DGNO eq. (26)), verified:**
> "Let (G, q) be a pre-metric group. … Any such braided fusion category will be denoted by C(G, q). … The corresponding twist is given by (26) θ_g = q(g), see (18). The fact that θ_g = q(g) satisfies (15) means that if X, Y are simple objects of C(G, q) … then (27) c_{Y,X} c_{X,Y} = b(X̄, Ȳ)"

DGNO §2.11.5 (p. 18).

*Correction for the lemma headers* (Megatron's review; I have not edited the lemmas). DGNO eq. (26) says only θ_g = q(g). DGNO never uses the word "fermion": 0 hits in the 100 of 102 pages I extracted. So Lemma 2:31 and Lemma 5:45, which cite DGNO (26) for "θ = −1 is a fermion", need a two-part citation:
- DGNO (26) for θ_g = q(g);
- GKu §3 ("anyon f of topological spin −1") or Ki Table 1 ("ε (fermion) … θ_ε = −1") for the word "fermion".

*Variants.*
- **Microscopic fermion:** "local fermionic degrees of freedom" (GK abstract).
- **Emergent fermion:** a line of spin −1 in a bosonic theory (GKu; Ki).
- **Categorical:** Z₂(ΩC) super-Tannakian (DHJF).

These are three different meanings.

### 56. Fermionic boundary condition — SOURCED (with the authors' caveat)
> "but there is also a fermionic boundary condition B_f where f can end. Secretly, the toric code is isomorphic to a topological Z₂^f gauge theory, such that f is the Wilson line and B_f the Dirichlet boundary."

GKu §3.

> "Fermionic boundary conditions of a bosonic 3d TFT should admit a similar description in terms of some Lagrangian super-algebras. It would be nice to spell that out in detail."

GKu, later section. The authors say the general definition is not yet developed.

### 57. 3+1D Lagrangian algebra; string condensation — SOURCED (usage)
> "We present three Lagrangian algebras in the modular 2-category associated to the 3+1D Z₂ topological order and discuss their physical interpretations, connecting algebras with gapped boundary conditions, and interestingly, maps (braided autoequivalences) exchanging algebras with bulk domain walls."

ZLZHKT abstract. A formal definition in the body was not quoted.

### 58. Anyon — UNSOURCED
Used in GKu §3 without definition.

### 59. Wilson line — UNSOURCED (definition)
Used in KS and GKu; no definition quoted.

---

## F. Topology and combinatorics in the lemmas

### 60. Homology H₂(M₃, ℤ_N), Hom(H₁, ℤ_N), lens space L(p,q) — SOURCED (one gap: S¹×S²)
**H₁ as abelianised π₁:**
> "By regarding loops as singular 1-cycles, we obtain a homomorphism h : π₁(X, x₀) → H₁(X). If X is path-connected, then h is surjective and has kernel the commutator subgroup of π₁(X), so h induces an isomorphism from the abelianization of π₁(X) onto H₁(X)."

H Thm. 2A.1 (ATch2 p. 70).

**S³:**
> "H̃ₙ(Sⁿ) ≈ Z and H̃ᵢ(Sⁿ) = 0 for i ≠ n."

H Cor. 2.14 (ATch2 p. 18). So H₁(S³) = 0.

**ℝP³:**
> "Hₖ(RPⁿ) = Z for k = 0 and for k = n odd; Z₂ for k odd, 0 < k < n; 0 otherwise"

H Ex. 2.42 (ATch2 p. 48). So H₁(ℝP³) = ℤ/2.

**Lens spaces:**
> "define the lens space L = L_m(ℓ₁, ···, ℓₙ) to be the orbit space S^{2n−1}/Z_m … In particular, when m = 2, ρ is the antipodal map, so L = RP^{2n−1} in this case."

H Ex. 2.43 (ATch2 p. 48).

> "For a lens space L^{2n+1} of dimension 2n+1 with fundamental group Z_m, we computed Hᵢ(L^{2n+1}; Z) in Example 2.43 to be Z for i = 0 and 2n+1, Z_m for odd i < 2n+1, and 0 otherwise. In particular, this implies that L^{2n+1} is orientable"

H Ex. 3.41 (ATch3 p. 67). So H₁(L(p,q)) = ℤ/p. That the usual 3-dimensional L(p,q) is Hatcher's L_p(1,q) is my inference from the definition.

**T³:**
> "For both T³ and K × S¹ we have a CW structure with one 3-cell, three 2-cells, three 1-cells, and one 0-cell." H Ex. 2.39 (ATch2 p. 46).

> "Hₖ(Tⁿ; Z) is isomorphic to the direct sum of (n k) copies of Z." H §3.3 (ATch3 p. 47).

So H₁(T³) = ℤ³.

**S¹×S²:** NOT FOUND. Neither chapter file I searched contains "S¹ × S²" or a Künneth statement. H₁(S¹×S²) = ℤ therefore rests on no quote here.

**Poincaré duality:**
> "If M is a closed R-orientable n-manifold with fundamental class [M] ∈ Hₙ(M; R), then the map D : Hᵏ(M; R) → H_{n−k}(M; R) defined by D(α) = [M] ⌢ α is an isomorphism for all k."

H Thm. 3.30 (ATch3 p. 57).

> "an orientable manifold is R-orientable for all R"

H §3.3 (ATch3 p. 51).

**Universal coefficients:**
> "If a chain complex C of free abelian groups has homology groups Hₙ(C), then the cohomology groups Hⁿ(C; G) of the cochain complex Hom(Cₙ, G) are determined by split exact sequences 0 → Ext(H_{n−1}(C), G) → Hⁿ(C; G) → Hom(Hₙ(C), G) → 0"

H Thm. 3.2 (ATch3 p. 11).

> "Ext(H, G) = 0 if H is free."

H §3.1 (ATch3 p. 11).

**Assembly** (my inference from the quoted theorems, not a quoted statement). For M closed, connected and orientable of dimension 3:
1. By Thm. 3.30 with R = ℤ_N, H₂(M; ℤ_N) ≅ H¹(M; ℤ_N).
2. By Thm. 3.2, H¹(M; ℤ_N) sits in 0 → Ext(H₀(M), ℤ_N) → H¹(M; ℤ_N) → Hom(H₁(M), ℤ_N) → 0.
3. H₀(M) = ℤ is free, so the Ext term vanishes, and H₂(M; ℤ_N) ≅ Hom(H₁(M), ℤ_N).

That last isomorphism is the "cited, not proved" input of Lemma 11.

### 61. Permanent — SOURCED (tertiary)
> "The permanent of an n×n matrix A = (a_{i,j}) is defined as perm(A) = Σ_{σ∈Sₙ} Π_{i=1}^{n} a_{i,σ(i)}. The sum here extends over all elements σ of the symmetric group Sₙ; i.e., over all permutations of the numbers 1, 2, ..., n."

WP "Permanent (mathematics)", lead. It cites Minc, whom I did not open.

*Note.* Lemma 1 computes the permanent by expansion along rows. That this expansion agrees with the sum over Sₙ is not proved in Lemma 1 and is not quoted here.

### 62. Group ring, unit, zero divisor (Lemma 7) — SOURCED (tertiary)
**Group ring:**
> "Let G be a group, written multiplicatively, and let R be a ring. The group ring of G over R, which we will denote by R[G], or simply RG, is the set of mappings f:G→R of finite support … To turn the additive group R[G] into a ring, we define the product of f and g to be the mapping x ↦ Σ_{uv=x} f(u)g(v) = Σ_{u∈G} f(u)g(u⁻¹x)."

WP "Group ring", definition.

**Unit:**
> "an element u of a ring R is a unit if there exists v in R such that vu = uv = 1, where 1 is the multiplicative identity"

WP "Unit (ring theory)", lead. It cites Dummit–Foote and Lang, neither of which I opened.

**Zero divisor:**
> "[An element a of a ring R] is called a left zero divisor if there exists a nonzero [x in R such that ax = 0] … An element that is a left or a right zero divisor is simply called a zero divisor."

WP "Zero divisor", definition. The bracketed parts were lost in the HTML math markup and are my reconstruction.

---

## G. Will's words

The terms below are Will's own. The repository uses them, but no source I opened defines them as he does. I list how the lemmas use each one and do not choose a meaning for him.

### 63. "Two fields" — DEFINED in `Obelisk/Primitives.lean` (Will's primitive 3)
The interior domain (`InInterior`, `0 ≤ r < 1 − h`) and the exterior sites (`IsExteriorSite`, `r ≥ 1 − h`), meeting along the cone `Γ`. The interior is topological; the exterior may have emergent dynamics; the interior field itself is deliberately left undefined. Reading Lagrangian subgroups (Lemma 2) as ways the fields meet is a *reading*.

### 64. "Field boundary" — DEFINED in `Obelisk/Primitives.lean` (Will's primitive 2)
The 45° conical interface `Γ`, `r = 1 − h` (`OnLateralInterface`). Boundary condition (39) and domain wall or interface (41, 46) are *readings* of it.

### 65. "Interior" — DEFINED as a domain in `Obelisk/Primitives.lean` (`InInterior`); the interior field is left undefined (Will)
It does not appear in the lemma files. A possible standard counterpart is "bulk" (50), which is itself unsourced as a definition.

### 66. "Exterior" — DEFINED as a domain in `Obelisk/Primitives.lean` (`IsExteriorSite`); the project label EXTERIOR below is a separate, local convention
In the repository, "EXTERIOR" is a project label for claims that are ratios rather than counts. Lemma 11: "Reading it as the defect's "size" (`d² = terms / |H⁰|`) would be a ratio: EXTERIOR, not claimed." This is a local convention, not a literature term. The companion label CORE ("counting only … no metric, no measurement", lemmas/README) is also local.

### 67. "Fermions" (Will's usage) — UNSOURCED as Will means it
The three sourced meanings are in 55. Which one Will intends is his decision.

### 68. "Asymptotic": standard meanings, quoted so that Will can choose

**Conformal boundary / conformal compactification:**
> "This is why the conformal compactification M_d of Minkowski space is the boundary of AdS_{d+1}."

W §2.

**Boundary at infinity:**
> "Thus, from this point of view, the boundary of AdS_{d+1} is a conformal compactification of R^d obtained by adding in a point P at infinity; this of course gives a sphere S^d."

W §2.

**Null infinity:**
> "BMS showed that infinite-dimensional subgroups BMS± of the diffeomorphism group act nontrivially at future and past null infinity I±, transforming one set of Cauchy data to a physically inequivalent one."

S §1.

**Asymptotic symmetry:**
> "An asymptotic symmetry group (ASG) is defined as ASG = allowed gauge symmetries / trivial gauge symmetries. (2.10.1)"

S §2.10. S §1 also says: "Soft theorems, memory effects, and asymptotic symmetries are three different ways of characterizing the behavior of the universe around us at very long distance scales."

**Asymptotic limit** (limit as a parameter → ∞, e.g. system size): UNSOURCED. I opened no source for it.

These are four distinct notions:
- a boundary attached by conformal rescaling (W);
- a single point added at infinity (W, Euclidean case);
- light-like infinity of flat spacetime (S);
- the symmetries that act there (S).

None of them is used in the v6 lemmas.

---

## Tally

68 entries (updated in the follow-up pass, 2026-12-06):
- **SOURCED: 48.** Items 1–12, 14–27, 29–34, 36, 37, 40, 42, 43, 45, 47, 51, 52, 54–57, 60–62.
  - Sourced with a stated limit: 9, 10, 11, 40, 51, 55, 56, 57 (as before).
  - Tertiary source only (Wikipedia) for the general definition: 17, 61, 62.
  - 25: EGNO Def. 8.1.1 still unopened. The hexagons are quoted from KS App. A instead.
  - 60: one gap, H₁(S¹×S²); the isomorphism H₂ ≅ Hom(H₁, ℤ_N) is assembled from quoted theorems.
- **PARTIAL: 10.** Items 13, 28, 35, 39, 41, 44, 46, 48, 49, 68.
- **UNSOURCED: 10.** Items 38, 50, 53, 58, 59, 63–67.

**Changes in this pass:**
- 17 UNSOURCED → SOURCED.
- 18 PARTIAL → SOURCED.
- 23 PARTIAL → SOURCED (ENO §2.4 verbatim).
- 60, 61, 62 UNSOURCED → SOURCED.
- 25 and 55 gained quotes and two citation corrections for the lemma headers: hexagons → KS (35)–(36), not DGNO §2.11; "fermion" → GKu §3 / Ki Table 1, not DGNO (26) alone.

**Next places to look for the gaps:**
- EGNO Def. 8.1.1 and §8.4: extract PDF pages beyond 100 of egnobookfinal.pdf.
- Brown, *Cohomology of Groups*, to replace the tertiary source for 17.
- Minc, to replace the tertiary source for 61.
- A Künneth statement, for H₁(S¹×S²).
- ENO §4.1, for invertible bimodule category (13).
