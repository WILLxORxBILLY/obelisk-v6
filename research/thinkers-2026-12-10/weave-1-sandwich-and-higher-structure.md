# Wave 3 weave: the sandwich and higher structure

I took the seventeen throughlines as premises and composed them. I also checked three of the joins myself in exact arithmetic; the scripts are in `/private/tmp/claude-501/s/856840669050/scratchpad/weave/`:

- **Two-cell Lagrangians.** Of the 15 two-cell Lagrangians, 6 are bosonic under q ⊕ q. Four are products and two are graphs: the graph of the identity is ⟨XX, ZZ⟩ and the graph of the X↔Z swap is ⟨XZ, ZX⟩. Those two graphs are exactly the entangled vacua of `Bridges.Information.VacuumWords`.
- **Gauss sums.** The words' refinement q = a₁a₂ has Gauss sum +2 and two bosonic order-2 Lagrangians. The cone's spin-lift refinement q = (a² + ab + b²)/2 has Gauss sum −2 and none.
- **Temperley–Lieb Gram determinants.** det G₂ = d²(d²−1), det G₃ = d⁵(d²−1)⁴(d²−2), and det G₄ = d¹⁴(d²−1)¹³(d²−2)⁶(d²−d−1)(d²+d−1).

I read OPEN.md and module headers to anchor the contacts. I edited nothing.

---

## 1. Compositions

### W1. The Gram matrix of non-crossing pairings
**Thinkers:** Schreiber 4, Freed 4, Woit 3, A. Steinberg 4, Barandes 4, Hoffman 1–2, Maudlin 4, Friston 2, Fields 3, Wolfram 1, Finster 1.

**Shared object:** the Gram matrix G_N(d) = (d^loops(a,b)) on the non-crossing pairings of 2N endpoints. This is the Temperley–Lieb (Jones) inner product. At N = 2 it is [[d², d], [d, d²]], so the normalized overlap of the two pairings is 1/d = cos θ, and κ = cos 2θ = 2/d² − 1.

Each thinker reads one entry or invariant of this matrix:
- **Freed:** the 2×2 matrix is forced by the snake identities of a dualizable object, with d = F(S¹).
- **A. Steinberg:** the weak value of one pairing between pre- and post-selection on the other is 1/d² = (1 + κ)/2.
- **Barandes:** the shadow |F|² of the recoupling matrix is sym2(κ).
- **Maudlin:** κ is the credence of the vacuum channel, Cr(1) = 1/d².
- **Friston:** misalignment noise is 1 − 1/d².
- **Hoffman:** κ = 0 is the rank drop he calls fusion.
- **Wolfram:** the commutator norm 2|sin 2θ| is largest at d² = 2.
- **Fields:** Tsirelson saturation happens exactly at c = 0.
- **Finster:** the causal-cone half-angle at radius τ satisfies sin α = 1/τ. With the stated choice τ = d, this is the same 1/d.
- **Schreiber:** carries the matrix to all N. G_N is positive definite iff d > 2cos(π/(N+1)), so n = 3 and n = 4 are the first two degenerations (the zero factors of G₂ and G₃).
- **Woit:** supplies the sandwich face. For Lagrangians L, L′ of a metric group A with L ∩ L′ = 0, the projectors obey p_L p_L′ p_L = |A|⁻¹ p_L, which is the Jones relation with d² = |A|.

Woit's relation turns `Fusion.Dimensions.angle_matches_ty_number` ("cos² = 1/n matches 1/d_m² of TY(ℤ/n), with no map between them") into a theorem with a map: Lagrangian vacua are Temperley–Lieb vectors at d = √|A|.

### W2. The vacuum is a folded wall
**Thinkers:** Freed 1, Fields 1–3, Barandes 1.4, Chaitin 3, Woit 3, Maudlin 2, Levin 3.

**Shared object:** a Lagrangian in K ⊕ K under q ⊕ (−q) that is the graph of an automorphism preserving q.

- **Freed:** for a doubled theory the regular boundary is the diagonal (Freed–Teleman Rem. 1.16; FMT Example 3.13).
- **The repo:** the two-cell vacua of VacuumWords are the graphs of the two elements of O(K, q) = ℤ/2. ⟨XX, ZZ⟩ is the folded transparent wall and ⟨XZ, ZX⟩ is the folded e↔m duality wall. The other four bosonic Lagrangians are the factorized walls, and ⟨YI, IY⟩ is the spin product. That count of six matches the toric code's six domain walls (Kitaev–Kong; to be cited).
- **Fields:** ER=EPR says a monogamous pair cannot be told apart from a topological identification of two locations. That identification is the transparent wall.
- **Barandes:** J⊗J = +1 on ⟨XX, ZZ⟩ is the folding sign: the second cell carries the conjugate complex structure.
- **Chaitin:** a Lagrangian is a complete theory, with n settled words and n fair coins.
- **Woit:** its state is a pure spinor (a Gaussian).

### W3. One commutator form, two quadratic refinements
**Thinkers:** Freed 1, 3; Woit 1, 4; B. Steinberg 3; Schreiber 1; Mannheim 1 (item 5); Barandes 1; Finster 4.

**Shared object:** quadratic refinements q of the commutator form χ on K = ℤ/2 × ℤ/2. Each refinement decides several things at once:

- the group extension of K by ±1 (Steinberg's Zhang-twist table: D₄ when one nonzero element has square −1, Q₈ when all three do);
- the reality type of each word (Woit: W² = (−1)^{2q(W)}, so bosons are real structures and the fermion is quaternionic);
- the antilinear lift that squares to −1 (Mannheim: XZK is the Kramers-type lift);
- the pointed braided category and its Gauss sum, Witt class and Lagrangians (Freed: sums 2, 2, 2, −2; the three even refinements and their bosonic Lagrangians form an S₃-torsor, which matches FST Table 1, where θ_em is 12 mod 24 ≡ 4 mod 8).

The repo carries two of these refinements:
- The dualities ⟨X, Z⟩ carry q = a₁a₂: the toric code, signature 0, signed words D₄.
- The cone's exchange and conjugation ⟨F, c⟩ (`ConeSign.quaternion_lift`) carry q = (a² + ab + b²)/2: the three-fermion refinement, signature 4, lift Q₈, no Lagrangian.

The two refinements differ by the character (a₁ + a₂)/2, which is exactly Steinberg's twist b′ = ω + a₁b₁ + a₂b₂. Their Arf invariants differ.

Schreiber's Q₈ = π₁(SO(3)/D₂) is the same Q₈ seen as monodromy. The higher rungs (π = ω ⌣ σ in degree 4, c₁/2 in degree 5) sit above this one form. Woit's ℤ/8 enters as H⁴(BQ₈; ℤ), generated by the k-invariant of S³/Q₈, and QuaternionClass's class is 4 times that generator.

### W4. The boost continued to complex rapidity
**Thinkers:** Mannheim 1–2, Woit 1–2, Finster 3 (Finster–Much), Freed 2, Barandes 1, Hoffman 4, Chaitin 1 (rapidity is a code-length gap), Friston 3.

**Shared object:** the boost continued to complex rapidity, acting on Hermitian forms by Q ↦ A(s) Q B(s)⁻¹ with A(s) = diag(e^{s/2}, e^{−s/2}) and B(s) = diag(e^{−s/2}, e^{s/2}).

- At s = iπ: on forms it is the wedge reflection (t, z) ↦ (−t, −z). On one spinor factor it is iZ, which is SL(2, ℂ)-conjugate to XZ.
- At s = 2πi: it is the identity on forms and −1 on spinors.

The other readings are faces of this one group:
- **Mannheim:** three such continuations compose to CPT, and J = F∘c exists for every Schmidt state.
- **Woit:** positive energy means holomorphy on a half-plane, and the choice of half-plane picks the orientation root ±J₋.
- **Finster–Much:** the Fermi–Dirac compression spectrum, computed without Bisognano–Wichmann.
- **Freed:** Kramers–Wannier on one meridian, with T_a = e + aX, has dual coupling a′ = e^{−β_O(a)}.

Taken together these make open join 5 a single object. ⟨XZ⟩ is the continuation at iπ, the light cone is what the continuation preserves, and the positive generator is the half-plane on which the continuation stays bounded.

### W5. The SymTFT bulk is the minimal dilation of a non-invertible boundary line
**Thinkers:** Barandes 3, Freed 2, B. Steinberg 2, Levin 1, Deacon 1, Hoffman 1, Wolfram 2, Friston 4.

**Shared object:** the shadow Γ = |Θ|² of a partial isometry, together with its unitary completion.

- **B. Steinberg's Shadow Lemma:** row-monomial representations have multiplicative shadows, so any monoid action is divisible. Indivisibility therefore needs a signed sum of group-like terms, which is a non-invertible line.
- **Barandes:** for Kramers–Wannier, W = V/√2 is a partial isometry onto the η-even sector, and its completion has a one-bit ancilla, the twisted-sector label.
- **Freed:** that completion is the Dirichlet–Neumann exchange of the bulk.
- **Levin:** the memory curve m(1) = 0, m(2) = N − 1 bits certifies indivisibility.
- **Deacon:** the closure obstruction Ω = PΦ(1 − P) is the absence that carries the cause.
- **Hoffman:** Kramers–Wannier sits at the centre of his fusion simplex.

### W6. The port line and its three real structures
**Thinkers:** Woit 1, Schreiber 2, Finster 1, Mannheim 1, Barandes 1, Maudlin 1.

**Shared object:** CP¹ of ports with the antilinear maps c_W(v) = W·v̄.
- c_X and c_Z have fixed circles. c_XZ has none: it is Woit's twistor structure.
- w ↦ ww† is the Hopf map (Schreiber) and the null-ray map (Maudlin's det(A + B) = |[w₁ w₂]|²).
- Finster's L(adj x, v v†) vanishes exactly on the ports.
- Mannheim's PT-unbroken, exceptional and broken phases are the interior, boundary and exterior of V₀ = sI + Y.

### W7. Finster's causal Lagrangian is the Lorentz Gram deficit
**Thinkers:** Finster 1–2, Mannheim 3, Fields 4, Maudlin 1, Wolfram 4, Friston 1.

**Shared object:** η = det on 2×2 Hermitian forms. L(adj x, y) = 2·max(0, η(x,y)² − η(x,x)η(y,y)). Its readings:
- **Finster:** causal classes are plane types, area is an L-weighted cut, and the metric is a second moment of L.
- **Mannheim:** the conformal class is the dynamics and the conformal factor is the one free constant (`ConeField.potential_unique`).
- **Fields:** Plebanski simplicity is roundness on the internal half.
- **Wolfram:** stable dimension forces Ricci = 0 in vacuum.
- **Friston:** a blanket is a pattern of vanishing plaquettes.

### W8. Coherence is confluence one dimension up
**Thinkers:** Wolfram 1, 3; B. Steinberg 1, 3; Freed 4; Schreiber 1.

**Shared object:** the critical pairs of the presentation xx → 1, zz → 1, zx → λxz + a.
- **Wolfram:** by the diamond lemma, the system is confluent iff λ = 1, a = 0 (commuting) or λ = −1 with a free (the Clifford law with a = 2c).
- **Squier/Guiraud–Malbos (cited):** resolutions of the critical pairs are the 3-cells, so a ℚ/ℤ weighting of them is a 4-cocycle candidate. π = ω ⌣ σ is such a weighting, and its nonzero class says the presentation cannot be made strictly confluent in dimension 3.
- **Freed:** the SO(3) sign that separates ev^L from ev^R is the next coherence sign.

---

## 2. Breakthrough paths

### P1. κ from Temperley–Lieb, and the n = 3 / n = 4 selection in two stages
**First Lean step (core, `decide`).** Add `Analysis.Substrate.PairingGram`:
- the non-crossing pairings of `Fin 4` and `Fin 6`;
- a `loops` function, with `loops` table = [[2,1],[1,2]] at N = 2;
- theorem `gram_two_overlap`: with G = (d^loops), G₁₂² / (G₁₁G₂₂) = 1/d², hence 2·(1/d)² − 1 = `twoChanC d`.

This closes join 1 against `PairingClifford.twoChan_anticomm`; the remaining cited step (the pairing space) becomes a statement about loops. The 5×5 matrix at N = 3 can be stated over ℤ with d² = t (entries d^{3−k}) and its determinant identity certified in the engine first.

**Chain:**
1. N = 2 as above (Freed's snake identities give the abstract form).
2. det G₃ ∝ (d²−1)⁴(d²−2): the first two zero factors are n = 3 and n = 4 (Schreiber).
3. Cited Jones rigidity: G_N ⪰ 0 for all N iff d ∈ {2cos(π/n)} ∪ [2, ∞). Positivity of every Gram matrix picks the discrete series.
4. Already proved: within that series, Niven (`twoChanC_rational_iff`) and mirror-group finiteness (`PairingInfinite`) pick n ∈ {3, 4}, and the duality requirement picks n = 4.
5. Woit's Lagrangian-overlap lemma, |⟨ψ_L | ψ_L′⟩| = |L ∩ L′| / √|A|, with the Jones relation. This makes `angle_matches_ty_number` a map.

**Starts from:** PairingClifford, PairingMirrors, PairingInfinite, Fusion.Dimensions, Harmonic.

**Unifies:** Freed, Schreiber, Woit, A. Steinberg, Barandes, Maudlin, Friston, Hoffman, Fields, Wolfram, Finster.

**What it explains:** the operational κ, the CHSH families, the noise law, Hoffman's fusion point and Finster's ring closure (cos(2π/m) = −c only at n = 3, 4) all become entries of one positive Gram form. The selection becomes positivity followed by rationality, not a coincidence seen five ways.

### P2. The information-side vacuum is the folded transparent wall (join 3)
**First Lean step (core, `decide`, in `Bridges.Information.VacuumWords` style).** On (ℤ/2)⁴ with q ⊕ q, where q = a₁a₂:
- exactly 6 of the 15 Lagrangians are q-isotropic;
- 4 of those are products L₁ ⊕ L₂ with L_i ∈ {⟨X⟩, ⟨Z⟩};
- 2 are graphs of O(K, q) = {id, swap};
- those 2 graphs are exactly the entangled pair of `invariant_lagrangians`, while ⟨YI, IY⟩ is the fermionic product.

**Chain:**
1. Cite the domain-wall classification as a `def … : Prop`: Lagrangians of Z(C) ⊠ Z(C)^rev that are graphs correspond to braided autoequivalences and to invertible walls (ENO; Kitaev–Kong), plus Freed–Teleman Theorems A and A′ and Remark 1.16.
2. Repeat on ℤ/4 × ℤ/4 with Q = q(x) − q(y). By Freed, D and D′ are Lagrangian, map to ⟨e⟩ and ⟨m⟩, and are exchanged by winding reversal (`WindingCondensate`).
3. On D₈: gauging ⟨X⟩ turns the duality wall into the Tambara–Yamagami mirror defect (`MirrorTwoCategory`).

**Starts from:** VacuumWords, ManyCells, OneFormSandwich, ToricDatum, WindingCondensate, IsingExchange (ENO).

**Unifies:** Freed, Fields (ER=EPR), Barandes, Chaitin, Woit, Maudlin.

**What it explains:**
- "Two fields and the boundary where they meet": the vacuum is the transparent wall between them.
- The setpoint swap is the duality wall.
- The vacuum is flat (β = 0) because a topological wall has no scale.
- The finite sandwich selects the wall, and the 2π has to come from W4.

### P3. The tower of quadratic refinements up to the Drinfeld centre (join 2)
**First Lean step (core, `decide`).** Add `Bridges.RefinementTable`. For each of the 8 functions q: K → ½ℤ/ℤ with the given commutator form, compute:
- the element-order profile of the extension (ℤ/2³, ℤ/4 × ℤ/2, D₄, Q₈);
- the Gauss sum Σ(−1)^{2q};
- the bosonic order-2 Lagrangians.

Then prove two things:
- q_words = a₁a₂ (D₄, sum +2, Lagrangians ⟨X⟩, ⟨Z⟩) and q_cone = (a² + ab + b²)/2 (Q₈, sum −2, none) differ by the character (a₁ + a₂)/2.
- S₃ acts simply transitively on the 6 pairs (even refinement, bosonic Lagrangian).

**Chain:**
1. Cite Joyal–Street (the `Cited.PointedBraided` slot) to read q as the twist.
2. Cite Freed–Teleman: a Gauss sum of −2 means no topological boundary. Lean then gets the precise statement that the cone's own Klein symmetry carries a chiral refinement with signature 4, which needs the mirror double, matching ConeSign section 3.
3. Cite Sati–Schreiber Props. A.4 and A.8 with Lemma A.3, and prove by `decide` the counts for Z(Vec_{D₈}) and Z(Vec_{Q₈}): 22 simples each, Σdim² = 64.
4. Twist by π̃: centraliser transgressions are trivial in degree 2 (the Schur multipliers of ℤ/4 and Q₈ vanish), so π̃ appears only in the spins. Compute the spins from the quarter-valued tables of `QuaternionClass.blind_of_sub`.
5. Classify the gapped boundaries of the D₈ Dijkgraaf–Witten bulk as (H′, ψ′) with dψ′ = π̃|_{H′}, and locate ⟨X⟩, ⟨Z⟩, ⟨XZ⟩ among them.
6. Use Wolfram's presentation (W8) for the pentagonator: π as resolution weights.

**Starts from:** SignedWords, OneFormSandwich, ConeSign, QuaternionClass, MirrorTwoCategory, TwoCategoryDatum, Cocycles.Z2xZ2, Cited.FusionExtensions.

**Unifies:** Freed, Woit, B. Steinberg, Schreiber, Mannheim, Wolfram, Barandes.

**What it explains:** why a single field cannot end topologically and two fields can, what the Q₈ anomaly is in 2+1 terms, and a finite route to the centre and the pentagonator.

### P4. ⟨XZ⟩, the light cone and the positive generator as one object (join 5)
**First Lean step (core over GQ = ℚ(i), extending `FiniteWedge.reflection_is_imaginary_boost`).** Prove four things:
- with (A, B) = (iZ, −iZ), Q ↦ AQB⁻¹ sends (t, z, x, y) to (−t, −z, x, y);
- its square is the identity on forms, while A² = −I on spinors;
- iZ = g·XZ·g⁻¹ for an explicit g ∈ SL(2, GQ);
- on ports, iZ is the harmonic involution fixing {0, ∞} and swapping 1 ↔ −1 (`HarmonicResponse.respond`).

Add Mannheim's cell lemma (Analysis lane): J = swap∘K satisfies J² = 1, Jψ_p = ψ_p and JΔJ = Δ⁻¹ for every p.

**Chain:**
1. Analysis lane: the continued boost has period 2πi on forms and 4πi on spinors (s ∈ 2πiℤ acts trivially on forms).
2. Analysis lane: Woit's half-plane lemma. Positive spectrum gives holomorphy on Im z < 0, and Woit's (O) identifies ±J₋ with the upper-half-plane port.
3. Cite Borchers 1992 and Bisognano–Wichmann, or Finster–Much Theorem 3.3 as the 2D free alternative.
4. Reduced theorem: with the generator normalized by its period on forms, the cell's modular flow equals the geometric boost iff ℓ = 2π, which is `FiniteWedge.bw_iff`.

**Starts from:** FiniteWedge, BoostTemperature, FormTemperature, NullEnergy, DualityOrientation, EnergyOrientation, SelfDualHolonomy, ModularCover, ConeSign.

**Unifies:** Mannheim, Woit, Finster, Freed, Barandes, Hoffman, Chaitin.

**What it explains:**
- Unruh's 2π and the spin-statistics sign are one fact: the boost's Euclidean period on forms is 2π, and on spinors the same rapidity gives −1 = (XZ)².
- The arrow at n = 1 comes from the half-plane choice. This is consistent with Finster's result that his Lagrangian carries an arrow only for f > 2n.

### P5. The bulk as the minimal dilation of a non-invertible line
**First Lean step.**
- Core: `defect_partial_isometry_all`. For every N, (V/√2)†(V/√2) = (1 + η)/2 is idempotent with trace 2^{N−1}, from `DD_eq` and `char_sum`.
- Core over GQ: B. Steinberg's Shadow Lemma. For row-monomial V, |VW|² = |V|²|W|² entrywise, so shadows of monoid actions are divisible.

**Chain:**
1. Corollary: the indivisibility in `DefectShadowAll` needs a non-monomial element.
2. Engine: the memory curves m(t) for Kramers–Wannier with N = 3, 4, with the mirror (divisible) and η (invertible) as null controls.
3. Barandes' prediction, tested on `Fusion.Rings`: the minimal Kraus rank of a line L equals the number of simple summands of L ⊗ L̄ (2, 4, 3, 2 for Kramers–Wannier, TY(Klein), Rep(S₃)'s 2-dimensional object, Fibonacci).
4. Cite FMT Prop. 3.36: the completion is the Dirichlet–Neumann exchange.

**Starts from:** DefectShadow(All), FusionShadow, KramersWannierSeams, Fusion.KramersWannier, Readings.Dynamics.Closure, MemoryCost.

**Unifies:** Barandes, Freed, B. Steinberg, Levin, Deacon, Hoffman, Wolfram, Friston.

**What it explains:** "memory lives in the signs" becomes "memory lives in the non-invertible lines, whose unitary completion is the bulk". The SymTFT appears as a dilation theorem.

### P6. The Lorentz Gram deficit, cut area and the cited Einstein step
**First Lean step (core over GQ).** Add `Bridges.CausalGram`:
- theorem `lagrangian_gram`: the eigenvalues of adj(x)·y have trace 2η(x,y) and product det x · det y, and L(adj x, y) = 2·max(0, η² − η_xx η_yy). The real case restricts to `CausalCommutator.lagrangian_commutator`.
- theorem `port_zero`: L(adj x, v v†) = ½(v† adj(x) v)².

**Chain:**
1. Finite cut area: A(Ω) = s·c(Ω) − S(Ω × Ω) at a critical measure, set beside `CutBits.cutArea`.
2. Mannheim's lemma: for g = η/f², Bach = 0 for every f, and Einstein holds iff Hess f = hη with h constant. This closes NullVacuum's open "Next" item.
3. Declare as cited hypotheses: FinsterKrpoun_Einstein, CurielFinsterIsidro_Jacobson, PlebanskiEinstein and the Wolfram stable-dimension statement.
4. Record, with its witness, that the real circle slice is not where causally trivial minimizers sit (3/16 < 2/9).

**Starts from:** CausalCommutator, Cited.CausalFermion, SelfDualHolonomy, ConeField, NullVacuum, EntanglementEquilibrium, CutBits.

**Unifies:** Finster, Mannheim, Fields, Maudlin, Wolfram, Friston.

**What it explains:** four routes to Einstein's equation meet on the one free constant, and that constant is located exactly.

**How the paths depend on each other:** P1 and P3 feed P2 (the Lagrangian overlaps and the refinement). P5 uses P2's walls. P6 takes its orientation from P4.

---

## 3. Where throughlines conflict, and the boundary each draws

1. **Two CHSH formulas.** Barandes and Friston give S = 2√(2 − κ²), with both parties' settings as pairing signs. Maudlin and Fields give S = 2√(1 + √(1 − c²)), with only Alice constrained. They agree at c ∈ {0, ±1} and differ in between (2.7487 versus 2.7877 at c = −1/3). The boundary is which parties are constrained, and any theorem must state it.

2. **Where the Ising point sits.**
   - Friston: free-energy minimization drives toward κ = 1 (n = 3).
   - Obelisk's duality requirement: κ = 0.
   - Hoffman: κ = 0 is the one-step rank collapse, and also the edge between Markov-embeddable kernels (κ > 0, heat-like) and alternating ones (κ < 0).
   - Wolfram: κ = 0 is maximal non-resolution.

   There is no disagreement of fact: learning and complementarity pick opposite ends of one parameter. The boundary is exactly n = 3 (κ = 1, the identity vertex) against n = 4 (κ = 0, the unique rank-one response).

3. **Which vacuum.**
   - Fields: the vacuum is any L with c(L) > 0 on cuts that are used.
   - Finster: the osculating vacuum takes the Dirac sea as input, so it selects nothing.
   - P2: symmetry selects the invertible walls.

   The boundary: the finite sandwich selects a topological interface with β = 0. The thermal vacuum with β = 2π is not a stabiliser state, so no finite Lagrangian is the Bisognano–Wichmann vacuum.

4. **Where Einstein's equation comes from.** Finster says the action principle (G ~ δ², a scaling only). Jacobson and EntanglementEquilibrium say equilibrium. Wolfram says stable dimension. Mannheim says Weyl gravity, with Einstein appearing only after a scale. The boundary: on conformally flat cone fields Bach = 0 for every f, and Einstein holds iff f is quadratic (`NullVacuum.quadratic_vacua`). All four agree on that vacuum family, and none fixes the free constant (`eta_onto`, `potential_unique`).

5. **The Lorentz group in Finster.** Finster's own L is only U(2)-invariant. L(adj x, y) is SL(2, ℂ)-covariant by a stated choice. His arrow functional C vanishes at f = 2n, so at n = 1 the orientation cannot come from his Lagrangian and must come from P4.

6. **Where the complex numbers enter.**
   - Barandes: complex numbers are needed only from N ≥ 3, and real dilations exist.
   - Obelisk: J (with J² = −1) is forced at N = 2 as an element of the algebra, not as a scalar field.
   - Schreiber: level 1 already gives D₈; level 2 needs the Pauli group D₄ ∘ ℤ/4.

   The boundary: the Gaussian tower ℚ(i) stops where ℚ(ω) begins (the 3-state table). That is also where Freed's 3-primary ℤ/3 inside ℤ/24 sits, so the n = 3 rung needs ℚ(ω).

7. **Woit's PT± orbits against Obelisk's strata.** Woit's orbits are on single ports; Obelisk's strata are on pairs of ports. They match only through the port count. The hemisphere split of an interior pair is the orientation sign, not interior against exterior.

8. **"Cone" means two different things.** The cone–cocone diagrams of Fields, Friston and Levin are categorical, and the sequential-measurement TQFT functor is nearly trivial. They join Obelisk by name only.

9. **Links that are not supported.**
   - Hopf invariant 2 = d² is unsupported: the 2 is H([ι, ι]) / H(h).
   - Cordova–Freed–Teleman rationality forcing n ∈ {3, 4, 6} is unsupported: their theorem controls a gerbe class, not the finiteness of the mirror group.
   - Finster's two τ's (the flip τ = 4 and the radius τ = d) must not be identified.
   - Wolfram's 45° = 1/√2 = 1/d is the same identity as Finster's sin α = 1/τ at τ = d. It composes with W1, but an angle is a metric reading, so it belongs in Readings.