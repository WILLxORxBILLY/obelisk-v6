## 1. Compositions

### C1. The Ising point is where the interior flow's shadow collapses

**Thinkers:** Barandes (throughlines 2 and 4), Hoffman (1), Fields (3), Friston (2), Maudlin (2 and 4), Steinberg (4), Wolfram (1), Finster (1), Freed (2 and 4), Schreiber (4).

**Shared object:** the real rotation ρ(θ) with cos θ = 1/d. Here θ is the Temperley–Lieb angle between the two non-crossing pairings. Its Born shadow is |ρ(θ)|² = sym2(cos 2θ) = sym2(κ), with κ = 2/d² − 1.

**How the pieces fit:**
- `Bridges.FlowShadow.rot_shadow` and `rot_divides_iff` already prove two facts. The shadow of the interior flow p I + q J is sym2(p² − q²). The flow is divisible up to the eighth turn, collapses there to rank 1, and becomes indivisible past it.
- Barandes 4.1 shows the recoupling F_d has shadow sym2(κ).
- So the family d = 2cos(π/n) is a sequence of points θ_n along one interior flow:
  - n = 3 gives θ = 0, the identity.
  - n = 4 gives θ = π/4, the collapse.
  - n ≥ 5 lies past the collapse, with θ_n rising toward π/3 and κ toward −1/2.
- Each thinker's distinguished point is this one collapse:
  - Hoffman: the "fusion" rank drop.
  - Fields: Tsirelson saturation at 45°.
  - Friston: perpendicular frames, noise ½.
  - Maudlin: equal credence of the two channels.
  - Steinberg: weak value 1/d² = ½.
  - Wolfram: maximal non-resolution, ‖[X,Z]‖ = 2 sin 2θ = 2.
  - Barandes: the maximum of the CHSH budget 2√(2 − κ²).
- One step further: |κ_n| grows for n ≥ 5, so no two levels past n = 4 join by a stochastic table (`fails_across`, `sym2_divides_iff`).

### C2. Helmholtz split, Cartan split and the cone are one decomposition

**Thinkers:** Friston (4), Deacon (4), Finster (4), Barandes (1 and 2), Mannheim (1 and 2), Woit (1 and 2).

**Shared object:** a traceless real generator A = S + K. Here S = aZ + bX is symmetric (gradient and dissipation, the exterior words) and K = cJ with J = XZ is antisymmetric (solenoidal circulation, the interior word). Then A² = (a² + b² − c²) I = (‖S‖² − ‖K‖²) I.

**How the pieces fit:**
- The cone class of A is the sign of gradient minus circulation:
  - exterior: gradient dominates;
  - interior: circulation dominates;
  - boundary: the two balance.
- Friston's sparse-coupling Helmholtz form (Γ symmetric, Q skew) and Finster–Gresnigt's Cartan split sl(2,ℝ) = k ⊕ p (k = ⟨XZ⟩, p = ⟨X, Z⟩) are the same split.
- Deacon's swap split is the same split again: the odd part only circulates (`relEnt_const`) and the even part decides convergence.
- Barandes's dichotomy is the dynamical consequence: interior flows are indivisible in every basis, exterior flows are divisible in the basis of the ports. Friston's 2D Langevin check (the marginal is divisible iff q = 0) is the continuum instance.
- Mannheim's exceptional point is the boundary, where N² = 0 and e^{tN} = I + tN.
- Woit's Wick rotation multiplies the generator by i. That sends s to −s, so it exchanges the interior and exterior classes and fixes the boundary.

### C3. The Markov blanket, the screen and the area law are one cut

**Thinkers:** Friston (1), Fields (1 and 2), Chaitin (2 and 3), Deacon (1), Levin (3), Lahav (1), Hoffman (3).

**Shared object:** a cut A | B of cells together with two readings of it.
- The quantum reading is the crossing-word count c(L) = dim L − dim L_A − dim L_B (`AreaLaw`).
- The classical reading is the plaquettes, the mixed second differences of the surprisal −log p (`Obelisk.Plaquette`).

**How the pieces fit:**
- Friston: conditional independence across a blanket is exactly vanishing plaquettes (`flat_iff_endpoint_sum`).
- Fields: a screen of N commuting ±1 questions is a Lagrangian with a basis.
- Chaitin: the "organization" of a CSS Lagrangian is the connectivity function of a binary matroid, and equals S_A.
- Deacon: the closure obstruction Ω of an order-m description is priced by the seam cells of span greater than m (`SeamCells`, `MarkovCut`).
- Fields–Levin: H_U = 0 on a symmetric screen.
- Lahav: the frame change is trivial exactly on the boundary.
- Both of the last two are about the fixed set of the swap Φ (`SwapFields.swap_fixed_iff`). An agent, in Friston–Fields Definition 1, is a nonzero Φ-odd part.
- The common object: the blanket is the fixed locus of the exchange of the two sides, and what crosses it is counted by crossing words.

### C4. An observer is a reading, and the only source of indivisible memory is signs

**Thinkers:** Wolfram (2), Levin (1), Steinberg (2), Barandes (2 and 3), Deacon (1 and 2), Friston (4), Hoffman (2 and 3), Chaitin (4), Bach (2 and 3), Lahav (2).

**Shared object:** a pair (reading R with lift J, step Φ), its obstruction Ω = PΦ(1 − P) (`Closure`), and the Born shadow S(V) = |V|².

**How the pieces fit:**
- Wolfram's observer is a block partition.
- Hoel–Levin's macro-scale is a lumping.
- Deacon's substrate transfer is lumpability by the orbits of a symmetry group G.
- Hoffman's veridical interface is a lumpable reading.
- Lahav's privacy depth is the Krylov order min{r : R Lʳ v ≠ 0}, which Track T already computes.
- Steinberg's Shadow Lemma supplies the missing link. If V is row-monomial, then S(VW) = S(V) S(W), so every process built from a monoid acting by monomial matrices is divisible.
- Consequences:
  - Indivisibility needs a signed sum of monoid elements, which is the content of closed route 16 ("memory lives in the signs").
  - Friston's circulating part on ℤ/4 is the part that is not lumpable.
  - Levin's memory curve can only rise (m(2) > m(1)) in a process that is not divisible.
  - Hoffman's decorated permutation, Gabora–Bach's RAF closure and Chaitin's Kraft counts are all unsigned, so they cannot see this memory.

### C5. A frame is a Lagrangian, and contextuality is the sign cocycle

**Thinkers:** Fields (1 and 3), Levin (2), Lahav (1), Maudlin (2 and 3), Wolfram (1 and 3), Steinberg (3), Barandes (3), Freed (3), Schreiber (1).

**Shared object:** the commutator sign ω ∈ H²(K; ±1) on the signed words, with its partners one and two degrees up: c₃ ∈ H³(Q₈; ℚ/ℤ) and π = ω ⌣ σ ∈ H⁴.

**How the pieces fit:**
- A classical frame (a QRF, a maximal co-deployable family) is a subspace on which ω restricts trivially. A maximal one is a Lagrangian.
- Contextuality is ω being nontrivial on a cover: there is no global section (`MagicSquare`, `GHZ`).
- Lahav's frame groupoid is the projective Klein groupoid, and its only form-invariant law is the round one (`invariant_form_scalar`).
- Maudlin's non-locality is the sign carried by shared ports.
- Wolfram's "resolution up to −1" is ω itself.
- Steinberg's Theorem 2.34: graded-set data cannot tell ℤ/2³, D₈ and Q₈ apart.
- Barandes's symmetry criterion sees only H¹-type data.
- At the next level, the Q₈ class that no abelian subgroup sees is contextuality one degree up: no abelian observer sees the anomaly.
- Schreiber's S³/Q₈ = SO(3)/D₂ turns the frames into triples of orthogonal lines and the sectors into monodromy around A.

### C6. The 2π splits into an antilinear half and a positive-generator half

**Thinkers:** Mannheim (2), Woit (2), Finster (3), Friston (3), Fields (1c), Chaitin (1d), Freed (2), Barandes (1).

**Shared object:** the cell state ρ = ½(I + rZ) with log-odds ℓ = log((1+r)/(1−r)), its modular flow (a boost), and the antilinear map J = F∘c (exchange composed with conjugation).

**How the pieces fit:**
- Mannheim's three iπ boosts and Woit's Θ supply J and the iπ normalization at every Schmidt odds p, so this half fixes nothing.
- Woit's half-plane holomorphy, the strip of width π, and Borchers's theorem supply the other half from a positive generator. That positive generator is the "missing positive generator" named in `FiniteWedge` and `NullEnergy`.
- Finster–Much supply the thermal spectrum of the free 2D Majorana field by a Fourier computation, as a citable replacement for Bisognano–Wichmann.
- ℓ has several readings that all agree:
  - Friston: a heat in units of kT;
  - Chaitin: a code-length gap;
  - Fields: tanh(βα) radii of a Gibbs screen;
  - Freed: the Kramers–Wannier-dual Boltzmann factor, with fixed point tan(π/8).

### C7. The exterior is the reset layer, the interior is the group layer

**Thinkers:** Steinberg (1 and 2), Maudlin (1), Levin (4), Chaitin (4), Bach (1), Deacon (4), Barandes (2).

**Shared object:** the two-setpoint cell as the transformation monoid T₂ = U₂ ⋊ ℤ/2, acting on an order.

**How the pieces fit:**
- Krohn–Rhodes splits any finite dynamics into reset layers (aperiodic, order-only, divisible shadows) and group layers (signs).
- That is Barandes's exterior/interior split again, now on the side of finite automata.
- Order-only dynamics all live on the reset side:
  - Maudlin's directed lines, where the swap reverses order and the boundary is a maximal antichain;
  - Levin's sorting, where the inversion count is a potential;
  - Chaitin's record walks, where time counts records;
  - Steinberg's 17-element face monoid of the meridian, with A as its identity.
- Bach's ReCoN outcomes are Kleene's three values, which is the {is, is not, neither} subsystem.

### C8. The hexagonal level n = 6 (a short note)

Barandes's first non-orthostochastic table is the uniform 3-state table, and its lift needs ℚ(ω). TY(ℤ/3), which is the n = 6 level with d² = 3 and κ = −1/3, has the ℤ/3 Fourier matrix over ℚ(ω) as its F-matrix. Freed's counting argument shows TY(ℤ/3) cannot live in a trivially gapped phase. The three-state memory threshold r ≤ 1/√3 in `MemoryCost` (the Karpelevich bound) equals 1/d₆, but that equality holds only because sin(π/6) = ½. Treat it as a coincidence to test, not a join. The structural content is that n = 6 is the rational level past the collapse, and it is where ℚ(i) stops being enough.

## 2. Candidate breakthrough paths

### P1. The pairing levels as points of one interior flow (joins 1 and 4, and the law of time)

**Chain:**
1. Loop count on the two non-crossing pairings of four points gives the normalized overlap² = 1/d². This is join 1 in its algebraic form, and it is also Freed 4(i) and Schreiber 4 at N = 2.
2. The response kernel is the shadow of the recoupling: sym2(κ) with κ = 2/d² − 1.
3. By `rot_shadow`, the level-n kernel is the interior flow's shadow at θ_n.
4. Collapse holds iff d² = 2. From n = 4 nothing joins to any later level, and the levels n ≥ 5 form a chain in which no level joins to a later one.
5. Selection theorem: n ∈ {3, 4} ⟺ κ_n ∈ ℚ and κ_n ≥ 0. This uses `twoChanC_rational_iff` plus the fact that κ decreases in n (`twoChanC_lt`). It says the selected levels are exactly the rational levels on the divisible side of the eighth-turn collapse.
6. Add as equivalent views: the CHSH budget 2√(2 − κ²) is maximal exactly at the collapse, and Finster's Dirac ring closes iff n ∈ {3, 4}.

**First Lean step:** a new core module, `Bridges.PairingShadow`, over ℚ with D := d² as a parameter. It needs:
- `loops : NCPairing 4 → NCPairing 4 → ℕ`, with `loops p p = 2` and `loops p₁ p₂ = 1` (by `decide`);
- `overlapSq_eq : d^(2·loops p₁ p₂) / (d^(2·loops p₁ p₁) · d^(2·loops p₂ p₂))... = 1/D`;
- `response_is_shadow : sym2 (2/D − 1) = !![1/D, 1 − 1/D; 1 − 1/D, 1/D]`;
- `collapse_iff : (sym2 (2/D − 1)).det = 0 ↔ D = 2`;
- `level_divides_iff`, from `sym2_divides_iff`.

**Starts from:** `Readings.Dynamics.Divisible`, `Bridges.FlowShadow`, `Bridges.ReadingDivides`, `Analysis.Substrate.PairingClifford`, `PairingMirrors`, `Forms.ResponseSufficiency`, `Bridges.Games.CHSH`.

**Unifies:** Barandes, Hoffman, Fields, Friston, Maudlin, Steinberg, Wolfram, Finster, Freed, Schreiber.

**What it explains if it lands:** why n = 3 and n = 4 are selected. Six earlier criteria turn out to be one fact about where a fusion level sits on the interior flow. The Ising line is the single point where the response becomes a projection. A law of time whose steps are pairing recouplings is classical (divisible) up to n = 4 and indivisible past it.

### P2. The Helmholtz–Cartan law of time (open choice: heat, wave or unitary)

**Chain:**
1. `helmholtz_sq`: (S + K)² = (‖S‖² − ‖K‖²) I. The classes are:
   - exterior ⟺ gradient dominates, a hyperbolic flow that relaxes toward one port, which is heat-like;
   - interior ⟺ circulation dominates, an elliptic flow, which is unitary;
   - boundary ⟺ balance, a nilpotent flow that is linear in t and moves every direction toward the one port, which is transport along a null port, a wave-like reading.
2. `wick_swaps_class`: s(iA) = −s(A) over ℚ(i).
3. `no_real_wick`: no real 3×3 matrix M has Mᵀ η M = −η for the (2,1) form η, because det(M)² = −1 would follow. So Wick rotation, like the setpoint swap, is invertible only after complexification. That is the same pattern `SwapShadow` proves for the swap at the level of tables: invertible above, a relation below.
4. Analysis: the Ornstein–Uhlenbeck marginal with H = I and drift −γI + qJ is divisible iff q = 0.
5. Prove Deacon's D1 for general payoffs: d/dt D(p‖x) = (x − p)ᵀ S (x − p).

**First Lean step:** `helmholtz_sq` and `no_real_wick` in `Forms.Traceless` (or a new `Forms.Helmholtz`), over ℚ.

**Test to run before stating it as a theorem:** whether the setpoint swap, acting on the form attached to a meridian point, is exactly s ↦ −s. If it is, the swap of fields is Wick rotation.

**Starts from:** `Forms.Traceless`, `Bridges.FlowShadow`, `Bridges.ReadingShadow`, `Obelisk.SwapFields`, `Bridges.SwapShadow`, `Analysis.Games.Replicator`.

**Unifies:** Friston, Deacon, Finster, Barandes, Mannheim, Woit.

**What it explains if it lands:** the open choice "law of time" becomes the class of a generator, with no new primitive. The interior is topological and unitary, the exterior dissipative and emergent, and the boundary is the exceptional point. Woit's Euclidean and Minkowski readings are the two classes exchanged by multiplying the generator by i.

### P3. The blanket is the cut, on CSS Lagrangians (join 3)

**Chain:**
1. `crossing_css`: for L_W = {(w|u) : w ∈ W, u ∈ W^⊥}, crossing words = 2(r(A) + r(B) − r(E)), where r is the rank of the binary matroid M[W].
2. The uniform law on W has Shannon I(x_A; x_B) = S_A exactly. This is Chaitin 2c with no algorithmic constants.
3. For a three-way split A | M | B, I(x_A; x_B | x_M) = r(AM) + r(MB) − r(M) − r(E). So a blanket is a zero of a matroid connectivity function, and on a chain this sum equals the seam cells of span greater than m (`MarkovCut`).
4. Organisms are the connected components of M[W].
5. The crossing count is invariant under S_A ⊕ S_B (Fields 2a). This is the statement that boundary information does not depend on bulk dynamics.
6. A perfect Lagrangian exists on 6 cells (hexacode) and on none of the 2295 Lagrangians on 4 cells. Record the 4-cell case as a closed route.
7. Agents are Φ-odd fields (`odd_separates`, the converse of `odd_vanishes_on_boundary`).

**First Lean step:** `crossing_css` in core over `ZMod 2`, next to `AreaLaw`, checked by `decide` for n ≤ 4, then proved generally with Mathlib linear algebra.

**Starts from:** `Bridges.Information.AreaLaw`, `VacuumWords`, `Bridges.ManyCells`, `Obelisk.Plaquette`, `Readings.Information.SeamCells`, `Analysis.Information.MarkovCut`, `Obelisk.SwapFields`.

**Unifies:** Friston, Fields, Chaitin, Deacon, Levin, Lahav, Hoffman.

**What it explains if it lands:** why "one bit per crossing cell" is at once a Markov-blanket statement, an organization statement and a code statement. It also gives join 3 a selection rule: the information-side vacuum is the swap-symmetric Lagrangian whose blankets are the cell cuts.

### P4. Signs are the only source of indivisible memory

**Chain:**
1. `shadow_monomial_mul`: for V row-monomial over ℚ(i), S(VW) = S(V) S(W). Corollary: every Pauli-word and face-monoid process is divisible, and the Kramers–Wannier D is not monomial (because D·D = 2^N(1 + η)T has cross terms).
2. Wolfram's equivalencer law: S_π = H + D(P‖glue_π P). Equality for every block-flat start holds iff T permutes the blocks. The cost of seeing no arrow is the extra blocks in the `Consolidation` refinement.
3. Backflow certificate: if the process is divisible, m(t) cannot increase. Predicted engine values for the Kramers–Wannier defect: m(1) = 0 and m(2) = N − 1 bits, at N = 3, 4. Null controls: the mirror (non-increasing m) and η (m constant).
4. Friston's ℤ/4 Helmholtz split: the symmetric part is lumpable, the circulating part is not.
5. Barandes `no_finite_ctmc`, in Analysis.

**First Lean step:** `shadow_monomial_mul` in core over GQ, with the Pauli corollary.

**Starts from:** `Readings.Dynamics.Closure`, `Lumpable`, `Observed`, `Consolidation`, `MemoryCost`, `Bridges.DefectShadow`, `DefectShadowAll`, `FusionShadow`, `engine/dynamics`.

**Unifies:** Barandes, Steinberg, Wolfram, Levin, Friston, Deacon, Hoffman, Chaitin, Bach.

**What it explains if it lands:** closed route 16 becomes a theorem rather than a list of witnesses. An observer's arrow and memory become exact quantities (a relative entropy and a block count). The Krohn–Rhodes split between reset layers and group layers becomes the exterior/interior split.

### P5. The 2π from a positive null generator (join 5)

**Chain:**
1. Core, over ℚ(i): B(iπ) = diag(i, −i) = iZ acts on ports as z ↦ −z, which is the harmonic response of {0, ∞}. B(2πi) = −I, the second lift of `ModularCover`.
2. Analysis: J = swap∘K satisfies J ψ_p = ψ_p and J Δ J = Δ⁻¹ for every p, so the antilinear half leaves p free.
3. `flip_relative_entropy`: D(XρX‖ρ) = r ℓ, which equals 2π tanh π at the Bisognano–Wichmann cell.
4. Declare as cited hypotheses (`def … : Prop`, never axioms):
   - `BorchersHalfLine`: Commun. Math. Phys. 143 (1992) 315;
   - `RindlerOneParticleThermal`: Finster–Much, Theorem 3.3, with the 4π versus 2π normalization recorded;
   - `CPTExtension`: Mannheim, arXiv:1512.03736.
5. Conditional target: if a null translation generator P ≥ 0 (`NullEnergy`) has a half-line semigroup that maps the cell algebra into itself, then ℓ = 2π, equivalently r = tanh π.

**First Lean step:** `boost_ipi_harmonic` and `boost_2pii_central` in `Bridges.ModularCover`.

**Starts from:** `Analysis.Information.FiniteWedge`, `BoostTemperature`, `FormTemperature`, `HilbertDisk`, `Bridges.NullEnergy`, `DualityOrientation`, `ModularCover`, `Forms.HarmonicResponse`.

**Unifies:** Mannheim, Woit, Finster, Friston, Fields, Chaitin, Freed, Barandes.

**What it explains if it lands:** the 2π stops being a convention. It is forced by positivity of the exterior's null generator. Join 5 (⟨XZ⟩, the light cone and the missing positive generator) becomes a single cited step plus a finite core.

### P6. Observer-relative measurement as a cocycle, up to Q₈ (the observer side of join 2)

**Chain:**
1. Fields's faithful-readout theorem over F₂, restated over ℚ.
2. Contextual rank equals the rank of the symplectic form on X × Y.
3. `contextual_iff_sign`: a cover of Lagrangians has no global section iff ω is not a coboundary on it. Check it by `decide` on the 3-cell GHZ cover and the magic square.
4. Lahav's relativity principle on the projective Klein groupoid.
5. Its counterpart one degree up: c₃ is 4γ with γ a generator of H⁴(Q₈; ℤ) = ℤ/8, the k-invariant of S³/Q₈. Its blindness to abelian subgroups means no abelian frame detects it.

**First Lean step:** `contextual_iff_sign` for the GHZ cover in `Bridges.Games`.

**Starts from:** `Bridges.SignedWords`, `Bridges.ManyCells`, `Games.MagicSquare`, `Games.GHZ`, `Bridges.QuaternionClass`, `Forms.HarmonicQuadruple`.

**Unifies:** Fields, Levin, Lahav, Maudlin, Wolfram, Steinberg, Barandes, Freed, Schreiber.

**What it explains if it lands:** an observer's frame is a choice of Lagrangian, and what observers can disagree about is a cohomology class. This puts the information side and the sandwich side in one object at degrees 2, 3 and 4.

## 3. Where the throughlines conflict, and the exact boundary each one draws

1. **Two CHSH ceilings.**
   - Barandes and Friston: 2√(2 − κ²). Both parties are bound to anticommutator 2κ, and the state is optimal.
   - Maudlin and Fields: 2√(1 + √(1 − c²)) = 2(cos θ + sin θ). Only Alice is bound, Bob is free, and the state is the Bell state.
   - Both are correct. They agree at c = 0 (2√2) and at c = ±1 (2) and differ in between: at c = ½ they give 2.646 versus 2.732, and at c = −⅓ they give 2.749 versus 2.788.
   - Boundary: whose settings are tied to a pairing. Record both.

2. **Free-energy alignment versus duality.**
   - Friston: minimizing free energy drives toward κ = 1, the n = 3 point where the two signs coincide.
   - Obelisk: the duality forces κ = 0.
   - Boundary: free-energy minimization alone selects n = 3. Selecting n = 4 needs the two reciprocal dualities as input. The conical boundary sits at the point of maximal alignment noise.

3. **Divisible, CTMC-embeddable and fusion are three different properties of sym2(κ).**
   - It is divisible from κ₁ to κ₂ iff |κ₂| ≤ |κ₁|.
   - It is the time-one map of a classical Markov semigroup iff κ > 0.
   - It has rank 1 iff κ = 0.
   - Iterates of one table are always divisible.
   - Hoffman's "heat-like for d² < 2" is the second property, not Barandes's.

4. **Hamiltonian convention versus flow convention.**
   - Mannheim's "real spectrum" is about H. Obelisk's class is about the flow generator A = −iH. So s(H) = −s(A).
   - Boundary: attach the cone class to the flow generator. Then PT-unbroken = interior = unitary in both. Only the boundary (the exceptional point) is the same in both conventions.

5. **Entropic arrow versus orientation.**
   - Wolfram's and Friston's arrows depend on the reading: they vanish for block-permuting readings and for circulation-free flows.
   - The orientation ±J₋ does not depend on the reading. It is fixed by positive energy.
   - Finster's time-direction functional C vanishes at f = 2n, so at n = 1 the Lagrangian supplies no orientation.
   - Boundary: an entropic arrow needs a non-invariant reading; an orientation needs P ≥ 0. Hoffman's "positive half of the characters" is the second, not the first.

6. **Fisher geometry versus Hilbert geometry.**
   - Fisher length is arcsin m = gd(artanh m). It reaches the boundary at π/2.
   - Hilbert length 2·artanh m diverges at the boundary.
   - Boundary: a Laplace or Gaussian treatment of a blanket loses the horizon, and rapidity is the natural-parameter length.

7. **Unsigned ontologies versus signs.**
   - Hoffman's M_n, Gabora–Bach's RAF closure, Deacon's constraint counts and Chaitin's Kraft weights cannot represent ω, the Q₈ class, cycle orientation or indivisible memory (Steinberg T3, Hoffman's blindness result, the Shadow Lemma).
   - Boundary: everything these frameworks capture lives in the reset layer.

8. **Conway–Kochen and separability (Fields–Levin).**
   - Their premise grants agency to unentangled systems, while the Conway–Kochen argument uses an entangled pair.
   - Boundary: the state-independent magic-square argument supplies free response without entanglement, which removes the conflict.

9. **Privacy: apparent or absolute.**
   - Lahav's "only apparent" holds for Cone3D, where privacy depth is finite and equals the distance from the seal.
   - It fails for FlatMeridian, where n² dimensions are permanently blind.
   - Boundary: privacy belongs to the pair (sensor, dynamics), not to the state. The general-n claim waits on (S2) for n ≥ 5.

10. **Whether ℚ(i) is enough.**
    - Barandes: complex numbers are forced at N ≥ 3.
    - On Obelisk's side, ℚ(i) lifts every 2-state shadow, but the uniform 3-state table needs ℚ(ω).
    - Boundary: the Gaussian tower is complete for two states and stops at n = 6 (C8).

11. **Exact symmetry versus O(1) symmetry.**
    - Chaitin's information symmetry holds only up to O(1) and only after conditioning on s*.
    - Obelisk's area law S_A = S_B is exact.
    - The algorithmic area law (P3, step 2) holds with error 2k + c and probability at least 1 − 3·2⁻ᵏ.
    - Wolfram's computational-irreducibility half of the second law is not captured by any of these readings.