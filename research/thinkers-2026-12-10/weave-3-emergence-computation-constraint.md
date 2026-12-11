# Wave 3 weave: emergence, computation and constraint

Read from the computation lens, the seventeen throughlines come down to one claim with three parts:

- **Absence.** What a reduced description leaves out is a definite obstruction. It has a depth, a price and a memory cost, and all three are readouts of one Krylov filtration.
- **Order and signs.** The order-only layers of any dynamics are monoid layers, and their shadows always divide. Memory, orientation and anomaly live only in the sign layers, and every non-negative shadow forgets those layers.
- **The one free number.** Confluence of the two dualities leaves exactly one number, c. Fusion fixes it as c = 2/d² − 1. The computational constraints (fair coins, finite memory, a finite mirror group) select n = 3 and n = 4.

Obelisk is the common object because it already holds each part as theorems: Closure, Consolidation, Track T, MemoryCost, FlowShadow, DefectShadow and PairingClifford.

How the main claims were checked:
- Repo anchors: I located every module and theorem name used below in the repo.
- Kraft selection: checked numerically for n ≤ 26.
- Diamond-lemma overlaps and the Helmholtz–Cartan identity: re-derived by hand.
- Grep of the repo: no Krohn–Rhodes, Kraft, Temperley–Lieb, confluence, matroid, effective-information or weak-value material exists yet.
- Closed routes: `tools.obelisk closed` returns 0 of 47 closed routes for confluence/rewriting and for Temperley/Gram.

---

## 1. Compositions

### C1. One obstruction, three numbers

**Thinkers:**
- Deacon 1–2: the absential is the closure obstruction, and substrate-transfer is orbit lumpability.
- Levin/Hoel 1: effective information, and the memory curve as an indivisibility certificate.
- Wolfram 2: the observer as equivalencer, with the arrow as a relative entropy to the flattened law.
- Hoffman 3: the veridical interface is lumpability, and the trace chain is a Schur complement.
- Friston 1 and 4: the blanket is a pattern of vanishing plaquettes, and circulation obstructs lumpability.
- Lahav 2: privacy depth over a lossy sensor.
- Chaitin 2 and 4: organization as non-additivity across a cut, and record walks that need hidden state.
- Bach 2: a self-model is a closed reading.
- Barandes 2: indivisible versus Markov.

**The shared object.** A reading R with lift J (RJ = 1), the projection P = JR, and a step Φ.
- **The obstruction:** Ω = PΦ(1−P), from `Closure.closes_iff_obstruction`.
- **The filtration:** K_r = ∩_{k≤r} ker(RΦ^k), with blind space K_∞.

Two existing results are one object seen from two sides:
- `Consolidation.closed_refines_orbit` says the coarsest closed refinement of q is the reading of the whole future, x ↦ (qx, qTx, …).
- Track T's observability map is the stack (R, RL, RL², …).

Both are the Krylov orbit of the reading.

**Three numbers come off this one filtration:**

| Number | Definition | Who asks for it | Obelisk anchor |
|---|---|---|---|
| depth | least r with RΦ^r v ≠ 0 | Lahav (privacy depth); Levin (a cognitive light cone as reach of a reading); Bach (the level count of the tower) | Track T: a plaquette at order-distance d is seen at order d+1 (`extPlaq_propagates`); odd states at order 1, even states at order 2 |
| price | relative entropy of the law against its closed reduction | Deacon, Wolfram (S_π = H + D(P‖glue_π P)), Friston (cost of a leaky blanket), Chaitin (organization) | `SeamCells.cut_identity` (D(p‖q_m) = cells of span > m), `MarkovCut`, `condEnt_coarse_sub` |
| memory | rank or state count of the coarsest closed refinement | Barandes (exchange rate between nomology and ontology), Wolfram (a bounded observer), Deacon (one bit per loop) | `MemoryRank`, `MemoryCost.three_states_iff`, `Switching.memory_bound`, `Consolidation` (9 and 13 states) |

**What the composition adds:**

- **A cognitive light cone with an exact meaning.** On `Cone3D(n)` the reach of the boundary reading advances one order-step per application of the generator: a plaquette at order-distance d is seen at order d+1. So the set of states a reading can distinguish within r steps is a cone with unit-speed front, issuing from the boundary seal. On `FlatMeridian` the cone never opens: n² dimensions stay blind. Levin's verbal cone (base, height, depth) is this cone in (order-distance, Krylov order).

- **Emergence and the arrow partition the readings.**
  - Hoel-type gain needs a lumpable reading with unequal blocks. It is bounded by capacity (Levin Theorem 1).
  - Wolfram's coarse arrow needs a non-lumpable reading. It vanishes exactly when the step permutes the blocks (Wolfram 2, (iv)).
  - So one lumpability test sorts every reading into three kinds: emergent, arrowed, or neither.

- **Nested blankets and recursive selves are lumping towers.** This covers Friston (d), Deacon B1 (orbit partitions of a commuting symmetry are lumpable) and Bach's tower (nested closed consolidations). In each case the number of levels is the depth of nesting of agent inside environment (`Dynamics.Agents`, `Observed`). It is not an iteration of one operator.

### C2. The law of time is the causal class of the generator

**Thinkers:**
- Friston 4: Helmholtz split into gradient Γ (symmetric) and solenoidal Q (skew).
- Finster 4: Cartan split sl(2,ℝ) = k ⊕ p, with the interior word XZ compact and the exterior words X, Z as boosts.
- Mannheim 1: PT phases unbroken / exceptional / broken.
- Barandes 1–2: unitary versus antiunitary, indivisible versus divisible.
- Deacon 4: the even part decides convergence and the odd part only circulates.
- Hoffman 1: the three κ regimes.
- Levin 4: sorting as an order-only gradient flow.
- Lahav 3: graded coupling.

**The shared object.** Take a traceless real generator A = aX + bZ + jJ, with J = XZ. Then:
- Friston's gradient part is Γ = (A + Aᵀ)/2 = aX + bZ.
- Friston's circulation is Q = (A − Aᵀ)/2 = jJ.
- A² = (a² + b² − j²)·1, so the Helmholtz decomposition is the Cartan decomposition.
- The square is the Killing form x² + z² − j² of signature (2,1). Barandes noted this signature, and it is `ComplexChange`'s s = a² + bc in other coordinates.

**The three classes of generator:**

| Generator class | Ports | Shadow (repo) | Thinker reading |
|---|---|---|---|
| spacelike (gradient dominates) | two real | divisible in port basis (`ext_divides`) | heat, relaxation, Markov blanket at steady state, sorting |
| null (\|Γ\| = \|Q\|) | one | divisible, but A² = 0 so exp(tA) = 1 + tA (`bnd_divides`) | Mannheim's exceptional point and Jordan block, transport and shift along a null line, light-front data |
| timelike (circulation dominates) | conjugate pair | indivisible in every non-port basis (`interior_indivisible`) | unitary evolution, solenoidal memory, Barandes' i |

**What the composition adds:**

- **The open choice "heat, wave or unitary" is three causal classes of one generator.** Each class is native to one region of the cone. This matches the premise exactly: the interior is topological (circulation only, no Markov dynamics of its own), the exterior carries emergent relaxation, and the boundary carries null transport.

- **The Temperley–Lieb family is a sweep of the interior clock.** The recoupling shadow satisfies |F|² = sym2(κ) = |R(θ)|², with cos θ = 1/d. So the family runs θ from 0 (n = 3) through π/4 (n = 4) to π/3 (n → ∞).

- **Hoffman's three regimes are positions on that clock:**
  - κ > 0 (n = 3): embeddable in a continuous-time chain.
  - κ = 0 (n = 4): one-step collapse to the fusion line.
  - κ < 0 (n ≥ 5): alternating.

### C3. Confluence leaves one number, fusion fixes it, and fair coins select n = 3, 4

**Thinkers:**
- Wolfram 1: the diamond lemma.
- Freed 4: snake identities give the Gram matrix.
- Schreiber 4: Gram positivity phases.
- Steinberg 4: the weak value on the Temperley–Lieb sector equals 1/d² = (1+κ)/2.
- Bach 1: the ReCoN's two scripts are the two pairings.
- Hoffman 1–2: the fusion point, and a stochastic row as a cross-ratio.
- Friston 2: noise = 1 − 1/d².
- Barandes 4, Maudlin 2, Fields 3: the CHSH budget.
- Maudlin 4: the credence of the vacuum channel.
- Finster 1: the Dirac ring closes at n ∈ {3, 4}.
- Chaitin 1: Kraft weights.

**The shared object.** The two-dimensional pairing space Hom(1, X^{⊗4}), with Gram matrix [[d², d], [d, d²]].

**The chain:**
1. *Confluence leaves one number.* Two involutions rewriting under zx → λxz + a are confluent iff λ² = 1 and a(λ+1) = 0. I re-derived the overlaps zxx and zzx by hand. So the only non-commuting confluent law is XZ + ZX = 2c with c free. This is Wolfram's "resolution of the branch pair" given an algebra.
2. *Fusion fixes it.* Freed's snake identities give cos θ = 1/d. Hence c = cos 2θ = 2/d² − 1.
3. *All the other readings are this one angle:*
   - Steinberg's weak value: (1+c)/2 = 1/d².
   - Maudlin's credence of the vacuum channel: 1/d².
   - Friston's noise: 1 − 1/d².
   - Hoffman's kernel: x = y = 1 − 1/d².
   - Bach's ReCoN: the overlap of "A then B" with "B inside A".

**New: the computational selection.** Under the stated choice n = k + 2 (SU(2)_k), the anyon sector law p_a = d_a²/D² is dyadic, that is, a complete prefix code with integer bit lengths, **exactly at n = 3 and n = 4**:
- n = 3 (semion): lengths 1, 1.
- n = 4 (Ising): σ → `0`, 1 → `10`, ψ → `11`.

Checked numerically for n ≤ 26. The proof route is short:
- Dyadic weights need D² = n / (2 sin²(π/n)) to be a power of 2.
- That needs sin²(π/n) rational, so n ∈ {3, 4, 6} by Niven's theorem.
- n = 6 has D² = 12, which is not a power of 2.

**The computation-lens views of the selection now line up:**

| Constraint on the observer or process | Levels it allows |
|---|---|
| rational c (`twoChanC_rational_iff`) | 3, 4, 6 |
| finite mirror group (`pairingMirrors_closure_infinite`) | 3, 4 |
| sector law generated by finitely many fair coins (Chaitin and Kraft, new) | 3, 4 |
| first Gram degenerations (Schreiber) | 3 at N = 2, 4 at N = 3 |
| Dirac ring closes (Finster) | 3, 4 |
| extremes of the response kernel (Hoffman, Friston, Tsirelson) | 3 = identity and least noise; 4 = fusion point and maximal CHSH |

### C4. Every non-negative shadow forgets the same thing: the sign class

**Thinkers:**
- Steinberg 1–3: the Shadow Lemma, Krohn–Rhodes, Zhang twists.
- Hoffman 2: decorated permutations forget the orientation and the central sign.
- Bach 3: RAF closure is unsigned; coherence is signed.
- Deacon 2: a non-integrable constraint is an H¹ class.
- Barandes 3: Schur–Hadamard data are H¹ and cannot see the H³ class of Q₈.
- Friston 4: circulation carries memory.
- Schreiber 1: the centre sees the class only in spins and associators.
- Wolfram 1 and 3: sign-confluence, and completions as cells.

**The shared object.** The sign class and its ladder:
- **H² rung:** XZ = −ZX, ω(a,b) = a₁b₂ (`SignedWords`).
- **H³ rung:** the Q₈ class, blind to every abelian subgroup (`QuaternionClass`).
- **H⁴ rung:** π = ω ⌣ σ (`TwoCategoryDatum`).

**The shadow functors, each with the same kernel:**
- Born square |·|² (Barandes)
- Boolean support (Izhakian–Rhodes–Steinberg)
- decorated permutation (Hoffman)
- fusion ring / RAF (Bach)
- graded-set category (Zhang, T3)
- lumped Markov kernel (Hoel)

Every one of them kills the sign class.

**Krohn–Rhodes says where that kernel lives:**
- Steinberg's Theorem 1: the two-setpoint cell with field swap is T₂ = U₂ ⋊ ℤ/2. It has one reset (flip-flop) layer and one group layer.
- The meridian face monoid is all reset layers.
- Steinberg's Shadow Lemma: row-monomial actions have multiplicative shadows, so they are always divisible.

**What the composition adds.** Closed route 16 ("a fusion rule alone forces no memory") becomes a theorem schema:
- Order-only (reset, aperiodic) layers never produce indivisibility.
- Indivisibility needs a non-monomial algebra element, such as the cross terms of 1 + η.
- Its memory is carried by group layers with a non-trivial extension class.

Deacon's "absence is efficacious" and Bach's "a self needs closure and coherence" are both this split.

### C5. Order-only dynamics lives on the meridian's mirror arrangement

**Thinkers:** Steinberg 1 (face monoid), Levin 4 (sorting by inversions), Chaitin 4 (record walks), Maudlin 1 (directed lines), Bach 1 (ReCoN, three-valued), Hoffman 2 (cyclic order).

**The shared object.** The left regular band F of sign vectors of the four mirror forms:
- 17 faces: A, 8 rays, 8 chambers.
- A is the identity.
- The chambers are the minimal ideal.

**How the readings land on it:**
- Levin's inversion count is Coxeter length on the eight chambers of B₂ = D₄, i.e. the number of mirrors separating a chamber from the base chamber.
- Levin's "cross purposes" is inv(w) + inv(ww₀) = 4, a constant-sum game.
- Chaitin's record walk is an order-only proposal kernel. It is divisible on its fitness levels exactly when the reading lumps.
- The Tits product ("keep x where it is decided, otherwise take y") is the flip-flop.
- The ReCoN's three outcomes {confirmed, failed, undecided} read as {+, −, 0}. This last match is a labelling to be proved.

**What the composition adds.** Every chamber walk on F is divisible (Steinberg E). That makes it the matched order-only null control the Dynamics lane needs: anything indivisible on the exterior must come from C4's sign layers.

### C6. An observer is a Lagrangian, and doubling squares the loop weight

**Thinkers:**
- Chaitin 2–3: settles n words and leaves n fair coins; capacity is log D; CSS organization is matroid connectivity.
- Fields 1–2: a sign family is a Lagrangian with a basis; a perfect tensor is a saturated area law.
- Woit 3: the vacuum is a pure spinor; a Lagrangian overlap is Jones' relation e₁e₂e₁ = d⁻²e₁.
- Freed 1: Witt class, the fold, the perfect-square test.
- Levin 3: redrawing the cut is choosing a Lagrangian.
- Lahav 1: frames.
- Deacon 3: referential content is the deficit from the area-law maximum.

**The shared object.** A Lagrangian L in (words, ω).

**What it settles and how it reads:**
- Words in L have determined signs. Every other word is a fair coin (`lagrangian_orth`), which is Chaitin's capacity theorem with constant 0.
- Crossing words count the area law.
- For CSS L_W, S_A is the connectivity function of the binary matroid M[W]. Its organisms are the connected components.

**New dictionary entry.** For transverse Lagrangians of a metric group A, |⟨ψ_L | ψ_L'⟩| = 1/√|A|. So the loop weight they realize is d = |L|, an integer.
- The harmonic angle at d² = 2 is therefore not realized by any pair of abelian Lagrangians. This is Freed's perfect-square test from the other side.
- It is realized on the operator space after doubling. The Hilbert–Schmidt overlap of the states is the square of the state overlap, so d_doubled = d², and Ising's d = √2 becomes the toric code's d = 2 (c = −1/2).

### C7. Completions are cells

**Thinkers:** Wolfram 3 (Squier, Guiraud–Malbos), Steinberg 3 (Zhang twists are degree-2), Bach 3 (signed RAF needs a pentagon), Schreiber 1 (monodromy is a Drinfeld centre), Freed 1–4.

**The shared object.** Weights on the critical branchings of the Klein presentation {xx → ε, zz → ε, zx → xz}:
- The 2-cell weights are ω.
- Consistency on triple overlaps is the 4-cocycle condition. π is its nonzero solution.
- The pentagonator is the weight of a 3-cell resolution.

---

## 2. Candidate breakthrough paths

### P1. Rank backflow leads to the obstruction's three numbers and to an exact cognitive light cone

**Chain:**
1. Rank cannot rise along a divisible process.
2. Mutual-information backflow (Levin Theorem 3).
3. Window closure ⇔ far seam cells vanish, with price D(p‖q_m) (the join of Deacon's Theorem A).
4. Privacy depth on Cone3D equals order-distance to the seal (Lahav, from Track T).
5. Memory lower bound from MemoryRank.

**First Lean step (core, over ℚ):**

```
theorem rank_backflow {K₁ K₂ G : Matrix _ _ ℚ} (h : K₂ = K₁ * G) : K₂.rank ≤ K₁.rank
corollary defect_rank_rises :
  rank (shadow 1) = 1 ∧ rank (shadow 2) = 2^(N-1)   -- for N = 3, 4 by decide
```

The corollary re-proves `defect_shadow_indivisible` with a number attached. With MemoryRank, any classical model of the Kramers–Wannier shadow then needs at least 2^{N−1} states. That is the first exact memory cost of a non-invertible defect.

**Starts from:** `Readings.Dynamics.Closure`, `Divisible`, `Lumpable`, `Consolidation`, `MemoryRank`, `Bridges.DefectShadowAll`, `Readings.Information.SeamCells`, `Analysis.Information.MarkovCut`, `Readings.Observability` (Track T).

**Unifies:** Deacon, Levin/Hoel, Wolfram, Hoffman, Friston, Lahav, Chaitin, Bach, Barandes.

**What it explains if it lands:**
- Deacon's absential becomes a definition with a depth, a price and a memory.
- "Privacy is only apparent" becomes the statement that the blind space is zero.
- The cognitive light cone becomes the unit-speed observability front of the boundary reading.
- Hoel's emergence and Wolfram's arrow become the two non-closing cases of one test.

### P2. The law of time as the causal class of the generator

**First Lean step (core, over ℚ):**

```
theorem helmholtz_cartan (a b j : ℚ) :
  let A := a•X + b•Z + j•J
  (A + Aᵀ)/2 = a•X + b•Z ∧ (A - Aᵀ)/2 = j•J ∧ A*A = (a^2+b^2-j^2) • 1
theorem null_generator_linear (h : a^2+b^2 = j^2) : A*A = 0   -- exp(tA) = 1 + tA, one port
```

Then assemble one trichotomy theorem keyed on the sign of a² + b² − j², with port count, shadow divisibility and reality type. The pieces exist in `Forms.ComplexChange`, `Bridges.FlowShadow`, `ReadingShadow` and `ReadingDivides`.

**Next steps:**
- Deacon D1 for a general payoff table: d/dt D(p‖x) = (x−p)ᵀ S (x−p). This extends `Analysis.Games.Replicator.relEnt_const` and `Readings.Games.Swap.zeroSum_iff_odd`.
- Friston (b): the Langevin marginal is divisible iff q = 0.
- Hoffman: sym2(κ) is the time-one map of a continuous-time chain iff κ > 0.

**Unifies:** Friston, Finster, Mannheim, Barandes, Deacon, Hoffman, Levin, Lahav.

**What it explains if it lands:**
- Why the interior is topological: timelike generators have no Markov shadow.
- Why the exterior carries emergent dynamics: spacelike generators relax along their ports.
- Why the boundary has one, self-orthogonal port: it is the exceptional, nilpotent locus.
- The open choice of a law of time becomes one generator whose class is set by the region.

### P3. Confluence forces Clifford, Temperley–Lieb evaluation fixes c, fair coins select {3, 4} (open joins 1 and 4)

**First Lean step (core, over a commutative ring R).** In an R-algebra with x² = 1, z² = 1 and zx = λxz + a, in which 1, x, z, xz are linearly independent:

```
theorem clifford_of_confluent : λ^2 = 1 ∧ a*(λ+1) = 0
```

The proof expands z(xx) = (zx)x and (zz)x = z(zx). The converse at λ = −1, a = 2c is the existing realization in `PairingClifford`. This is a sixth derivation of the Clifford relation, and the only one that is purely about rewriting.

**Next steps:**
- `tl_gram_two`: det [[d², d], [d, d²]] = d²(d² − 1), and cos²θ = 1/d². Together these close join 1 in its N = 2 form.
- In Analysis: `sector_law_dyadic_iff`, the SU(2)_{n−2} sector law is dyadic iff n ∈ {3, 4}. It uses `twoChanC_rational_iff` plus D²(6) = 12.
- The observer-class table above, as Bach's `Readings.ObserverClass`.

**Unifies:** Wolfram, Freed, Schreiber, Steinberg (A.), Bach, Hoffman, Friston, Barandes, Maudlin, Fields, Finster, Chaitin.

**What it explains if it lands:**
- Why the dualities anticommute up to one constant: confluence.
- Why that constant is 2/d² − 1: snake identities.
- Why n = 3, 4: they are the only levels whose sector statistics a finite coin-flipping machine generates exactly, and the only levels with a finite mirror group. The first is a Chaitin-type reason, and it agrees with the Niven-type one.

### P4. The sign ladder through Krohn–Rhodes and the Shadow Lemma

**First Lean step (core, over GQ):**

```
theorem shadow_mul_of_rowMonomial (hV : ∀ i, (Finset.univ.filter (V i · ≠ 0)).card ≤ 1) :
  absSq (V * W) = absSq V * absSq W
corollary monomial_process_divisible  -- every signed-word / Pauli process has a divisible shadow
```

**Next steps:**
- T₂ = U₂ ⋊ ℤ/2 divides U₂ ≀ ℤ/2, with group complexity 1. This is a finite `decide`.
- Zhang twists of the Klein-graded sign monoid by quadratic functions give ℤ/2³, ℤ/4 × ℤ/2, D₄ and Q₈. All of them are equivalent as graded sets (T1–T3).
- `Fusion.Autocatalysis`: ¬Invertible a ↔ ∃ b ≠ 0, N a b a > 0. This follows from `frob` and `invertible_iff`.
- The meridian face monoid F (17 faces) and the divisibility of its chamber walks, as C5's null control.

**Unifies:** Steinberg (B.), Hoffman, Bach, Deacon, Barandes, Friston, Wolfram, Chaitin, Levin.

**What it explains if it lands:**
- Closed route 16 is stated in general: reset layers carry no memory.
- Every indivisible shadow in the repo is traced to a non-monomial element.
- It gives a precise conjecture to test: the Krohn–Rhodes group complexity of the signed meridian dynamics counts the ladder rungs (H², H³, H⁴) the dynamics actually uses.

### P5. Doubling squares the loop weight; the vacuum Lagrangian and its organization (open join 3, and join 1 from the sandwich side)

**First Lean step (core, decide on ℤ/2 × ℤ/2).** In ℚ[A] with p_L = |L|⁻¹ Σ_{a∈L} a:

```
theorem transverse_lagrangian_jones (hLL' : L ⊓ L' = ⊥) : p_L * p_L' * p_L = (1/|A|) • p_L
theorem doubled_overlap : ⟪ρ_φ, ρ_φ'⟫_HS = ⟪φ, φ'⟫^2   -- so d_doubled = d^2
```

**Next steps:**
- `css_crossing_eq_connectivity`: crossing words(L_W; A|B) = 2(r(A) + r(B) − r(E)). This is in the `AreaLawN` style. Organisms are the connected components of M[W].
- `fair_coin_of_not_mem`: Chaitin's capacity theorem from `lagrangian_orth`.
- Compute the overlap table of the 3 vacuum Lagrangians of `VacuumWords` against the sandwich Lagrangians ⟨X⟩ and ⟨Z⟩, and against the fold Lagrangians of the ℤ/4 × ℤ/4 winding double.

**Unifies:** Chaitin, Fields, Woit, Freed, Levin, Lahav, Deacon.

**What it explains if it lands:**
- Join 3 becomes a finite overlap table.
- The invariants' harmonic c = 0 and the toric code's c = −1/2 become one angle read before and after doubling.
- Chaitin's "definition of life" (organization) becomes the area-law entropy of a stabilizer state, with no ensemble.

### P6. Weighted rewriting resolutions toward the pentagonator (open join 2)

**First Lean step.** List the critical branchings of the Klein presentation, and show that ω(a,b) = a₁b₂ is the weight on the resolution of zx. Then state, as a target, that weights on the triple overlaps compose consistently iff they form a 4-cocycle. With `pi_eq_cup`, π is then a weighted resolution that no change of basis trivializes.

**Alongside, by decide:**
- Z(Vec_{Q₈}) and Z(Vec_{D₈}) each have 22 simple objects and Σ dim² = 64 (Schreiber).
- The transgression of the Q₈ class to each centralizer is trivial, so the class appears only in spins and associators.

**Unifies:** Wolfram, Steinberg, Bach, Schreiber, Freed.

**What it explains if it lands:** the pentagonator gets a computational meaning (coherence of a convergent rewriting system in dimension 3), and the Drinfeld centre gets a finite test.

---

## 3. Where throughlines conflict, and the boundary each conflict draws

1. **Free-energy alignment against complementarity.**
   - Friston and Fields drive the frames toward κ = 1, where noise 1 − 1/d² is zero.
   - Obelisk's duality, Tsirelson saturation and Hoffman's fusion point sit at κ = 0.
   - **Boundary:** these are two functionals on one family. Noise is minimized only at n = 3; the contextual budget is maximized only at n = 4. The selection {3, 4} is the pair of their extremes, and both survive the Kraft constraint. It is a split, not a contradiction.

2. **Two Tsirelson formulas.**
   - Barandes: 2√(2 − κ²), with both parties constrained.
   - Maudlin and Fields: 2√(1 + √(1 − c²)), with Bob free.
   - **Boundary:** they agree exactly at c ∈ {0, ±1} and differ elsewhere (2.7487 against 2.7877 at c = −1/3). Every statement of S(d) must say which side is constrained.

3. **Causal emergence against the coarse arrow.**
   - **Boundary:** Hoel's gain needs a lumpable reading with unequal blocks or a changed intervention law. With equal blocks, EI(macro) ≤ EI(micro).
   - Wolfram's arrow needs a non-lumpable reading.
   - No reading has both.

4. **The coarse arrow against the missing positive generator.**
   - For a reversible T, S_π(T^k P) ≥ S_π(P) holds for negative k as well as positive k, starting from a block-flat P.
   - **Boundary:** the coarse arrow points away from a preparation time and does not orient the generator. It cannot supply ±J₋.
   - Finster (no time functional at f = 2n), Mannheim (J exists for every Schmidt p) and Hoffman (orientation is forgotten by the decorated permutation) draw the same line.
   - So orientation is a sign datum, and it must come from a group layer (C4).

5. **Computational irreducibility against exact certificates.**
   - **Boundary:** at fixed width every asymptotic reading of Cone3D(n) is decided by finite exact rank (Cayley–Hamilton).
   - Undecidability needs unbounded width (Chaitin's Wang tiles).
   - Irreducibility therefore enters Obelisk only through uniform-in-n statements such as (S2). Finite certificates can never close those.

6. **"Absence is a cause" against "a fusion rule forces no memory".**
   - **Boundary:** an absence is efficacious exactly when the reading fails to close (Ω ≠ 0).
   - It carries memory only through sign layers. The Shadow Lemma and closed route 16 rule out reset and order-only constraints as a source of memory.

7. **Hoffman's non-negative kernels against the signed lifts.**
   - **Boundary:** M_n contains the shadows only. The central −1 of the meridian group maps to the identity of the Klein quotient.
   - Hoffman's ontology cannot host the Q₈ anomaly or the indivisibility of the Kramers–Wannier defect.

8. **The pointed sandwich against the harmonic angle.**
   - **Boundary:** abelian Lagrangian pairs realize only integer d = |L|, so c ∈ {1, −1/2, …}.
   - The harmonic c = 0 (d² = 2) appears only before doubling, or on the non-invertible TY(ℤ/2) line. This is Freed's perfect-square test.
   - Any claim that the vacuum's angle is a pointed Lagrangian overlap must be stated on the doubled (operator) space.

9. **Euclid against counting geometry.**
   - Maudlin's "whole > part" rules out a scale-invariant finite measure on the contracting cone.
   - Wolfram's ball-growth estimator needs a counting distance.
   - **Boundary:** counting volume is a declared reading with one free scale. That is the same freedom as `potential_unique` and CutBits' η, so it must live in a Readings or Analysis module with the choice stated.

10. **Free responses against separability (Fields and Levin).**
    - Conway–Kochen uses an entangled pair, while the free-agent premise uses unentangled systems.
    - **Boundary:** the magic square's parity contradiction holds for every state, including product states. Free response needs only contextuality, not entanglement.

11. **Over-readings from earlier waves, recorded once so they are not reused.**
    - RAF percolation thresholds do not transfer to 3r² ≤ 1.
    - The ReCoN is planar only after the events are ordered.
    - Schreiber's level 2 does not select the Obelisk sign: level 1 already reduces to D₈.
    - Fields' web weights are not Gram weights.