# Obelisk: the short list of breakthrough paths, integrating the seventeen throughlines

I re-ran two counts that the paths depend on, in exact arithmetic, and both hold:

- **Two-cell Lagrangians.** Of the 15 two-cell Lagrangians, 6 are bosonic under q = a₁a₂ on each cell. Exactly two of them are graphs of automorphisms: ⟨XX, ZZ⟩ and ⟨XZ, ZX⟩.
- **Gram determinant at three cells.** det G₃ = d⁵(d−1)⁴(d+1)⁴(d²−2).

Every starting module named below exists. The core ones are under `core/ObeliskV6/`; the Analysis ones (PairingClifford, PairingInfinite, FiniteWedge, AreaLawN, CutBits) are under `ObeliskV6/Analysis/`.

## The shared picture

Take Obelisk as the common object and the seventeen programs describe one boundary at four depths.

1. **The unsigned layer.** Every program has an order-only layer: comparisons, lumpings, reset monoids and Markov kernels. This is what Hoffman's kernel polytope, Friston's blankets, Wolfram's equivalencers, Levin's lumpings, Deacon's constraints, Chaitin's Kraft counts and Steinberg's face monoids all see. Everything they capture has a divisible shadow.
2. **The sign layer.** Above it sits one sign: the commutator form on K = ℤ/2 × ℤ/2, with XZ = −ZX. Its quadratic refinements decide four things at once: which words are real and which are quaternionic (Woit, Mannheim), whether the extension is D₄ or Q₈ (Steinberg, Schreiber), whether a topological boundary exists (Freed), and where indivisible memory lives (Barandes). Every non-negative shadow forgets this layer.
3. **The one free number.** Confluence of the two dualities leaves one number, c (Wolfram). Fusion fixes it as the Temperley–Lieb angle, c = 2/d² − 1 (Freed, Schreiber, Woit). Many thinkers' distinguished values are entries of that single Gram form, among them Barandes's κ, Maudlin's credence, Steinberg's weak value, Friston's noise, Hoffman's rank drop and Fields's Tsirelson point.
4. **The wall and the generator.** The two fields meet at a wall, and the wall is a Lagrangian: transparent for the vacuum, e↔m for the setpoint swap. Observers' frames, blankets and screens are cuts of that wall. Time is the causal class of one traceless generator A = aX + bZ + jXZ, whose square is (a² + b² − j²)·I. Only positivity of the exterior's null generator brings in the 2π, and only one free scale brings in Einstein's equation.

The five paths below are these depths made into theorems. Each starts from modules already in the repo.

---

## The ranked short list

### 1. One Gram form: c from Temperley–Lieb evaluation, and the selection of n = 3, 4 as positivity, then rationality, then finiteness (joins 1 and 4)

**Claim.** The operational κ, the Clifford constant, the CHSH family, the response noise and the ring closure are all entries of the Temperley–Lieb Gram matrix G_N(d) = (d^loops) on non-crossing pairings. The selection of n = 3 and n = 4 is then three checks on that one form:
- every G_N is positive semidefinite, which picks the series d = 2cos(π/n);
- c is rational only at n ∈ {3, 4, 6};
- the two mirrors generate a finite group only at n ∈ {3, 4}.

**Chain.**
1. **First step (core, by `decide` plus ring arithmetic).** Add a new module `Bridges.PairingGram`.
   ```lean
   -- the two non-crossing pairings of Fin 4
   def p₁ : Pairing 4 := [(0,1),(2,3)]
   def p₂ : Pairing 4 := [(0,3),(1,2)]
   def loops : Pairing 4 → Pairing 4 → ℕ   -- closed loops of the glued diagram
   theorem loops_table : loops p₁ p₁ = 2 ∧ loops p₁ p₂ = 1 ∧ loops p₂ p₂ = 2 := by decide
   -- normalized overlap squared, with D := d²
   theorem gram_two_overlap (D : ℚ) (hD : D ≠ 0) :
     D ^ loops p₁ p₂ / D ^ ((loops p₁ p₁ + loops p₂ p₂) / 2) = 1 / D
   theorem gram_two_clifford (D : ℚ) (hD : D ≠ 0) : 2 * (1 / D) - 1 = 2 / D - 1
   ```
   The second line is to be matched against `PairingClifford.twoChan_anticomm` (c = 2/d² − 1). The cited input "dimension of the pairing space = 2" then becomes the loop count above. That count is the snake-identity content of Freed–Teleman Theorem 1.13.
2. **A sixth derivation of the Clifford law, from rewriting (Wolfram).** In an R-algebra with x² = 1, z² = 1, zx = λxz + a, and 1, x, z, xz linearly independent: λ² = 1 and a(λ + 1) = 0. The proof is to expand z(xx) = (zx)x. So confluence forces either commuting dualities or the Clifford law with c free, and step 1 fixes c.
3. **The interior flow (Barandes, Hoffman).** The response kernel is the shadow of the interior flow, |ρ(θ)|² = sym2(κ) with cos θ = 1/d (`FlowShadow.rot_shadow`).
   - n = 3 is the identity, θ = 0.
   - n = 4 is the one-step collapse to rank 1, θ = π/4.
   - n ≥ 5 lies past the collapse. By `sym2_divides_iff`, no level past n = 4 divides into a later one.
4. **The three-cell Gram matrix (Schreiber).** det G₃ is proportional to (d² − 1)⁴(d² − 2). So n = 3 and n = 4 are the first two degenerations of the Gram form. Certify G₃ and G₄ in the engine, over ℤ[d].
5. **Positivity at every N (cited).** Declare as a cited hypothesis: G_N ⪰ 0 for all N iff d ∈ {2cos(π/n)} ∪ [2, ∞). Sources: Jones 1983; Di Francesco–Golinelli–Guitter for the meander determinants.
6. **Rationality and finiteness (already proved).** After positivity, `twoChanC_rational_iff` leaves {3, 4, 6}, and `pairingMirrors_closure_infinite` leaves {3, 4}. A computational form of the same cut, which I add here and which is not proved: the SU(2)ₙ₋₂ sector law d_a²/D² is a dyadic Kraft code exactly at n ∈ {3, 4}. This uses Niven's theorem plus D²(6) = 12, which is not a power of 2.
7. **The sandwich face (Woit).** For Lagrangians L, L′ of a metric group A with L ∩ L′ = 0, the projectors satisfy p_L p_L′ p_L = |A|⁻¹ p_L. This is the Jones relation with d² = |A|. It turns `SignedWords.angle_matches_ty_number` into a theorem with a map behind it.

**Starting modules:** `Analysis.Substrate.PairingClifford`, `PairingMirrors`, `PairingInfinite`, `Bridges.FlowShadow`, `Readings.Dynamics.Divisible`, `Bridges.SignedWords`, `Fusion.Dimensions`, `Forms.ResponseSufficiency`, `Bridges.Games.CHSH`.

**Unifies:**
- Freed: snake identities.
- Schreiber: Gram thresholds 2cos(π/(N+1)).
- Woit: Lagrangian overlaps obey the Jones relation.
- Wolfram: the diamond lemma.
- A. Steinberg: the weak value 1/d² = (1 + κ)/2.
- Barandes: |F|² = sym2(κ), and the CHSH budget 2√(2 − κ²).
- Maudlin: the credence of the vacuum channel; Euclid's commensurability at n ∈ {3, 4, 6}.
- Hoffman: fusion as the rank drop at κ = 0.
- Friston: noise 1 − 1/d².
- Fields: Tsirelson saturation at c = 0.
- Finster: the Dirac ring closes iff n ∈ {3, 4}.
- Bach: the ReCoN's two scripts are the two pairings.
- Chaitin: Kraft weights.

**What it explains.**
- Learning and complementarity sit at the two ends of one parameter. Free-energy alignment is extremal at n = 3, where the noise is zero. The contextual budget and the commutator norm 2|sin 2θ| are maximal at n = 4.
- So the selection {3, 4} is the pair of extremes of one Gram form. It is not a coincidence seen five ways.
- A law of time built from recoupling steps is classical, meaning divisible, up to n = 4 and indivisible beyond it.

**Exact boundaries.**
- **Abelian Lagrangian pairs cannot realize the harmonic angle.** Transverse pairs realize only d² = |A|, so c ∈ {1, −1/2, …}, and d² = 2 is never a pointed Lagrangian overlap. Any claim that the vacuum's angle is a Lagrangian overlap must be stated either on the doubled (operator) space, where d becomes d², or on the non-invertible TY(ℤ/2) line. This is Freed's perfect-square test.
- **Two CHSH formulas.** 2√(2 − κ²) holds when both parties are constrained; 2√(1 + √(1 − c²)) holds when only Alice is. They agree only at c ∈ {0, ±1} (at c = −1/3: 2.7487 against 2.7877). Every statement must say which party is constrained.
- **Two links to record as unsupported, so they are not reused.** "Hopf invariant 2 = d²" fails: the 2 is H([ι, ι]) / H(h). "Cordova–Freed–Teleman rationality selects n" also fails: their theorem controls a gerbe class, not mirror finiteness.

---

### 2. The information-side vacuum is the folded transparent wall (join 3)

**Claim.** The two entangled vacua of `VacuumWords` are exactly the graph Lagrangians of the two elements of O(K, q) = {id, swap}:
- ⟨XX, ZZ⟩ is the folded transparent wall between the two fields;
- ⟨XZ, ZX⟩ is the folded e↔m duality wall, which is the setpoint swap;
- ⟨YI, IY⟩ is the fermionic product.

So "two fields and the boundary where they meet" is the transparent interface between the two fields, and the finite sandwich selects it at β = 0.

**Chain.**
1. **First step (core, `decide`, in the `VacuumWords` encoding).** With q ⊕ q, q = a₁a₂:
   ```lean
   theorem bosonic_count : (lagrangians.filter bosonic).length = 6
   theorem bosonic_products : ((lagrangians.filter bosonic).filter isProduct).length = 4
   theorem vacua_are_graphs :
     (lagrangians.filter fun L => bosonic L && invariant L) = [L_XX_ZZ, L_XZ_ZX] ∧
     graphOf id = L_XX_ZZ ∧ graphOf swapK = L_XZ_ZX
   ```
   I checked these counts this session: 15 Lagrangians, 6 bosonic, and the two graphs {XX, YY, ZZ} and {XZ, YY, ZX}.
2. **Cited.** Graph Lagrangians of Z(C) ⊠ Z(C)^rev correspond to braided autoequivalences and to invertible walls (Etingof–Nikshych–Ostrik; Kitaev–Kong). Also Freed–Teleman Theorems A and A′ and Remark 1.16: every double has the diagonal as its regular boundary. Six bosonic Lagrangians match the toric code's six domain walls.
3. **The ℤ/4 winding double (`decide`, k odd).** In (ℤ/4 × ℤ/4, q_k − q_k), the diagonal D and antidiagonal D′ are Lagrangian and contain H = ⟨(2,2)⟩. Under `WindingCondensate.toQuot`, D maps to ⟨e⟩ and D′ to ⟨m⟩, and winding reversal exchanges them. A single field has Gauss sum 2ζ₈^k, so no Lagrangian; only the double has one.
4. **The overlap table (Woit).** Compute |⟨ψ_L | ψ_L′⟩| = |L ∩ L′| / √|A| for the three vacua against ⟨X⟩, ⟨Z⟩ and the fold Lagrangians. Join 3 becomes a finite table.
5. **The cut reading (Chaitin, Friston, Fields).**
   - For a CSS Lagrangian L_W, the number of crossing words is 2(r(A) + r(B) − r(E)), where r is the rank in the binary matroid M[W].
   - So "one bit per crossing cell" is a matroid connectivity, a Markov blanket (vanishing plaquettes) and a code at once.
   - A perfect Lagrangian exists on 6 cells (the hexacode). On 4 cells none of the 2295 Lagrangians is perfect; record that as a closed route.
6. **Gauging.** Gauging ⟨X⟩ on D₈ turns the duality wall into the Tambara–Yamagami mirror defect (`MirrorTwoCategory`).

**Starting modules:** `Bridges.Information.VacuumWords`, `Bridges.ManyCells`, `Bridges.Information.AreaLaw`, `Analysis.Information.AreaLawN`, `Bridges.OneFormSandwich`, `Bridges.ToricDatum`, `Bridges.WindingCondensate`, `Bridges.ConeSign`, `Bridges.MirrorTwoCategory`, `Obelisk.Plaquette`, `Obelisk.SwapFields`.

**Unifies:**
- Freed: the diagonal boundary of a doubled theory.
- Fields: ER=EPR as the transparent identification; a screen as a Lagrangian with a basis; the perfect tensor as the saturated area law.
- Barandes: J⊗J = +1 on ⟨XX, ZZ⟩ as the folding sign.
- Chaitin: a Lagrangian as a complete theory, with n words settled and n fair coins.
- Woit: the vacuum as a pure spinor.
- Maudlin: shared ports carry the non-locality.
- Friston: blanket = cut.
- Levin: redrawing the cut = choosing a Lagrangian.
- Lahav: frame-relative properties are Φ-odd, and the boundary is the fixed set of the swap.

**What it explains.**
- The vacuum is flat (β = 0) because a topological wall has no scale.
- The swap of setpoints is the e↔m wall.
- One field cannot end topologically and two fields can.
- Blankets, screens and observers' frames are cuts of one wall.

**Exact boundary.** The thermal vacuum at β = 2π is not a stabilizer state, so no finite Lagrangian is the Bisognano–Wichmann vacuum. The finite sandwich selects the wall; the 2π must come from Path 4.

---

### 3. The tower of quadratic refinements to the Drinfeld centre and the pentagonator (join 2)

**Claim.**
- **One form, two refinements.** The repo carries one commutator form with two refinements:
  - the words' refinement a₁a₂: D₄, Gauss sum +2, Lagrangians ⟨X⟩ and ⟨Z⟩;
  - the cone's refinement (a² + ab + b²)/2: Q₈, Gauss sum −2, no Lagrangian.
- **Q₈ as monodromy.** The cone's Q₈ is π₁(SO(3)/D₂) = π₁(S³/Q₈), with K = ⟨F, c⟩ acting as the three π-rotations. The centre is therefore monodromy around A.
- **Where the anomaly sits.** QuaternionClass's class is 4 times the k-invariant generator of H⁴(Q₈; ℤ) = ℤ/8.
- **Where the twist sits.** H⁴(Q₈; U(1)) = 0, so the 3+1D twist that the fusion 2-category needs lives on D₈ (π̃), not on Q₈.

**Chain.**
1. **First step (core, `decide`).** Add `Bridges.RefinementTable`. For the 4 quadratic refinements q of χ(a,b) = a₁b₂ + a₂b₁ on K, tabulate the extension group, the Gauss sum and the bosonic order-2 Lagrangians. Prove:
   ```lean
   theorem words_row : table qWords = (D4, 2, [gX, gZ])
   theorem cone_row  : table qCone  = (Q8, -2, [])
   theorem differ_by_character : ∀ a, qCone a - qWords a = (a.1 + a.2) / 2
   theorem s3_torsor : -- Sp(2,F₂) ≅ S₃ acts simply transitively on the 6 pairs (even q, bosonic L)
   ```
   Also extend to all 8 classes of H²(K; ℤ/2): ℤ/2³, three ℤ/4 × ℤ/2, three D₄, and Q₈.
2. **Cited.** Joyal–Street: q is the twist of the pointed braided category, filling the `Cited.PointedBraided` slot. Freed–Teleman: a Gauss sum of −2 means no topological boundary, so the cone's own Klein symmetry needs the mirror double. This matches `ConeSign` §3.
3. **Cited.** Sati–Schreiber, Props. A.4 and A.8 with Lemma A.3, and Example 2.2 (Q₈ = π₁(SO(3)/D₂)). Then by `decide`: Z(Vec_{Q₈}) and Z(Vec_{D₈}) each have 22 simple objects with Σdim² = 64, and the Prop. A.8 fusion coefficients are commutative and associative.
4. **The anomaly class.** Show that QuaternionClass's class equals 4γ, with γ the generator of H³(Q₈; ℚ/ℤ) ≅ ℤ/8. Its pairing with the eleven-term cycle is ½. Its blindness to abelian subgroups follows: 4γ restricted to each ℤ/4 is zero.
5. **Twisting.** The transgressions to every centralizer are trivial (the Schur multipliers of ℤ/4 and Q₈ vanish). So π̃ shows only in spins and associators. Compute the spins from `QuaternionClass.blind_of_sub`.
6. **Gapped boundaries (Freed–Moore–Teleman).** Gauging ⟨X⟩ changes the boundary ρ but not the bulk σ. So the centre of C(D₈, ⟨X⟩, π̃, 0) is the D₈ Dijkgraaf–Witten bulk. Classify its gapped boundaries as pairs (H′, ψ′) with dψ′ = π̃ restricted to H′, and locate ⟨X⟩, ⟨Z⟩ and ⟨XZ⟩ among them.
7. **The pentagonator.** Use the critical pairs of {xx → ε, zz → ε, zx → xz} (Squier; Guiraud–Malbos, cited). ω weights the 2-cells. The 4-cocycle condition is consistency on triple overlaps, and π = ω ⌣ σ is a weighted resolution that no change of basis trivializes.

**Starting modules:** `Bridges.SignedWords`, `OneFormSandwich`, `ConeSign`, `QuaternionClass`, `TwoCategoryDatum`, `MirrorTwoCategory`, `Cocycles.Z2xZ2`, `Cited.FusionExtensions`.

**Unifies:**
- Freed: Gauss sums, the Witt class, and Freed–Scheimbauer–Teleman Table 1.
- Schreiber: centre as monodromy around a defect.
- B. Steinberg: Zhang twists; D₄ and Q₈ as twists of one graded monoid.
- Woit: reality type 2q(W); bosons are real structures, the fermion is quaternionic; the ℤ/8 of H⁴(BQ₈; ℤ).
- Mannheim: XZK is the Kramers lift.
- Wolfram: completions as cells.
- Fields, Lahav, Maudlin: contextuality as the sign cocycle, with no abelian frame seeing the degree-3 class.

**What it explains.**
- Why the anomaly is invisible to every abelian observer.
- What the Q₈ class is in 2+1-dimensional terms.
- Where the twist must live for the 3+1-dimensional target.
- A finite, checkable route to the centre and the pentagonator.

**Exact boundaries.**
- Zhang twists are degree-2 data and cannot realize π, which is degree 4.
- Graded-set (fusion-level) data cannot separate ℤ/2³, D₄ and Q₈ (Steinberg Theorem 2.34).
- Krohn–Rhodes group complexity is three ℤ/2 factors for both D₄ and Q₈.
- So the class is seen only in the multiplication, the spins and the associators. The untwisted Sati–Schreiber theorem does not compute the spins; step 5 has to.

---

### 4. One generator: the law of time, ⟨XZ⟩, the light cone and the positive generator as one object (join 5 and the open choice of law of time)

**Claim.** Write A = aX + bZ + jXZ, so A² = (a² + b² − j²)·I.
- **Law of time.** The sign of a² + b² − j² decides it:
  - exterior (spacelike): two real ports, a divisible shadow, relaxation, heat-like;
  - interior (timelike): unitary flow, indivisible in every basis away from the ports;
  - boundary (null): A² = 0 and exp(tA) = I + tA, Mannheim's exceptional point, transport along one self-orthogonal port.
- **⟨XZ⟩ and the cone.** The boost continued to rapidity iπ is iZ, which is SL(2, ℂ)-conjugate to XZ. On forms it is the wedge reflection. The light cone is what the continuation preserves, and it is the zero set of Finster's Lorentz Gram deficit.
- **The 2π.** Positivity of the exterior's null generator, which is holomorphy on a half-plane, is the one thing that fixes 2π.

**Chain.**
1. **First step (core).** Over ℚ, in `Forms.Traceless`:
   ```lean
   theorem helmholtz_cartan (a b j : ℚ) :
     let A := a•X + b•Z + j•(X*Z)
     (A + Aᵀ)/2 = a•X + b•Z ∧ (A - Aᵀ)/2 = j•(X*Z) ∧ A*A = (a^2 + b^2 - j^2) • 1
   ```
   Over GQ, in `Bridges.ModularCover`, with A = iZ and B = −iZ:
   ```lean
   theorem boost_ipi_reflection : ∀ t x y z, iZ * herm t x y z * (-iZ)⁻¹ = herm (-t) x y (-z)
   theorem boost_ipi_square : iZ * iZ = -1     -- identity on forms, −1 on spinors
   theorem boost_ipi_harmonic : portAct iZ = fun w => -w   -- fixes 0, ∞; swaps 1, −1
   theorem ipi_conj_XZ : ∃ g : SL2 GQ, g * (X*Z) * g⁻¹ = iZ
   ```
   I checked the action on forms by hand: Q ↦ −ZQZ sends (t, z) to (−t, −z) and fixes x and y.
2. **One trichotomy theorem.** Key it on the sign of a² + b² − j²: port count (`ComplexChange`), shadow divisibility (`FlowShadow`, `ReadingDivides`), and nilpotency on the boundary.
   - Mannheim's PT dimer has metric V₀ = sI + Y with det V₀ = s² − 1, so its PT phases (unbroken, exceptional, broken) are the cone classes of V₀ as a Hermitian form.
   - Multiplying a generator by i flips its class, s(iA) = −s(A). So the Wick rotation is the exchange of classes.
3. **The light cone (Finster).**
   - L(adj x, y) = 2·max(0, η(x,y)² − η(x,x)η(y,y)). This generalizes `CausalCommutator.lagrangian_commutator`.
   - L(adj x, vv†) = ½(v†adj(x)v)², so the zero set is exactly the ports.
   - Mannheim's lemma: for g = η/f², Bach = 0 for every f, and Einstein holds iff Hess f = hη with h constant. This closes `NullVacuum`'s open "Next" item and lands on `quadratic_vacua`.
4. **The antilinear half fixes nothing (Analysis lane).** J = swap∘K satisfies J² = 1, Jψ_p = ψ_p and JΔJ = Δ⁻¹ for every Schmidt odds p (Mannheim).
5. **The positive half (Analysis lane).** Woit's half-plane lemma: positive spectrum gives holomorphy on Im z < 0. Declare as cited hypotheses (`def … : Prop`, never axioms):
   - `BorchersHalfLine` (CMP 143 (1992) 315);
   - `RindlerOneParticleThermal` (Finster–Much Theorem 3.3, with the 4π-versus-2π normalization recorded);
   - `PlebanskiEinstein`, `FinsterKrpoun_Einstein`, `CurielFinsterIsidro_Jacobson`.
   Conditional target: if the null translation generator P ≥ 0 (`NullEnergy`) has a half-line semigroup mapping the cell algebra into itself, then ℓ = 2π. That is the content of `FiniteWedge.bw_iff`.

**Starting modules:** `Forms.Traceless`, `Forms.ComplexChange`, `Forms.HarmonicResponse`, `Bridges.FlowShadow`, `Bridges.ReadingDivides`, `Bridges.ModularCover`, `Bridges.NullEnergy`, `Bridges.CausalCommutator`, `Bridges.NullVacuum`, `Bridges.ConeField`, `Analysis.Information.FiniteWedge`.

**Unifies:**
- Mannheim: PT phases, CPT from three iπ boosts, the Weyl/Einstein split.
- Woit: positive energy as half-plane holomorphy; the reflection Θ as exchange composed with conjugation.
- Finster: the causal Lagrangian, the Cartan split (Finster–Gresnigt), the Rindler spectrum (Finster–Much).
- Friston: Helmholtz split = Cartan split.
- Deacon: the odd part only circulates; the even part decides convergence.
- Barandes: unitary versus antiunitary is interior versus exterior; pseudo-quaternions.
- Hoffman: the three κ regimes.
- Maudlin: the null parallelogram det(A + B) = |[w₁ w₂]|².
- Chaitin: rapidity is a code-length gap.
- Fields: Plebanski simplicity as roundness on the internal half.

**What it explains.**
- The open choice of heat, wave or unitary becomes the class of one generator, set by the region. No new primitive is needed.
- Unruh's 2π and the spin-statistics sign are one fact: the period on forms is 2π, and the same rapidity gives −1 = (XZ)² on spinors.
- Four routes to Einstein's equation meet on the one free constant (`potential_unique`, `eta_onto`).

**Exact boundaries.** The 2π cannot come from any finite antilinear or order data:
- J and the iπ normalization exist at every Schmidt odds p.
- An entropic arrow does not orient time: a reversible step increases coarse entropy from a block-flat start in both time directions.
- Finster's arrow functional C vanishes at f = 2n.
- On the real slice Q ↦ gQg†, the iπ boost is a rotation by π, not the wedge reflection; the reflection needs the second SL(2, ℂ) factor.

So the route is: the finite core plus exactly one cited positivity theorem.

---

### 5. Memory lives in non-invertible lines, and the SymTFT bulk is their minimal dilation

**Claim.**
- **The Shadow Lemma.** Born shadows of row-monomial actions are multiplicative. So every monoid, Pauli or face-monoid process is divisible, and indivisibility needs a signed sum: a non-invertible line.
- **The completion.** That line's unitary completion has a minimal ancilla, which is the twisted-sector bit. The completion is the bulk's Dirichlet–Neumann exchange.
- **What this makes of closed route 16.** "Memory lives in the signs" becomes "memory lives in the non-invertible lines, whose minimal dilation is the bulk".

**Chain.**
1. **First step (core).**
   ```lean
   -- over GQ
   theorem shadow_mul_of_rowMonomial
     (hV : ∀ i, (Finset.univ.filter (V i · ≠ 0)).card ≤ 1) :
     absSq (V * W) = absSq V * absSq W
   -- all N, from DD_eq and char_sum
   theorem defect_partial_isometry_all (N : ℕ) :
     let P := (1 + η N) / 2; P * P = P ∧ trace P = 2 ^ (N - 1)
   ```
2. **Corollary.** The indivisibility in `DefectShadowAll` needs a non-monomial element: the cross terms of 1 + η.
3. **A memory cost with a number.** The rank of the defect's shadow rises from 1 at one step to 2^{N−1} at two steps. With `MemoryRank`, any classical model of the Kramers–Wannier shadow needs at least 2^{N−1} states.
   - Engine: memory curves m(1) = 0 and m(2) = N − 1 bits at N = 3, 4.
   - Null controls: the mirror (divisible) and η (invertible).
4. **A prediction to test on `Fusion.Rings` (Barandes).** The minimal Kraus rank of a line L equals the number of simple summands of L ⊗ L̄: 2 for Kramers–Wannier, 4 for TY(Klein), 3 for Rep(S₃)'s 2-dimensional object, 2 for Fibonacci. Cite Freed–Moore–Teleman Prop. 3.36 for the completion as Dirichlet–Neumann exchange.
5. **The observer's three numbers.** Depth, price and memory of one closure obstruction Ω = PΦ(1 − P):
   - Deacon's "absential" is Ω, priced by `SeamCells.cut_identity`.
   - Lahav's privacy depth is the Krylov order of Track T: d + 1 for a plaquette at order-distance d.
   - Hoel's emergence and Wolfram's arrow are the two ways a reading can fail to close.
   - Krohn–Rhodes: the two-setpoint cell with swap is T₂ = U₂ ⋊ ℤ/2, with group complexity 1. The 17-face meridian monoid is the order-only null control.

**Starting modules:** `Bridges.DefectShadow`, `DefectShadowAll`, `FusionShadow`, `Fusion.KramersWannier`, `Bridges.KramersWannierSeams`, `Readings.Dynamics.Closure`, `Lumpable`, `Consolidation`, `MemoryCost`, `Readings.Information.SeamCells`, `Readings.Observability`.

**Unifies:**
- Barandes: dilation and the Kraus ancilla.
- B. Steinberg: Shadow Lemma, Krohn–Rhodes, the face monoid.
- Freed: Kramers–Wannier as Dirichlet–Neumann exchange.
- Levin and Hoel: the memory curve as an indivisibility certificate; the effective-information capacity bound.
- Deacon: the absential.
- Lahav: privacy depth.
- Wolfram: the equivalencer second law.
- Friston: circulation obstructs lumpability.
- Hoffman: kernels are shadows.
- Bach: autocatalysis = non-invertibility; closure versus coherence.
- Chaitin: record walks need hidden state.

**What it explains.** It recasts as one split several things the programs leave apart:
- Order-only (reset) frameworks never produce indivisible memory. This covers Hoffman's kernel polytope M_n, the RAF closure, Kraft weights and the face monoid.
- Memory, orientation and anomaly all sit in group layers with a nontrivial extension class.
- The SymTFT appears as a dilation theorem.

**Exact boundary.** If step 4's Kraus-rank prediction fails on any ring, record the ring as its witness. The Shadow Lemma itself draws the line: monomial means divisible.

---

**How the paths depend on each other:**
- Path 1 supplies the Jones relation used in Path 2's overlap table.
- Paths 2 and 3 together locate ⟨X⟩, ⟨Z⟩ and ⟨XZ⟩ among the boundaries of the D₈ bulk.
- Path 5 uses Path 2's walls.
- Path 4 supplies the orientation everything else leaves open.

Why this order:
- Paths 1 and 2 have first steps that are pure `decide` and close joins outright.
- Path 3 is the stated direction, but it is a longer climb.
- Path 4 needs one cited positivity theorem.
- Path 5 recasts what is already proved and adds a testable prediction.

---

## Thinker → paths → specific work

| Thinker | Paths | Specific work |
|---|---|---|
| Felix Finster | 4, 1 | Finster–Jonsson–Kilbertus arXiv:2201.06382 (n = 1 cone, ring closure); Finster–Much 2505.14076 (Rindler compression spectrum); Finster–Krpoun 2607.13871; Curiel–Finster–Isidro 1910.06161; Finster–Gresnigt 2609.24888 (Cartan split) |
| Philip Mannheim | 4, 3 | arXiv:1512.03736 (CPT from iπ boosts); 1512.04915 (antilinearity, PT dimer); 1101.2186 (conformal gravity, Weyl/Einstein split) |
| Jacob Barandes | 5, 1, 4 | 2309.03085 (stochastic-quantum theorem, dilations); 2512.18105 (CHSH and locality); 2608.04354 (Born representation); 2602.01043 (the complex numbers) |
| Tim Maudlin | 1, 2, 4 | "What Bell Did" 1408.1826; "Credence and Chance Without Numbers" (PhilSci 19237); New Foundations for Physical Geometry (2014) |
| Karl Friston | 1, 2, 4, 5 | Friston et al., Physics Reports 2023 (2201.06387: Helmholtz split, sparse coupling); Parr–Da Costa–Friston 2019; Fields–Friston–Glazebrook–Levin 2112.15242 |
| Donald Hoffman | 1, 5 | Fusions of Consciousness (Entropy 2023); Objects of Consciousness (2014); Fact, Fiction, and Fitness (2020) |
| Chris Fields | 2, 1, 3 | 2611.11356 (holographic screen readout); 2410.16496 (ER=EPR); 2303.16461 (protocols induce codes); 2004.13751 (Plebanski, MacDowell–Mansouri) |
| Michael Levin | 5, 2 | Hoel–Levin 2020 (effective information); Fields–Levin, Physics of Life Reviews 2025; Zhang–Goldstein–Levin 2024 (sorting) |
| Terrence Deacon | 5, 4 | Deacon–García-Valdecasas, Phil. Trans. A 2023; Deacon–Srivastava–Bacigalupi 2014; Leijnen–Heskes–Deacon, ALIFE 2016 |
| Joscha Bach | 1, 5 | Bach–Herger, ReCoN (CoCoNIPS 2015); Gabora–Bach (EPIA 2023); Bach–Verdicchio (2018) |
| Gregory Chaitin | 2, 1, 4 | J. ACM 1975 (Kraft, coding theorem); Adv. Appl. Math. 1987 (capacity theorems); "Toward a Mathematical Definition of Life" (1979) |
| Stephen Wolfram | 1, 3, 5 | arXiv:2004.08210 (branch pairs and confluence); The Concept of the Ruliad (2021); Second Law (2023); Observer Theory (2023) |
| Benjamin Steinberg | 3, 5 | Hazrat–Mesyan–Steinberg 2610.21005 (Zhang twists); Diekert–Kufleitner–Steinberg 1111.1585 (Krohn–Rhodes); Margolis–Saliola–Steinberg 1508.05446 (face monoids) |
| Aephraim Steinberg | 1, 4 | Phys. Rev. A 52, 32 (1995), quant-ph/9502003 (weak values as conditional probabilities) |
| Peter Woit | 1, 2, 3, 4 | Notes on Wick Rotation and Chiral Field Theories (July 2026); Notes on the Twistor P¹ 2202.02657; hep-th/0206135 (isotropic Grassmannian, pure spinors) |
| Daniel Freed | 2, 3, 1, 5 | Freed–Teleman 2006.10200 (Theorems A, A′, Remark 1.16); Freed–Moore–Teleman 2209.07471; Freed–Teleman 1806.00008 (Kramers–Wannier); Freed–Scheimbauer–Teleman 2601.05518 |
| Urs Schreiber | 3, 1, 4 | Sati–Schreiber 2603.22029 (centre as monodromy, Q₈ example); Corfield–Sati–Schreiber 2105.02871 (weight-system positivity); Sati–Schreiber 2311.11035 (Quantum and Reality) |
| Nir Lahav | 5, 2 | Lahav–Neemeh, Frontiers in Psychology 2022 (frame relativity); Lahav et al., Phys. Rev. E 2018 (local synchronization) |

## Read these first

1. **Freed, Moore, Teleman, "Topological symmetry in quantum field theory," arXiv:2209.07471.**
   - It is the sandwich itself: quiche, augmentation, and Kramers–Wannier as Dirichlet–Neumann exchange (Prop. 3.36), with the perfect-square test for duality defects (Examples 5.27, 5.30).
   - That test is the exact boundary in Path 1.
   - The exchange is the completion in Path 5.
   - Its gauging remark (gauging changes the boundary ρ, not the bulk σ) is step 6 of Path 3.
   - Read Freed–Teleman 2006.10200 §1 alongside it for the diagonal boundary that Path 2 cites.
2. **Sati and Schreiber, "Drinfeld Center as Quantum State Monodromy over Bloch Hamiltonians around Defects," arXiv:2603.22029.**
   - Its worked example is Obelisk's Q₈ as π₁(SO(3)/D₂).
   - Props. A.4 and A.8 give the centre's simple objects and fusion directly.
   - It is the shortest route into join 2 (Path 3). It also gives "is A an invariant" a precise meaning: whether a sector has a nontrivial conjugacy class.
3. **Woit, "Notes on Wick Rotation and Chiral Field Theories" (preliminary, 14 July 2026, math.columbia.edu/~woit/twistorunification/chiralwick-sketch.pdf).**
   - It makes positive energy into holomorphy on a half-plane, and Minkowski against Euclidean into a choice of conjugation.
   - These are the two halves of Path 4.
   - It is also the clearest statement of why the 2π comes from positivity and not from an antilinear structure.