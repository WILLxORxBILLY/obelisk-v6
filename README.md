# Obelisk

## What Obelisk is

Obelisk is a metric-free model of the boundary between two fields, built as the boundary of a SymTFT
sandwich and aimed at a fusion 2-category.

- Two fields and the boundary where they meet. That is the whole starting point.
- Metric-free at its core: the invariants use plus, minus and order. No distance, angle, measure or
  Hamiltonian is put in.
- Metric-free coordinates with scale-homogeneous meridians: `Primitives.lean` stipulates the
  ordered boundary `r = 1 − h` (slope 1 in its own unit); `ScaleGauge.lean` shows any
  single-meridian radial graph invariant under common dilation about `A` is a ray `φ(d) = m d`.
- Target sandwich architecture: joining the invariants to SymTFT sandwich data (cocycles,
  Lagrangian subgroups, fusion rules and non-invertible symmetry) via explicit stated choices in
  `core/ObeliskV6/Bridges/` and `ObeliskV6/Analysis/Substrate/`.
- Interior vs exterior reading: the interior is modeled with topological/group-cohomology data
  and the exterior with dynamical/observability models (`engine/arena/`, `Readings/Dynamics/`).
- The direction is a model of a fusion 2-category, with 3+1D non-invertible symmetry as the natural
  setting, and a fusion 3-category after it.
- The work that moves this forward joins the two descriptions of the one boundary: the invariants on one
  side, the sandwich data on the other. `OPEN.md` lists the joins still to be built.

## What is proved (11 December 2026)

The general theory is written out in [`THEORY.md`](THEORY.md): two axiom systems, one main theorem
and 102 corollaries, each tagged CLASSICAL (known, credited), JOIN (known pieces, new connection),
NEW (no source found) or CITED (rests on a cited hypothesis). The headline results, with the tag
THEORY.md gives them (module names are under `ObeliskV6.`):

- **The closed region comes from one quadratic form.** Two anticommuting dualities `X`, `Z`, positivity and
  one comparison with the state `ω` both dualities keep give the remainder `D = ρ − hω`, with
  `4 det D = (1 − h)² − x² − z²`. Every invariant of the locked file is a signature stratum of `D`:
  for `0 ≤ h ≤ 1`, the interior is `D` positive definite, the boundary `D` of rank one, the
  exterior `det D ≤ 0` below `A` (indefinite strictly outside, with cells additionally requiring
  normalized positive `ρ`, i.e. `r ≤ 1`), and the point A `D = 0` (`Bridges.FormBoundary`) [JOIN]. The chart itself is forced by mixing: a reading
  compatible with mixtures that respects the predicates, commutes with the swap and reads the axis
  as `ω` is the stated chart up to scale (`Bridges.ChartForced`) [JOIN, C86]. [Main theorem](THEORY.md#3-the-main-theorem)
- **3+1 and the Lorentz cone.** With `Y = iXZ` the same six biconditionals hold for the Hermitian
  remainder: the strata are the causal classes of Minkowski space and the boundary is the future
  light cone, a cone over a sphere (`Bridges.HermitianStrata`, `Bridges.HermitianBoundary`) [JOIN;
  the causal classes themselves, C12, CLASSICAL]. The light cone is also the null cone of the
  duality response (`Bridges.DualityResponse`, C14) [JOIN], and positive energy fixes its
  orientation (C17) [CITED]. [Section 4.2–4.3](THEORY.md#42-three-and-one)
- **One bit forces the Clifford relations and the round cone.** A port adds exactly one bit of
  collision entropy to a sector exactly when it compresses to zero there; one bit on every later
  sector plus the seed's second sector forces every pair of ports to anticommute, so the span is the
  spin factor with a round positive cone (`Analysis.Information.OneBitClifford`, `Bridges.Information.SeedClifford`)
  [JOIN, C38 and C72]. Conversely, a fair and private port raises the Rényi entropy of every integer
  order `α ≥ 2` by exactly one bit for every state of the sector (`Analysis.Information.RenyiFactor`). [C38, C72](THEORY.md#46-information)
- **Temperature is distance from `ω`, and the state is a boost.** An interior state (`0 ≤ r < 1`) of
  Bloch length `r` along a unit direction in the real `(x, z)` plane is the centre boosted by
  rapidity `artanh r`; its modular Hamiltonian is the boost generator, and its inverse temperature
  is its Hilbert distance `log((1 + r)/(1 − r))` from `ω`, equal to `2π` exactly at `r = tanh π`
  (`Analysis.Information.BoostTemperature`, `Analysis.Information.FormTemperature`) [JOIN, C44].
- **The stabiliser cut formula, one bit per crossing cell.** For a Lagrangian state on a cut, the
  entropy is half the number of independent crossing generators `dim L/(L_A + L_B)`, at most one bit
  per cell; matching `S = A/4ℓ_p²` sets the unit at `4 log 2` Planck areas by convention
  (`Analysis.Information.AreaLawN`, `Analysis.Information.CutBits`) [CLASSICAL, C23]. The vacuum is
  stationary on its support across every cut, and for a declared smooth crossing measure `N(ε)`
  (note: a differentiable integer count has `δN = 0`) the generalised entropy balance matches
  Jacobson's equilibrium (`Analysis.Information.EntanglementEquilibrium`) [CITED, T3].
- **Transport between cells, and curvature as holonomy.** Under the vector-preserving transport choice
  (`μ = 1`), cells sharing a port are joined by a unique determinant-one map: a star is flat, every
  triangle has holonomy `H² = −I`, and a square's trace is `−(x + 1/x)` in its cross-ratio `x`.
  Odd-loop `H² = −I` survives arbitrary nonzero link scales, while star and even-loop flatness depend
  on link calibration (`Bridges.PortTransport`, `Bridges.TransportScale`, `Bridges.SelfDualHolonomy`) [JOIN, C67].
- **Tunnelling: the forbidden region is the exterior stratum.** One step of the tight-binding wave
  equation keeps its own form; band, band edge and gap are its definite, degenerate and indefinite
  strata. One transmission law covers all three, and the tunnelling exponent is the growth rate of
  the Hilbert distance from `ω` (`Analysis.Tunnelling`) [JOIN, C74].
- **A 3+1D twist no abelian probe sees.** On `Q₈ × ℤ/2` the class `(x ∪ x ∪ y ∪ a)/2` is not a
  coboundary, yet is one on every abelian subgroup; under Décoppet's Morita criterion every abelian
  sub-sandwich is untwisted and the whole is not (`Bridges.QuaternionFourClass`) [JOIN + CITED, C76]. In
  2+1 the `Q₈` class is invisible to every abelian boundary and to every anyon twist, and seen only
  by the one boundary that gauges all of `Q₈` (`Bridges.QuaternionSandwich`) [CITED, see C63].
- **The sandwich data.** The sign of the two dualities is the 2-cocycle of the sandwich, its cup
  product is the 4-cocycle of a fusion 2-category datum (C26) [CITED], the degree-5 class is carried
  only by the pair (C28) [JOIN], and the spin boundary is the interior duality `XZ` (C27) [JOIN].
  [Section 4.5](THEORY.md#45-the-sandwich)
- **The sharp three-state memory boundary.** For `0 < a, b ≤ 1` and preparation contrast
  `0 ≤ λ ≤ 1/2`, a time-homogeneous three-state model carrying the two damped reflections `aS₀`,
  `bS₁` exists exactly when `a⁻² + b⁻² ≥ 4`, an exact iff (`Analysis.Memory.CommonMemory`,
  `Analysis.Memory.CommonMemorySuff`) [NEW, C65]. Without gates, over `ℚ`, three states hold the
  four preparations exactly up to contrast `2/3`, the BM-001 threshold
  (`Analysis.Memory.TriangleDiamond`) [JOIN, C64].
- **The memory invariant is a commutator square.** The two-gate invariant
  `𝓘(A, B) = tr([A, B]²)/(2 det(B − A))` is the commutator square over the separation of the gates;
  on two rank-one idempotents it is their transition probability, and its optimum `𝓘 = 1` forces
  `(AB)³ = I`, the standard representation of `S₃` (`Bridges.Information.MemoryInvariant`) [JOIN, C75]. The
  best two-gate design on the restricted domain `ab ≤ 1/√3`, `0 < λ ≤ ½` is reached only at
  contrast `½` (`Analysis.Memory.DesignGap`) [NEW, conditional on external certificates, C66]. The witness table with both retentions `3/4` is at distance exactly `λ(8 − √61)/24` from every
  admissible three-state model for contrast `0 < λ ≤ ½`, `(8 − √61)/48` at `λ = ½`; an equal-error model
  attains the lower bound. For other equal retentions only the lower bound is proved
  (`Analysis.Memory.OptimalWitness`, `Analysis.Memory.OptimalConstruction`) [NEW, C77].
- **Full contrast costs a Hadamard matrix.** `n + 1` classical states hold the `2n` full-contrast
  preparations of `n` anticommuting dualities exactly when a Hadamard matrix of order `n + 1` exists,
  and the model is forced; at `n = 3` its table is the toric code's braiding table, at `n = 7` the
  character table of `(ℤ/2)³` (`Analysis.Memory.HadamardStates`, `Analysis.Memory.HadamardToric`,
  `Analysis.Memory.HadamardSylvester`) [JOIN, C78].
- **The `k`-gon rule.** Two damped reflections at angle `π/m` are carried by an invariant regular
  `k`-gon whenever `𝓘 ≤ 4cos²(π/k)`, and this placement is the better one exactly in the window
  `k ≤ m ≤ 2k`; only sufficiency is proved (`Analysis.Information.MemoryPolygon`,
  `Analysis.Memory.PortCostWindow`) [JOIN, C80].
- **The parity Wyner value, for every `n`.** Wyner's common information of the noisy parity
  relation on `n` agents has a closed form for every `n` and every noise level, `n − 1` bits at the
  sharp relation (`Analysis.Games.ParityWyner`) [NEW, C68].
- **The signed cycle as a game.** Frustration is the classical defect, saturation the value, and
  CHSH is the negative square; the negative cycle, Mermin's game and the magic square share one
  obstruction (`Forms.SignedCycle`, `Bridges.Games.CycleGame`) [CLASSICAL, C59].
- **The magic square is the six gapped boundaries.** The six lines of the Mermin–Peres square are
  exactly the six bosonic Lagrangian subgroups of two cells, every boson lies on two of them, and
  the six boundary signs multiply to `−1`, the classical defect (`Bridges.Games.LagrangianSquare`)
  [JOIN, C61].
- **Divisibility is read by the cross-ratio.** A reading sees the flow of a change of directions as
  divisible when the ports separate its two directions, and as indivisible through a rational
  collapse when both lie on one side (`Bridges.ReadingShadow`, `Bridges.ReadingDivides`) [NEW, C47].
- **The diagonal.** A change of directions defeats every self-description exactly when it has no
  port; the interior duality `J = XZ` does, the boundary and the exterior dualities do not. On pairs
  of directions none does (`Forms.Diagonal`, `Forms.DiagonalPairs`) [CLASSICAL, C62].

This repository is the Lean 4 formalization. Every statement listed in [`WALL.md`](WALL.md) is checked by
the Lean kernel with at most the three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). [`THEORY.md`](THEORY.md) states the theory those statements make up. What is next to
build is in [`OPEN.md`](OPEN.md).

## What is here

- [`THEORY.md`](THEORY.md): the general theory, its axioms, its main theorem and its tagged
  corollaries, each with the Lean names that prove it.
- [`WALL.md`](WALL.md): every kernel-checked statement; [`OPEN.md`](OPEN.md): what is next and the
  routes already closed.

### `core/Obelisk/`: the invariants and theorems about them

Lean core only, no Mathlib.

- **`Primitives.lean`** is the locked file, carried from obelisk-v5; since then only its header comment has changed (SHA-256 `7bcdaf75…`,
  checked by `scripts/check_primitives.sh` on every run; changing it is the owner's decision).
  It defines a point `(r, θ, h)`, the point `A` at `r = 0`, `h = 1`, the closed region `C`
  (`InCone`), the interior field, the boundary `r = 1 − h` (slope 1: the boundary written in its
  own unit; no angle is imposed: see `ScaleGauge.lean` and `BaseNorm.lean`), the exterior field,
  the two setpoints of a point, and the two-setpoint rule for a cell. It uses plus, minus and order.
- **Theorems about the invariants.** These use plus, minus, times and order. None mentions a
  distance, an angle or a measure.
  - `ThreeOrders.lean`: read through its two setpoints `(x, y)`, a point is an exterior cell
    exactly when `0 < x ≤ y ≤ 1`, on the boundary when `0 < x = y ≤ 1`, in the interior when
    `0 ≤ y < x ≤ 1`.
  - `ImpliedBoundary.lean`: no cylinder is typed in. The two-setpoint rule gives `r ≤ 1` for
    every cell, and every point with `r = 1`, `0 ≤ h < 1` is a cell.
  - `Apex.lean`: `A` is the one point of each meridian of the closed region `C` that lies in neither field.
  - `Symmetry.lean`: any relabelling of `θ` keeps every predicate and commutes with the swap.
  - `Geometry.lean`, `DomainBoundary.lean`, `Contraction.lean`: the swap `Φ` of the two
    setpoints, the two fields and their boundary, and rescaling toward `A` (from obelisk-v5).
  - `SwapFields.lean`: functions on points under `Φ`. Any function splits into an even and an odd
    part; an odd function is zero on the boundary; two functions on the two sides glue freely; an
    even function is one function on the exterior side.
  - `Pairs.lean`, `EndpointKernel.lean`, `BandInversion.lean`: totals taken at the two setpoints
    do not fix how weight is paired between them. What they miss is spanned by
    `(n − 1)(n − 2) / 2` unit squares (from obelisk-v5).
  - `BaseNorm.lean`: the norm of the closed region `C`, built from `C` and depth alone, is
    `max(|D|, |v|/m)`. The two-setpoint rule cuts out its unit ball, the two arms have equal norm,
    and the swap of setpoint depths preserves it, at every slope. (v5 PR 69's hand proofs, now in
    Lean.)
  - `ScaleGauge.lean`: a single-meridian radial graph invariant under common dilation about `A` is
    a straight ray `φ(d) = φ(1)·d` (meridional homogeneity, not a derivation of a circular 3D cone
    from two fields alone). No slope and no angle is a property of
    it: in its own unit a boundary of any slope has the locked cells and the locked swap; the whole system is one copy of itself inside the cells with
    `y ≤ c`, for every `0 < c ≤ 1`.
  - `Plaquette.lean`: a reading on cells is zero around every unit square of cells exactly when
    it is a function of the radial setpoint plus a function of the vertical setpoint, which is
    exactly when the totals at the two setpoints fix it.
  - `SlopeFamily.lean`, `SlopeOne.lean`: the same construction at every slope `m`. The exchange
    of the two fields by the swap of setpoint depths holds at every slope. The statements that
    hold only at `m = 1` compare radius and depth in one shared unit, so they are about the unit,
    not the geometry.
  - `Recovery.lean`, `EndpointGains.lean`, `DualNorms.lean` (from obelisk-v5): a target is
    recovered from a reading exactly when it is constant on the reading's fibres; the
    endpoint-resolved 2×2 cross-ratio does not depend on unknown gains; the closed region `C` and
    the cylinder are the unit balls of two dual norms built from sums and maxima.
- **`Readings/`**: each file adds one thing the invariants do not give and says so in its first
  lines. Nothing else in `core/Obelisk/` may import them (`scripts/layers.py` checks this).
  - `Readings/Distance.lean` adds a squared distance in a meridian.
  - `Readings/Locality.lean` adds a Hamiltonian and a relation saying which sites touch. It
    proves that `k` commutators with a local Hamiltonian reach at most `k` steps, the exact core
    of the Lieb–Robinson bound.
  - `Readings/CellTouching.lean` applies it to cells. If cells touch when their setpoint
    intervals meet, or when they share a setpoint depth, every two cells are two steps apart and
    the commutator cone says nothing after two commutators. With a chosen scale (grid levels) the
    commutator cone is real: one level per commutator.
  - `Readings/ScaleCone.lean`: if cells touch when their setpoint depths are within a fixed
    ratio `ρ`, the rule is unchanged by every rescaling toward `A`, and `k` commutators reach at
    most a factor `ρ ^ k` in depth. A commutator cone in scale; `A` is infinitely many steps away.
  - `Readings/PermanentCone.lean` adds the 2 × 2 permanent: `perm(J + t) = 2 + 2(s² − p² − q²)`
    for the unit square `s` and the two profiles `p, q`. Read on a point, it is above 2 exactly in
    the interior, equal to 2 exactly on the boundary, below 2 exactly outside, and `perm − 2` is
    odd under the swap.
  - `Readings/MatrixChart.lean` adds the chart `M = [[t + x, y], [y, t − x]]` with `t = 1 − h`,
    `x² + y² = r²`. `det M = t² − x² − y²` (even pairing minus odd pairing) equals
    `(perm(J + t) − 2)/2`. It is positive exactly in the interior, zero exactly on the boundary,
    negative exactly outside, and the swap negates it. `M = 0` exactly at `t = x = y = 0`.
  - `Readings/Block.lean` selects the table `[[1 − h, r], [r, 1 − h]]` for a point and defines
    `bethe = max(ad, bc)` (proof that this is the Bethe permanent: `ObeliskV6/Analysis/Bethe*.lean`, not imported).
    `2 · det = permAt − 2`; the swap is the column swap (keeps perm and bethe, negates det);
    `bethe = (1 − h)²` inside, `r²` on cells; `perm = 2 · bethe` exactly on the boundary; under
    `contract c` perm, bethe and det scale by `c²`. With the (2, 2) forms, the unit-square
    determinant rival, the two swaps of the alternating form and the two-generator Clifford cone.
  - **From obelisk-v5, carried unchanged** (each file's first lines say what it adds): weights
    and pooled readings (`Hierarchy`, `Obstructions`, `MirrorQuotient`); the order-8 reflection
    group of the signed meridian (`MeridianSymmetry`); blindness that lasts under a step law
    (`BlindEvolution`); a transport law (`FiniteTransport`, `Counterexamples`); v1's walk and
    arrivals (`Walk`); volume and density (`SurfaceReading`, `VolumeLaws`, `InteriorGradients`);
    a Euclidean metric (`SlopeMetric`, `FortyFive`, `ArchimedesChart`, `SmoothFold`); the qubit
    reading (`BlochHalfBall`); heat and wave laws with a sealed boundary (`SealedApex`,
    `SealedJordan`, `FoldKernel`, `EqualHalfGrid`, `PairFold`, `SetpointSignal`); operator
    identities (`MirrorCoupling`, `Ceiling`, `BandIdentity`); the sandwich non-invertibility and
    spectator theorems (`NonInvertibility`, `Spectator`); level sets of the permanent near `J`
    (`PermanentLevel`); walk parity for cube and mirror edges (`EdgeParity`, from v5 branch
    `codex/edge-parity`); the first returned arrival (`ReturnedArrival`, from the 5–6 December 2026
    research folder `obelisk-2031-research-2026-12-05` (literal original folder name)); weighted Huang matrices on the n-cube (`CliffordCube`, from an uncommitted
    Codex worktree `codex/clifford-cone`; no join to the invariants is claimed). v5's vocabulary (`wall`, `sealed`, `45°`) stays in those files as v5's.
  - **New in v6:** the setpoint counterexample in general form (`SetpointPairing`): two admissible
    preparations with the same endpoint record and different pairings, and no label. A concrete
    case was already in `Counterexamples` (`fourBin_paired_pooled_witness`). With pairings read as
    configurations of cells, these limit `NonInvertibility` to fusion-rule models. Also new in v6:
    the scale-free joint volume-and-orientation reading (`JointReading`, Keying A `ε_θ`); exact
    border-hook and null-plane permanent identities (`NullPermanent`); all-`n = 4m`, all-finite-`g`
    order-2 product-channel separation and flat tie (`ProductChannel`, propositions `P1–P3` and
    Check R); and general-`n` Krylov observability, 1D core ring-chain 2-adic coprimality `(M-ring)`,
    outer-ring Schur reduction `(PBH-S)`, unconditional all-`n ≥ 2` single-sheet PBH closure for
    both `sheetLE` and `sheetLIT`, and the two-sheet joint PBH reduction eliminating simplicity
    `(S1)` (`Observability`, `RingChains`, `ConeReductions`, `ConeSpectralPBH`, `ConePBHClosure`,
    `ConeJointPBH`).
  - **`Readings/Pairing/`**, from the v5 locality workspace (kept unbuilt on branch
    `archive/arkenos-locality` until now): cells as sites touching by a ratio `ρ`, a concrete
    Pauli instance of the locality axioms, cell configurations as endpoint singlet states, the
    proof that no Hermitian operator implements the `ρ`-gated swap, value-window exchange and its
    light cone, the constrained chain, the Majorana and singlet pairing models and the map that
    cannot link them, spectator lemmas and their counter-instances.
  - `Readings/CellPermanent.lean` adds the permanent. On the cells, the second-order term of
    `perm(J + t)` has exactly two independent null directions for every `n ≥ 3`
    (`CellRadical.lean`): the row of cells nearest `A` (total `1`), and the hook (total `0`). The
    hook lives on that row and the column on the cylinder, with `+1` and `−1` at the two ends of the
    boundary; it is the only null direction among tables of total zero.

### `core/ObeliskV6/`: the sandwich side

Layers `Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges`, Lean core only. These build
the data of the sandwich: cocycles that are not coboundaries, Lagrangian subgroups of small metric
groups, the Ising fusion ring, the hexagon equations, and others, each traced to its source. [`lemmas/README.md`](lemmas/README.md) indexes them by lemma number and
[`lemmas/DEFINITIONS.md`](lemmas/DEFINITIONS.md) quotes a source for each technical term.

**Where the two sides are joined.** The modules under `core/ObeliskV6/Bridges/` (230 modules;
exact live totals in `WALL.md`) join these layers to the invariants, each by a choice or hypothesis it states, and `ObeliskV6/Analysis/Substrate/` joins them
to the emergent boundary: the law of the boundary is the operators on the pairing space of the Ising
line (`PairingSpace`), with the fusion rules and the change of pairing inside it, and the same for
any line with two fusion channels is under way (`PairingMirrors`). More joins are the main work
ahead:

- `Bridges/Meridian.lean` chooses `n` setpoint levels on one meridian. On that grid the exterior
  cells are the pairs `a ≤ b`, the boundary is `a = b`, the interior is `b < a`, and the swap is
  the transpose.
- `Bridges/CellKernel.lean` uses the same grid. On its cells, what the totals at the two
  setpoints miss is a sum of `(n − 1)(n − 2) / 2` unit squares, against `(n − 1)²` on the full
  square without the cell rule.
- `Bridges/Exchange.lean` chooses a labelling of those grid points by `ℤ/n ⊕ ℤ/n`. Under it the
  exchange of `Forms/Orthogonal.lean` is the swap, and the boundary is the diagonal, which is
  not a Lagrangian subgroup. At `n = 2` it is exactly the one spin Lagrangian (`q` takes the
  values `0` and `1/2` on it), the form of a boundary at which the fermion condenses (a reading;
  the physics is cited). The invariants give order only and no group law, so this labelling
  is a choice.
- `Bridges/IsingExchange.lean` places the grade-1 component of the Ising fusion ring at the `e ↔ m`
  exchange under the cited hypothesis `Cited.ENO.GradeOneClass`.
- `Bridges/PermanentBridge.lean` connects `Obelisk.Readings.NullPermanent`'s border-hook Laplace
  expansion directly to `ObeliskV6.Tables.perm`.

### `ObeliskV6/Analysis/`: real analysis on Mathlib

The one layer that may import Mathlib and Physlib.

- The Bethe permanent: `Bethe`, `BetheN`, `BetheBlock`, `BetheCycle`, `BetheCited`. The ratio
  `per/bethe` reaches `√2ⁿ` exactly when `M(A)` is `n/2` disjoint 2×2 blocks with `ad = bc`; the
  "only if" direction and the stability theorem take Narang–Perkins Lemma 4.5 as a named
  hypothesis. Scripts and searches for L-gct-086: [`research/l-gct-086/`](research/l-gct-086/).
- `FoldBit` and `LogBarrier`: readings in a chosen qubit chart and a chosen barrier.
- `Information/` (46 modules): entropy and the boundary. The one-bit theorems (`OneBitClifford`,
  `OneBitBarrier`, `RenyiFactor`), the Hilbert distance and the boost temperature (`HilbertDisk`,
  `BoostTemperature`, `FormTemperature`), the area law and one bit per crossing cell (`AreaLawN`,
  `StabiliserReduction`, `CutBits`), the first law and entanglement equilibrium (`FirstLaw`,
  `EntanglementEquilibrium`, `EquilibriumCited`, `FiniteWedge`), the fold as the condensation defect
  (`FoldChannel`), seam cells and Markov cuts (`SeamShannon`, `MarkovCut`), lumpability as an
  entropy equality (`LumpEntropy`).
- `Memory/` (39 modules): the classical memory of the four preparations. `TriangleDiamond` (three
  states hold the rational diamond exactly up to `2/3`), `CommonMemory` and `CommonMemorySuff`
  (for `0 ≤ λ ≤ 1/2`, three states carry both gates exactly when `a⁻² + b⁻² ≥ 4`), `BoundaryMemory` and `DesignGap` (the best two-gate
  design, given its computer-assisted certificates in `engine/memory`).
- `Games/` (17 modules): Kelly betting on shared ports (`PortKelly`, `SharedPortKelly`), the parity
  Wyner value for every `n` (`ParityWyner`, `ParityWynerTangent`), communication bounds
  (`Communication`), records of permitted readings (`PortRecords`), the replicator and rigidity.
- `Tunnelling`: the tight-binding step's own form, its three strata (band, edge, gap), the
  transmission law across them and the tunnelling exponent as the growth rate of the Hilbert
  distance from `ω`.
- `Substrate/` (38 modules; among them `Quadratic`, `Form`, `FormalReality`, `SpinFactor`, `Metric`,
  `Spectral`, `Setpoints`, `Polarity`, `Dual`, `Circular`, `Volumes`, `AutDimension`,
  `PrimitivesBridge`, and the pairing-space modules `PairingSpace`, `PairingClifford`,
  `PairingMirrors`, `Harmonic`): metric-free quadratic emergence over `ℝ`. From a formally real quadratic
  multiplication law `x ∘ x = 2τ(x) x − q(x) e` alone (or from the pure subspace condition
  `x ∘ x ∈ ℝ e + ℝ x` with `e ≠ 0`, `SubspaceQuadraticLaw.toQuadraticLaw`), derives the
  positive-definite trace inner product and operator-trace identity `Tr(L_{x ∘ y}) = dim E · metric`
  (`leftTraceForm = Tr(L_{x ∘ y})` at `dim E = 3`), spectral idempotents with
  `cos² θ = 1/2` in the derived metric (`unit_idempotent_cos_sq`), equal-length orthogonal exterior setpoint arms
  (`setpoint_arm_norm_sq`, `setpoint_arm_orthogonal`), arbitrary-dimension convex polarity
  `CylinderBall = (ConeBall)°` (`cylinder_iff_polar`), flat lateral unrolling (`coneChart_flat`,
  `cylinderChart_flat`), `Aut₁(J) ≃* SO(ker τ)` and dimension forcing `dim(ker τ) = 2, dim E = 3`
  from nontrivial abelian `Aut₁(J)` (`autOneEquivSpecialOrth`,
  `finrank_eq_three_of_autOne_nontrivial_abelian`), non-vacuity and `MeasureTheory` `1 : 2 : 3`
  volumes (`π/3, 2π/3, π`) on `Spin3` (`spin3Law_formallyReal`, `derived_volume_1_2_3`), and the
  explicit meridian chart centred at the point `A`, joining `core/Obelisk/Primitives.lean` to `Obelisk.Substrate`
  (`meridianField_swap_eq_mul`: `Obelisk.swap = L(μ θ)`, spectral sign classification of
  `InInterior` / `OnLateralInterface` / `IsCell` / `InStrictExterior`, and the `ℓ₁` cross-meridian
  bilinearity no-go `no_bilinear_mul_for_l1PlanewiseSquare`).

### `archive/`: the Lean of obelisk v1 and obelisk-v3

The archive is its own Lake package (`obelisk_archive`, library `ObeliskArchive`), outside the
live build and checked weekly and on change (`python3 -m tools.obelisk gate archive`). Its
results are listed in `archive/PROVED-archive.md`.

- `archive/ObeliskArchive/V1/`: the Lean of obelisk v1 (`obelisk-theory`, `theory/proofs/lean/Obelisk`), 115 modules,
  namespace `ObeliskV1`, including the five modules of v1 branch `claude/polarity-axes-488038`.
  Proofs unchanged except local fixes for Lean 4.36; quotations of the owner in comments are
  replaced by a marker. v1 has its own geometry; nothing there is stated on the invariants.
- `archive/ObeliskArchive/V3/`: the Lean of obelisk-v3 (`lean/Canon`, `lean/Lenses`, `lean/Mathlib/ObeliskMathlib`),
  38 modules (two from v3's open PR #21: `Canon/LogChart`, `ApexLadder`), namespaces `ObeliskV3`
  and `ObeliskV3M`, proofs unchanged except local fixes for
  the newer Mathlib. v3 has its own geometry; nothing there is stated on `core/Obelisk/Primitives.lean`.

### `engine/` and `research/`: executable certificates and catalogues, not Lean

- [`engine/arena/`](engine/arena/): zero-dependency exact `Fraction` and modular Krylov transport,
  product-channel, observability, PBH Schur, and all-`g` certificate suite (`check_certs.py` runs
  inside `scripts/check.sh`), with matched rival and null controls.
- [`engine/memory/`](engine/memory/): the boundary-memory reports BM-009 and BM-010 (rational dual
  certificates for the balanced and the global two-gate design optimum, replayed with every pinned
  hash), the four rational certificates of the `2/3` triangle threshold, and independent checks
  with null controls. Computer-assisted, not Lean.
- [`engine/dynamics/`](engine/dynamics/), [`engine/games/`](engine/games/),
  [`engine/information/`](engine/information/), [`engine/sandwich/`](engine/sandwich/) and
  `engine/emergence/`: exact `Fraction` certificates for divisibility and shadows, games, the
  information results, gapped boundaries as codes, and the geometry read off one binary form.
- [`engine/unitary/`](engine/unitary/) and [`engine/seam/`](engine/seam/): `ApexReference` unitary
  system, Wilczek–Zee holonomy probe, 1+1D Dirac/wave runners, and free-fermion scattering
  scripts.
- [`research/code-boundaries/`](research/code-boundaries/): exact classification of two- and
  four-block odd self-dual codes over `ℤ/4` (with Orbit 475's all-weight Witten index `Z₁₁ = 288`
  proved in Lean at `core/ObeliskV6/Forms/SpinOrbit475.lean`).
- [`research/l-gct-086/`](research/l-gct-086/): exact checks and the numerical searches for
  4×4 level spaces.
- [`research/cone-lattice-deficit/`](research/cone-lattice-deficit/): lattice points in a rational
  cone lose `kappa(a) T^(3/2)` against the volume; the angle with the largest loss depends on the
  lattice (computed, with an independent re-check; not proved).

## Using the core without Mathlib

`core/` is a Lake package of its own, `obelisk`. It requires nothing: `core/Obelisk/` and the layers
`Sums` to `Bridges` of `core/ObeliskV6/` import only Lean core. Another Lean project depends on it with

```
[[require]]
name = "obelisk"
git = "https://github.com/WILLxORxBILLY/obelisk-v6.git"
rev = "<a commit>"
subDir = "core"
```

and `import Obelisk`, which imports every module of the package. `ObeliskV6/Analysis/` (on Mathlib),
the smoke test and the blueprint are in the root package, which requires `core/` by path. Module names
do not say which package a module is in: `ObeliskV6.Forms.BinaryForm` is `core/ObeliskV6/Forms/BinaryForm.lean`.

## Checking it

```
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get      # prebuilt Mathlib, used by ObeliskV6/Analysis/ (213 modules) and the smoke test
(cd core && lake build) # the core package alone: no Mathlib needed
bash scripts/check.sh   # hash lock, layer order, build of both packages with their guard files, source audit
```

The guard files (`core/Guardrails/` and `Guardrails/`, one for each module) hold the exact statement
and axiom list of every result; `lake build` fails if one changes. `WALL.md` is generated from them. [`SCAFFOLD.md`](SCAFFOLD.md) describes the tools.
