# OPEN: what is not built

`WALL.md` lists what is proved. This file lists what is not. Each item names the module whose
header says the same.

## Between the primitives and the cited mathematics
- No theorem identifies an object of `ObeliskV6/` (a cocycle, a Lagrangian subgroup, a fusion
  ring) with an object of `Obelisk/`. The two files that join the libraries do it under a stated
  choice: `Bridges.Meridian` (a grid of levels on one meridian) and `Bridges.Exchange` (a labelling
  of grid points by `ℤ/n ⊕ ℤ/n`). The primitives give order and no group law.
- Under that labelling the boundary is the diagonal and is not a Lagrangian subgroup
  (`Bridges.Exchange.diagonal_not_isotropic`). So "a Lagrangian subgroup is a way the two fields
  meet" is not a theorem here, and under this labelling it is false of the boundary itself. At
  `n = 2` the diagonal is exactly the one *spin* Lagrangian (`q` is `0` and `1/2` on it;
  `Bridges.Exchange.boundary_is_spin_lagrangian`, `Forms.Bilinear.spin_Z2`). Reading, not proved:
  the boundary has the form of the gapped boundary at which the fermion condenses (cited,
  Aasen–Lake–Walker arXiv:1709.01941). For `n ≥ 3` the diagonal is not a spin Lagrangian either
  (`diagonal_not_spin`).
- `Bridges.CellKernel` joins the grid to `Obelisk.EndpointKernel`: on the cells of the grid, what
  the totals at the two setpoints miss is `(n − 1)(n − 2) / 2` unit squares. It is not joined to
  `ObeliskV6.Tables`, whose split is on the full square; the two counts are compared in the
  module header, not in a theorem.

## About the primitives
- `Obelisk.Readings.CellPermanent` and `CellRadical` prove that on tables of total zero on the
  cells, the null directions of `σ₂` are exactly the multiples of `hook`, for every `n ≥ 3`, and
  that over all tables on the cells they are exactly the combinations of `topRow` and `hook`. The
  signs `(n−1)(n−2)/2 + 1` positive and `2n − 4` negative are computed exactly for `n = 3, …, 7`
  and not proved.
- Not in Lean (computed exactly for `n = 3, …, 7`, and by a short hand argument for every `n`):
  `perm(J + s·hook + u·topRow) = n! + u·(n − 1)!`. So every `σ_k` with `k ≥ 2` vanishes on the
  whole null space of `σ₂` on the cells. Hand argument: both tables live on row 0 and the last
  column (the cells nearest `A` and the cells on the cylinder), so a matching uses at most two of
  their entries, and `σ₂` of such a table is (row-0 sum without the last column) × (last-column
  sum without row 0), whose first factor is 0. The tables on row 0 and the last column with total
  0 and that first factor 0 form a family of dimension `2n − 3`: the "hook" family of the
  level-space work on L-gct-086 (see "Bethe permanent and L-gct-086" below).
- `Obelisk.Readings.CellTouching` tries the touching rules that use only the setpoints (intervals
  meet; a shared setpoint depth). Under both, every two cells are two steps apart, so the
  commutator cone says nothing after two commutators. A cone exists once a scale is chosen:
  grid levels (`grid_cone_commutes`), or a touching ratio `ρ` (`Obelisk.Readings.ScaleCone`).
  The ratio rule removes no cell, is unchanged by every rescaling toward `A` (the continuous
  family, no discrete levels), and gives a cone in scale: `k` commutators reach at most a factor
  `ρ ^ k` in each setpoint depth, so `A` is reached in no finite number of steps. The value of
  `ρ` is not given by the primitives.
- `Obelisk.SwapFields` is stated for fields on all points. It is not restricted to the cone and
  the cells, and says nothing about which fields occur.
- `Obelisk.ScaleGauge` derives the ray shape of the boundary from invariance under rescaling about
  `A`. It takes the boundary as a graph `r = φ(d)` over depth, one per meridian. It does not
  derive why there is a boundary, nor the invariance itself: that is the reading of `A` as the
  centre of a scale gauge.
- The rescalings form a continuous family (`contract c`, `0 < c ≤ 1`). A fixed factor (for
  example `1/2`) gives shells by powers of that factor. One factor gives self-similarity, not a
  fractal with a non-integer dimension; that would need two or more contractions. Nothing here
  chooses between a fixed factor and the continuous family.
- `Obelisk.Symmetry` shows every relabelling of `θ` preserves every predicate and commutes with
  the swap. No theorem relates different meridians beyond that.
- v5 PR 69's `metric-free-core.md`: statements 1 to 5 are in Lean (`Obelisk.BaseNorm`,
  `Obelisk.ScaleGauge`). Statement 6 (volume ratios) needs measure and is not. Statement 7 (a
  Euclidean metric from the log-barrier): `Analysis.LogBarrier` proves only that at unit slope the
  second partials of `−log(D² − r²)` at `(1, 0)` form `2 · I`. Not proved: the Fréchet Hessian,
  any other point, and that this Hessian is the cone's metric. The v5 file was not read.
- Every Lean file of obelisk-v5 `main` (`cfbdb4f`) is now here, with the Lean files of v5 PRs #70
  and #71, of the branch `claude/project-thread-m20e8n`, and of the v5 locality workspace
  (`Readings/Pairing/`; see `README.md`). Still not here: the v3 footprint coupling, and every
  Lean file of obelisk-v1 to v3 that v5 did not carry (v1 `TheWall.lean`, `FoldBridge.lean`,
  `StokesCone`, `FoldClosure`, `ShadowKernel.lean`, `ConeStateSpace.lean`; v3 `QubitChart.lean`,
  `PolarBridge.lean`, `TheoremR1AndAdjoint.lean`, `GramChart.lean`, `ReciprocalObserver.lean`,
  `MediatedAcquisition.lean`, `FortyFive.lean`, `StokesMatrix.lean`, `GapSelection.lean`,
  `FourChannels.lean`, `ShannonCells.lean`, `TotalsAndPairings.lean`). Those repositories are not
  reachable from here.

## Analysis: the Bethe permanent
- Proved: the Bethe permanent of an `n × n` matrix and its existence (`BetheN`); the support lemma
  and deletion off `M(A)`; relabelling; block multiplicativity of `per` and `bethe`; Theorem A,
  "if" (`BetheBlock.perm_eq_two_pow_mul_bethe`); the cycle lemma and `bethe = max(w₁, w₂)` on a
  single cycle (`BetheCycle`). The 2×2 pieces are in `Bethe`. The symmetric block
  `D·I + r(cos θ σ_z + sin θ σ_x)` has `ad − bc = D² − r²`: equal weights exactly on the cone
  `r = ±D`, a cone in the plane of the matrix's own entries, not the boundary of `Obelisk`.
- Proved with one cited hypothesis, `BetheCited.NarangPerkins45` (Narang–Perkins
  arXiv:2608.31061, Lemma 4.5): Theorem A, "only if"
  (`perm_eq_two_pow_mul_bethe_only_if`), and Theorem B (`block_angle_stability`). The block-angle
  bound on one `C₄`-component (`angle_of_C4`) needs no hypothesis.
- Not stated: Anari arXiv:2608.28031, Lemmas 8–9. The proofs above do not use them.
- The Lean statement of Lemma 4.5 asks `c < √2`, and reads `per_B` as `bethe` (support restricted
  to `supp A`); see the module header. The paper's text was read through a tool that limits
  verbatim quotes, so the header gives a close paraphrase.
- Not in Lean: the permanent of a single cycle.
## Readings in Analysis
- `Analysis.FoldBit` chooses the qubit chart: a site `(x, y)` is `(I + x Z + √(y² − x²) X)/2`.
  The primitives do not give this chart; nothing here says it is the right one or the only one.
  The fold `(ρ + Z ρ Z)/2` sends the site `(x, y)` to `(x, x)`. Proved: the loss
  `h₂((1+x)/2) − h₂((1+y)/2)` is `≥ 0`, is `0` only at `x = y`, is `< log 2` for `0 < x`, and has
  zero cell mass; the matrix facts and the eigenvalues `(1 ± y)/2`. Not in Lean: von Neumann
  entropy. That the loss is the entropy the fold adds is the standard qubit identity, not a
  theorem here. The two numeric values (`0.143156` and `0.176398` bits) are a check in the module
  header, not theorems.

## Cited, taken as a hypothesis
- `Bridges.IsingExchange.N_sits_at_exchange` takes `Cited.ENO.GradeOneClass`. Not in Lean: the
  Ising fusion category, its ℤ/2 grading, and the grade-1 component as an invertible bimodule
  category (ENO arXiv:0909.3140v2, Section 6, Cor. 1.2, Prop. 10.8, Ex. 9.4).

## Checked for small cases only
- `Forms.Hyperbolic`: each `L_d` has `n` elements, and every Lagrangian subgroup is an `L_d`:
  `n ≤ 7`. For general `n` the second is `Cited.ENO.Prop_10_3_cyclic` (ENO Prop. 10.3). The first
  has no proof and no citation for general `n`.
- `Forms.PrimeSquare`: one Lagrangian subgroup of `(ℤ/p², kx²/p²)`: `p = 3, 5, 7`.
- `Fusion.TermCount`: `#Hom(ℤ/m, ℤ/N) = gcd(m, N)`: `m, N ≤ 12`. The one-term rule: 8 homology
  types, `N = 2, 3`.
- `Cocycles.Hexagon`: no braiding for `h` on ℤ/3. For other odd `n`: not proved.

## Cited, with no Lean statement
- `Cocycles.Cyclic`: that `h` generates `H³(ℤ/n, U(1))`.
- `Cocycles.Z3`: that `h` is the boundary associator of Kapustin–Saulina §5.3.
- `Cocycles.Z2xZ2`: that a class in `H⁴(BG, ℂ×)` is one of the data of a fusion 2-category.
- `Cocycles.BraidedZ2`: completeness up to braided equivalence (DGNO Prop. 2.41); the string-end
  reading (arXiv:2208.07865).
- `Cocycles.Hexagon`: the hexagon axioms (DGNO §1.1). The scalar form used here has no citation.
- `Forms.Mu4`: the identification of the 32, 16, 4 with bimodules (BDSY Lemmas 4.2.4, 4.2.5).
- `Fusion.Convolution`, `Fusion.TermCount`: the KOZ fusion rule (arXiv:2209.11062, eq. 5.13–5.14);
  `H₂(M; ℤ_N) ≅ Hom(H₁(M), ℤ_N)` and the homology of each space (Hatcher).
- Of these papers, only ENO was read in the session that built `Cited/`. The other quotations
  come from the lemma headers as they were.

## Argued, not proved
- `Tables`: the signature of `Q` on the whole space; permutation invariance of the permanent.
- `Fusion.TermCount`: the one-term rule for every `N ≥ 2`.

## Structure
- Two more sums beside `Sums.S`: `Tables.S` (over `Int`; `Tables.S_eq_Sums` states they are
  equal) and `Fusion.Convolution.S` (weaker assumptions). `Cocycles.Hexagon.hex2` repeats
  `Cocycles.BraidedZ2.hexOK` in another encoding.
- The blueprint chapters follow the layers of `ObeliskV6/`. `Obelisk/` has no blueprint chapter.
- The guard files were generated by scripts that are not in the repository. A generator for the
  Bethe modules exists outside it; as written, it rewrites the whole of `Guardrails/Analysis.lean`
  from the Bethe modules only and would drop the entries of `FoldBit` and `LogBarrier`.
- The same fact under two names: `Readings.Block` and `Readings.MatrixChart` both give
  `2 · det = permAt − 2`; `Readings.Block.tie_iff_det_zero` and `Analysis.Bethe.ratio_eq_two_iff`
  both state the 2×2 tie.

## Not yet carried into this repository

Results, candidates and questions from obelisk-v1 to v5, the v5 research notes and the open pull
requests. Nothing here is proved in this repository unless a module is named. Tags: *cited*
(established mathematics), *candidate* (a formal candidate bridge), *reading*.

### Symmetry and fusion
- The Pontryagin-square / discrete-theta data of the walls (Lagrangian subgroups of `A ⊕ Â`).
  Only the counts are here (`Forms.Hyperbolic`, `Forms.Bilinear`).
- The signed swap `(a, α) ↦ (α, −a)` and the plain swap are in `Readings.Block` for one copy of
  `ℤ/n`. For a general finite abelian `A`: not done.
- Chirality: `Cocycles.Z3.mirror_not_relabelling` proves `h` and `−h` are different classes not
  related by any relabelling, for `n = 3`. For general `n` (a relabelling `a ↦ ka` multiplies the
  class by `k²`, *cited*): not done.
- PR #3 (open): "the label sector is the open constrained chain; end response". It computes when
  and how much a local write at one end is felt at the other (kernel-checked for `L ≤ 7`), the
  only computed local-Hamiltonian response so far. Its allowed band comes from a ratio rule
  (`ρ = 2`); its file name collides with Lemma 8.
- PR #2 (open, Python): spin boundaries as self-dual codes in `(ℤ/4)^{2d}`; two supersymmetric
  boundaries compared; *candidate*: the junction of two boundaries `C, D` has squared size
  `4^d / |C ∩ D|`, which is 2 for the pair studied, the squared size of `N` in Lemma 3. Its source
  paper (arXiv:2612.06187) was not read here.
- A fermion target with a checkable count (arXiv:2011.11165: one boson-only order and two
  fermion-only orders), cited only on the PR #3 branch.
- *Candidate*: if the cone continued past `A`, the mirror would become a two-branch line of
  quantum dimension 2 (Bhardwaj–Tachikawa, §5.3, as read in the v5 notes). The group theory it
  rests on is in Lean (`Readings.MeridianSymmetry`: the order-8 reflection group, the half-turn
  subgroup not normal, the three double cosets of sizes 2, 2, 4); the line itself is not.
- Bulk from boundary through the enriched centre (arXiv:2606.19137), and the question whether two
  histories with the same seam shape that a later probe tells apart are the same state.
- The entropic order parameter of JHEP06(2026)083. Its fusion data is cited in `Fusion.Ising` and
  `Cocycles.Hexagon`; the entropic part is not used.

### Locality and dynamics
- Lieb–Robinson on the fields. `Readings.Locality` and `Readings.CellTouching` are about cells.
  The analytic bound for a given interaction graph (*cited*: Lieb–Robinson; Hastings) is not in
  Lean. Which graph the fields give is open: the setpoint-only rules give no cone
  (`CellTouching`); a ratio rule gives one (`ScaleCone`). *Candidate*: `ρ` is a unit of the
  scale gauge, as the slope is, and not a free parameter.
- No law of time is recorded (unitary or heat).

### Readings that need a metric or a measure
- The interface turns by `(2 − √2)π` once round the axis, concentrated at `A`; the two holonomy
  axes (surface normal, generator) agree exactly at slope 1. *Candidate*: this is the number in
  "`A` as a gauge". Rival: a flat ring with a flux at `A`, separated by the spacing of exponents.
- At `A`: solid-angle ratio `1 + √2` between the two fields; the contact at `A` reflects with
  amplitude `tan(π/8)` (`R² = 3 − 2√2`); scaling exponents `4.40533, 8.44711`.
- The cone from the gradient of the boundary: `xz` carries zero flux through `x² + y² = k²z²`
  exactly when `k² = 1`. Now in Lean as a reading (`Readings.SealedJordan.only_unit_law_seals`,
  `sealed_iff`; v5 PR 71). Not shown: that a boundary which seals some mode must be a cone.
- Volume laws: `(1 − h)/r` uniform on the exterior cells (so `−log` of it is `Exp(1)`); slice
  areas and `cone : exterior : cylinder = 1 : 2 : 3`; departure density `π(1 − d²)`; exterior
  centroid. Now in Lean as a reading (`Readings.VolumeLaws`), except the `Exp(1)` form.
- The cell measure: `y dx dy`, or `du dv/(v − u)²`. The second is unchanged by rescaling toward
  `A`, the first picks up `c³`.
- Real or complex entries: real symmetric 2×2 (as in `Readings.MatrixChart`) or Hermitian 2×2,
  whose determinant is the `3+1` Minkowski form.

### Fold and information
- The fold as `|M|` in the matrix chart; the folded heat table is indivisible (Barandes's sense);
  no partner split makes the fold Markov, and the residual is a difference of inverse-square
  potentials; the two exceptions are weight `r²` and angular order `1/2` (a sign flip once round
  the axis).
- `Analysis.FoldBit`'s loss is the relative entropy of coherence in the `Z` basis (*cited*:
  Baumgratz–Cramer–Plenio 2014). *Candidate* readings: Landauer cost of erasing coherence (Singh
  et al. arXiv:1506.08186); entropic uncertainty (Korzekwa et al. 2014).
- The decision dictionary: an exterior cell as a binary decision problem (Helstrom); the boundary
  as where measuring and guessing tie; `Obelisk.BaseNorm`'s `max(|D|, r)` as half the trace norm
  of the matrix chart. *Candidate*, not stated in Lean.
- Kinematic space (Czech et al., arXiv:1505.05515) already has intervals as points, the two null
  arms and the mixed second difference (`Obelisk.Plaquette`, `Obelisk.BandInversion`). What it
  does not have: the fold as a conditional expectation (`Analysis.FoldBit`), a cone norm that is
  not quadratic (`Obelisk.BaseNorm`), a cone that is an output (`Obelisk.ScaleGauge`), and a
  topological interior (not here).

### Statements about the primitives from obelisk-v1 to v3 (no metric needed)
- Now in Lean (carried from v5): recovery on fibres (`Obelisk.Recovery`), blindness that lasts
  (`Readings.BlindEvolution`), the gain-free cross-ratio (`Obelisk.EndpointGains`), the dual
  norms (`Obelisk.DualNorms`), the interior-gradient change (`Readings.InteriorGradients`), the
  volume laws and Archimedes (`Readings.VolumeLaws`), the sealed `xz` mode
  (`Readings.SealedJordan`, `Readings.SealedApex`).
- Crossings plus nestings depend only on the two endpoint lists; crossing minus nesting vanishes
  for every product density on the staircase.
- The flat fold law with half-weight boundary cells (v1 `TheWall.lean`; false with whole cells).
- The mirror as a sheared swap of boundary data, the shear set by ring weight; pooled readings
  separate pairings only through ring weight.
- Which cells act on the interior (activation).

### Bethe permanent and L-gct-086
- The 4×4 bound "every complex level space has dimension ≤ 5": open in four cases `r = 0, …, 3`
  (`r = dim(L ∩ DC)`). About 27,000 numerical searches found no 6-dimensional space; `r = 2, 3`
  are weakly tested. Suggested route: sharpen the special-element argument of L_gct_214.
- The `2n − 3` families: level for every `n`, and maximal beyond `n = 5`.
- The permanent of a single cycle.
- The block in the cone's own unit `[[1 − h, k·r], [k·r, 1 − h]]`, `k = 1/m`: `bethe = baseNorm²`
  and `per/bethe = 2` exactly on `r = m(1 − h)` at every slope (hand check; *candidate*).

### Questions the primitives leave open
- The header of the locked `Obelisk/Primitives.lean` still reads "Unit 45° conical interface" and
  lists `A` as a primitive. Only the owner can change the locked file.
- Is the setpoint rule a primitive, or the picture of the table statement? What do the setpoints
  measure: geometry, or totals?
- Boundary roughness; an interior that is topological and an exterior with emergent dynamics: no
  statement here.
