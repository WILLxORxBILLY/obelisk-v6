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
  meet" is not a theorem here, and under this labelling it is false of the boundary itself.
- `Bridges.CellKernel` joins the grid to `Obelisk.EndpointKernel`: on the cells of the grid, what
  the totals at the two setpoints miss is `(n − 1)(n − 2) / 2` unit squares. It is not joined to
  `ObeliskV6.Tables`, whose split is on the full square; the two counts are compared in the
  module header, not in a theorem.

## About the primitives
- `Obelisk.Readings.CellPermanent` and `CellRadical` prove that on tables of total zero on the
  cells, the null directions of `σ₂` are exactly the multiples of `hook`, for every `n ≥ 3`, and
  that over all tables on the cells they are exactly the combinations of `topRow` and `hook`. The
  signs `(n−1)(n−2)/2 + 1` positive and `2n − 4` negative are computed exactly for `n = 3, …, 7`
  and not proved. The higher terms `σ₃, …, σₙ`
  are not studied.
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
- Still in obelisk-v5 and not ported: the measure and volume files, the dynamics files, and the
  remaining distance statements of `SlopeFamily` (isometry, reflection, slice duality).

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
- The guard files were generated by scripts that are not in the repository.
