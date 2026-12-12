# OPEN: what is next to build

Obelisk is a metric-free model of the boundary between two fields, built as the boundary of a SymTFT sandwich and aimed at a fusion 2-category. Stand as a builder: a gap is the next theorem, and a closed route is recorded once with its witness (`AGENTS.md`).

`WALL.md` lists what is proved. This file lists what comes next, starting with the joins between
the invariants, the emergent boundary and the sandwich data. Each item names the module whose header
says the same.

## Unification: joins between the ten work areas

Measured at `3849148`: 11,015 declarations, 111 formal joins, 14 of 45 area pairs.

* `Bridges.ConeBoundaryGroup`. The boundary reflection extension (`emul (beta (true, true))`) is sent to the
  nappe-zero factor of the boundary group `Q₈ × ℤ/2` by `toQ`, `(s, a) ↦ (−1)^s i^{a₂} j^{a₁}`.
  `toQ_hom` and `cone_q8_hom` are the homomorphism, `toQ_injective` and `q8_factor` the bijection
  onto `{g | aa g = 0}`, `cone_lift_reads` and `lift_compatible` the same map read off
  `coneLift`. `reflections_are_words`: the lifts of `X`, `Z`, `XZ` are `i`, `j`, `k`, and the
  word matrices are the traceless elements `tX`, `tZ`, `tXZ`. `characters_on_reflections`: the
  abelianization of those lifts is `(1,0,0)`, `(0,1,0)`, `(1,1,0)`, and the squares of the three
  words are `+1`, `+1`, `−1`. `q8_invariant_characters`: the four characters that ignore the nappe,
  on a cone element `(s, a)`, are the bits `p a₂ + q a₁`.
  Next: the port-count of a matrix and the square class of its traceless part.
* `Bridges.PortSquareClass`. The traceless part of a `2 × 2` matrix is
  `[[(a − d)/2, b], [c, −(a − d)/2]]`, and its square is `(tr² − 4 det)/4`
  (`sq_disc`). `keeps_iff_isPort`: the matrix keeps a nonzero line exactly when
  that vector is a port of the traceless part. `no_kept_line`, `one_kept_line`,
  `two_kept_lines`: a non-scalar matrix keeps no line, one line, or two lines
  according as that square is not a square, zero, or a nonzero square.
  `rat_hasPort`: over `ℚ` the existence is `PortDecide.hasPort`.
  Next: the memory invariant of two channel signs, as a function of the quantum dimension.
* `Bridges.ChannelMemory`. If two dualities anticommute by `XZ + ZX = 2c I` with
  `c = 2/d² − 1` the loop-counting constant, then `g = c` (`anticomm_trace`) and
  `𝓘 = 4/d²` whenever `g ≠ 1` (`channel_memory`). `two_cell_value`: the two-cell Gram
  determinant vanishes exactly when `4/d² = 4`, i.e. `d² = 1`, where `g = 1` and `𝓘` is
  not defined. `three_cell_value`: for `d > 0` the three-cell Gram vanishes exactly when
  `4/d²` is `4` or `2`. The value `2` is the input of `PortCost.cost_four` (a loop of
  order `4`); that order is not restated here.
  Next: the magic square's spin as the orthogonal sum of two toric-code forms.
* `Bridges.ToricSquare`. A two-cell word `v = a₁ + 2 a₂ + 4 b₁ + 8 b₂` is the pair of
  cell words `(a₁, b₁)`, `(a₂, b₂)` (`cell_bijection`, `pack_split`). `spin_is_sum`: the
  diagonal of the word cocycle equals the sum of `toricDatum.qA` on the two cells.
  `symp_is_sum`: the antisymmetrisation equals the sum of the two polarizations.
  `bosonic_vacua`: the identity and the swap lie in the square's bosonic list, they are
  the automorphisms that keep one cell's form, and exactly two of the six graphs are
  bosonic. The other four graphs are Lagrangian and not bosonic (`FoldedWall`).
  Next: the memory invariant as `2` plus the trace of the loop's holonomy.
* `Bridges.MemoryHolonomy`. For two traceless involutions with `g ≠ 1`, the port map of
  the product `AB` has holonomy matrix `AB`, the loop of the two ports acts as that
  product, and `𝓘 = 2 + tr(AB)` (`memory_is_holonomy`).
  Next: that holonomy at the lifts of `i` and `j` on the boundary.
* `Bridges.ConeQuaternionMemory`. The pair of dualities named by `i` and `j` of `G` is their
  word pair `tX`, `tZ`. `loop_is_k`: `tX · tZ = tXZ` and `i j = k` in `G`, so the holonomy of the
  loop of the two ports is the word of `k`. `q8_holonomy`: `memory_is_holonomy` there gives
  `𝓘 = 2 + tr(tXZ) = 2`. `q8_memory`: `g = 0` and `𝓘 = 2` for `(i, j)`, `(j, i)` and `(i, −j)`.
  `commutator_is_anticommutation`: the commutator `−1` of `i` and `j` in `G` is
  `tX tZ = −(tZ tX)`, an anticommutator `2c I` with `c = 0`. `channel_constant`: for `d ≠ 0` that
  is `ChannelMemory`'s anticommutator exactly when `4/d² = 𝓘(tX, tZ) = 2`, i.e. `d² = 2`, the
  Ising value. `q8_gram`: for `d > 0` the three-cell Gram vanishes exactly when `4/d²` is `4` or
  `𝓘(tX, tZ)`.
* `Bridges.MemorySquareClass` (`3–6`). For any two dualities `A, B` with `g(A, B) ≠ 1`, `A + B` is
  traceless with `(tracelessPart (A + B)).sq = 𝓘(A, B)` (`sum_sq_is_inv`), `[A, B]` has
  `sq = 𝓘(𝓘 − 4)` (`comm_sq_is_sqc`), and `4 · (tracelessPart (AB)).sq = 𝓘(𝓘 − 4)`
  (`loop_sq_is_quarter_sqc`). Over `ℚ`, `A + B` has a port iff `IsSquare 𝓘(A, B)` and escapes the
  diagonal iff `¬ IsSquare 𝓘(A, B)` (`sum_port_iff_inv_square`, `sum_escape_iff_inv_not_square`):
  at the `S₃` optimum `𝓘 = 1`, `t23 + t13` has a rational port (`s3_sum_has_port`); at the `Q₈`
  pair `𝓘 = 2`, `tX + tZ` has no rational port and escapes (`q8_mirror_escapes`); strictly inside
  `0 < 𝓘 < 4`, `AB` keeps no rational line (`elliptic_loop_keeps_no_line`).
* `Bridges.GramHolonomy` (`7–9`, `3–7`). For traceless involutions `A, B` meeting
  `AB + BA = 2 (gramC d) I`, `MemoryHolonomy`'s loop `AB` has holonomy trace `2 · gramC d = 4/d² − 2`
  (`channel_holonomy_trace`); the two-cell Gram degenerates iff that trace is `2`
  (`two_cell_gram_iff_holonomy_trace`), and for `d > 0` the three-cell Gram degenerates iff that
  trace is `2` or `0` (`three_cell_gram_iff_holonomy_trace`). Over `ℚ`,
  `chanX d = ⟨gramC d, 1, 1 − (gramC d)²⟩` realises the channel law with `tZ` for every `d`
  (`chanX_realizes`): `reflLoop d = tZ · tracelessPart(tZ · chanX d)` has
  `sq = (2/d²)² (d² − 1)` and a rational port iff `IsSquare (d² − 1)` (`reflLoop_sq_gram_two`,
  `reflLoop_port_iff`), while `isingProbe d = ⟨0, d, −d · gramC d⟩` has `sq = d² − 2` and a
  rational port iff `IsSquare (d² − 2)` (`isingProbe_sq_gram_three`, `isingProbe_port_iff`), with
  both vanishing at the exact Gram roots (`gram_zeros_iff_null_squares`).
* `Bridges.ToricGenerators` (`4–10`). `anyonWord` sends `gX, gZ, gXZ` to `tX, tZ, tXZ`
  (`anyonWord_values`), with `(anyonWord a).sq = 1 − 2 · toricDatum.qA a` (`toric_form_from_sq`):
  bosonic (`qA = 0`) iff exterior (`sq = +1`), fermionic (`qA = 1`) iff interior (`sq = −1`)
  (`boson_iff_exterior`). On two cells, `pack gX 0`, `pack gZ 0`, `pack 0 gX`, `pack 0 gZ` carry
  `tX` and `tZ` on each cell, have bosonic spin `beta v v = false`, and XOR-generate all `16`
  square words (`two_cell_generators`).
* `Analysis.Memory.ToricAnyonMemory` (`6–10`). For `HadamardToric`'s bosonic anyons
  `e = anyon (some 0)` (`tX`) and `m = anyon (some 1)` (`tZ`), `braid(e, m) = −1` and
  `𝓘(tX, tZ) = 1 − braid(e, m) = 2` (`em_braid_and_memory`). In every minimal four-state classical
  model `HoldsFull V` of three dualities, distinct anyon columns are orthogonal
  (`∑ j, V j a * V j b = 0 = g(tX, tZ)`) with memory value `2 = 𝓘(tX, tZ)`
  (`holds_columns_match_memory`).
* `Bridges.CharacterWordMap` (`1–5`, `2–3`, `2–6`, `2–7`, `2–9`, `5–6`, `5–7`). With
  `charWord g = anyonWord ((ab g).2.1, (ab g).1)` and `diagSquare g = pack ((ab g).2.1, (ab g).1) ((ab g).2.1, (ab g).1)`
  on `G = Q₈ × ⟨nappe⟩`: `ab g` decides the square class (`+1`, `−1`, `0`) and port existence of
  `charWord g` (`char_decides_ports`), reads the `SelfDualHolonomy` loop trace on the involution
  cosets (`holonomy_trace_from_ab`), gives `𝓘 = 2` and the Ising root `d² = 2` of the three-cell
  Gram determinant on opposite cosets (`char_memory_and_gram`), maps `G` homomorphically onto the
  Bell bosonic Lagrangian `graphOf idK = [0, 3, 12, 15]` (`diagSquare_hom_to_bell`), separates
  within-line (`𝓘 = 0`) from intersecting-line (`𝓘 = 2`) magic-square generators
  (`square_lines_memory`), and matches `[p₁, p₂]`'s loop counts to local product vs Bell
  magic-square Lagrangians (`square_lagrangians_match_pairings`).
* `Bridges.InformationJoins` (`1–8`, `2–8`, `3–8`, `6–8`, `7–8`, `8–10`). `twoPointLaw m = m δ₋₁ + (1 − m) δ₊₁`
  has collision probability `C = m² + (1 − m)²` (`= 1/2` iff `m = 1/2`, `twoPointLaw_collision`).
  The nappe character bit `dot3 (false, false, true) (ab g)` switches `AreaLaw.purity16` between
  `16` (`0` bits on `Q₈`) and `8` (`1` bit on the nappe coset, `nappe_bit_selects_area_entropy`);
  `bitProbe C = ⟨0, 1, 2C − 1⟩` has `sq = 2C − 1` (`0` at `OneBit.sharp`, square `(2m − 1)²` on
  `twoPointLaw m`, negative with no rational port and diagonal escape for `μ.C < 1/2`,
  `bitProbe_square_class`); `twoPointLaw (𝓘/4)` hits `1` bit iff `𝓘 = 2` (`memory_quarter_collision`);
  at `m = overlapSq d`, `C = 1` iff the two-cell Gram vanishes and `C = 1/2` iff `d² = 2`
  (`gram_overlap_collision`); and toric bosons `e = gX, m = gZ` carry `0` bits on local product
  boundaries and `1` bit entangled across the cut (`toric_anyon_pair_purity`).
* `Analysis.Memory.ToricSquareHadamard` (`2–5`, `7–10`, `9–10`). For every `HoldsFull V`,
  `minimal_model_is_toric` sends the trivial-response supports of `e` and `m` onto `trivialWith e`
  and `trivialWith m`, whose two-cell product squares are `[0, 1, 2, 3]` and `[0, 4, 8, 12]` in
  `LagrangianSquare.bosonic` (`hadamard_supports_in_magic_square`); over `ℚ(i)`, `anyonPhase a`
  (`1` on `qA = 0`, `i` on `qA = 1`) gives `Fusion.Crossing`'s Hopf closure with exact toric spin
  sign `1 − 2 · toricDatum.qA a` (`crossing_hopf_matches_toric_spin`); and `SelfDualHolonomy`'s
  matrix `H = mat (app (embed (bosonDuality a · bosonDuality b)))` satisfies
  `H² = braid(a, b) · Ic` (`holonomy_monodromy_is_toric_braid`).
* A boundary, not a closed route: the six automorphism graphs of one cell are not all
  bosonic. Exactly two are, the identity and the swap (`ToricSquare.bosonic_vacua`,
  `FoldedWall.isometries`). The other four graphs are Lagrangian and fermionic.

**Dictionary.**
* `Bridges.DistinctionGroup`. The stated choice is `neither = 0`, `is = Z`, `isNot = X`,
  `both = XZ`. `exchange_matches`: `exchIs` and `exchBoth` act on the four ports as `dIs`
  and `dBoth` act on the labels. `dIs` is an automorphism; `dBoth` is that automorphism
  followed by translation by `XZ`. `commutator_sign`: `chiB(X, Z) = 1`, and on every port
  the two orders of the exchanges differ by `opp`.
* `Bridges.PortNotions`. `Traceless.app` is the map of directions. `class_is_bracket`,
  `shared_is_bracket`, `complex_is_bracket`: `SquareClass.IsPort`, `SharedPort.Port` and
  `ComplexChange.Port` are each “nonzero, and the bracket with `A · v` vanishes”.
  `class_iff_shared` and `complex_iff_shared`: on a rational matrix and a rational vector
  the three agree.
* `Bridges.SharesOneField`. `SharesOne` over any field `F`: two traceless matrices have a
  common port, and some port of the first is not fixed by the second. `sharedPort_iff` and
  `complexChange_iff`: `SharedPort.SharesOne` over `ℚ` and `ComplexChange.SharesOne` over `GQ`
  are instances. `complex_of_rational`: a rational pair sharing one port over `ℚ` shares one
  over `ℚ(i)`.
* `Bridges.LagrangianNotions`. `IsLagrangian q b L` (`q` vanishes on `L` and `L = L^⊥`, with
  finite boolean form `isLagrangianOn`) unifies `Forms.LagrangianPorts.Lagrangian` over any field
  (`lagrangianPorts_iff`), `Forms.Hyperbolic.lagrangians` on `ℤ/n ⊕ ℤ/n` (`hyperbolic_satisfies`,
  `hyperbolic_from_all_subsets`, `hyperbolic_from_choose`), and `Bridges.ManyCells.lagrangians` /
  `LagrangianSquare.bosonic` on `(ℤ/2)⁴` (`manyCells_characterised`, `bosonic_characterised`).
* `Bridges.TwoSetpointForm`. Under `FormBoundary.Reads p x z`, `TwoSetpointAdmissible p` is
  `0 ≤ p.h ∧ p.h ≤ 1 ∧ StateOK x z` (`twoSetpointAdmissible_iff`), and the vertical setpoint's
  remainder form has `det = 0` (`vertical_setpoint_det_zero`). Neither direction holds between
  `TwoSetpointAdmissible p` and `D(p)` admitting a Lagrangian line (`admissible_not_lagrangian` at
  `(1/2, 1/4)`, `lagrangian_not_admissible` at `(5/4, 1/4)`).
* `Bridges.ThreeSums`. `pairs_sumTo_eq`: `Obelisk.sumTo n f = Sums.S n f` over `ℚ`.
  `fusion_sumTo_cast` and `fusion_sumTo_cast_int`: `Fusion.sumTo`, cast to `ℚ` or `ℤ`, is
  `Sums.S` of the cast. `convolution_S_eq`: `Convolution.S` is `Sums.S` over any commutative ring.

**All `45` pairs of the ten work areas are now joined** (`ConeQuaternionMemory`, `MemorySquareClass`,
`GramHolonomy`, `ToricGenerators`, `ToricAnyonMemory`, `CharacterWordMap`, `InformationJoins`,
`ToricSquareHadamard`, together with the earlier Phase 1 joins), and **all `34` derivable rows of
the forced-or-chosen audit** are proved (`DictionaryForced`, `Games.CHSHDefect`, `TransportScale`,
`ShadowFunction`, `WilsonChoice`, `ConeFieldTranspose`, `HubThreshold`, `ToricLabellingForced`,
`MirrorLabellingForced`, `RemainingAuditForced`).

## Between the invariants and the cited mathematics
- Across the two live packages (`667+` live modules on the single connected spine of
  `Obelisk.Primitives`, with `0` disconnected islands), no theorem identifies an object of
  `ObeliskV6/` (a cocycle, a Lagrangian subgroup, a fusion ring) with an object of `Obelisk/`
  without a declared choice. In `ObeliskV6.Bridges`, under `core/ObeliskV6/Bridges/` (`226+`
  modules, every one stating its choice or forcing in its header), `28` modules directly import
  both an invariants module (`Obelisk.*`) and a sandwich module (`ObeliskV6.*` outside `Bridges`),
  and `159+` modules transitively join `Obelisk.*` to the sandwich layers (`Sums` through `Cited`).
  The joins work under
  stated choices or cited hypotheses, for example `Bridges.Meridian` (a grid of levels on one
  meridian), `Bridges.CellKernel` (missing squares on that grid), `Bridges.Exchange` (a labelling of
  grid points by `ℤ/n ⊕ ℤ/n`), `Bridges.IsingExchange` (taking `Cited.ENO.GradeOneClass`), and
  `Bridges.PermanentBridge` (linking `Readings.NullPermanent` to `Tables.perm`). The invariants
  give order and no group law.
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

- A join with no grid and no labelling (`Analysis.Substrate.PairingSpace`): the law of the
  emergent boundary, `spin3Law`, is exactly the real symmetric operators on the two-dimensional pairing space of
  the Ising line `N` (four endpoints, one basis vector for each channel of `N ⊗ N = 1 + ψ`), with
  the symmetrised operator product (`pairingOp_mul`), identity as unit, half the operator trace
  as trace and the determinant as norm. The two channel projectors are the two idempotents of one
  meridian plane and lie on the emergent boundary (`channels_frame`). Changing which endpoints
  go together is conjugation by the Ising recoupling matrix, an automorphism of the law that
  carries one meridian to the one at a right angle (`pairingOp_repair`, `repair_isAut`,
  `repair_channels`). The Ising fusion rules hold in the law with `1 ↦ e`, `ψ ↦ σ_z`,
  `N ↦ √2 · chanOne`, and `N` lies on the boundary (`ising_fusion_in_law`, `isingElt_norm`).
  Taken from the literature, not proved: the dimension count of the pairing space and the
  recoupling matrix. Next to build: the same with complex recoupling data, where the law is the
  four-dimensional one of `abelian_needed`.
- The four distinctions select the Ising pairing space (`Analysis.Substrate.Harmonic`; source: the
  emergent-cone derivation of 10 December, private, obelisk-v5 `archive/v6-private-notes-20261207`).
  Put is, is not, both and neither on a real projective line and ask each duality to be a
  projectivity that exchanges its own pair and fixes the other pair's two points. **Proved:** the
  four points form a harmonic quadruple (`harmonic_forced`); the only linear lifts of the two
  dualities are multiples of `Z` and `X` (`lift_fixing_pair_is_Z`, `lift_fixing_other_pair_is_X`);
  every pair of lifts anticommutes and `(XZ)² = −1` (`lifts_anticommute`, `XZ_sq`), a projective
  Klein four-group with a nontrivial sign; the only symmetric form both lifts keep is a multiple
  of the identity (`invariant_form_scalar`), so roundness and the right angle between the two
  pairs are forced. The join: on the pairing space of a line with two fusion channels, the channel
  sign of one pairing exchanges the channels of the other exactly when `d² = 2`
  (`ising_selects_harmonic`). The duality requirement picks out the Ising line, the same line
  whose pairing mirrors alone generate a finite group (`PairingInfinite`). Ports are the isotropic
  directions of the configuration: none in the interior, one line on the boundary, two outside,
  all at `A` (`interior_no_port`, `boundary_one_port`, `exterior_two_ports`, `apex_every_port`);
  the discriminant is `−4 det` (`port_disc`). An exterior response has two tangent contacts on the
  boundary at its own level, at squared distance `4t²(R − t²)/R`, which closes to one contact on
  the boundary (`tangent_unit`, `tangent_level`, `tangent_on_boundary`, `tangent_orthogonal`,
  `tangent_gap_sq`). Two exterior configurations with a common linear factor share a port.
  Built since, from the same derivation: the entropy boundary and the Fisher angle and curvature
  (`Analysis.Information.FormEntropy`; the Information lane continues it on `Shannon`); the
  lifted exchange, an involution above and a relation `R` with `R³ = R`, `R² ≠ 1` on the cylinder
  that is not lumpable (`Bridges.SwapShadow`). The core-Lean base of the whole derivation is
  `Forms.HarmonicQuadruple`, `Forms.BinaryForm` and `Forms.Traceless`; `Analysis.Substrate.HarmonicAgree`
  states that this module's objects are theirs read over `ℝ`, and that `d² = 2` is the binary case
  of `cos² = 1/n`. Still to build: the interior of the solid cone is contractible and the exterior
  inside the cylinder is not, so no homeomorphism exchanges them.
- The invariants as operators on the pairing space (`Analysis.Substrate.PairingInvariants`,
  part 1). `pairingField μ p` is a point of `Obelisk/Primitives.lean` sent through
  `meridianField` and `pairingOp`; the chart `μ` is the only choice. **Proved:** its determinant
  is `(1 − h)² − r²` and its trace is `2(1 − h)`; the point `A` is the zero operator. For a point
  below `A` with `r ≥ 0`: it is in the interior field exactly when the determinant is positive
  (`inInterior_iff_det_pos`), on the boundary exactly when the determinant is zero
  (`onLateralInterface_iff_det_zero`), and, when also `r ≤ 1`, a cell exactly when the
  determinant is at most zero (`isCell_iff_det_nonpos`). On the boundary the operator is
  `2(1 − h)` times a projector of trace 1 and determinant 0 (`pairingField_boundary`,
  `boundaryProjector_idem`, `boundaryProjector_trace`, `boundaryProjector_det`). The swap of the
  two fields is left multiplication by the operator of the meridian's direction, which squares to
  the identity and has trace 0 (`pairingField_swap`, `pairingDir_mul_self`, `pairingDir_trace`);
  the two operators commute, so this is also the symmetrised product
  (`pairingField_swap_jordan`). **Next:** a cell together with its two setpoints as three
  operators (the cell and the two boundary projectors).
- Any line with two fusion channels (`Analysis.Substrate.PairingInvariants`, part 2). For a line
  `X` with `X ⊗ X = 1 + Y` and quantum dimension `d`: with `X ↦ d · chanOne` and `Y ↦` the
  operator that is `d² − 1` on the channel `1` and `−1` on the other, `X ∘ X = e + Y`,
  `Y ∘ X = (d² − 1) X`, `X` lies on the emergent boundary and the norm of `Y` is `−(d² − 1)`
  (`twoChanLine_sq`, `twoChanSecond_mul_line`, `twoChanLine_norm`, `twoChanSecond_norm`).
  Changing which endpoints go together is conjugation by `recouplingOf d s`, an automorphism of
  the law that carries the two channels to the idempotents of the meridian with direction
  `(2/d² − 1, 2s/d²)` (`pairingOp_twoChanRepair`, `twoChanRepair_isAut`,
  `twoChanRepair_chanOne`); the mirror of the second pairing is the mirror of the first carried
  over by it (`mirrorAxis_eq_repair_conj`), so `pairRotation (2/d² − 1) (2s/d²)` is the product
  of the two pairing mirrors of the line. The Ising line is the case `d = 2√(1/2)`, `s = 1`
  (`twoChanLine_ising`, `recouplingOf_ising`, `twoChanRepair_ising`). In the family
  `d = 2cos(π/n)`: `d² = 2 + 2cos(2π/n)` (`twoChanDim_sq`), `n = 4` is the Ising line
  (`twoChanDim_four`), and for `n ≥ 5` other than 6 and 10 the cosine `2/d² − 1` is not the
  cosine of a rational multiple of `π` (`twoChanAxis_not_rational`). Taken from the literature,
  not proved: the dimension of the pairing space, the recoupling matrix `recouplingOf d s`, and
  that the lines with `d = 2cos(π/n)` exist. The assignment `X ↦ d · chanOne` gives the rule
  `X ⊗ X = 1 + Y` and the dimensions; it is not a map of the whole fusion ring of the line.
  With `PairingInfinite`: the same for every `n ≥ 5` (`twoChanAxis_not_rational_all`), and no
  positive number of applications of the product of the two mirrors is the identity
  (`twoChanDim_pairRotation_iterate_ne_id`).
- The two channel signs obey the law `XZ + ZX = 2c` (`Analysis.Substrate.PairingClifford`, on
  `Forms.HarmonicQuadruple` and `Forms.BinaryForm`, with nothing of theirs proved again). For a
  line with two fusion channels and quantum dimension `d`, with `Z` the channel sign of one
  pairing and `X` the channel sign of the other, the core law `mulC c` is the matrix product on
  the pairing space with `c = 2/d² − 1` (`cliffRep_mul`, `twoChan_cliffRep_mul`,
  `twoChan_anticomm`); `c = 0` exactly when `d² = 2` (`twoChanC_zero_iff`), so by `round_iff` the
  square of the two channel signs is round exactly for the Ising line. In the family
  `d = 2cos(π/n)`, `c` is rational exactly at `n = 3, 4, 6`, with `c = 1, 0, −1/3`
  (`twoChanC_rational_iff`, by Niven's theorem); at `n = 3` the two signs are equal
  (`twoChan_three_degenerate`). The form `Q = tI + xX + zZ` of `Forms.BinaryForm` is an element
  of the law with norm `Q.det`, trace `Q.t` and port form `Q.val` (`norm_formElt`,
  `trace_formElt`, `portForm_formElt`), and the Ising change of pairing exchanges its `x` and
  `z` (`repair_formElt`). The product of the two channel signs acts on the law as
  `pairRotation`, by conjugation (`pairingOp_pairRotation`); at `n = 4` its square is `−1`
  (`chanSign_prod_ising`), and for every `n ≥ 5` no positive power of it is the identity matrix
  (`twoChan_chanSign_prod_pow_ne_one`). So the two channel signs generate a finite group of
  matrices only at `n = 3` and `n = 4`. **Next:** the invariant symmetric form of the law
  `mulC c` for `c ≠ 0` and its ports; the group of order 8 at `n = 4` as the `Word` group of
  the core module in one statement.

- The two pairing mirrors (`Analysis.Substrate.PairingMirrors`): for a line with two fusion
  channels and quantum dimension `d`, each way of pairing four endpoints gives a mirror of the emergent boundary,
  and the two mirrors meet at an angle of cosine `2/d² − 1` (`recouplingOf_conj`,
  `pairingOp_mirrorAxis`, `pairRotation_apply`). For the Ising line they are at a right angle and
  their product is the half-turn (`pairRotation_ising`). With `d² = 2 + t`, twice the cosine of
  the rotation angle is `2 − 16(1 + t)/(2 + t)²` (`mirror_trace_identity`), which exceeds 2 when
  `−2 < t < −1` (`two_lt_of_lt_neg_one`); and for every `n ≥ 5` other than 6 and 10 some `j`
  coprime to `n` has `n/3 < j < n/2` (`exists_coprime_between`).
  **Proved** (`Analysis.Substrate.PairingOrder`, `cos_rational_angle_ne`): for `d² = 2 + 2cos(2π/n)`
  and every `n ≥ 5` other than 6 and 10, the cosine of the angle between the two mirrors is not the
  cosine of any rational multiple of `π`. So at every level `k = n − 2 ≥ 3` other than 4 and 8 the
  two mirrors generate no finite group. First found by exact computation at `k = 3..40, 46, 58`
  (`~/Developer/lean-push/pairing-mirrors`, the conjecturer bot's claim, run at levels it did not
  use). **Proved for every `n ≥ 5`** (`Analysis.Substrate.PairingInfinite`): the two levels left out,
  `n = 6` and `n = 10`, by Niven's theorem of Mathlib (the cosine is `−1/3` at `n = 6`; at
  `n = 10` the cosine of the double angle is `−3/5`) (`cos_rational_angle_ne_six`,
  `cos_rational_angle_ne_ten`, `cos_rational_angle_ne_all`); and the statement on the operator: no
  positive power of the product of the two mirrors is the identity of `Spin3`
  (`pairRotation_iterate_ne_id`; in the group of linear equivalences,
  `pairRotationEquiv_pow_ne_one`, `orderOf_pairRotationEquiv`). Both mirrors are involutions and
  automorphisms of `spin3Law`, the first conjugates their product to its inverse
  (`mirrorOne_conj_pairRotation`), and the subgroup they generate is infinite
  (`pairingMirrors_closure_infinite`). So in this family the levels with a finite group of
  pairing mirrors are `n = 3` (one channel) and `n = 4` (the Ising line). Not written: the
  isomorphism of that subgroup with `DihedralGroup 0`.
- The Ising half-turn (`Analysis.Substrate.PairingHalfTurn`): the product of the two Ising pairing
  mirrors is `x ↦ 2 τ(x) e − x` on the law, and an element times its image is `q(x) e`
  (`pairRotation_ising_eq_conj`, `mul_pairRotation_ising`). It exchanges the projectors onto the
  two fusion channels `1` and `ψ` (`pairRotation_ising_chanOne`, `pairRotation_ising_chanPsi`).
  On the points of the invariants it is the relabelling of `θ` that sends each meridian to the
  opposite one (`pairRotation_ising_relabel`; `θ ↦ θ + π` on the circle,
  `pairRotation_ising_circle`), and it fixes exactly the points with `r = 0`
  (`pairRotation_ising_fixed_meridianField`). So the recoupling of the Ising line supplies a
  relabelling of meridians, which the invariants alone do not single out (`Obelisk.Symmetry`).
  Compared in the module header, not in a theorem: on one meridian it is `(x, y) ↦ (x, −y)`, the
  formula of `sy` in `Readings.MeridianSymmetry`, whose subgroup is not normal there.
  **Next:** a class on the sandwich side for this two-element group going once round the axis;
  and the same for a line with more than two channels, where the product of the mirrors has
  infinite order.

- **A second derivation of the boundary, from the two swaps of the harmonic quadruple.** Asking
  each duality (is / is not, both / neither) to be a projective map of a line that exchanges its
  own pair and fixes the other forces the harmonic quadruple `0, ∞, 1, −1` and the two swaps
  `X`, `Z`, which commute as maps of the line and anticommute as matrices
  (`Forms.HarmonicQuadruple`). Every symmetric form is `tI + xX + zZ`, and the remainder
  `ρ − hω` of a state after removing a share `h` of the invariant state has
  `4 det = (1 − h)² − x² − z²` (`Forms.BinaryForm`). Proved: the point `A`, `Γ₀`, the interior,
  the exterior sites, `C` and the cells are exactly the zero, rank-one, positive definite,
  non-positive-determinant, positive semidefinite and "exterior with `ρ` a state" cases
  (`Bridges.FormBoundary`); the contacts of an exterior form are tangent, lie on `Γ₀` at the
  cell's height, straddle the radial setpoint and never lie in the cell's meridian; the vertical
  setpoint is the comparison at `h_max = 1 − r`; rescaling about `A` scales the form, so its
  zero set is the ray `φ(d) = d` of `ScaleGauge`. On the sandwich side (`Bridges.SignedWords`):
  the sign is the 2-cocycle `ω(a, b) = a₁b₂`, not a coboundary over `ℚ/ℤ`, and the
  repository's 4-cocycle is `π = ω ⌣ σ` with `σ` the multiplier of the complex structure `XZ`;
  the signed words are `MeridianSymmetry.Sym`, and their plane has the character of the line `m`
  of `Rep(D₄)` (`m ⊗ m = 1 + a + b + ab`); a rank-one form makes `cos² = 1/n` with the identity
  in every dimension `n`, the number `Fusion.ty_unbiased` gives. The swap of the two magnitudes
  is an involution above and a relation `R` with `R³ = R`, `R² ≠ 1` on the cylinder, not
  lumpable (`Bridges.SwapShadow`). The boundary is the equality of every strictly decreasing
  entropy of the magnitude; `cos² φ = 1/2` and curvature `1/2` under equal Fisher weights
  (`Analysis.Information.FormEntropy`). Exact certificate with the commuting law as control:
  `engine/emergence/check.py`. **Next to build:** (1) the 2-category whose associator is
  `π = ω ⌣ σ`, with `ω` and `σ` as the two layers; (2) the same construction on symmetric
  `n × n` forms, whose determinantal boundary is the rank-drop locus of the `n`-dimensional
  object, toward the fusion 2- and 3-categories. Done: Hermitian `2 × 2` forms (`Forms.Hermitian`,
  `Forms.ComplexChange`, `Bridges.HermitianBoundary`, `Bridges.HermitianStrata`,
  `Bridges.LorentzCone`, `Bridges.SpinorTwoForms`); the shared-port law (`Forms.SharedPort`).

- **The boundary from what a change leaves fixed, and shared ports.** A change of directions is a
  traceless `A`; its fixed directions solve `v ∧ Av = 0`, and `A² = (x² + z² − t²)·I`: two fixed
  directions outside, one on the boundary (`A ≠ 0`, `A² = 0`, image = kernel), none inside, all at
  `A = 0` (`Forms.Traceless`). It is the same object as the symmetric form: `J Q` with `J = XZ`,
  whose fixed directions are the roots of `Q`; the form of signature `(2, 1)` is the Killing form.
  **Proved** (`Forms.SharedPort`): two exterior elements share exactly one port iff their
  commutator is nonzero with square zero, and the shared port is its kernel; every boundary element
  is such a commutator of two elements with square `I`. Up to scale an exterior element is its
  unordered pair of ports, and sharing a port is sharing a member; the four distinctions are the
  ports of `Z` and `X`, `X` and `Z` share none and `[X, Z] = 2XZ` is interior; the matrix function
  `tr(AB)²/(tr(A²)tr(B²))` is `((1 + χ)/(1 − χ))²` for the cross-ratio `χ` of the four ports, `1`
  exactly when a port is shared (`Forms.PortCrossRatio`). Realising the junction labels of the two
  gapped boundaries of `Forms.CodePair` by `X` and `Z`, each boundary carries one duality and the
  four distinctions are the junction's four ports (`Bridges.JunctionPair`). The invariants-side
  `Obelisk.ExteriorField`, `Distinctions` and `SharedPorts` state the same objects: an excitation is
  `portElt` of its ports, its cross is `−2` times the commutator, and `[A, B]²` is their resultant,
  so shared / linked / neither is `[A, B]` on the boundary / interior / exterior, and for no shared
  port the sign of `[A, B]²` is the sign of the cross-ratio; on the affine line negative means the
  two pairs interleave (`Bridges.ExcitationJoin`). Done: the games on a shared port
  (`Analysis.Games.SharedPortKelly`, `Bridges.Games.Commutator`, `Bridges.Games.CrossRatio`);
  `log |χ|` as an information quantity (`Analysis.Information.CrossRatioInfo`). **Next:** the
  Möbius-band shape of the pairs of ports, stated in the `PortCrossRatio` header and not proved.

- **The rung n = 3.** Traceless `3 × 3` changes of directions (`Forms.TracelessThree`): `A³ = sA + dI`
  with `s = tr(A²)/2`, `d = det A`, and the discriminant `4s³ − 27d²` of the cubic is the square of
  the differences of its roots; the `n = 2` elements embed with `Δ = 4 sq³`, the interior ones
  getting exactly one port. Every real change in odd dimension fixes a direction
  (`Analysis.Substrate.ThreeFixed`), so there is no port-free interior at `n = 3`. The boundary
  `Δ = 0` is strictly larger than the nilpotent elements, which split into `N² = 0` and `N³ = 0`,
  `N² ≠ 0`. Sharing one port gives a singular commutator, sharing two a square-zero one; a
  singular commutator can come from two elements with no shared port. **Next:** the detector of
  a shared port at `n = 3` (a common eigenvector: the Shemesh criterion, that the subspaces killed
  by all words in commutators meet), and whether shared-port pairs give the codimension-2 defects
  the closed route "rank strata skip codimension two" asks for.

- **Three and one.** Over the Gaussian rationals (`Forms.Gauss`), with `Y = iXZ` put back:
  `X, Y, Z` pairwise anticommute with `XYZ = iI`, the sixteen words are the Pauli group, the
  Hermitian forms are `tI + xX + yY + zZ` with `det = t² − x² − y² − z²`, and the real derivation
  is the slice `y = 0` that conjugation fixes (`Forms.Hermitian`). An exterior form has a circle of
  isotropic directions. For changes of directions over `ℂ` there is no interior: two ports
  (`s ≠ 0`), one, or all; in the real slice exterior means ports fixed by conjugation and interior
  means ports exchanged by it; the ports of `Z`, `X`, `Y` are an octahedron; the shared-port
  theorem holds verbatim (`Forms.ComplexChange`). The invariants with `r² = x² + y² + z²` are a cone
  over a sphere, and the contacts of a cell a circle (`Bridges.HermitianBoundary`). **Next:** the
  general statement that a cross-ratio is real exactly for four concyclic directions; the phase of
  `s` off the real slice (loxodromic changes) as a field of its own; the circle of contacts as the
  locus a cell is wired to.

- **Many cells.** On `n` cells the words of the two dualities commute exactly when the symplectic
  form `Σ (aᵢb'ᵢ + bᵢa'ᵢ)` vanishes (every `n`); for two cells the maximal commuting sets are exactly
  the 15 Lagrangian subgroups (6 bosonic, 9 fermionic), for one cell the three lines
  `⟨X⟩, ⟨Z⟩, ⟨XZ⟩` (`L₁`, `L₂` and the spin Lagrangian). Each has one joint fixed direction per sign
  choice; two overlap in `|L ∩ L'|/4` or `0`; the 6 subgroups mixing the cells have entangled joint
  fixed directions (`Bridges.ManyCells`). **Next:** `n` cells in Lean beyond the form (the count
  `Π (2^i + 1)` is in the engine for `n ≤ 3`); the joint fixed directions as the boundary states of
  the sandwich, and the Ramond sign on them. Built since: the joint fixed direction on `n` cells and
  its reduced state (`Analysis.Information.StabiliserReduction`, `Analysis.Information.AreaLawN`).

- **The relation no local probe sees.** On two cells in the real slice the local products span 9 of
  the 10 real symmetric directions; the tenth is `Q = J ⊗ J`, the interior element twice. A
  coupling keeps the local description closed exactly when it sends `Q` to `±Q`; otherwise one
  more coordinate is necessary and sufficient. Of the repository's operations (signed words,
  single-cell flows, the swaps) none reaches `Q`; the flows of the two-cell words pairing an
  interior with an exterior element do (`Bridges.RelationalCoordinate`). So the coordinate is
  allowed, not forced. **Next:** a law inside the derivation that makes those two-cell flows happen
  (without it, the relational coordinate is imported, as in the source document); the even-`Y`
  count for all `n` in Lean (the engine checks every graph on at most 4 vertices).

- **Responses: harmonic conjugation, von Staudt, the boundary.** Every exterior element acts on
  directions as harmonic conjugation with respect to its ports, and that is the only nontrivial
  response symmetric in the ports and equivariant under `PGL(2, ℚ)` with both signs of
  determinant; orientation reversal is used (`Forms.HarmonicResponse`). A bijection of rational
  directions keeping harmonic quadruples is projective (`Forms.VonStaudt`, no order or density step
  over `ℚ`). At the boundary the dilations stabilise the input, so a covariant response is the
  probe or the merged port; the boundary is the envelope of the planes of forms wired to one port;
  `T = I + N₁`, `U = I + N₂` satisfy the relations of `SL(2, ℤ)` and harmonic reflections from
  `{0, 1, ∞}` give `−1, 2, 1/2` (`Forms.BoundaryResponse`). The majority theorem is built on the
  Information lane's one-bit theorem (`Bridges.Majority.majority_theorem`): two systems below one
  bit whose majority responses correspond by a bijection are related by a projective map.
  `T`, `U` generate `SL(2, ℤ)`, `S = T U⁻¹ T` is the inverse of
  `DualityResponse`'s `XZ`, and the two lifts `±A` give the one-bit law (`Bridges.ModularCover`).
  **Next:** the Farey tessellation as a whole (its symmetry group), and the Möbius band of
  unordered port pairs as a topological statement.

- **The derivation's cone is the boundary's light cone.** `Q ↦ g Q g†` keeps Hermiticity and, for
  `det g = 1`, `det`; `±g` act alike and the kernel is `±I`; the real slice is `SL(2, ℝ)` on the
  `2 + 1` cone. Interior, exterior, boundary and point `A` are future timelike, spacelike, future
  null and the origin; null forms are `w w†`, the spinor unique up to a phase. The Hodge star of
  `diag(−1, 1, 1, 1)` (equally `diag(1, −1, −1, −1)`, the signature of `det`) is `DualityResponse`'s
  `J₋`; a diagonal metric with star `J₋` is a multiple of `diag(−1, 1, 1, 1)` (`Bridges.StarConformal`),
  and assuming (cited, Rubilar) that the star fixes the conformal class, its light cone is
  `det Q = 0` under the stated identification `v ↦ tI + xX + yY + zZ`, as
  conformal classes (`Bridges.LorentzCone`). The self-dual 2-forms are the traceless complex
  matrices with their square (`SO(3, ℂ)`). The equivariance is proved: `P adj Q − Q adj P` is
  `−2 Σ (p + iq) σ` for the 2-form `(p, q)` of `v ∧ w` and is conjugated by `g`, while
  `adj P Q − adj Q P` is `2 Σ (p − iq) σ` and is conjugated by `(g†)⁻¹`; so the two halves of `J₋`
  are the two spinor representations. The identification is derived from the wedge and `J₋`: the
  square of the traceless matrices is `−(F ∧ J₋G) − i (F ∧ G)`, nilpotents give the null rays,
  `Λ²L = 1` forces `L = ±1`, the centraliser of `X`, `Z` is the scalars (a positive scale); that the
  remaining freedom is exactly Lorentz × positive scale × orientation is the classical stabiliser
  of the Hodge star, not proved here (`Bridges.SpinorTwoForms`). The orientation is the root of `κ² = −1`: the two roots `±J₋` are
  both Lagrangian, and space inversion carries one to the other. Neither handedness of the
  sandwich picks the root. The response equation is even in the generator, so `S` and `S⁻¹` admit
  the same responses. `S`'s handedness is `T`'s (`(ST)³ = S²` holds only for `(S, T)` and
  `(S⁻¹, T⁻¹)`), and the toric braiding is its own mirror (spins `0, 1/2`, Gauss sum `2`, and mod 2
  `S ≡ S⁻¹`, `T ≡ T⁻¹`) (`Bridges.DualityOrientation`). **The orientation is closed by the sign of
  the energy.** In the split `F = E ∧ dσ + B`, `H = −ℋ ∧ dσ + D`, the energy density
  `½(E ∧ D + B ∧ ℋ)` of `αI + λJ₋` is `½ λ Σ Fₖ²`: positive on every nonzero 2-form exactly when
  `λ > 0`, with `α` carrying none, so of the roots `±J₋` only `J₋` has positive energy; space
  inversion negates the energy form (`Bridges.EnergyOrientation`, order only). Under the cited
  sign of the electromagnetic energy (Itin–Hehl, `Cited.EnergySign`), the identification is fixed
  up to a proper orthochronous Lorentz transformation and a positive scale (with the classical
  stabiliser of the Hodge star). The scale is the same
  gap as the Information lane's vacuum condition for Unruh's `2π` (target (i) below). That
  positivity is, along the boost axis, the positivity of the null generators: in a frame boosted
  by `a` the energy is `½ λ (a² P₊ + a⁻² P₋ + 2 P₀)` with `P±` sums of squares, so `λ > 0` makes
  both nonnegative and `−J₋` makes `P₊` negative; the boost scales `P± ↦ a^{±2} P±`
  (`Bridges.NullEnergy`). **Next:** the two steps from this classical positivity to the spectrum
  condition target (i) needs: positive-frequency quantization, and restricting the field's vacuum
  to the cell.

- **The anticommutator from sufficiency; the fold.** Requiring that every internal state of an
  outcome of `U` gives the same next probabilities for `V` (scalar compressions) is equivalent, in
  any ring, to `UV + VU = 2κ`, with `P(b | a) = (1 + abκ)/2`; the Gram matrix of transition
  probabilities is the metric, three ports must satisfy `1 + 2G₁₂G₂₃G₃₁ − ΣG² ≥ 0` (three valid
  kernels at `−9/10` violate it); checking `Aᵢ` and `Aᵢ ± Aⱼ` for two spectral values (`m²`
  directions) makes the span a spin factor, and the differences are needed; without sufficiency
  the parallelogram defect is `4Δ` and vanishes exactly under sufficiency
  (`Forms.ResponseSufficiency`). The two fields fold into the closed region `C`: `det(uvᵀ + vuᵀ) = −[u v]²`,
  real pairs to the exterior, conjugate pairs to the interior, coincident pairs to the boundary
  (`Bridges.FoldCone`). Done: the information reading of `Δ`
  (`Analysis.Information.HiddenVariation`). **Next:** the rest of the sweep's items in order.


- **A signed cycle derives the angle.** In any ring, for involutions `Uᵢ`:
  `(U₁ − U₂ + U₃)² = 3 − 2S₃` and, with a central `√2`, `L₁² + L₂² = 2√2 (2√2 − S₄)`; saturating the
  cycle forces the untested pairs (`C₁₃ = −½` at `n = 3`; `A₁₃ = A₂₄ = 0` at `n = 4`, step `π/4`) and the
  round cone. The sign class `∏ εᵢ` is a relabelling invariant, and with commuting ports the negative
  class reaches only `n − 2` (`Forms.SignedCycle`). **Next:** general `n` with step `π/n`; the
  saturation step from a faithful state (positivity of `⟨L²⟩`).

- **Sparse data and the Gram completion.** With two certified pairs `c₁₂ = a`, `c₂₃ = b`,
  `det G = (1 − a²)(1 − b²) − (c − ab)²`; the untested `c₁₃` is fixed exactly when
  `(1 − a²)(1 − b²) = 0`, and then (in a ring with no nonzero square-zero element) `U₁ = aU₂` and the
  untested anticommutator is `2ab`; fair relations alone leave it free (`Z ⊗ I`, `X ⊗ I`, `Z ⊗ Z`)
  (`Forms.GramCompletion`). **Next:** any pattern of certified pairs (unique PSD completion);
  the Clifford-core mechanism (`k − 1` anchors).

- **On one qubit four ports cannot all be nearly orthogonal.** Four Bloch vectors in `ℚ³` are
  dependent, while a unit-diagonal `4 × 4` Gram matrix with every `|g| < 1/3` is positive definite
  (strict diagonal dominance); so some pair has `|{Uᵢ, Uⱼ}| ≥ 2/3`, and the tetrahedron attains it
  (`Forms.QubitPortBound`). No tolerance on the anticommutators free of the port count holds.
  **Next:** the rounding theorem of item 73 (exact ports within `O(√k k²η)` of leaky ones) and
  `2^{⌊n/2⌋} | d` below `2/(n − 1)`.

- **The chart is forced (T7, corrected).** A reading of the invariants as remainders that is
  compatible with mixtures, respects the predicates, commutes with the swap of the two fields and
  reads the axis as a multiple of `ω` is the stated chart up to a positive scale
  (`Bridges.ChartForced.chart_forced`). Each extra condition is needed: without the comparison with
  `ω` the boosts `(a r + b d, b r + a d)` qualify, and without mixtures the curved reading
  `(d², r²)/(r + d)` does.
- **The gate-pencil invariant (BM-012, BM-014).** `𝓘(A, B) = tr([A, B]²)/(2 det(B − A))` is invariant
  under simultaneous similarity, transposition and the choice of gates on the pencil, and scales by
  `l²` under lazification; `𝓘 = tr(R₀R₁)` for rank-one endpoint defects; for the reversible
  three-state path `𝓘 = s²`; `𝓘 ≤ 1` is not universal (`81/25`); the reconstructed zero-holding family
  has `𝓘 = 1` (`Forms.PencilInvariant`). **Next:** the full constructive recognition; that the global
  minimisers near composition onset lie in the family is BM-014's certificate result, cited.

- **Two-step contrasts are fixed by one-step contrasts (BM-013, branch-gaps item 103).** For any
  three-state model, with preparation differences summing to zero and gate rows of one common sum,
  `det C₀ · C_{UV} = C_U adj(C₀) C_V`, so `C_{UV} = C_U C₀⁻¹ C_V` when `C₀` is invertible
  (`Forms.ContrastComposition.composition`, `composition_inv`): every contrast factors as `Φ B_T Y`
  through the gate's action on zero-sum rows (`contrast_factor`) and those actions multiply
  (`blk_mul`). No stationarity or reversibility is used. **Next:** `d₅ > d₃` on `[a_c, 0.754]` and the
  activation weight `μ_c = d₃/e₂`.

- **The path trace identity (BM-015).** For two gates with a common hub of escape `s`,
  `½ tr [U, V]² = s²δ + κ(κ + sT)` with `κ` the return asymmetry, over any commutative ring; so
  `𝓘 = s² + κ(κ + sT)/δ`, equal to `s²` exactly when `κ = 0` or `κ = −sT`; common stationarity gives
  `κ = 0`, not conversely (`𝓘 = 1` without a common row); for `δ < 0`, `𝓘 ≤ s²(1 + T²/(4|δ|))`,
  attained (`9/8`) (`Forms.PathTrace`). The locally optimal model breaking common stationarity is the
  package's computer-assisted result, cited.

- **The three-state hub threshold with return asymmetry, against the `m = 4` ladder.** In the hub
  class `𝓘 = s² + κ(κ + sT)/δ`: with `s ≤ 1` and `δ < 0`, `𝓘 ≤ 1 + T²/(4|δ|)`, and `𝓘 ≤ 1` when
  `κ(κ + sT) ≥ 0`. At `m = 4` with equal damping `𝓘(aS₀, aS₁) = 2a²`, so `three_states_iff` reads
  `a ≤ 1/√2 = a₃(4)`; with `κ = 0` (`s² = 2a²`) that threshold is exactly `s ≤ 1`. Hub pairs with
  `κ ≠ 0` reach `𝓘 = 9/8`, so at `m = 4` the bound `𝓘 ≤ 1` comes from the preparation diamond, not
  from the gate algebra (`Bridges.HubThreshold`). **Next:** the `k`-state analogue against
  `MemoryPolygon`'s `a_k(m)` (a trace law for `k`-state hub models).

- **The intrinsic triangle and its capacity (BM-017).** For two traceless gates at the Gram floor
  with `𝓘 = 1`: Cayley–Hamilton gives `D² = hI`, `L₀² = I/4`, `L₀D + DL₀ = 0`, and the path `T(c_g)`,
  `c_g = ½ + k_g/√3`, acts on the triangle `w, −w/2 ± (√3/2)v` exactly as `L_g`; barycentric weights
  give the preparations, so `q(L_A), q(L_B) ≤ 1` and `Ξ = A*B* ≤ 1` suffice; `Ξ` is scale and sign
  invariant; a sheared pair keeps `G = ½I`, `𝓘 = 1` and the spectra yet has `Ξ = (1 + 2√3)/4 > 1`; at
  symmetric saturation `d_max = 2/(1 + max{2|x|, |x| + √3|y|}) ∈ [1, 8 − 4√3]`, both ends attained
  (`Forms.TriangleCapacity`). **Saturation forces the common path** (`Forms.SaturationFace`): on a
  common face, `𝓘` is four times the pencil minimum of `q`, cancelling the tangent gives `𝓘 ≤ 1`, and
  `𝓘 = 1` forces zero off-face mass (path support, zero hub holding). **Next:** the common face and
  opposite tangents (BM-008's quantitative common-face theorem, the Rayleigh exclusion), which make the
  triangle criterion an exact equivalence; the memory lane's `k`-gon saturation lemma.
  The three inputs are now proved in their own coordinates (`Forms.CommonFace`, core Lean, no
  imports): `Coord.quot_trace`, `Coord.quot_mul`, `Coord.quot_swap`, `Coord.offface_mass`,
  `Coord.normal_is_leak` (normal coordinate `= −1/2 + ℓ/2`), `Coord.on_face`; `Face.common_face`
  (BM-008's quantitative common-face theorem, with `Face.psd_form`, `Face.diag_nn`);
  `Tangent.opposite_tangents` and `Tangent.floor_bound` (the same-sign exclusion at `g = 2/5`).
  **Next:** the coordinate dictionary. Write a gate's quotient `L_U` (basis: classes of `e₁, e₂`) in
  the orthonormal basis of sum-zero vectors, show the Euclidean coefficient vector `x` of
  `Face.common_face` and the tangent/skew of `Tangent` are its coordinates, and prove
  `Gram_q = SᵀS − zzᵀ` so that `G ⪰ gI` gives `SᵀS ⪰ gI`. Then instantiate
  `SaturationFace.saturation` with these three and restate `TriangleCapacity` as an iff with no
  extra hypotheses; that also supplies the memory lane's `k = 3` base case.

## About the invariants
- **Proved** (`Obelisk.ExteriorField`, `Obelisk.Distinctions`, core only): the exterior field
  given by ports. A port is a pair of ring elements, two ports have a bracket
  `[p q] = p.u q.v − p.v q.u`, and an excitation is two ports; nothing else is put in and nothing
  moves. An excitation is wired to exactly its own two ports (`wired_iff`). Its form is
  `a u² + h u v + c v²` with `4ac − h² = −[p q]²` (`norm_eq`), so it is never in the interior
  field (`norm_nonpos`) and is on the boundary exactly when its two ports coincide
  (`norm_eq_zero_iff`); a form with `4ac − h² > 0` vanishes at no direction
  (`interior_has_no_port`). Round any three ports the brackets sum to zero against a fourth
  (`three_term`). The four distinctions are the ports `(0, 1)`, `(1, 0)`, `(1, 1)`, `(1, −1)`: a
  harmonic quadruple whose fourth member is forced (`fourth_forced`, `harmonic_iff`); the two
  exchanges differ by the sign in the two orders (`exch_anticommute`, `quarter_twice`); the unit
  is the sum of squared brackets with either pair, with the factor 2 between them
  (`unit_from_both`), and has no port (`unit_has_no_port`). Join with the locked file, with the
  chart stated in the hypotheses and no map defined: a point whose depth and radius are those of
  an excitation is an exterior site, on `Γ₀` exactly when the two ports coincide
  (`exteriorSite_of_excitation`, `onInterface_iff_coincide`; a cell meets the chart,
  `sample_cell`). The same derivation is on the other two sides: over the rationals as forms
  (`Forms.HarmonicQuadruple`, `Forms.BinaryForm`) and over the reals on the pairing space
  (`Analysis.Substrate.Harmonic`, where the ports number 2, 1, 0 by the sign of the determinant:
  `exterior_two_ports`, `boundary_one_port`, `interior_no_port`). Here an excitation is given by
  its ports, so no square root is taken and the ring is any ordered ring. Two excitations
  (`Obelisk.SharedPorts`, core only): they share a port exactly when the form of one at the two
  ports of the other, multiplied, is zero (`shares_iff`); their cross is a form made of brackets,
  and for `(p, q)` and `(q, s)` it is `2 [p s] [q w]²`, the boundary form at the shared port
  (`cross_shared`, from `three_term`); its norm is `−16` times that product (`cross_norm`), so
  the cross is on the boundary exactly when they share a port, in the interior field exactly
  when they are linked, and in the exterior field otherwise (`cross_boundary_iff`,
  `cross_interior_iff`, `cross_exterior_iff`); the two pairs of distinctions are linked and
  their cross is `−2` times the unit (`distinctions_linked`, `cross_distinctions`). The sandwich
  side has the commutator form of the same statement (`Forms.SharedPort`). **Next:** the three
  files joined by theorems, not by their headers: the form of an excitation as
  `Forms.BinaryForm`'s `Q = tI + xX + zZ` with `2t = a + c`, `2x = h`, `2z = a − c` (the port
  names here are those of `Forms.HarmonicQuadruple`; `Analysis.Substrate.Harmonic` has `is` and
  `is not` the other way round), and `4ac − h²` as four times the determinant of
  `PairingInvariants.pairingField`; the two exchanges as the two pairing mirrors of
  `PairingMirrors`; the two ports of `isPair` as the two Lagrangian lines of `Forms.Hyperbolic`;
  three or more excitations at once (a closed chain); the cylinder `r ≤ 1` in ports. (Built since:
  the boundary as the envelope of the planes of forms wired to one port, `Forms.BoundaryResponse`;
  the crossing and the first knots, next entry.)
- **Proved** (`Fusion.Crossing`, `Bridges.ClassicalCrossing`, core only, ring identities): the
  crossing and the first knots. One number `A` with inverse `B` and the loop value
  `d = −A² − B²`; two strands (`1`, `e`, `e e = d e`) and three (`1, e₁, e₂, e₁e₂, e₂e₁`), both
  associative; the crossing `σ = A + B e`. The crossings satisfy the braid relation (`braid`);
  `σ² = A² + (1 − B⁴) e`, so `σ² = 1` exactly at `A² = 1` and `σ² = −1` exactly at `A² = −1`
  (`cross_sq_eq_one_iff`, `cross_sq_eq_neg_one_iff`). Closures, each loop counting `d`: Hopf link
  minus two loops is `−d (d + 2)(d − 1)` (`hopf`; equal at `A² = 1`, opposite at `A² = −1`);
  trefoil minus a once-twisted loop at equal twist is `A d (d² − 4)(d² − 1)` (`trefoil`);
  figure-eight minus a circle is `d (d² − 4)(d² − 1)` (`figure_eight`). So both knots equal the
  circle at `d² = 4` (`A⁴ = 1`: `trefoil_classical`, `figure_eight_classical`) and at `d² = 1`;
  at `A⁸ = −1`, `d² = 2` (`ising_loop`, the Ising line's squared dimension) and both are minus
  the circle (`trefoil_ising`, `figure_eight_ising`). The join: on four ports, reading each
  strand as the bracket of its two ends, the crossing at `A = 1` is the third pairing
  `[p r][q s]` (`classical_crossing`, which is `ExteriorField.three_term`), and for the four
  distinctions it is the linked pair `isPair`, `bothPair` of `SharedPorts` (`crossing_linked`).
  So the exchange the invariants have is the crossing at the one value where no knot is seen,
  and `A` is the deformation that sees them. *Reading:* the `−1` at the Ising level is
  `(−1)^{Arf}` (Murakami 1985), and `(d² − 4)(d² − 1)` divides every knot's distance from the
  circle (Jones 1985); neither is cited in Lean. **Next:** `e` as the line `N` on the pairing
  space (`PairingSpace`: `N N = √2 N`), so the crossing is an element of the four-dimensional law
  and braiding is what calls for the fourth dimension; joining stacked pictures on ports (the
  inverse bracket, Penrose's binor calculus) so the classical closures are computed from ports;
  the Ising braids form a finite group and the Fibonacci ones do not (the method of
  `PairingInfinite`); more strands, and a knot as a closed chain of excitations.
- **Proved** (`Fusion.CrossingPowers`, core only): the crossing satisfies the Hecke relation
  `(σ − A)(σ + B³) = 0` (eigenvalues `A`, `−B³`, ratio `q = −B⁴`); `σᵏ = Aᵏ + cₖ e` with
  `−d cₖ = Aᵏ − (−B³)ᵏ` for every `k`; `(d − 2e)² = d²`, so `1 − 2e/d` is a reflection. At the
  Ising level (`B⁸ = −1`) `d σ² = A² (d − 2e)` and `σ⁴ = A⁴`; on three strands `σ₁²`, `σ₂²` are
  `A²` times the reflections `1 − 2eᵢ/d`. At the Fibonacci level (`B²⁰ = 1`) `d σ⁵ = A⁵ (d − 2e)`.
  *Reading:* on the pairing space the reflection is the channel sign of a pairing, so the two
  pairing mirrors are powers of the two braids. **Next:** land
  `Analysis.Substrate.PairingBraid` (written; its last compile had seven errors, all fixed, not
  re-compiled; branch `core/pairing-braid`, `STATE.md`): the turn-backs on the pairing space satisfy
  the three-strand relations; the braid relation there; at the Fibonacci level the fifth powers of
  the two crossings are the two pairing mirrors, so `σ₂⁵ σ₁⁵` has no power that is a scalar (from
  `PairingInfinite.pairRotation_iterate_ne_id` at `n = 5`), with `A = e^{πi/10}` shown to exist; at
  the Ising level the squares are the mirrors and `σ₂² σ₁²` acts as the half-turn. Then: the whole
  Ising braid image finite (quarter-turns about two perpendicular axes generate the octahedral
  group; or Coxeter's theorem on `B₃` modulo fourth powers as a `Cited` hypothesis); the crossing
  as a rotation of the four-dimensional law of Hermitian operators about its channel axis by the
  angle of `q`.
- **Proved** (`Readings.IntervalCochains`): the boundary's intervals form a cochain complex. Cells
  are arrows between cut points (1-cochains); flat is coboundary with no antisymmetry assumed
  (`gradient_iff_triangles`, `flat_iff_coboundary`), for bits too (`bit_flat_iff_coboundary`),
  with the kernel of `δ` the global flip (`bit_potential_unique`); the flat Shadow landing misses
  exactly the circulations (`shadow_kernel_iff`); Shadow and two points together miss exactly
  `EndpointKernel`'s squares (`both_landings_iff_squares`). The Games lane uses
  `gradient_iff_triangles` as its triangle-sum criterion (a results table is transitive exactly
  when every triangle sum vanishes). **Next:** the two-points kernel's complement `U_m` and the
  one field both landings see, `(−1)^i + (−1)^j` (v1 S3); gain holonomies as cycle sums (`Obelisk.EndpointGains`
  generalised: `∏ p_e^{c_e}` gain-invariant iff `c` is a cycle).
- **Proved** (`Bridges.KramersWannierSeams`): the prefix `Z j = X 0 ⊕ … ⊕ X (j−1)` has the seams
  as its coboundary, an interval's `xor` is the `xor` of its endpoints, and the map is a bijection;
  `X_j D = D Z_j Z_{j+1}` for the defect `Fusion.KramersWannier.D` on 3 and 4 sites. **Next:** the
  same for every `N` (not by `decide`).
- `Obelisk.Readings.CellPermanent` and `CellRadical` prove that on tables of total zero on the
  cells, the null directions of `σ₂` are exactly the multiples of `hook`, for every `n ≥ 3`, and
  that over all tables on the cells they are exactly the combinations of `topRow` and `hook`. The
  signs `(n−1)(n−2)/2 + 1` positive and `2n − 4` negative are computed exactly for `n = 3, …, 7`
  and not proved.
- Proved in Lean core (`Obelisk.Readings.NullPermanent` + `ObeliskV6.Bridges.PermanentBridge`):
  `perm(J + s·hook + u·topRow) = n! + u·(n − 1)!` for every `n = k + 2 ≥ 3` (`perm_null_plane`),
  and `perm(J + T) = n!` for every border-hook perturbation `T` on row 0 and column `n − 1` with
  zero total and zero interior row-0 sum (`perm_border_hook_level`). Still prose, not formalized:
  the `(2n − 3)` dimension count of the border-hook family and the formal identification of higher
  elementary permanent coefficients `σ_k` (`k ≥ 2`).
- `Obelisk.Readings.CellTouching` tries the touching rules that use only the setpoints (intervals
  meet; a shared setpoint depth). Under both, every two cells are two steps apart, so the
  commutator cone says nothing after two commutators. A commutator cone exists once a scale is chosen:
  grid levels (`grid_cone_commutes`), or a touching ratio `ρ` (`Obelisk.Readings.ScaleCone`).
  The ratio rule removes no cell, is unchanged by every rescaling toward `A` (the continuous
  family, no discrete levels), and gives a commutator cone in scale: `k` commutators reach at most a factor
  `ρ ^ k` in each setpoint depth, so `A` is reached in no finite number of steps. The value of
  `ρ` is not given by the invariants.
- `Obelisk.SwapFields` is stated for functions on all points. It is not restricted to the closed
  region `C` and the cells, and says nothing about which functions occur.
- `Obelisk.ScaleGauge` derives the ray shape of the boundary from invariance under rescaling about
  `A`. It takes the boundary as a graph `r = φ(d)` over depth, one per meridian. It does not
  derive why there is a boundary, nor the invariance itself: that is the reading of `A` as the
  centre of the rescalings.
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
  any other point, and that this Hessian is the metric of the closed region `C`. The v5 file was not read.
- Every Lean file of obelisk-v5 `main` (`cfbdb4f`) is now here, with the Lean files of v5 PRs #70
  and #71, of the branch `claude/project-thread-m20e8n`, and of the v5 locality workspace
  (`Readings/Pairing/`; see `README.md`). The Lean of obelisk-v3 is here as
  `archive/ObeliskArchive/V3/` (38 modules, own geometry, namespaces `ObeliskV3`, `ObeliskV3M`).
  The Lean of obelisk v1 (`obelisk-theory`) is here as `archive/ObeliskArchive/V1/` (115 modules,
  namespace `ObeliskV1`), with the five modules of v1 branch `claude/polarity-axes-488038`
  (`Polarity`, `GapSelection`, `Collapse`, `MirrorMeasure`, `FourChannels`) that v3 kept unbuilt.
  The Lean of obelisk-v2 (17 modules) is the same as v3's except import paths, so V3 carries it.
  The archive (`archive/`) is its own Lake package, checked weekly and on change.
  Kept on branch `archive/obelisk-v1-v3-lean`, not built: v1's `check/` axiom files (the guards
  replace them), v1's older originals and `formalization/` copies, and the October research Lean
  tests (`Deep`, `Deep2`).
  Still not here: the v3 footprint coupling. None of the v1 or v3 modules is stated on
  `Obelisk/Primitives.lean`; restating any of them on the invariants is open, one by one.

## Analysis: the Bethe permanent
- Proved: the Bethe permanent of an `n × n` matrix and its existence (`BetheN`); the support lemma
  and deletion off `M(A)`; relabelling; block multiplicativity of `per` and `bethe`; Theorem A,
  "if" (`BetheBlock.perm_eq_two_pow_mul_bethe`); the cycle lemma and `bethe = max(w₁, w₂)` on a
  single cycle (`BetheCycle`). The 2×2 pieces are in `Bethe`. The symmetric block
  `D·I + r(cos θ σ_z + sin θ σ_x)` has `ad − bc = D² − r²`: equal weights exactly on the lines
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
  The invariants do not give this chart; nothing here says it is the right one or the only one.
  The fold `(ρ + Z ρ Z)/2` sends the site `(x, y)` to `(x, x)`. Proved: the loss
  `h₂((1+x)/2) − h₂((1+y)/2)` is `≥ 0`, is `0` only at `x = y`, is `< log 2` for `0 < x`, and has
  zero cell mass; the matrix facts and the eigenvalues `(1 ± y)/2`. Not in Lean: von Neumann
  entropy. That the loss is the entropy the fold adds is the standard qubit identity, not a
  theorem here. The two numeric values (`0.143156` and `0.176398` bits) are a check in the module
  header, not theorems.
- `Analysis.Substrate` (21 modules: `Quadratic`, `Form`, `FormalReality`, `SpinFactor`, `Metric`,
  `Spectral`, `Setpoints`, `Polarity`, `Dual`, `Circular`, `Volumes`, `AutDimension`,
  `PrimitivesBridge`, `Necessity`, `BoundarySymmetry`, `PairingSpace`, `PairingMirrors`, `PairingOrder`, `PairingHalfTurn`, `PairingInfinite`, `Harmonic`) formalizes metric-free quadratic emergence over `ℝ`: from a formally real
  `QuadraticLaw E` (`x² = 2τ(x)x − q(x)e`), it proves `u ∘ v ∈ ℝ e` on `ker τ`,
  positive-definiteness of the trace bilinear form, operator-trace identity
  `Tr(L_{x ∘ y}) = dim E · metric` (`leftTraceForm = Tr(L_{x ∘ y})` at `dim E = 3`,
  `trace_leftMul_mul`, `leftTraceForm_eq_trace_leftMul_mul`), idempotent angle `cos² θ = 1/2` in the derived metric
  (`unit_idempotent_cos_sq`), equal-length orthogonal exterior setpoint arms
  (`setpoint_arm_norm_sq`, `setpoint_arm_orthogonal`), arbitrary-dimension convex polarity
  `CylinderBall = (ConeBall)°` (`cylinder_iff_polar`), flat lateral first fundamental forms
  (`coneChart_flat`, `cylinderChart_flat`), non-vacuity on `ℝ³` (`spin3Law_formallyReal`),
  `MeasureTheory` pushforward volumes `π/3, 2π/3, π` (`1 : 2 : 3`) on `Spin3`
  (`derived_volume_1_2_3`), group isomorphism `Aut₁(J) ≃* SO(ker τ)` (`autOneEquivSpecialOrth`),
  dimension forcing `dim(ker τ) = 2` and `dim E = 3` from nontrivial abelian `Aut₁(J)`
  (`finrank_traceKer_eq_two_of_autOne_nontrivial_abelian`,
  `finrank_eq_three_of_autOne_nontrivial_abelian`), canonical `QuadraticLaw` + normalized trace
  extraction `τ(x) = Tr(L_x) / dim E` from the pure subspace condition
  `∀ x, ∃ a b : ℝ, x² = a • x + b • e` with `e ≠ 0` (`SubspaceQuadraticLaw.toQuadraticLaw`,
  `trace_leftMul`, `SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace`), and an explicit
  meridian join, centred at the point `A`, to `Obelisk/Primitives.lean` (`PrimitivesBridge`: `meridianField`
  maps `Obelisk.apex` to `0`, identifies `Obelisk.swap` with Jordan multiplication `L(μ θ)`
  (`meridianField_swap_eq_mul`), classifies `InInterior` (`J.norm > 0`), `OnLateralInterface`
  (rank-1 `c₊` ray, `J.norm = 0`), `IsCell` (`J.norm ≤ 0`), and `InStrictExterior`
  (`Substrate.Exterior`), and proves the cross-meridian bilinearity no-go
  `no_bilinear_mul_for_l1PlanewiseSquare` showing the `ℓ₁` square-pyramid planewise square map
  satisfies `sq x ∈ ℝ e + ℝ x` globally yet admits no bilinear product).
  Scope / not in Lean here: `Obelisk/Primitives.lean` indexes meridians by a bare type `Θ` with no
  cross-meridian linear structure, so linear invariants and pooled readings alone underdetermine
  cross-meridian bilinearity (`mul_add`); deriving `QuadraticLaw` from a convex cone with unit `e`
  requires an added cross-meridian symmetry hypothesis (e.g. boundary-ray transitivity of cone
  automorphisms fixing `e`, via compact-stabilizer Haar averaging), and `1 : 2 : 3` (`1 : d : d + 1`
  across general gauge cones) characterizes horizontal dimension `d = 2` rather than circularity.
  Which hypotheses of the dimension theorem are needed (`Analysis.Substrate.Necessity`), read on
  the family `diagLaw m ε` (the law on `ℝ × ℝ^m` with coefficient form `∑ ε_i u_i v_i`):
  `hypotheses_hold_together` (on `diagLaw 2 (1, 1)` formal reality, a nontrivial `Aut₁` and an
  abelian `Aut₁` all hold, and the dimension is 3, so the theorem is not vacuous);
  `nontrivial_needed` (`pairLaw`: formally real, `Aut₁` trivial, dimension 2); `abelian_needed`
  (`diagLaw 3 (1, 1, 1)`: formally real, `Aut₁` nontrivial with two elements that do not commute,
  dimension 4); `formallyReal_not_forced` (the split law `diagLaw 2 (1, −1)`: `Aut₁` nontrivial
  and abelian, dimension 3, not formally real); `diagLaw_two_autOne_comm` (for `m = 2` and
  `ε_0 ≠ 0` the special automorphisms commute, for any sign of `ε_1`).
  Not proved: that `FormallyReal` can be removed from
  `finrank_eq_three_of_autOne_nontrivial_abelian`. The examples show that formal reality does not
  follow from the other two hypotheses and that on them the dimension is 3 without it; they do not
  show it is unnecessary. The single statement "for any finite-dimensional law, `Aut₁` is abelian
  and nontrivial exactly when `dim ker τ = 2` and the form is nonzero" is argued on paper only
  (obelisk-v5 `.arkenos/research/square-law/AUDIT.md`, T6; that audit marks its degenerate cases
  in dimension at least 3 as paper proofs). In Lean there is its forward direction under
  `FormallyReal`, and its backward direction on `diagLaw 2 ε` with `ε_0 ≠ 0`. Also not in Lean:
  the zero form on the plane, and that the square law itself is needed (`IsAut` is defined only
  for a `QuadraticLaw`).
  Boundary symmetry (`Analysis.Substrate.BoundarySymmetry`): `gauge_eq_const_mul_norm` and
  `exists_quadraticLaw_of_transitive_isometries`. Let `N` be a gauge on a real inner product
  space `V` and let linear maps that preserve the norm act transitively on `{N = 1}`, the
  boundary rays of the epigraph `{a ≥ N(u)}` in `ℝ × V`. Then `N` is a constant multiple of the
  norm, and the planewise square map `(a, u) ↦ (a² + N(u)², 2a u)` is the square of a
  `QuadraticLaw`. That file takes two added hypotheses, neither from
  `Obelisk/Primitives.lean`: the symmetry, and that it preserves an inner product.
  **Proved** (`Analysis.Substrate.BoundarySymmetryAverage`): the second hypothesis is removed.
  A finite group of linear automorphisms of a finite-dimensional real space preserves a positive
  definite symmetric form, the sum of the squares of coordinates over the group
  (`avgForm_invariant`, `exists_invariant_form_of_finite`); a compact group that acts linearly
  and continuously preserves one too, the Haar integral (`haarForm_invariant`,
  `exists_invariant_form_of_compact`). So if a finite group, or a compact group acting
  continuously, acts linearly and transitively on `{N = 1}`, the planewise square map is the
  square of a `QuadraticLaw` with unit `(1, 0)`, with no inner product assumed
  (`exists_quadraticLaw_of_transitive_finite_group`,
  `exists_quadraticLaw_of_transitive_compact_group`). The hypothesis that remains is the
  symmetry: a compact group acts transitively on the boundary rays; the rival
  `l1PlanewiseSquare` shows it cannot be dropped. A finite group is transitive on `{N = 1}` only
  when `V` has dimension at most 1, so the compact statement is the one with content. **Next:**
  that the group of all linear automorphisms of the closed region that fix the unit is compact
  (then "compact" follows from "preserves the closed region and fixes the unit"). The
  equivalence with the parallelogram law for `N²`, and the converse, are not in Lean either.

- **Tunnelling and transport: transmits or tunnels is the stratum of the holonomy.** Proved:
  `Analysis.Tunnelling` (`stepForm_det`: band, band edge and gap are the definite, degenerate and
  indefinite strata of the step's own form; `barrierForm_remainder`: the band edge is the null locus of
  `ρ − hω`; `transmission`, `refl_ratio`, `gap_law`, `edge_law`, `interior_bounded`: one Chebyshev
  law `R/T = V²U_{N−1}(tr M/2)²/(4s²)`; `gap_distance_rate`, `gap_rate`: `η_N/N → 2κ`;
  `neg_log_bounds`: `η − 2 log 2 < −log T < η`); `Analysis.TunnellingHolonomy`
  (`transmission_general`, `lead_pairing`, `inv_trans_cosh`: `1/T = (1 + cosh d)/2` with `cosh d`
  the Lorentz pairing of the lead's form and its image; `resonance_iff`: `T = 1` exactly when
  `Q_P ∝ Q_L`; `chain_law`, `chain_gap`: `R/T` of `N` links is `U_{N−1}(tr H/2)²` times one link's;
  `triangle_trace`, `square_stratum`, `square_rapidity`: the triangle is interior, the square
  exterior with rate `2|log x|` per loop); `Bridges.LosslessHolonomy` (core, `ℚ(i)`:
  `lossless_iff`: keeping the exterior current form `Z` is `SU(1,1)`; `transmission`,
  `inv_trans_cosh`, `resonance_iff`: resonance is fixing the centre; `trace_real`: keeping any
  invertible form forces a real trace; `square_lossless_real`: a lossless complex square has `x`
  real or `|x|² = 1`). **Next:** (1) run the scattering statements through `engine/seam/`'s
  controls (gauge/coboundary invariance, `T_L = T_R` null), as AGENTS.md asks for scattering
  statements about the sandwich; (2) prove `η = d` as a statement about `HilbertDisk.hilbert`
  (now it is the Lorentz pairing `cosh d`, with `hilbert = 2d` by convention); (3) with the GR lane
  (handed over 10 Dec): whether `2|log x|` per crossing square is the area per crossing word, and
  whether the value `2 log 2` (`x = 2`) of `EntanglementEquilibrium` is forced.

## Games between the two fields

Proved (`Obelisk/Readings/Games/`, core only):
- `Tables`: game tables; zero-sum, common-interest and gradient tables; exact potentials. The
  cocycle criterion `gradient_iff_cocycle`: a table is a gradient exactly when every triangle sum
  vanishes (the full simplex has no first cohomology). A zero-sum symmetric game has an exact
  potential exactly when its table is a gradient. Rock–paper–scissors is the smallest table with
  a cyclic part (`rps_not_gradient`, `two_strategies_gradient`).
- `Swap`: each field chooses a setpoint depth; the play is a point and the boundary is the set of
  plays where the two choices agree. A payoff is zero-sum between the fields exactly when it is odd
  under the swap `Φ`, of common interest exactly when it is even, and every payoff splits uniquely
  into the two. A zero-sum game is a draw on the boundary. Join with `EndpointKernel`: a zero-sum
  table is fixed by its endpoint totals exactly when it is a gradient, so the totals see the
  transitive part and lose the cyclic part.
- `Split`: every zero-sum table on `n` strategies is its rating's gradient plus a cyclic part with
  zero row sums, the two orthogonal; triangle sums read only the cyclic part.
- `MeasureGuess`: at a point `(D, v)` guessing pays `|D|` and measuring pays `Obelisk.BaseNorm`'s
  base norm `max(|D|, k|v|)` (half the trace norm of a matrix with eigenvalues `D ± k v`,
  `half_trace_norm`). The value of measuring is zero exactly on the convex cone; at an exterior
  site it is the departure `r + h − 1`, so among exterior sites it is zero exactly on the boundary.
  The replicator step on {measure, guess} rests at a mixed population exactly on the boundary
  (`rest_iff_boundary`).
- `ObeliskV6/Analysis/Games/Replicator` (Mathlib): along the replicator flow of a zero-sum game the
  mean payoff is zero and the relative entropy of an interior rest point to the population is
  constant (`relEnt_const`), with `Information.Shannon.relEnt`, the repository's one relative
  entropy.
- `ObeliskV6/Analysis/Games/Kelly` (Mathlib): a bettor who stakes the fractions `b` on a race with
  law `p` and odds `o` grows at `Σ p log(b o)`, which falls short of staking `p` itself by exactly
  `relEnt p b` (`growth_gap`), so the law is the best bet and the only one (`kelly_optimal`,
  `kelly_unique`). **Kelly growth as a channel rate** (`sideInfo_gain`): seeing a side reading
  before betting raises the best growth by exactly `sharedInfo P`, the mutual information between
  the outcome and the side reading. The informed bettor stakes the posterior, the replicator step
  of `Bayes`.
- `TwoPort`: two-port games (a symmetric game on the radial and vertical ports) and Maynard
  Smith stability over `ℚ`. The swap of the two fields exchanges the ports, and the stable set of
  the swapped game is exactly the swap of the stable set (`ess_portSwap`); in a game the swap
  fixes, a unique stable share is `1/2`. The port-sharing game has exactly one stable share,
  `1/2`, and at every exterior cell off the boundary the radial and vertical arms are equal (both
  the departure), so the stable set there is `{1/2}` (`cell_ess_iff`). Exact certificate:
  `engine/games/two_port_ess.py` (closed form against the definition, covariance on 2401 games,
  unswapped null control differs on 1820), in the full gate.
- `Bayes`: one replicator step with a population-free fitness is Bayes' rule; two steps are one
  step with the product fitness (`repStep_comp`); an equal fitness leaves the population alone.
- `Cochains` (join with `IntervalCochains`): a table is flat exactly when its cyclic part vanishes;
  a table minus its cyclic part is the coboundary of its rating, so the cyclic part represents the
  table modulo coboundaries.
- `PortGraph`: an agent (an exterior element up to scale) is an unordered pair of distinct
  directions, its ports; a population is a graph with ports as vertices and agents as edges. Two
  different agents share at most one port (`two_shared_same`, `shareOne_unique`). An agent's two
  strategies are its two ports, and reading it the other way round is `portSwap` (`mixAt_flip`,
  `flip_ess`).
- `Congestion` (the game read from incidence alone: an agent pays the number of agents on the port
  it uses). `rosenthal`: one agent's change of port changes `Σ_v load(v)²` by twice its change of
  cost, so it is an exact potential game whose potential is the sum of squared counts per port
  (the count per port is the sufficient statistic; the count itself is not the potential). The
  half-and-half mix at every agent rests exactly when every agent joins two ports of equal degree,
  that is when every part of the graph is regular (`half_rest_iff`); there the replicator field
  along a circulation `y` is exactly `(1/4 − ε² y_i²) · 2ε y_i` (`half_breaks_along_cycles`): the
  swap-symmetric mix breaks along every cycle of agents, and a cycle settles on one of its two
  orientations. Exact certificate `engine/games/port_graph.py` (all 1023 graphs on at most five
  ports): Rosenthal on 393660 moves; rest exactly on the 78 regular graphs; linearisation
  `−(1/4)(MᵀM − 2I)`; breaking along a cycle on 53, neutral on the 25 matchings, stable on none;
  coordination (the null control) flips the sign. In 410 graphs some agent uses the same port in
  every potential minimiser (an agent hanging off a triangle is pushed to its free port).
  What congestion conserves: nothing. It is a potential game, so the zero-sum conservation of
  `relEnt` (`Replicator`) does not apply; its replicator flow runs down the potential instead.
- `ObeliskV6/Bridges/Games/CrossRatio` (join with `Forms.HarmonicQuadruple` and
  `Forms.SharedPort`): two agents with no shared port carry the cross-ratio of their four ports.
  A projective map multiplies every bracket by its determinant, so the cross-ratio, and every
  payoff that is a function of it, is unchanged by every projective change (`crossRatio_apply`,
  `payoff_invariant`). Exchanging the two agents leaves it unchanged, so cross-ratio payoffs are
  common-interest games: potential games with no zero-sum and no cyclic part
  (`crossTable_commonInterest`, `crossTable_zeroSum_iff`); reading one agent the other way round
  inverts it; a shared port makes it degenerate. **The harmonic case**: the agent `{c, d}` sends
  `A`'s port `a` to `A`'s other port `b` exactly when the cross-ratio is `−1`
  (`[B a, b] = crossNum + crossDen`, `harmonic_iff`), and mutually (`harmonic_mutual`): there each
  agent's exchange of its two ports is carried out by the other agent. The agents of the harmonic
  quadruple are `−Z` and `−2X` (`portElement_zero_infty`, `portElement_one_negOne`,
  `dualities_harmonic`). Two agents with one port in common share exactly one port in the sense
  of `Forms.SharedPort`, so their commutator is a nonzero boundary element (`agents_share_one`).
- `ObeliskV6/Analysis/Games/PortKelly` (Mathlib): knowing the outcome is worth exactly its entropy
  (`known_gain`). If an agent learns which of its two ports is live (for example through a shared
  port, by the reading of `PortKelly`), that knowledge is worth the entropy of its port law
  (`shared_port_worth`), one bit at the even mix (`shared_port_half`): Kelly 1956, classical. A
  reading independent of the outcome is worth nothing (`independent_worth_zero`).
- `ObeliskV6/Analysis/Games/SharedPortKelly` (Mathlib; **the join for referee C54**): ports carry
  independent states; agent `A` bets on the state of its port `p`, agent `B` reads its own two
  ports. The joint law of `A`'s outcome and `B`'s reading is derived from the port states
  (`joint_shared`: `[a = b₁] μ_p(a) μ_t(b₂)` when `B` holds `p`; `joint_disjoint`: a product when it
  holds neither). Seeing `B`'s reading raises `A`'s Kelly growth by exactly `H(μ_p)` when they share
  the port bet on (`shared_gain`, one bit at the even law, `shared_gain_half`) and by nothing when
  they share no port (`disjoint_gain`).
- `Triangle` (three agents). The number that first appears with three agents is the triple
  `ω = tr(A[B, C])` (`Bridges.Ladder`); on agents it is `0` on every star (`triple_star`) and
  `−8 [a,b][b,c][c,a]` on every triangle (`triple_triangle`), nonzero for distinct ports. On three
  strategies the cyclic part of every zero-sum table is `−(triangle sum / 3)` times
  rock–paper–scissors (`cyc_three`): **the cyclic part of a three-agent game is exactly its triangle
  term.** The game in which each pair of three agents plays through the third has triangle sum
  `3ω`, so it is a coboundary exactly when `ω = 0` (`medium_gradient_iff`): always on a star
  (`star_gradient`), never on a triangle of distinct ports (`triangle_not_gradient`). For a
  population (each meeting pair plays through every third agent meeting both), **the game is a
  coboundary exactly when the graph of agents has no triangle**, for every finite simple graph on
  ports in general position (`Population.pop_gradient_iff`: a third agent meeting two agents either
  shares their port, `star_zero`, or closes the unique triangle on them, `triangle_ne`,
  `closer_unique`); exact certificate `engine/games/triangle_graph.py` on all 1023 graphs on five
  ports, in the full gate.
- `Linking`: the contact of two agents (shared, linked, unlinked; `Obelisk.SharedPorts`) is
  symmetric (`contact_symm`), so every game read from it is common interest with no zero-sum or
  cyclic part (`contactTable_commonInterest`, `contactTable_zeroSum_iff`). In a two-strategy
  game the swap fixes, half and half is stable exactly when meeting the other pays more than
  meeting oneself (`swapFixed_ess_iff`); so two agents coexist at half and half exactly when their
  contact pays more than sharing (`pair_contact_ess_iff`). **Linking does not change which
  graphs rest**: a payoff that does not depend on which port an agent uses leaves the congestion
  field unchanged (`orientation_free_field`). The certificate tabulates triangles, stars and
  linked pairs against rest, coboundary and the least potential (`certs/triangle_graph.json`).
- `ObeliskV6/Analysis/Games/TriangleFlow` (Mathlib): the triangle game is `ω` times the cyclic
  table, zero-sum, with the even mix at rest; along its replicator flow the relative entropy of
  the even mix to the population is constant (`triangle_relEnt_const`). **Triangles do not break
  the conservation**: they make the flow turn round the even mix; on a star nothing moves
  (`star_still`).
- `ObeliskV6/Bridges/Games/Commutator` (join with `Forms.Traceless`): **is the replicator a
  commutator flow?** Along `dA/dt = [A, B]` the rates of `sq A` and `tr(AB)` are zero (`sq_rate`,
  `trB_rate`) and the ports move by `−B` (`fix_rate`); brackets, hence cross-ratios, of agents
  moving by the same `B` are constant (`bracket_rate`, `crossNum_rate`). Moving an agent's mix
  point `[s : 1 − s]` by `−B` moves `s` at the quadratic rate `B.fixPoly s (1 − s)`; the
  replicator moves it at `s(1 − s)(β + κs)`. **Some `B` does exactly this at every `s` exactly
  when `κ = a − b − c + d = 0`** (`commutator_iff`), and then `B = −(β/2) Z` commutes with the
  agent whose ports are the strategies. With `κ ≠ 0` and an interior rest point the replicator
  has three rest points and a nonzero `B` moves at most two points of the line not at all, so no
  commutator flow carries it. A zero-sum two-port game has `κ = 0`, no interior rest point and
  nothing to conserve; relative entropy conservation needs three strategies. **Two splits**:
  exchanging an agent's ports is conjugation by the exterior element `X`
  (`portSwap_conj`, even/odd = commuting/anticommuting with `X`), while zero-sum against common
  interest is the split by the interior element `J = [[0, 1], [−1, 0]]` (`zeroSum_iff_J`,
  `commonInterest_iff_J`); they are different splits, they commute, and every zero-sum two-port
  table is odd under the exchange of ports (`zeroSum_portSwap_odd`), not conversely
  (`Z_odd_common`). For an agent `A`, `B = B∥ + B⊥` with `B∥` along `A` commuting and `B⊥`
  anticommuting (`commutant_split`). **The population** moving by the commutator with its sum:
  the sum is constant (`total_still`), and so are every `tr(A_i A_j)` and every triple number
  (`pair_rate`, `triple_rate`): the triangle game keeps its table while the ports turn, and its
  replicator conserves relative entropy on that fixed table. Commutator flows are symmetries of
  every port game; the replicator moves within one. Exact certificate
  `engine/games/commutator.py` (exact Cayley steps; Euler control; all 2401 two-port games: a
  commutator flow on exactly the 231 with `κ = 0`, on none of the 882 with an interior rest point).
- `Cubic` (**the cubic of a game**). With `p = a − c`, `q = b − d`, the two-port replicator in
  homogeneous coordinates is `C / L`, `C = x y (p x + q y)`, `L = x + y`: three rest points (the
  roots of `C`: the two ports and `[q : −p]`) and one pole. `disc C = (p q)²`, a square: the rest
  points are always real. The third is a port when `p = 0` or `q = 0` (repeated), on the pole when
  `p = q` (the commutator case `a − b − c + d = 0`), and a mix exactly when the agents `{ports}` and
  `{rest point, pole}` are linked (`interior_iff_linked`). **As forms all games with three
  distinct rest points are alike, sign included** (`forms_one_class`: `C(q x, p y) = (p q)² x y (x + y)`,
  and `v ↦ −v` flips the sign), so the expected "only the sign is left" is false for the form.
  **With the pole the four points carry the cross-ratio `p / q = (a − c)/(b − d)`**
  (`game_cross_ratio`), inverted by exchanging ports: up to projective change two-port games are a
  one-parameter family (negative cross-ratio for an interior rest point), not finitely many.
  Stability: `κ = p − q = [(p, q), (1, 1)]`, the bracket of the third root with the pole; the
  interior rest point is stable exactly when `κ < 0` (hawk–dove, `p < 0 < q`), unstable for
  coordination (`q < 0 < p`); `κ = 2(i − x)` in the parts `iI + jJ + xX + zZ`, so the zero-sum part
  never decides stability (`kappa_parts`). The Hessian `−4(p²x² + pqxy + q²y²)` is definite (an
  interior element) for every game with three distinct rest points and blind to the sign
  (`hessian_scale`): it does not decide the class; the bracket with the pole does.
  `ObeliskV6/Analysis/Games/CubicEntropy`: the relative entropy to the interior rest point changes
  at exactly `κ (s − s*)²` (`kl_rate`), a Lyapunov function for hawk–dove, conserved only when
  `κ = 0`. Exact certificate `engine/games/cubic.py` (all 2401 games; 12 distinct cross-ratios
  among the interior ones). **Four rest points**: a game whose advantage is quadratic in the mix
  (three players, or a three-port game along an edge) has a quartic `x y Q` and up to four rest
  points, whose own cross-ratio is a second modulus independent of the pole.
- `ObeliskV6/Bridges/Games/ThreeStrategy` (join with `Forms.TracelessThree`, the rung `n = 3`).
  **The rest points of a three-strategy game are the fixed points of the quadratic map
  `x ↦ x ∘ Ax`** of the plane (`rest_iff`), as an agent's ports are the fixed points of a linear
  map: the three corners, one on each edge (each edge is a two-port game and its rest condition is
  that game's cubic, `edge_cubic`) and one inside, `1 + 2 + 4 = 7` (the standard count for a
  quadratic map; 3232 of the 15625 certified games have all seven distinct). The pole is the line
  `x₁ + x₂ + x₃ = 0`. **The invariants**: corners and pole line are a projective frame, so the
  invariants are the game's own data relative to it, five numbers: the three edge cross-ratios
  `χ_ij = −a_ji/a_ij` and **two** more, the position of the interior rest point (the expected
  "one more" is two); `reconstruct`: with them the game is fixed up to scale (certificate: each of
  2896 invariant tuples is one game up to scale), the sign of the scale remaining. **Rock–paper–
  scissors**: `x₁x₂x₃` is conserved (`rps_product_rate`), and `x₁x₂x₃ = m³ − m s + d` in the
  `n = 3` invariants `s = tr(Y²)/2`, `d = det Y` of `Y = diag(x) − mI` (`product_invariants`): the
  conserved relative entropy to the centre is `−log 3 − (1/3) log(1/27 − s/3 + d)` at total one.
  **It is not a commutator flow of the rung `n = 3`** (`not_commutator`, `rps_moves`): a `B`
  fixing the corners and the centre is scalar; only a population-free fitness gives a linear
  motion (`constant_fitness_linear`). **Linking in the plane** (`inside_iff_linked`,
  `third_edge`): the interior rest point is inside the triangle exactly when on two edges (then all
  three) the corners separate its cevian foot from the edge's pole point. Exact certificate
  `engine/games/three_strategy.py`, in the full gate.
- `ObeliskV6/Bridges/Games/ComplexPorts` (join with `Forms.ComplexChange`, over `ℚ(i)`): **when
  ports are complex**, everything that was a ring identity survives: agents as pairs and their
  graph on the sphere `ℚ(i) ∪ {∞}` (`sphere_two_shared_same`), the projective invariance of the
  cross-ratio (`crossNumC_apply`), its behaviour under exchanging agents and reading one the other
  way round (`crossC_swap`, `crossC_flip`), and the triangle term (`triangle_ne_zero_C`). The real
  payoffs are the real functions of the one invariant `τ = ((χ + 1)/(χ − 1))²` (`tau_flip`,
  `tau_swap`), all of common interest (`complexTable_commonInterest`). **Linking**: two pairs on a
  sphere do not separate; four points lie on a circle exactly when the cross-ratio is real
  (`Concyclic`) and on it separate exactly when it is negative (`CLinked`); for real ports this is
  the real resultant (`real_points_linked`). Reality alone is not enough (`concyclic_not_linked`;
  264 of 400 certified concyclic samples); `{0, ∞}` and `{1, i}` lie on no circle
  (`not_concyclic`); the three dualities' port pairs are pairwise linked on great circles
  (`octahedron_linked`). Exact certificate `engine/games/complex_ports.py`, in the full gate.
- `Hypergraph` (**agents wired to any number of ports**; a port with several agents is one
  attachment of all of them). The pairwise graph of agents loses information that the triple
  number keeps: three agents through one port and three agents sharing ports pairwise meet
  pairwise alike (`config_both_meet`) and have triple numbers `0` and `−8[a,b][b,c][c,a] ≠ 0`
  (`config_one`, `config_two`). The potential `Σ_v load(v)²` survives unchanged
  (`hyper_rosenthal`). **What replaces "regular"**: the uniform mix rests exactly when the ports of
  every agent have the same weighted degree `w(v) = Σ_{j wired to v} 1/k_j` (`uniform_rest_iff`).
  Exact certificate `engine/games/hypergraph.py` (6195 populations of 2- and 3-port agents;
  Rosenthal on 1272800 moves; 95 at rest).
- `ObeliskV6/Bridges/Games/Composition` (**composition and credit**, from principles about agents
  turned into statements). *A composite can do what neither part can*: two moves done and undone
  give the commutator at second order (`group_commutator`), and two exterior moves `X`, `Z` reach
  the interior direction `[X, Z] = 2XZ` (`exterior_compose_interior`), while Bayes steps compose
  within their class (`Bayes.repStep_comp`). *Three degrees of obstruction*: degree 0, a rating is
  unique up to a constant (`rating_unique`); degree 1, the triangle criterion
  (`Tables.gradient_iff_cocycle`); degree 2, the exchange of ports and the zero-sum/common-interest
  transposition commute on every table (`symmetries_commute`) while the matrices `X`, `J` that carry
  them out anticommute (`lifts_anticommute_XJ`): the sign 2-cocycle is the obstruction to lifting.
  *Relational invariants modulo gauge*: the frame map of three ports (a projective change,
  `frame_det`) sends them to `0, ∞, 1` and the fourth to `[den : num]` (`frame_d`); two
  configurations land alike exactly when their cross-ratios agree (`same_frame_iff`).
  `ObeliskV6/Analysis/Games/Credit` (Mathlib): credit (growth over the agent that predicts
  nothing) is `D(p‖u) − D(p‖b)` (`credit_eq`); *a zero witness earns nothing*
  (`credit_uniform_zero`); *a mismatch buys nothing*: no prediction earns more than the true law,
  and only it earns that much (`credit_le`, `credit_eq_max_iff`); credit is positive exactly when
  the prediction is closer to the outcome than the even law (`credit_pos_iff`).
- `ObeliskV6/Bridges/Games/ResponseGame` (**the one-bit theorem as a game**; join with
  `Bridges.Information.OneBit`). A responder is paid the weight `w(s)` of its answer in the
  environment's symmetric law, the same against every population, so the replicator on responses
  is Bayes' rule and stability is a comparison of weights (`free_ess_iff`). **Below one bit**
  (symmetric, `C > ½`, identity not a majority) harmonic conjugation is stable against every
  other response and no other response is stable against it (`harmonic_ess`,
  `harmonic_unique`); **at the sharp witness** it is paid `0` and not stable, and no response is
  strictly stable (`sharp_not_ess`, `sharp_no_strict`). **The valley**: for two responses the
  population's collision is `½ + 2(s − ½)²` (`pop_collision`), so every path from identity to
  harmonic crosses one bit (`path_crosses`); it is a valley in collision, not in fitness: each
  replicator step multiplies the odds by `a/b` (`odds_step`, `step_down`) and the population is
  past one bit once `(n + 1)(b − a) ≥ a z₀` (`crossing_time`). **Selection alone crosses from every
  mixed start; it cannot leave the pure identity state** (`pure_rest`), so drift is needed only
  to seed harmonic conjugation. **The cubic**: payoffs that ignore the population are the
  commutator case `p = q` (`free_commutator`); with a reward `λ` for matching another responder,
  `λ²(p + q)² = (2C − 1)(p − q)²` (`coord_tau`): `τ = ((χ + 1)/(χ − 1))² = (2C − 1)/λ²`, and **one bit
  is the harmonic point `χ = −1` of the family** (`one_bit_harmonic`).
  `ObeliskV6/Analysis/Games/MajorityKelly` (Mathlib): the majority bettor's credit is
  `D((m, 1 − m) ‖ (½, ½))` (`majority_credit`), zero exactly at `m = ½` (`majority_credit_zero_iff`),
  which for the two-point law is collision `½` (`collision_half_iff`): at one bit the majority is
  worth nothing. Exact certificate `engine/games/response_game.py`, in the full gate.
- `ObeliskV6/Bridges/Games/TwoCells` (**games on two cells**; join with `Bridges.ManyCells` and
  `Bridges.RelationalCoordinate`). **`J ⊗ J` is invisible to every game played locally** (real
  slice): `tr(Q(A ⊗ B)) = tr(JA) tr(JB)` and `tr(JS) = 0` for symmetric `S` (`tr_Q_kron`,
  `tr_J_symm`), so every joint reading of real local effects is the same for preparations that
  differ by a multiple of `Q` (`local_blind`). In the 3+1 case a local `Y` reading on each cell
  sees it (`complex_sees_Q`: `tr(Q(Π ⊗ Π)) = −1` for `Π = (I + Y)/2`). **Correlation devices**: a
  product state read locally gives a product law (`product_device`); the Bell states give the fair
  coordination and fair hawk–dove laws (`P₀₀P₁₁ − P₀₁P₁₀ = ±¼`, `bell_coordination`,
  `bell_hawk_dove`), correlated equilibria (`coordination_ce`, `hawk_dove_ce`) that no product
  device reaches; **shared classical randomness reaches them too** (`classical_reaches`), so for
  games with no inputs entanglement adds nothing beyond a shared coin, in the real slice and in the
  3+1 case. **With inputs it does**: CHSH is `±2` on every classical assignment (`chsh_classical`)
  and `4/√2 = 2√2` on the real Bell state with real observables (`chsh_real_bell`). **The coupling
  as a move**: `U = cI + s(J ⊗ X)` sends `Q` to `(c² − s²)Q − 2cs(I ⊗ Z)` (`coupling_reads_Q`), so
  the two preparations `(I ± Q)/4` become a local `Z` bias `∓2cs` (`coupled_bias`).
  `ObeliskV6/Analysis/Games/CouplingValue` (Mathlib): the move is worth exactly the shared
  information of the coupled reading with the preparation (`coupling_value`), positive exactly
  when the coupling turns (`coupling_value_pos_iff`); it pays exactly when that exceeds its cost.
  Exact certificate `engine/games/two_cells.py`, in the full gate.
- `ObeliskV6/Bridges/Games/CHSH` (**CHSH on the real slice**). A real `±1` setting is a
  reflection `R(u)`; two anticommute exactly when their vectors are orthogonal (`anticomm_iff`) and
  their commutator is a multiple of `J` (`comm_is_J`). On the real Bell state the normalised
  correlation is `u·v` (`bell_correlation`). `C² = 4 − [A₀, A₁] ⊗ [B₀, B₁]` (`chsh_square`): the
  derivation's commutator is the whole excess over the classical `4`. **Tsirelson for the real
  slice**: `S² ≤ 8` for every four rational unit settings on the real Bell state (`tsirelson_bell`).
  The equality `S² = 8` has no rational instance (`CHSHDefect.rat_sq_ne_eight`,
  `optimum_hyp_empty`), so `optimum_anticommute` is vacuously true over `ℚ` and proves nothing
  about anticommutation (its hypothesis requires infinite descent, so `tools.obelisk sat` leaves it
  in `open-prop`). With Bob's
  vectors of square `2`, expression `±8` does force both dots to vanish (`optimum_unnormalised`,
  `optimum_at_eight`), and the derivation's settings attain `8` (`derivation_attains`). `bob_half`
  is the direct ratio for the vectors `(0, 1)` and `(1, 1)`. At the
  derivation's settings (Alice `X`, `Z`; Bob `X ± Z`, each squaring to `2I`, `sq_XpZ`) the
  expression is `4|Φ⁺|²` (`value_at_derivation`), so the value is `2√2 ∈ ℤ[√2]` (`value_exact`).
  **As a game**: classical value `3/4` (`chsh_game_classical`), quantum value
  `(2 + √2)/4 = cos²(π/8)` (`chsh_game_quantum`, `cos_sq_pi_8`); the optimal state is the joint
  fixed direction of `⟨XX, ZZ⟩` with both signs `+` (`bell_lagrangian`), the entangled Lagrangian
  of `ManyCells`. Exact certificate `engine/games/chsh.py`, in the full gate.
- `ObeliskV6/Bridges/Games/GHZ` (**a game with no classical strategy, in the real slice**).
  Mermin's game on the derivation's own words: `XXX`, `XZZ`, `ZXZ`, `ZZX` (only the two dualities,
  no `Y`) commute pairwise (`words_commute`) and `XZZ · ZXZ · ZZX = −XXX` (`product_rule`); their
  real joint fixed direction `(−1, 1, 1, 1, 1, 1, 1, −1)` (`fixed_direction`) wins every question with
  certainty (`quantum_certain`), while no classical assignment meets the four conditions
  (`no_classical`) and every deterministic strategy wins at most 3 of 4
  (`classical_three_of_four`). **The real slice is enough**: a contradiction-type advantage needs
  three cells, not the third generator; the 3+1 setting is not what a paradox of this kind needs.
  The subgroup `⟨XXX, XZZ, ZXZ⟩` is a Lagrangian of the three-cell words (`ghz_card`,
  `ghz_isotropic`), real (`ghz_real`: `XZ` on an even number of cells in every element) and
  entangled across all three cells (`ghz_entangled`). Exact certificate `engine/games/ghz.py`: of
  the 135 three-cell Lagrangians, 30 are real and 54 entangled across all three.
- `ObeliskV6/Bridges/Games/MagicSquare` (**the magic square on the derivation's words**). The
  square `XI IX XX / IZ ZI ZZ / XZ ZX Q` with the real corner `Q = J ⊗ J = −YY` commutes along every
  row and column (`rows_commute`, `cols_commute`); rows multiply to `+I, +I, −I` and columns to `+I`
  (`row_products`, `col_products`): with the real corner the one `−I` moves from a column to a row,
  and the whole square lives in the real slice. Classical value `8/9` (`classical_eight_of_nine`,
  all 64 × 64 strategy pairs); on two copies of the real Bell state the square is won with
  certainty (`quantum_certain`). **The corner**: with `XZ` and `ZX` in the third row, only `J ⊗ J`
  among the two-cell words closes it (`corner_forced`), and `J ⊗ J` is no multiple of a product of
  real symmetric one-cell readings (`corner_not_local`, from `TwoCells.tr_Q_kron`). So in this
  square each party reads, on its own two rebits, the one two-rebit observable that real local
  tomography of those two rebits misses. (Referee C61: that every certain win must measure it would
  need a rigidity theorem for the real square; none is proved or cited.) Exact certificate
  `engine/games/magic_square.py`, in the full gate.
- `ObeliskV6/Bridges/Games/SharedParity` and `ObeliskV6/Analysis/Games/ParityFit` (**a shared
  port makes the parity relation; lower order sees only the uniform law**). For `n` agents
  `P_ρ(s) = 2⁻ⁿ(1 + ρ ∏ sᵢ)` has every proper marginal uniform (`law_pair`: one flipped answer
  removes `ρ`). A shared port generates it (`port_law`, `deliver_iff`): fair bits to `n − 1`
  agents, the port's answer `e ⊕ par u` to the last, with no agent reading another's state. **Three
  cells realise the port**: `X` read on each cell of Mermin's real direction `ψ` gives `P_1`, and
  mixing with `Z₁ψ` gives every `P_ρ` (`cells_parity`, `cells_noisy`): the port is the joint reading
  `XXX` of the real Lagrangian `⟨XXX, XZZ, ZXZ⟩`. Any positive model whose logarithm is a sum of
  terms each blind to some agent satisfies `D(P‖Q) = D(P‖U) + D(U‖Q)` (`pythagoras`), so the best
  lower-order model is uniform (`best_fit`); `H(P_ρ) = (n − 1) log 2 + h((1 + ρ)/2)` and the gap is
  `log 2 − h((1 + ρ)/2)`, one bit at `|ρ| = 1` (`ent_parity`, `gap_parity`, `gap_sharp`). This bit
  is the parity bit, kept apart from the fold's bit of `OneBitBarrier.same_bit`. Exact certificate
  `engine/games/shared_parity.py` (2 to 6 agents, null: a pair relation is seen by its pair
  marginal), in the full gate.
- `ObeliskV6/Analysis/Games/IsingBoundary` (**a quadratic boundary leaves a pairwise Ising law, and
  every pairing arises**). Answers coupled to a real boundary field with weight
  `exp(−½ bᵀC⁻¹b + bᵀWσ + hᵀσ)` (`C⁻¹` symmetric): translating `b` by `CWσ` completes the square
  (`complete_square`), so integrating the boundary out leaves `exp(½ σᵀJσ + hᵀσ)` with `J = WᵀCW`
  times a factor free of `σ` (`integrate_out`): no interaction above order two. On `±1` answers a
  diagonal contributes only its trace (`diag_invisible`), and `J + λI` is positive definite for
  `λ = 1 + Σ|Jᵢⱼ|` (`shift_posDef`): every pairwise Ising law is the marginal of a positive quadratic
  boundary (`every_pairing`). The shared parity relation is outside this class (`ParityFit.best_fit`).
  No engine certificate: the statement is an integral identity, with no finite table to recompute.
- `ObeliskV6/Bridges/Games/TwoPortGluing` (**gluing along two ports creates one bit**). Gluing two
  connected structures at `m` ports adds `m − 1` cycles (`glue_rank`). A two-port structure has a
  relative polarity of mean `c`: in series the means multiply (`series`); in parallel the two
  polarities must agree, with probability `(1 + c_X c_Y)/2` (`agree_prob`), and then have mean
  `c_X ⊕ c_Y = (c_X + c_Y)/(1 + c_X c_Y)` (`parallel`, `oplus_assoc`). `D(c) = (1 − c)/(1 + c)` is an
  involution exchanging the two laws (`dual_dual`, `dual_series`, `dual_parallel`): on one edge,
  Kramers–Wannier. The new cycle's holonomy law, derived from the gluing law, has
  `Q(0) = (1 + c)/2` (`holo_total`, `holo_diff`); its Fourier dual on `ℤ/2` gives
  `P(L⊥) = Q(L)/(2 Q(0)) = 1/(1 + c)` (`dual_orthogonality`); for `0 ≤ c ≤ 1` these are the largest
  weights (`maxima`) and `Q(0) P(L⊥) = 1/2`: `H∞(Q) + H∞(P) = log 2`, one bit (`one_bit`). Over `ℝ`
  (`Analysis/Games/TwoPortGluingReal`) the two increments are equal, and `D(c) = c`, exactly at
  `c = √2 − 1`, where each is half a bit (`balanced_iff`, `selfdual_iff`, `half_bit`); over `ℚ` that
  point does not exist. (Referee C71: the earlier split was definitional and the `√2 − 1` statements
  over `ℚ` were empty; both replaced.) Exact certificate `engine/games/two_port_gluing.py` (40
  random networks by full enumeration; 200 glued graph pairs), in the full gate.
- `ObeliskV6/Analysis/Games/Communication` (Mathlib; **communication bounds the dependence agents
  can create**). One message `m = f(a)` from Alice raises the shared information of the two views
  by exactly `H(M | B)` (`send_gain`), at most `log |M|` (`condMsg_le`, `send_le`); shared
  information does not see which agent is first (`swap_sharedInfo`), so Bob's replies obey the
  same (`reply_le`). For a protocol of `c` one-bit messages, each computed from the sender's
  current view (`Reach`), `I(end) ≤ I(start) + c log 2` (`protocol_le`); the bound is attained by
  sending a fair bit (`bound_sharp`).
- `ObeliskV6/Analysis/Games/ParityWyner` (Mathlib; **the common information of the noisy parity
  family, exactly**). Wyner's common information `C_n(λ)` of `P_λ` (the least `I(S; W)` over finite
  shared sources given which the answers are independent) equals `Ĝ_n(λ) − f(λ)` (`wyner_eq`), with
  `f(a) = log 2 − h((1 + a)/2)` and `Ĝ_n` the lower convex envelope of `g_n(z) = n f(|z|^{1/n})`, for
  every `n ≥ 1` and every `λ`. Converse: `v ↦ f(e^v)` is convex (`psi_convex`), so
  `Σ f(aᵢ) ≥ g_n(∏ aᵢ)` (`sum_fN_ge`): for a fixed product of conditional means, equal magnitudes
  carry the least information. Achievability: random sign patterns with `∏ Rᵢ = sign z` and means
  `|z|^{1/n} Rᵢ`, mixed over points (`realize`, `info_realize`), reproduce `P_λ` exactly. Also
  `C_n(±1) = n − 1` bits (`wyner_one`). The explicit form follows from minorants (`wyner_line`,
  `wyner_support`): `C_n(λ) = κ_n|λ| − f(λ)` for `|λ| ≤ z_n = a_n^n` (`a_n f'(a_n) = n f(a_n)`), and
  `g_n(λ) − f(λ)` above. Exact rational certificate `engine/games/parity_wyner.py` for `n = 2, …, 6`:
  `κ_n` pinned to `10^-10` (two-sided, `κ_lo|λ| ≤ Ĝ_n(λ) ≤ κ_hi|λ|`), supporting lines above `z_n`
  within `10^-9`, and `C_n(1/2) = 0.6095260, 1.2656982, 1.7987388, 2.3076193, 2.8102074` bits; `κ_n/n`
  approaches `log 2`, so `C_n(λ)/n` approaches `|λ|` bits. The explicit form for every `n`
  is proved in `ParityWynerTangent`: with `H(a) = a f'(a) − n f(a)` and `Q = H'`,
  `Q' = (n a² − (n − 2))/(1 − a²)²` changes sign once, so every `b` with `H(b) ≥ 0` gives a supporting
  line at `bⁿ` (`supporting`, `wyner_curved`); the tangent point `a_n > √((n − 2)/n)` exists for
  `n ≥ 3` (`exists_tangent`); `C_n(λ) = κ_n|λ| − f(λ)` for `|λ| ≤ z_n` and `g_n(λ) − f(λ)` for
  `z_n ≤ |λ| < 1` (`wyner_explicit`), the curved form throughout for `n ≤ 2` (`wyner_two`); and
  `f(√((n − 2)/n)) ≤ κ_n/n ≤ log 2`, so `κ_n/n → log 2` (`kappa_bounds`, `kappa_div_tendsto`). The
  certificate gives the numerical values.
- `ObeliskV6/Analysis/Games/PortRecords` (Mathlib; **the records of permitted readings are blind to
  the protected state; the choice of port is not**). For ports `N` (involutions), `P_N = (1 + N)/2`:
  `NM + MN = 2c` gives `P_N P_M P_N = ((1 + c)/2) P_N` (`compress`, a ring identity). A run of
  readings has `K†K = ∏_t (1 + c_t)/2 · P_{N₁}` when each consecutive pair has a scalar
  anticommutator (`kdk_eq_pal`, `pal_eq`); so every record's probability depends on the preparation
  only through the first reading (`blind`, `blind_pair`): inside a known port sector the records
  are blind to the protected state, for adaptive settings too. A decoder `D = I ⊗ Z` beside
  `U = Z ⊗ I` makes the positivity section a square, `t ≥ |x| + |y|` (`decoder_section`), not round.
  A private state choosing the port is expressed by the choice only: `I(M; J, B) = I(M; J)` when the
  response depends on `M` through `J` alone (`port_choice`). A `±1` reading of mean `κ(e)` has Fisher
  information `κ'²/(1 − κ²)` (`fisher_binary`).
- `ObeliskV6/Bridges/Games/CycleGame` (**the signed cycle as a game**): the referee asks one edge of a
  signed cycle; the signed cycle sum is `2·wins − n` (`cycleSum_wins`), so the value is `½ + S/(2n)`.
  In the negative class every classical strategy loses an edge and some lose exactly one: value
  `(n − 1)/n` (`classical_value`, `n = 3, …, 6`), the frustration of `Forms.SignedCycle`. The triangle's
  `3/2` is the value `3/4`; the square's `2√2` is CHSH's `(2 + √2)/4`, and CHSH is the negative square
  (`chsh_is_square`). The cycle, Mermin's game and the magic square share one obstruction: every
  variable in two constraints, required signs multiplying to `−1` (`cycle_frustrated`,
  `mermin_frustrated`, `square_frustrated`).
- `ObeliskV6/Analysis/Games/Rigidity` (Mathlib; **rigidity**): for real symmetric involutions and any
  state, `L₁² + L₂² = 8 − √2 S_A` gives `S ≤ 2√2` (`square_bound`); on a faithful state
  `tr(ρ L²) = 0` forces `L = 0` (`zero_of_trace`), so the optimum forces `√2 U₂ = U₁ + U₃`,
  `√2 U₄ = U₃ − U₁`, `U₁U₃ + U₃U₁ = 0` (`square_rigid`): unique up to the choice of an anticommuting
  pair. On the maximally entangled real state the two-cell correlation is the sequential one on the
  faithful `I/|ι|` (`bell_is_sequential`), so every real strategy reaching Tsirelson's bound has
  anticommuting settings (`chsh_rigid`); the triangle forces `120°` (`triangle_rigid`). The magic
  square's rigidity (referee C61) is still open.
- `ObeliskV6/Bridges/Games/LagrangianSquare` (**the magic square is the gapped boundaries of two
  cells**): with the topological spin `(−1)^q` of `D(ℤ/2) ⊠ D(ℤ/2)`, the six bosonic Lagrangian
  subgroups (the gapped boundaries) are exactly the square's three rows and three columns
  (`bosonic_are_lines`); each boson lies on two, no fermion on any (`bosons_twice`); five boundaries
  carry `+I`, the row through `J ⊗ J` carries `−I` (`boundary_signs`, `negative_boundary`), and the six
  signs multiply to `−1` (`sign_product`): the classical defect is the product of the boundary signs.
- `ObeliskV6/Bridges/Games/SquareCocycle` (**the square's defect is a cohomology class, counted by
  discrete torsion**): the word cocycle `β(v, w) = b₁(v)a₁(w) + b₂(v)a₂(w)` on `(ℤ/2)⁴`
  (`beta_cocycle`; antisymmetrisation the symplectic form, diagonal the spin; `[β] ≠ 0`) splits exactly
  on the gapped boundaries (`split_on_bosonic`, `fermionic_not_split`). A boundary carries
  `(−1)^{β(v, w)}` (`sign_is_beta`); the six boundaries form a 2-cycle mod 2 (`cycle`), so the defect
  is the pairing `⟨[β], z⟩ = −1`, unchanged by every re-signing of the words (`gauge_invariant`). The
  six realise Ostrik's six pairs `(H, ψ)` of `D(ℤ/2 × ℤ/2)` (`ostrik_labels`, with
  `Cited.DijkgraafWitten`), and a boundary carries `−I` exactly when `ψ` is the nontrivial class of
  `H²(ℤ/2 × ℤ/2, U(1))` (`torsion_class`, `defect_is_torsion`): the classical defect counts the gapped
  boundaries with discrete torsion, and exactly one has it.
- `ObeliskV6/Bridges/Games/ThreeCellBoundaries` (**which gapped boundaries of three cells defeat every
  classical strategy**): the 30 bosonic Lagrangian subgroups of `D(ℤ/2)^{⊠3}` (`valid`), each with a
  stabilizer state that wins its seven-question game (`quantum_certain`); a perfect classical strategy
  exists exactly when the boundary condenses a boson on a single cell (20); on the 10 entangled
  across all three cells every classical strategy loses exactly one question (`defect_iff_entangled`,
  `counts`); Mermin's game lives on one (`mermin_boundary`). The game value detects the boundary's
  entanglement.
- `ObeliskV6/Bridges/Games/BoundaryCocycle` (**the classical defect as a class modulo local
  cochains**): a classical strategy is a local cochain on the words; winning a boundary's game
  is `β'|_L` being the coboundary of a local cochain. On three cells (`beta3_cocycle`,
  `product_rule`), `local_split_iff` proves `β'|_L` splits locally exactly when the boundary
  condenses a single-cell boson (20 of 30). On two cells, `two_cell_local` proves every one of
  the six gapped boundaries splits `β` locally, so the two-cell obstruction is purely global
  (`SquareCocycle.sign_product`).
- **Theorem types for populations of agents, and where each stands.** Six kinds of statement a
  theory of interacting agents on the boundary should have, with the module that gives each:
  - *representation* (every law of a class arises from a boundary): `IsingBoundary.every_pairing`,
    every pairwise Ising law from a positive quadratic boundary; `SharedParity.port_law` and
    `cells_noisy`, the parity law from a shared port and from three cells;
  - *reduction* (a richer model collapses to a smaller one): `IsingBoundary.integrate_out`;
  - *separation* (a relation outside a class, with its gap): `ParityFit.best_fit` and `gap_parity`,
    one bit outside every model of lower order;
  - *information bound* (what interaction can create): `Communication.protocol_le`, `c` bits for `c`
    exchanged bits; `SharedPortKelly.shared_gain`, the value of a shared port;
  - *closure* (composition stays in the class): `TwoPortGluing`, series and parallel and their
    duality; `Population.pop_gradient_iff`, when a population's game is a coboundary;
  - *rigidity* (every optimal strategy has a given form): `Rigidity.square_rigid`, `chsh_rigid`,
    `triangle_rigid`. Open: the real magic
    square (referee C61): that every certain win of the real square measures a non-product
    two-rebit observable. Cite the complex self-testing theorem (Wu, Bancal, McKague, Scarani, "Device-independent
    parallel self-testing of two singlets", Phys. Rev. A 93 (2016)) as a
    `Cited` hypothesis with its exact statement, or prove the real case on the 64 × 64 strategy
    table's quantum counterpart.

Next:
- The two-port game of obelisk-v2's shared-interior runs (Brier payoffs through the qubit pulse)
  needs irrational pulse amplitudes and agent-chosen rules; carry it in only as a reading with an
  exact payoff table at one rational gain.
- A game whose payoff is a reading of the cell (not equal on the two arms), so that the stable
  share moves off `1/2` and follows the swap: `(2R − V)/(R + V)` for arms `R`, `V`.

## Information: what one field can read of the other

**The memory ladder (open, with half proved).** Two damped reflections with equal damping `a` whose
holonomy is a rotation by `2π/m` are carried by a regular `k`-gon up to
`a_k(m) = cos(π/k)/cos(max(π/m, π/k − π/m))` (`Analysis.Information.MemoryPolygon`: the index
placement turns the polygon by `π/k − π/m`, the bisector placement by `π/m`). In the window
`k ≤ m ≤ 2k` this is `𝓘 = 4cos²(π/k)`, the Jones index of `A_{k−1}`; beyond it the threshold is
higher, so the index ladder is not the state count for `m > 2k`. Witness: at `m = 7` three states
carry the pair up to `𝓘 = 1.189 > 1`. Proved: `k = 3` at `m = 4` exactly
(`Analysis.Information.MemoryIndex.three_states_iff`, from BM-004), and sufficiency of `a_k(m)` for
every `k ≤ m`. Numerical: every local maximisation found (`m = 4, 5, 6, 8, 10, 12`, `k = 3, 4, 5`,
160–240 starts each) reaches exactly `a_k(m)`. With unequal damping the three-state boundary is
`𝓘 = 1` at `m = 4, 5, 6`, and the four-state boundary is `𝓘 = 2` at `m = 6`, `b = 0.8a`.
**Exact bounded four-state case at `m = 6`.** At preparation contrast `1/2` and equal damping
`a ≥ 0`, the seven short words and all finite words each admit a device with at most four states
exactly when `3a² ≤ 2` (`Analysis.Memory.FourStateSixty.short_records_iff`, `all_records_iff`).
The [proof and tables](research/record-cutoffs/four_state_sixty.md) cover singular preparations
and arbitrary response polygons. Both rotation directions bound the angle to a supporting normal.
Multiplying the reflection tests in reverse cyclic order gives the bound without a contact assumption.
`Analysis.Memory.FourStateSixtyCutoff` (`four_state_sixty_polygon_bound`,
`four_state_sixty_cutoff_iff`, `three_state_sixty_iff`, `sixty_index_ladder`) removes the readout
box from four-state necessity for every `l ≠ 0`, extends unit-circle rotated-square attainment up to
`2l² ≤ 1`, and proves the companion three-state cutoff `3a² ≤ 1` (`BoundedRealizesN 3 ↔ RealizesN 3`)
with exact `ℚ(ζ₄₈)` checks in `engine/memory/four_state_sixty.py`.

Three-state necessity at every angle reduces to a finite statement: CommonMemory's reduction gives
`P, Q` in the regular triangle with `Gram(P, Q) − Gram(ae₁, be₂)` positive semidefinite, and this
condition reproduces `a_3(m)` wherever it was tested. Geometric reading: `𝓘 = 4·dist(0, line(ae₁,
be₂))²`.
Necessity splits into two lemmas. Every numerical optimum is regular and contact-saturated: each
reflection sends vertex `j` onto edge `c − j` (and `c′ − j`), with shift `c′ − c = 0` on the index
side and `1` on the bisector side.
- Proved (L2 at the index placement,
  `Analysis.Information.MemoryContact.index_contact_regular`): if both damped reflections
  `v ↦ a·v̄` and `v ↦ a·ω·v̄` send vertex `c − i` onto edge `i` for every `i` (`IndexContact`, the
  edges given by polar points), the polygon is an orbit of one rotation `ρ`, `ρ^k = 1`, and
  `𝓘 = 2a²(1 + Re ω) = 2 + 2·Re ρ = 4cos²(πn/k)`. Steps: `pin`, `normSq_pin`, `incidence_rel`,
  `radius_step`, `radii_equal`. The polar of an invariant polygon is invariant
  (`MemoryPolar.polar_invariant`).
- Proved (the edge and vertex bound on an equal pair in a centred triangle,
  `Analysis.Memory.CentredPair`): a point at angle `φ` from a vertex on an edge of a centred unit
  triangle has radius at most `1 / (2 cos(π/3 − φ))` (`radial_factor`); an equal-length pair at
  angle `θ` on one edge or across one vertex has `r ≤ 1 / (2 cos δ)` with
  `δ = max(θ/2, π/3 − θ/2)` (`vertex_bound`, `chord_bound`, `threshold_edge`), matching `a_3(m)` at
  `θ = 2π/m`.
- Proved (polar-wedge convexity and equal-pair / orthogonal bounds,
  `Analysis.Memory.ContractedPolygon`): the polar intersection `polarSet A` of any point set is
  convex and contains `0` (`polarSet_convex`, `zero_mem_polarSet`); a polar wedge bounded by angle
  `φ < π/2` forces `r ≤ 1 / cos φ` (`equal_pair_edge`, bounded above by `CentredPair.threshold φ` on
  `[0, π/3]`, `equal_pair_le_threshold`); and orthogonal vectors of norms `a, b > 0` inside a common
  polar wedge force `1 ≤ 1/(4a²) + 1/(4b²)` (`orthogonal_disj`, `orthogonal_disj_four_le`).
- Proved (all-`k` corner-cap angular bound and global Fejes Tóth `m`-gon containment necessity,
  `Analysis.Memory.ContractedKGon`): for every `k ≥ 3` (`c = cos(π/k)`, `s = sin(π/k)`), two points
  of norms `a, b ∈ (c, 1]` in unit-circle vertex caps separated across `disk(c)` satisfy the
  all-`k` chord/corner disjunction (`kgon_cap_pair_disjunction`) and angular bound
  `α + β ≤ max(φ, 2π/k − φ)` (`kgon_angular_bound`), forcing
  `a cos(max(π/m, π/k − π/m)) ≤ cos(π/k)` at `a = b`, `φ = 2π/m` (`kgon_necessity_bound`); and any
  regular or irregular unit-circle `k`-gon whose supporting chords contain a radius-`a` regular
  `m`-gon satisfies `a cos(π/m) ≤ cos(π/k)` (`convex_kgon_contains_mgon_bound`).
- next: L2 at the bisector placement (shift 1). Vertex `ℓ`'s two images land on the two edges
  meeting at vertex `c + 1 − ℓ`, and `ℓ ↔ c + 1 − ℓ` is an involution. A at edge `i` and B at edge
  `i + 1` involve the same vertex `v_{c−i}`. With `μ_i = p_{i+1}/p_i` and `λ_j = v_{j+1}/v_j`, each
  product `p_i v_{c−i}` is pinned by `μ_i` (`Re = 1/a`, `Re(ω̄ μ_i ·) = 1/a`), and incidence pins
  `p̄_i v_i` by `λ_i` (`Re = 1`, `Re(λ_i ·) = 1`). This gives a recurrence among `μ_i`, `μ_{i+1}`,
  `λ_{c−i−1}`. Show the ratios are constant; the target is `a = cos(π/k)/cos(π/k − π/m)`.
- next: L1, saturation. Show some extremal invariant `k`-gon is fully contact-saturated in an
  order-reversing pairing, and decide which shift it takes (`m ≤ 2k`: index; `m > 2k`: bisector).
  The quadratic-form lane's `k = 3` saturation (pencil minimum `q(D)·q(L_A + sD) − det G =
  (s·q(D) + p)²`, tangent cancellation) is the model.
- next: the quantum–classical gap. One qubit realises every pair; state the classical count as a
  function of `𝓘` and the angle, and read the gap as nonnegative rank against rank (BM-002/003).

Proved:
- `ObeliskV6/Bridges/Information/ChiSquare` (core, ℚ): **the hidden part of the endpoint table is
  information.** The law `1/n² + ε t` keeps the uniform margins exactly when `t` is hidden
  (`uniform_margins_iff_hidden`), and its χ² information (χ² divergence from the product of its own
  margins, the second-order term of the mutual information between row and column) is
  `2 n² ε² Q(t)` (`chiInfo_law_hidden`). So `Tables.Q` on hidden tables is derived, not chosen.
  Weighted margins change the metric: two squares with `Q = 2` give `36` and `48`
  (`weighted_margins_break`).
- `Obelisk/Readings/Information/SeamCells` (core, ℚ; reading: `s a b` = entropy of the block
  `U_a..U_{b−1}`): the interval cell of `BandInversion` is the plaquette value of `Plaquette`
  (`cell_eq_square`), one conditional mutual information per pair; all cells vanish exactly when the
  table is a sum of endpoint functions (`no_cells_iff_endpoint_sum`); the far-past column
  (`column_far`); **the cut identity** (`cut_identity`: the cells of span `> m` add up to
  `H(q_m) − H(p) = D(p ‖ q_m)`); Markov of order `m` exactly when every far cell vanishes
  (`far_cells_zero_iff`).
- `ObeliskV6/Analysis/Information/Shannon` (Mathlib): relative entropy, Gibbs, **data processing**
  (`relEnt_push_le`), Shannon entropy; **shared information never grows under processing done on
  each field separately** (`sharedInfo_push_le`, `sharedInfo_antitone`), zero exactly on products.
  Restated live from the archive `HiddenInformation`. It is the relative entropy the zero-sum
  replicator conserves (`Analysis.Games.relEnt_const`). **The chain rule for the loss of
  a coarse-graining** (asked 17 Nov): `loss (g ∘ f) p = loss f p + loss (g ∘ f) (avg f p)`
  (`loss_comp`), every step `≥ 0`, and along a chain of any length the total loss is the sum of the
  step losses (`loss_chain`); each loss is `H(E p) − H(p)` (`loss_eq_ent_sub`, the classical
  `S(φ|φ∘E) = S(φ∘E) − S(φ)`). The fold on two points loses `log 2 − H(p)` (`fold_loss_two`), one
  bit on a sure bit (`fold_loss_point`).
- `ObeliskV6/Cited/ZSMV` and `ObeliskV6/Bridges/Information/EntropicOrder` (core): **the entropic
  order parameter** of JHEP06(2026)083 (eq. 4.4 cited verbatim, taken as a hypothesis), on the shared
  rings of `Fusion.Rings`: Ising `exp S = (4, 4, 2)`, Rep(S₃) `(6, 6, 3/2)`, a pointed ring
  `|G|` on every vacuum; constant exactly when every label is invertible
  (`ising_const_iff_invertible`, `repS3_const_iff_invertible`).
- `ObeliskV6/Analysis/Information/Conditional` (Mathlib), **for the Dynamics lane's entropy test of
  strong lumpability**: `condEnt` (`H(Y|X)`); coarsening the condition through `f` costs exactly
  `D(P ‖ glue f P) = I(Y ; X | f X)` (`condEnt_coarse_sub`), so `H(Y | f X) ≥ H(Y | X)`
  (`condEnt_coarse_ge`), with equality for a positive law exactly when `Y` depends on `X` only
  through `f X` (`condEnt_coarse_eq_iff`).
- `ObeliskV6/Analysis/Information/EntropicOrder` (Mathlib): the order parameter in nats (Ising
  `log 4, log 4, log 2`, one bit between the invertible vacua and `N`; Rep(S₃) `log 6, log 6,
  log 3/2`); **the fold is the `ℤ/2` case** (`z2_is_fold`: `log 2` = the order parameter of
  `Vec(ℤ/2)` = the classical fold of a sure bit = `FoldBit.loss 0 1`); the Plancherel law's entropy
  is the average order parameter (`plancherel_ent_eq_mean`), `(3/2) log 2` for Ising
  (`ising_plancherel`), `log n` for a pointed ring (`pointed_plancherel`); the diagonal law on two
  copies of the labels shares exactly that entropy (`diagonal_shared`): what one rim of an annulus
  reads of the other.
- `ObeliskV6/Analysis/Information/SeamSplit` (Mathlib; reading: a scattering mode across a weak
  bond): **heat = information created + two one-sided relative entropies**, per mode, exactly
  (`seam_split`), the left side `≥ 0` (`seam_split_nonneg`) and `0` at equal baths; the static form
  `I(P) = D(P‖Λ) − D(P_I⊗P_J‖Λ) + Σ (P − P_I⊗P_J) log Λ` for any positive reference
  (`static_seam`), and for a Gibbs reference the seam-energy shift plus the difference of two
  distances to equilibrium (`static_seam_gibbs`).
- `ObeliskV6/Cited/OkadaTachikawa`, `ObeliskV6/Bridges/Information/FoldDefect` (core) and
  `ObeliskV6/Analysis/Information/FoldChannel` (Mathlib): **the fold as one object.** `C = 1 + η`
  is twice a projector on the 3- and 4-site chains (`cond_sq_three/four`); with
  `KramersWannier.square_*` the fold is the square of the duality defect up to translation. The
  Okada–Tachikawa local action is checked there: `D X_j = Z_{j−1} Z_j D`, `D Z_j Z_{j+1} = X_j D`
  (`local_action_three/four`, instances of the cited `LocalAction`). The channel `O ↦ D O Dᵀ`
  erases every `Z_j` and cannot tell `η` from `1` (`erases_Z_*`, `eta_same_*`). In any algebra, the
  fold `E x = ½(x + η x η)` is the conditional expectation onto the commutant of `η`
  (`fold_idem`, `fold_comm`, `fold_eq_self_iff`, `fold_mul_left/right`), the defect's channel
  factors through it (`defect_factors_through_fold`), and `FoldBit.fold` is the case `η = Z`
  (`foldBit_is_fold`). Its cost is `Shannon.fold_loss_two`.
- `ObeliskV6/Analysis/Information/BoundaryEntropy` (Mathlib, on `FormEntropy`): **the fold, the
  order parameter and the boundary on one scalar, `h_max = 1 − r`.** `FormEntropy.shannon` is
  `Shannon.ent` of the eigenvalue law (`shannon_eq_ent`). The fold's cost on the spectrum,
  `log 2 − H(p)`, is `foldCost (h_max)` with `foldCost h = log 2 − h₂(1 − h/2)` (`fold_cost_eq`),
  strictly decreasing from one bit at a pure state to `0` at `ω`; at `h_max = 0` it is the
  order parameter of the broken `ℤ/2` and `FoldBit.loss 0 1` (`pure_cost_is_order_parameter`); the
  qubit fold `(x, y) ↦ (x, x)` costs `foldCost (1 − y) − foldCost (1 − x)` (`qubit_fold_cost`); a
  point is on the boundary `r = 1 − h` exactly when the fold costs its state what it costs at
  `h_max = h` (`boundary_iff_cost_eq`), and outside exactly when it costs more
  (`exterior_iff_cost_gt`).
- `ObeliskV6/Analysis/Information/SeamShannon` (Mathlib): **the Shannon half of the seam cells.**
  For a law on sequences `Fin n → α`, the block entropies `H(ω_a, …, ω_{b−1})`; each seam cell
  (the formula of `BandInversion.intervalCell`) is `I(ω_i ; ω_j | ω_{i+1}, …, ω_{j−1})`
  (`cell_eq_cmi`) and so `≥ 0` (`cell_nonneg`, strong subadditivity, from
  `Conditional.condEnt_coarse_ge`). The entropy of an image depends only on the level sets of the
  reading (`ent_push_eq_of_same_classes`).
- `ObeliskV6/Bridges/Information/CrossRatioOdds` (core) and
  `ObeliskV6/Analysis/Information/CrossRatioInfo` (Mathlib): **the cross-ratio of ports is a ratio
  of odds.** With one element fixed, the cross-ratio multiplies (`crossRatio_mul`) and its log adds
  (`log_crossRatio_add`): a distance along the axis. On the axis of `X` (ports both, neither) the
  second element's ports at `m`, `m'` give `χ = odds m' / odds m`, `odds m = (1 + m)/(1 − m)`
  (`crossRatio_axis`), so `log χ = ℓ(m') − ℓ(m)`, a difference of log-odds of the responses
  `((1 ± m)/2)` (`log_crossRatio_axis`); the Jeffreys divergence `D(p‖q) + D(q‖p)` is
  `((m' − m)/2) log χ` (`jeffreys_eq`, with `D` = `Shannon.relEnt`, `klBin_eq_relEnt`). It is not the
  integrated Fisher distance: `dℓ/dm = 2/(1 − m²)` is twice the Fisher information, not its square
  root (`hasDerivAt_logOdds`, `logOdds_deriv_twice_fisher`); `|log χ|` is the Hilbert distance of the
  interval `(−1, 1)`. As a port of the second element meets `both` (`m' → 1`), `χ → 0`
  (`crossRatio_axis_degenerate`), the log-odds diverges (`logOdds_tendsto_atTop`), and the fold's cost
  stays finite, tending to one bit at `h_max → 0` (`foldCost_tendsto`); `χ = 1` exactly at `m = m'`
  (`crossRatio_axis_one_iff`).
- `ObeliskV6/Analysis/Information/SeamCut` (Mathlib): **the price of a cut is a sum of conditional
  mutual informations.** The far-past combination of `SeamCells.column_far`, computed from a law, is
  `I(ω_{<L} ; ω_k | ω_{[L,k)})` (`far_eq_cmi`), so `≥ 0` (`far_nonneg`); with `cut_identity` the
  price of cutting at span `m` is `Σ_k I(ω_{<k−m} ; ω_k | window)`.
- `ObeliskV6/Analysis/Information/HilbertDisk` (Mathlib): **the interior's own distance.** For two
  positive definite forms the pencil `A − λB` meets the boundary at two real positive parameters
  `λ₋ ≤ λ₊` (`disc_nonneg`, `lor_pos`, `lamLo_pos`, `pencil_factor`), with `λ₋ ≤ t_A/t_B ≤ λ₊`
  (`ratio_between`). `hilbert A B = log(λ₊/λ₋) ≥ 0`. `λ₊` is the least `λ` with `A ≤ λB`
  (`lamHi_isLeast`), so `log λ₊ = D_max(A ‖ B)`, and `λ₋(A,B) λ₊(B,A) = 1`: **`hilbert A B =
  D_max(A ‖ B) + D_max(B ‖ A)`** (`hilbert_eq_dmax`). For a state and `ω`: `λ± = 1 ± r`, so
  `λ₋ = h_max`, `hilbert ρ ω = log((2 − h_max)/h_max) = ℓ(r)` (`hilbert_state_omega`), the same
  log-odds as on an axis, and `D_max(ω ‖ ρ) = −log h_max` (`dmax_omega_state`). No `λ` has
  `A ≤ λB` for a boundary form `B` (`no_dmax_to_boundary`): the boundary is at infinite distance
  from inside, while `h_max → 0` and the fold's cost tends to one bit.
- `ObeliskV6/Analysis/Information/HilbertTriangle` (Mathlib): the Hilbert distance is a distance:
  `λ₊(A,C) ≤ λ₊(A,B) λ₊(B,C)`, so `D_max` and `hilbert` satisfy the triangle inequality
  (`dmax_triangle`, `hilbert_triangle`), `hilbert_symm`, `hilbert_self`; and
  `R + R⁻¹ + 2 = 4⟨A,B⟩²/(det A det B)` with `R = e^{hilbert}` (`ratio_identity`):
  `cosh²(hilbert/2) = ⟨A,B⟩²/(det A det B)`.
- `ObeliskV6/Analysis/Information/MarkovCut` (Mathlib): **the price of a cut is a relative
  entropy.** With the order-`m` Markov reduction `q_m` written out (`markov`),
  `D(P ‖ q_m)` is the sum of the seam cells of span `> m` (`relEnt_markov_eq_cells`), each a
  conditional mutual information, so `≥ 0` (`relEnt_markov_nonneg`).
- `ObeliskV6/Analysis/Information/BlochBall` (Mathlib, on `Forms.Hermitian`): **three directions.**
  A state's determinant and its pairing with `ω` factor through `r` and equal the slice's
  (`factor_through_r`), so every spectral or centre-relative statement of `FormEntropy`,
  `BoundaryEntropy` and `HilbertDisk` holds on the ball verbatim; `hilbert4_omega`:
  `log((2 − h_max)/h_max)` on the ball. New with the third direction, the angle: two states at
  radii `r`, `r'` with angle `θ` between their Bloch vectors have
  `e^d + e^{−d} + 2 = 4(1 − r r' cos θ)²/((1 − r²)(1 − r'²))` (`ratio_states`). Readings are
  points of the sphere: read in a basis at angle `θ` from the state, the entropy is
  `shannon(r cos θ)` (`readEnt`), never below the state's own `shannon r` (`readEnt_ge`), with
  equality exactly at the state's own ports (`readEnt_eq_iff`).
- `ObeliskV6/Analysis/Information/ShadowInfo` (Mathlib, on `Bridges.ReadingShadow`): **the
  reading's permanent in information terms.** At the collapse (`perm M = 0`) the joint law of input
  direction and output through the shadow has zero shared information for every input law
  (`collapse_zero_info`): the collapse is where the reading's mutual information reaches its
  minimum, zero. On a rotation, `perm = c² − s²` and each column's collision probability (purity)
  is `(1 + perm²)/2` (`rotation_perm`, `rotation_collision`), so at the collapse the purity is `½`
  and the column entropy is `log 2`, its maximum (`rotation_collapse_entropy`). Off rotations the
  columns become equal but need not be uniform; the vanishing mutual information is what holds in
  general.
- `ObeliskV6/Analysis/Information/MemoryRank` (Mathlib): **what a memory must hold.** If every
  dependence of future tests on past preparations passes through a memory, a classical memory of
  `k` states factors the response table, so `rank H ≤ k` (`classical_rank_le`); a quantum memory of
  dimension `d` gives `rank H ≤ d²` (`quantum_rank_le`, `quantum_dim_ge`: `d ≥ √(rank H)`). The
  four-preparation table `±X, ±Z` at contrast `λ > 0` has rank 3 (`engine/information/check.py`), so
  the rank bound allows three classical states; the Dynamics lane's `2/3` threshold is the matched
  control where four are needed. A reduced description that identifies two histories whose
  futures are at total-variation distance `Δ` errs by at least `Δ/2` on one of them
  (`tv_identify`).
- `ObeliskV6/Analysis/Information/PathChain` (Mathlib): **the arrow kept by a record.**
  `D(P‖Q) = D(P_Y‖Q_Y) + Σ_y P_Y(y) D(P(·|y)‖Q(·|y))` (`relEnt_chain`); the second term, the
  arrow the record loses, is `≥ 0` (`lost_nonneg`, `record_le`). Keeping the future and keeping
  the arrow are different conditions: a biased three-state cycle keeps the future in its present
  state but none of the arrow (`D(P_Y‖Q_Y) = 0`, `D(P‖Q) = (1/3) log 3`,
  `arrow_lost_future_kept`); two equal bits are reversible, so every record keeps the arrow, yet
  the past shares `log 2` with the future (`copy_reversible`, `arrow_kept_future_lost`).
- `ObeliskV6/Bridges/Information/SharedSeed` (core): **the shared seed.** A shared uniform bit and
  one message bit reproduce the four-preparation table at full contrast exactly
  (`protocol_exact`); what crosses the cut is the pair, four joint states (`joint_states`). With the
  seed free the message costs one bit; counting every register that crosses the cut it costs four
  states.
- `ObeliskV6/Bridges/Information/OneBit` (core, ℚ) and `ObeliskV6/Analysis/Information/OneBitBarrier`
  (Mathlib): **the one-bit theorem.** With the ports normalised to `{0, ∞}` and the probe to `1`, a
  response is a nonzero multiplier (`1` leaves the probe, `−1` is harmonic conjugation), and swapping
  the ports sends `u` to `u⁻¹`. For a finitely supported law symmetric under `u ↦ u⁻¹`, with
  collision probability `C > ½` (collision entropy below one bit) and `w(1) ≤ ½`, harmonic
  conjugation is the unique majority, `w(−1) > ½` (`one_bit`). Sharp: `½δ₂ + ½δ_{1/2}` is symmetric
  with `C = ½` and weight `0` at `±1` (`one_bit_sharp`); not necessary: `0.6δ₋₁ + 0.2δ₂ + 0.2δ_{1/2}`
  has `C = 0.44` and a harmonic majority (`one_bit_not_necessary`). The majority's weight `m`
  satisfies `C ≤ m² + (1 − m)²`, i.e. `m ≥ (1 + √(2C − 1))/2` (`collision_le_two_point`, attained by
  `m δ₋₁ + (1 − m)δ₁`). Contracting toward the majority keeps the collision `≥ C`
  (`contraction_stays`), so below one bit the laws with majority at `+1` and at `−1` each contract to
  their endpoint. **Barrier:** every continuous path of laws from `δ₁` to `δ₋₁` meets collision
  `≤ ½` (`barrier`), and the straight path stays `≥ ½`, touching it only at its midpoint
  (`straight_path`): one bit is the exact minimax. **The same bit as the fold's:** a response law
  `(1 − p, p)` on `{±1}` has the spectral collision entropy `FormEntropy.collision (1 − 2p)`
  (`two_point_collision`); the barrier is the centre `m = 0` (`barrier_iff_center`), the even law,
  whose Shannon entropy `log 2` is the fold's cost of a sure law `foldCost 0` (`same_bit`): one
  quantity read from the two ends, the barrier at `h_max = 1`, the fold's payment at `h_max = 0`.
  **Quantum:** the coherent path `cos(πt/2)|I⟩ + sin(πt/2)|H⟩` stays pure (spectral entropy `0`)
  while its reading in `{I, H}` is a fair bit at the midpoint (`coherent_path`); purity `> ½` is
  exactly a unique dominant eigenray (`purity_dominant`).
- `ObeliskV6/Bridges/Information/OneBitHarmonic` (core): **below one bit, if leaving the probe is
  not a majority, the majority response is the harmonic conjugation of an exterior element**
  (without that hypothesis `δ₁` is a counterexample). The exterior element with ports
  `0`, `∞` (`Forms.HarmonicResponse.respond`) multiplies every probe by `−1`
  (`harmonic_is_minus_one`), so the one-bit theorem's majority acts on every probe exactly as that
  element (`one_bit_harmonic`).
- `ObeliskV6/Analysis/Information/OneBitRefine` (Mathlib, exact over ℚ): **refinements.** For a
  symmetric law, `C ≤ w(1)² + w(−1)² + (1 − w(1) − w(−1))²/2` (`invariant_mass`: every other
  multiplier is paired with a distinct inverse of equal weight); so below one bit the two
  self-inverse responses carry `> 2/3` (`invariant_two_thirds`), and with the identity absent
  harmonic conjugation alone does (`harmonic_two_thirds`; sharp: `(2/3)δ₋₁ + (1/6)δ₂ + (1/6)δ_{1/2}`
  has `C = ½`, `two_thirds_sharp`). With identity weight `¼`, `C > 11/32` already forces a
  harmonic majority (`eleven_32`; sharp at `¼δ₁ + ½δ₋₁ + ⅛δ₂ + ⅛δ_{1/2}`, `eleven_32_sharp`).
  Without symmetry, with `R = Σ w(u)w(u⁻¹)`: `C + R > 1` and `w(1) ≤ ½` force `w(−1) > ½`
  (`no_symmetry`; sharp: `½δ₂ + ½δ_{1/2}` has `C + R = 1`, `no_symmetry_sharp`).
- `ObeliskV6/Analysis/Information/OneBitApprox` (Mathlib, exact over ℚ): **approximate symmetry.**
  With `δ` the total-variation distance of a law from its inversion, `C − R ≤ δ²`
  (`collision_sub_return`), so `C > (1 + δ²)/2` (collision entropy below `1 − log₂(1 + δ²)`
  bits) and `w(1) ≤ ½` force a harmonic majority (`one_bit_approx`); the pair `(1 ± δ)/2` at
  `2, ½` sits exactly at the threshold (`approx_sharp`).
- `ObeliskV6/Bridges/Information/TestLadder` (core): **the test ladder for comparing two
  representations.** Three points carry no evidence: any three distinct directions are the image of
  `0, ∞, 1` under an explicit invertible matrix (`three_points_no_evidence`). The fourth point is the
  first test: its cross-ratio with `0, ∞, 1` is `1/x` and determines it
  (`fourth_point_cross_ratio`, `fourth_point_determines`), and cross-ratios are invariant
  (`PortCrossRatio.crossRatio_map`). Composition: `S² = −I` and `(ST)³ = −I`, the modular
  relations (`composition_S`, `composition_ST`).
- `ObeliskV6/Bridges/Information/ResponseScale` (core), `ObeliskV6/Analysis/Information/ScaleAndArea`
  (Mathlib) and `ObeliskV6/Bridges/Information/AreaLaw` (core): **the scale, and entropy proportional
  to area.** The interior generator of `Bridges.DualityResponse` fixes its response in the plane of
  `1` and `J` up to the sign of `λ` (`response_determined`: `α = −a/b`, `b²λ² = −(a² + bc)`), so
  there is no continuous family for an entropy to select from; rescaling the generator changes
  nothing (`scale_invariant`). Rescaling a form, `A ↦ cA`: the Hilbert distance, every cross-ratio and
  every entropy of a normalised state are invariant (`hilbert_scale`, `hilbert_scale_right`) and so
  cannot fix the scale; `D_max` shifts by `log c` and the largest removable multiple scales by `c`
  (`dmax_scale`, `hmax_scale`), and they stop carrying the scale exactly when the trace is fixed
  (`trace_fixes_scale`). On two cells one cell of a joint fixed direction has purity `1` (the 9
  product Lagrangians) or `½` (the 6 entangled), so entropy `0` or one bit (`cell_purity`,
  `purity_one_entropy`, `purity_half_entropy`), and that entropy is half the number of independent
  words crossing the cut (`crossing_count`); on three cells, for all 135 Lagrangians and every cut,
  the reduced state is flat with entropy `|A| − dim L_A = (dim L − dim L_A − dim L_B)/2`
  (`engine/information/check.py`, exact). The entropy is half the crossing count, not the count.
- `ObeliskV6/Analysis/Information/AreaLawN` (Mathlib, linear algebra over `ℤ/2`): **the area law on
  every number of cells.** With the symplectic form of `Bridges.ManyCells`, for every Lagrangian
  subgroup `L` (isotropic, dimension `n`) and every cut `A | B`: `|A| − dim L_A = |B| − dim L_B`
  (`area_law`), so `2(|A| − dim L_A) = dim L − dim L_A − dim L_B` (`area_law_half`): the entropy of
  either side is half the number of independent words crossing the cut. (Proof: `U_B^⊥ = U_A`,
  `L^⊥ = L`, so `(L + U_B)^⊥ = L_A`, and count dimensions.) The step from this count to the reduced
  state (flat on `2^{|A| − dim L_A}` directions) is the standard stabiliser reduction, checked exactly
  at two cells (`Bridges.Information.AreaLaw`) and three (`engine/information/check.py`).
- `ObeliskV6/Analysis/Information/StabiliserReduction` (Mathlib): **the stabiliser reduction.** For
  a finite abelian group acting by matrices, `P_G = |G|⁻¹ Σ ρ(g)` is idempotent (`proj_idem`) with
  trace `dim/|G|` when the nontrivial elements are traceless (`trace_proj`); a partial trace that keeps
  exactly the subgroup `H` sends `P_G` to `(c|H|/|G|) P_H` (`reduce_proj`). With `G = L`, `H = L_A`,
  the reduced state of a joint fixed direction is the normalised projector onto the joint fixed
  space of `L_A`, flat of rank `2^{|A| − dim L_A}`; with `AreaLawN.area_law_half` the area law is a
  theorem end to end, given the two facts about words used as hypotheses (nontrivial words are
  traceless; the partial trace of a word is `2^{|B|}` times its restriction if it lives on `A`, else
  `0`), which are checked exactly at two and three cells.
- `ObeliskV6/Analysis/Information/FirstLaw` (Mathlib): **the first law across a cut.** With
  `K = −log ρ_A`: exactly `ΔS − Δ⟨K⟩ = −D(σ ‖ ρ_A)` (`first_law_exact`), so `ΔS ≤ Δ⟨K⟩`
  (`first_law_le`) and to first order `δS = δ⟨K⟩` (`first_law`). For the flat reduced states of the
  area law `K` is constant on the support, so `δ⟨K⟩ = δS = 0` under every support-preserving
  perturbation (`flat_stationary`): the entropy is stationary there.
- **The causal action reads the commutator of two dualities** (`Analysis.Information.CausalAction`,
  a reading taking Finster's causal Lagrangian on eigenvalue moduli). At every spin dimension
  `L/W² = 2^{−H₂(p)} − 1/(2n)` for the spectral weights `p`, `L ≥ 0`, and `L = 0` exactly at equal
  moduli (`2N·L = Σᵢⱼ (aᵢ − aⱼ)²`). At `n = 1`, `L/W² = C − ½`, so `L > 0` exactly below one bit:
  the hypothesis of the one-bit theorem. On a two-weight law `C > ½` says one weight is a
  majority, so it is the same threshold read on a different law: there the responses, here the
  spectral weights of `xy`. For two dualities `A, B` (traceless involutions), `[A, B]² = 4(g² − 1)I`
  with `g = tr(AB)/2`. The action is `2(g² − 1)` when `|g| > 1` (real eigenvalues `e^{±d}`) and `0`
  when `|g| ≤ 1` (unit-modulus pair). So `L = ½ max(q, 0)` with `[A, B]² = qI`: zero exactly
  when the commutator squares to zero (a shared port) or to a negative. The spectral law of `AB`
  has odds `e^{2d}`, the composite's multiplier, and `L/W² = ½ tanh² d`.
- **The parallelogram defect, read as information** (`Analysis.Information.HiddenVariation`; the
  geometric identity `D = 4Δ` is the quadratic-form lane's). For two sharp ports `U, V`,
  `P_a V P_a = a P_a C P_a` with `C = (UV + VU)/2`, and `C` commutes with `U`. So the next
  response in sector `a` is `(1 + ab⟨C⟩)/2`, and the current outcome fixes it exactly when `C` is
  a scalar. In Jordan's block form, two states of one sector differ in next response by at most
  `Δ`, attained at the extreme blocks. A fair hidden choice between them puts
  `I(Z; B | A = a) ≥ log 2 − h(½ + Δ/2) = log 2 − h(½ + D/8)` into the next outcome, sharp at the
  centred pair. The proof is concavity of `h` plus the best guess of `Z` succeeding with
  probability `(1 + |p − q|)/2`. The reduction to blocks is cited (Jordan, Halmos), not proved.
- **One bit forces the Clifford relation** (`Analysis.Information.OneBitClifford`, branch-gaps
  item 70, first piece). For a sector `P` of a port `U` and the Lüders map of a port `V = 2Q − 1`,
  `tr N(P)² ≥ ½ tr P`, with equality exactly when `PQP = ½P`, i.e. `PVP = 0`. That is, the sector's
  maximally mixed state gains exactly one bit of collision entropy exactly when `V` is fair and
  private on it. One bit on both sectors of `U` forces `UV + VU = 0`, and conversely. With
  `Forms.ResponseSufficiency.quadratic_law` this gives `(Σ xᵢUᵢ)² = |x|²`, the round cone, from
  one-bit equalities alone. `Bridges.Information.SeedClifford` (written in the quadratic-form lane)
  takes item 70's weaker premises, which are the compressions on the `+` sectors only plus one seed
  pair, in any ring whose `−` corners are finite. From these it proves that every pair anticommutes
  (`one_bit_clifford`), that every port is balanced (`all_balanced`), and that
  `(Σ cᵢUᵢ)² = Σ cᵢ²` (`square_law`). Its witness `untested_sector_witness` shows the seed's second
  sector is needed. Still to build: the von Neumann form with a general faithful state
  (`ΔS = H(B) − I(R; B)`), finiteness of the matrix corners as a theorem, and `2^{⌊n/2⌋} | dim H`.
- **One bit at every Rényi order** (`Analysis.Information.RenyiFactor`, branch-gaps item 65 at
  integer orders). If the next port is fair and private on a sector (`PQP = ½P`), then for every
  state `ρ` on the sector, faithful or not, `(QρQ)^{k+1} = 2^{−k} Qρ^{k+1}Q` and
  `tr N(ρ)^α = 2^{1−α} tr ρ^α` for every integer `α ≥ 1`. So every integer-order Rényi entropy
  rises by exactly `log 2`, the purity halves, and the Tsallis entropy changes affinely. All
  integer moments of `N(ρ)` are those of `½I₂ ⊗ ρ`, so the von Neumann gain is one bit and the rank
  doubles; that moments determine the spectrum is stated, not formalised. Still open: non-integer
  orders, the faithful converse in von Neumann form, and the `1 − 1/r` witness.
- **Approximate one bit forces exact balance** (`Analysis.Information.ApproxBalance`, branch-gaps
  item 76, collision form). The collision deficit of a sector is exactly half the squared
  Frobenius norm of the compression, `δ(P) = ½ tr (PVP)²`, with no commutation assumed.
  Cauchy–Schwarz gives `(tr(PQ) − ½ tr P)² ≤ tr P · δ(P)/2`. Since `tr Q` and the dimension are whole
  numbers, `√(tr P₊ δ₊/2) + √(tr P₋ δ₋/2) < ½` forces `2 tr Q = d`. Still open: the von Neumann
  form through pinching and joint convexity, and the four-cycle score version.
- **Unread outputs** (`Analysis.Information.UnreadEntropy`, STOCH-010-R4 C.14). For eigenvalues
  `(1 ± r)/2`: `1 − S₁ ≤ r²` (`vn_deficit_le`, proved by showing `F = h((1+r)/2) − (1 − r²)log 2`
  rises and then falls between its zeros at `0` and `1`), `1 − S_∞ = log₂(1 + |r|)` and
  `1 − S₂ = log₂(1 + r²)`. With the transport lane's path error this bounds a path's entropy deficit.
- **Recovery when the response leaks** (`Analysis.Information.LeakRecovery`, branch-gaps item 66).
  Closed forms only: centred `cos L = √(1 − Δ²)`, `Δ²/4 ≤ ε ≤ Δ²/2`, `ε = (1 − √(1 − D²/16))/2`, and
  one deterministic extreme `cos L = √(1 − Δ)`. **The recovery law is optimal.**
  - Lower bound, exact (`engine/information/check.py`, `cert_leak_recovery`): the code states
    `(e_m ± e_M)/√2` on the extreme blocks have Lüders images at half trace distance `cos L`. So by
    the triangle inequality every recovery errs by at least `(1 − cos L)/2` on one of them.
  - Upper bound: the decoder that undoes each outcome's isometry is the Schur multiplier
    `M_jk = cos((θ_j − θ_k)/2)`, whose smallest entry is the extreme pair. On the witness it errs by
    exactly `(1 − cos L)/2`. Its worst case over entangled inputs equals `(1 − cos L)/2` numerically
    at two, three and four blocks (scipy, many restarts), and analytically at two blocks, where the
    error is `(1 − cos L)` times the off-diagonal part and `‖Π₁ρΠ₂‖₁ ≤ ½`.
  - Not in Lean, which has no trace norm or diamond norm on main: the lower bound, the upper bound
    for every number of blocks (a bound on the Schur multiplier norm of `J − M`), and polar decoding.
- **One score threshold certifies both opposite pairs** (`Analysis.Information.CycleBit`, branch-gaps
  item 94 at `n = 4`). For the square cycle with score deficit `D = 2√2 − S`, grouping the score at
  two ports and applying Cauchy–Schwarz to anticommutators gives `S ≤ √(2 + 2r) + √(2 − 2r)` for each
  opposite pair. With `√(1 + r) + √(1 − r) ≤ 2 − r²/4` this gives `r₀₂² ≤ 2√2 D` and `r₁₃² ≤ 2√2 D`
  from one deficit, with no union factor. With `UnreadEntropy.vn_deficit_le`, each pair's unread
  readout is within `2√2 D = nD/(2 cos(π/n))` of one bit. Still open: general even `n` and the
  Gibbs noise rates.
- **One bit on any faithful state** (`Analysis.Information.FaithfulOneBit`, item 70 for general
  faithful states, collision form). `tr N(ρ)² = ½ tr ρ² + ½ tr (VρVρ)` for any `ρ`. For `ρ = BᵀB`
  the extra term is `½ tr (BVBᵀ)² ≥ 0`, so at most one bit is gained on every state. If `ρ` is on
  the sector (`BP = B`) and faithful there (`P = BᵀC`), exactly one bit means exactly `PVP = 0`. So
  the Clifford relations follow from one bit on any faithful state of each sector, not only the
  maximally mixed one. Still open: the von Neumann form of the converse.
- **What this gives of a Jacobson-type step, and what is missing.** In hand: entropy proportional to
  area, exactly and on every number of cells (half the crossing words); the first law `δS = δ⟨K⟩`
  with `K` the modular Hamiltonian; a light cone from the interior generator
  (`Bridges.DualityResponse`); and the scale freedom located (projective quantities are blind to
  it, the trace fixes it). In Jacobson's derivation `K` is the boost generator of a local Rindler
  wedge, `2π/κ` times the energy flux, which turns `δS = δ⟨K⟩` into `δQ = T dS`. Missing, as
  targets: (i) a `K` that is a physical generator (a boost or clock built from the response, not
  `−log ρ`), which gives a temperature; for the flat states `K` is constant and carries no flux;
  against a boost (`BoostTemperature`) a qubit state of Bloch length `r` is proportional to the
  boost element `g_ℓ`, `ℓ = log((1+r)/(1−r))` (the centre carried by rapidity `ℓ/2 = artanh r`), its modular Hamiltonian is `−ℓ` times the boost generator, and `ℓ` is the
  Hilbert distance from the centre; every `β ≥ 0` occurs (`r = tanh(β/2)`), so the temperature is
  free, set by the state and not by the boost, and Unruh's `2π` would have to come from a vacuum
  condition (Bisognano–Wichmann), which nothing here supplies yet; flat states have `β = 0`; this is the same gap as the
  conformal scale the response leaves free in the light-cone join (`Bridges.SpinorTwoForms`,
  `Bridges.DualityOrientation`).
  The vacuum the derivation supplies (`VacuumWords`, `FiniteWedge`): of the 15 two-cell
  Lagrangians, 3 are kept by the cell swap and the duality exchange (1 of 135 at three cells, in the
  engine gate; 3 of 2295 at four, by a one-off count), and as states only 4 joint fixed directions are kept by both, all maximally
  entangled with a flat cell. Within the Schmidt family `√p|00⟩ + √(1−p)|11⟩`, opposite boosts and
  the swap keep every `p`, and the duality exchange forces `p = ½`. So the selected vacuum is
  flat, with `β = 0`: the wrong end, as `ω` is on one cell. The normalisation of the boost
  generator is not free: the boost by `iπ` is the wedge reflection. `β = 2π` holds exactly at
  `p = e^{2π}/(1+e^{2π})` (`r = tanh π`), strictly between flat and pure, and no stabiliser state
  attains it. So `2π` is one real number per one-cell cut: the vacuum's Schmidt odds `e^{2π}`,
  equivalently its Hilbert distance `2π` from the centre (`FiniteWedge`). The datum that would fix
  it is in hand in classical form: the positive energy that picks the orientation `J₋` is, along
  the boost axis, `λ P± ≥ 0` for the null translation generators, with `P± ↦ a^{±2} P±` under the
  boost (`Bridges.NullEnergy`). It is the same datum as the missing positive generator. Exactly two
  steps separate it from the spectrum condition that forces `2π`: (a) positive-frequency
  quantization of the field, which turns `λ P± ≥ 0` into positive spectrum of the null generators
  and gives a vacuum; (b) restricting that vacuum to the wedge of one cell, where
  Bisognano–Wichmann gives the boost at `β = 2π`, so Schmidt odds `e^{2π}` at each cut. Both
  steps are field-theoretic: no state on finitely many cells takes them, since every stabiliser
  state has a flat or a pure cell and the symmetric vacuum is flat (`VacuumWords`, `FiniteWedge`).
  Given both, one positivity fixes the orientation and the `2π`. `FormTemperature.one_quantity`
  bundles the three readings into one number: Hilbert distance from `ω`, boost rapidity and inverse
  temperature. That number is finite exactly inside, tends to `∞` at the boundary, takes every
  `β ≥ 0`, and is `2π` exactly at `r = tanh π`. Placing the one-cell cut there is the Bisognano–Wichmann
  statement, which needs the two steps above and is not assumed. Entropy per unit area
  (`CutBits`): what the counts give is entropy per crossing cell, at most one bit (`log 2` nats),
  attained for every number `k` of crossing cells by `k` copies of the selected two-cell vacuum
  (`bits_eq`). That bound is `S ≤ min(|A|, |Aᶜ|)` from the area law.
  Area needs a unit. With no metric, the area of a cut is the count of the faces it crosses,
  weighted by `Ω²`, and `Ω` is fixed only up to one overall constant
  (`Bridges.ConeField.potential_unique`). That constant is a declared choice. Witness:
  `eta_rescale`, rescaling it by `c` divides `η` by `c²`, and `eta_onto`, every `η > 0` occurs.
  `η = ¼` exactly when one cell has area `4 log 2` Planck areas (`quarter_iff`); this is a comparison,
  not a selection. The first law at `β = 2π` turns a declared `η` into `G`, but does not fix it.
  What would force `η` is a count fixing how many crossing cells one face of the boundary field
  carries in units of the null vacuum's scale, which nothing on main supplies;
  (ii) a link from the crossing count of a cut to the area of a cut of the light cone (a volume or
  clock normalisation that sets the trace); (iii) an entropy whose stationarity under variations of
  the boundary state gives a field equation; (iv) done up to the two facts about words, which are
  checked at two and three cells (`StabiliserReduction`). None of the present quantities fixes the conformal factor; only a
  normalisation does.
- `ObeliskV6/Bridges/ConeField` (Lean core): **a field of cones, and the scale the cones leave
  free.** Each cell carries its own cone; neighbouring cells are joined by `Q ↦ g Q g†`. A join
  multiplies `det` by `|det g|²` (`join_det`, `scale_pos`; the scale of `det`, a squared length);
  going round a loop multiplies `det` by the product of the link scales (`hol_det`), and when that
  product is `1` the loop keeps `det` (`hol_keeps_det`). Rescaling cells leaves every plaquette's
  flatness unchanged (`flat_gauge`). On the grid, the plaquettes are flat in scale exactly when the
  link scales are ratios `Ω_j / Ω_i` of one scale per cell (`weyl_integrable`, Weyl's integrability,
  classical), with the links taken as invertible joins in `joins_integrable`; `Ω` is then unique up
  to one constant (`potential_unique`). No statement concerns the Lorentz part of a loop. Read as
  geometry (an interpretation): the cones and the Lorentz part of loops are expected to carry the
  conformal class and its curvature, and `Ω` is the conformal factor.
  * `ObeliskV6/Bridges/ConeFieldTranspose` (Lean core): transposed congruences `g Qᵀ g†` lie in the
    proper-Lorentz coset of spatial parity (`transpose_eq_lorentz_adj`: `Qᵀ = Yc (adjM Q) Yc†`),
    form the graded group `GL(2, ℚ(i)) ⋊ ℤ/2` (`joinGraded_mul`), carry the same multiplicative
    scale `|det g|²` (`scale_conjM`, `scaleGraded_mul`, `joinGraded_det`), and satisfy Weyl's scale
    integrability verbatim (`graded_joins_integrable`). Fixing `J₋` per cell selects `g Q g†`
    because `transpose` swaps the `−i` (`pairM`) and `+i` (`dualPair`) halves of `J₋`
    (`transpose_swaps_halves`).
- `ObeliskV6/Bridges/NullVacuum` (Lean core): **among quadratic conformal factors, the vacuum null
  equation gives exactly the constant-curvature metrics with the cells' cones.** For a quadratic `f`
  the null second difference is the Hessian on `k` (`second_diff`); a symmetric form vanishing on
  nine rational null vectors is `c · det` (`null_forces_eta`); so the quadratic solutions are
  exactly `a + b·v + (c/2) det v` (`vacuum_iff`, `quadratic_vacua`; `minkowski_vacuum`,
  `desitter_vacuum`): six parameters, whose one invariant under the null boundary's conformal symmetries is
  the curvature, a multiple of `2ac − η(b, b)`, left free: `Λ`. Classical (Brinkmann 1925). The step
  from Jacobson's `δQ = T dS` to `(k·∂)² f = 4πG T_kk f` for `g = η / f²` is prose, with no
  `Cited` hypothesis. This is the classical vacuum `T_ab = 0`, not T3's quantum vacuum. `focusing`,
  `focusing_sum`: with null energy `σ ≥ 0` taken as a hypothesis, `f` is convex along a null line.
  **Next:** cite Jacobson as a `Cited` hypothesis; derive `σ ≥ 0` from `NullEnergy.one_sign`; the
  step from Hessian `∝ η` pointwise to a constant multiple; loops with nontrivial Lorentz part.
- `ObeliskV6/Analysis/Information/EntanglementEquilibrium` (Mathlib, a reading; cited hypotheses in
  `EquilibriumCited`): **entanglement equilibrium across a cut (`DRAFT.md` T3(iii)).** (a)
  `vacuum_stationary`: for every Lagrangian and every cut, the flat reduced law has entropy
  `k log 2` with `2k` crossing words, and its first variation is zero. (b) `first_law_gibbs`:
  `δS = β δ⟨H⟩` for `p = e^{−βH}/Z`; `equilibrium_iff`: the generalised entropy `η N + S` of a
  varied cut is stationary exactly when `η δN = −β δ⟨H⟩`; `equilibrium_relation`, under
  `ModularAtTwoPi` (Bisognano–Wichmann) and `MaxVacuumEntanglement` (Jacobson 2016):
  `η δN = −2π δ⟨H⟩`; `equilibrium_bits`: `½ log 2 · δN = −2π δ⟨H⟩`; (c) `equilibrium_area`: with
  `CutBits.cutArea` and `η_A = CutBits.eta u`, `η_A δA = −2π δ⟨H⟩`, Jacobson's equilibrium term for
  term, `u` free (`CutBits.eta_rescale`). `flat_rigid`: at `β = 0`, the derivation's own flat vacuum,
  stationarity forces `δN = 0`. **Declared choice (the reading):** a variation of a cut's crossing
  content is a one-parameter family `ε ↦ (N ε, p + ε q)` at a fixed number of cells (the volume
  held fixed). The tensor equation `G_ab + Λ g_ab = 8πG T_ab` is not derived; that step is
  Jacobson's, cited. **Next:** derive the Gibbs form at `2π` from T3(a)–(b) instead of citing it;
  a family of cuts from `ConeField`'s grid so that `N ε` is a count, not a parameter.
- `ObeliskV6/Bridges/PortTransport` (Lean core, any field: `ℚ` and `ℚ(i)`; certificate
  `engine/dynamics/cell_holonomy.py`): **transport between cells that share a port, and curvature
  as its holonomy.** The transport from cell `{x, s}` to `{y, s}` keeps the shared port vector, sends
  `x` to the line of `y` and keeps the bracket; these fix it (`transport_forced`). **Stated choice:**
  the shared port is kept as a vector; keeping only its line leaves one scale per link, the
  calibration of `FrameHolonomy`. Stars are flat (`star_flat`, any length via `transport_trans`); a
  triangle's holonomy has `H² = −1` and swaps the base cell's ports (`triangle_sq`,
  `triangle_flips`, `triangle_curved`): a fixed quarter turn, the `e^{−iπZ/4}` of `port_loops.py`;
  a square's has trace `−(x + 1/x)` with `x = [a,b][c,d]/([a,d][b,c])` (`square_trace`), a
  continuous curvature, and is `−1` exactly at the harmonic quadruple (`square_flat_iff`). Games
  join (`star_triangle_games`): on three-cell loops, flat star ↔ triple number `0`, curved triangle
  ↔ `−8[a,b][b,c][c,a]`; longer loops are not decided by the absence of triangles (squares).
  Controls: constant loop identity (null), and the Wilczek–Zee constant-projector null control and
  `ApexReference` run. Done: the self-dual `SL(2, ℂ)` curvature on the forms with its matrix written
  out (`Bridges.SelfDualHolonomy`, next item); link-scale variation (`Bridges.TransportScale`:
  around a triangle with arbitrary nonzero link scales `(μ, ν, ρ)`, the two exchange scalars have
  product `−1` (`triangle_scales_cancel`) so `H² = −1` holds for all nonzero link scales
  (`triangle_sq_mu`), while on a four-cell square `trace2` moves from `5/2` at `μ = 1` to `2` at
  `μ = 2` (`square_scale_moves`)). **Next:** the Plebański constraints as a cited
  hypothesis; vary the cross-ratio of loops crossing a cut in `EntanglementEquilibrium`.
- `ObeliskV6/Bridges/SelfDualHolonomy` (Lean core, `ℚ(i)`): **the self-dual curvature on the forms.**
  Each transport of complex ports is linear (`transport_lin`) with determinant `1`
  (`det_transport`): in `SL(2, ℂ)`. On the forms `Q ↦ g Q g†` it keeps `det Q`
  (`transport_keeps_det`), so the light cone and each causal class: the conformal metric is the
  form every transport keeps, read off rather than put in. It carries null rays `w w†` to
  `(g w)(g w)†` (`lorentz_outer`). The triangle holonomy's matrix squares to `−1`
  (`triangle_mat_sq`), so on the forms it is an involution (`triangle_on_forms`) that moves the null
  ray of `a` onto that of `b` (`triangle_moves_null_ray`); the harmonic square is the identity on
  the forms (`square_flat_on_forms`). Cited, not stated: Plebański / Capovilla–Dell–Jacobson /
  Krasnov (a self-dual connection with Plebański-constrained curvature is Einstein), Urbantke (the
  metric from self-dual 2-forms, here C16). **Next:** the Plebański constraints as a `Cited`
  hypothesis on a grid of cells; the signed-cycle join on `Forms.SignedCycle` (landed).
- `ObeliskV6/Bridges/SignedCycleHolonomy` (Lean core): **the saturated signed cycle is a discrete
  rotation closing with `−1`, and a fair triangle has phase `π/4`.** Joins `Forms.SignedCycle` to
  `PortTransport`, `FrameHolonomy` and `port_loops.py`. At saturation the tested pairs sit at
  `±cos(π/4)` (`square_tested`); a sequence with `s xₖ₊₁ = xₖ + xₖ₊₂`, `s² = 2`, has
  `xₖ₊₄ = −xₖ` (`rotation_closes_square`), and with `xₖ₊₁ = xₖ + xₖ₊₂`, `xₖ₊₃ = −xₖ`
  (`rotation_closes_triangle`); the saturated square and triangle close with `−1`
  (`cycle_closes_square`, `cycle_closes_triangle`, `square_recursion`): the sign class and
  `FrameHolonomy`'s reflection. The ports of `Z` and `X`, `Z`'s opposite, make `PortTransport`'s flat
  square (`dualities_flat_square`). Item 71 (rank one, qubit): three vectors of `ℚ(i)²` have
  vanishing Gram determinant (`gram_two`), so a fair triangle (overlaps `½`) has Bargmann product
  with `4 Re B = n₁n₂n₃` and `2 (Re B)² = |B|²`: phase `±π/4` (`fair_triangle`; `fair_example`,
  `B = 1 + i`), the phase of `port_loops.py`. Not proved: item 71's realisability law and dimension
  count.
- `ObeliskV6/Bridges/AbelianStokes` (Lean core): **the two-port transport's curvature is exactly a
  boost along the cell's ports, and it adds.** `boost a b c` scales `a` by `c` and `b` by `1/c`
  (`boost_ports`), a one-parameter group (`boost_one`, `boost_mul`); the holonomy is linear
  (`holN_linear`); every even cycle's holonomy is exactly `boost a b c` with `c` the alternating
  bracket product (`even_cycle_is_boost`): holonomy is the exponential of the curvature `log c` with
  no remainder; even cycles at one cell compose by multiplying their weights (`curvature_adds`).
  What this gives: curvature whose principal null directions are the cell's ports, the algebraic
  form of the Petrov type D class (Schwarzschild, Kerr); `Bridges.PortStabiliser` gives the
  classification by port count (boundary below). **Next:**
  - the port quartic (`Bridges.PortQuartic`, core): a cell's traceless element has a binary
    quadratic whose roots are its ports; one cell squared, `A²`, is type D; two cells, `A·B`, give
    type I with their four ports as principal null directions and their cross-ratio as the Petrov
    invariant; the derivation's own `Z·X = ξη(ξ² − η²)` has `I = 1/4`, `J = 0`: type I on the
    harmonic (`J = 0`) locus; invariants `I`, `J`, discriminant `I³ − 27J²` and the multiplicity
    table (I, II, D, III, N);
  - the second-order plaquette identity: for link transports `Rᵢ = 1 + hAᵢ + h²Bᵢ`,
    `H = 1 + h²F + h³E` exactly (Mathlib, noncommutative ring), then convergence of plaquette
    holonomy to the curvature on `Cone3D(n)` (`‖H − exp(h²F)‖ = O(h³)`; Cheeger–Müller–Schrader);
  - the discrete spin-2 equation (the vacuum Bianchi identity `∇^{AA'}Ψ_ABCD = 0` on the cell
    graph) and whether a product of cell forms solves it (the transport law is not it).
- `ObeliskV6/Bridges/CutHolonomy` (Lean core): **the hand-off to entanglement equilibrium.** A cut
  should vary the holonomy of the loops crossing it: the cross-ratio of its squares is the
  continuous part, triangles a fixed quantum. The square's cross-ratio is unchanged by rescaling any
  port (`cross_scale`), and every holonomy commutes with rescaling a cell's forms
  (`hol_commutes_scale`), while area scales (`CutBits.cutArea_rescale`): no holonomy fixes the area
  per crossing. Closed route below.
- `ObeliskV6/Analysis/TransportRobustness` (Mathlib): **the deterministic parts of STOCH-010-R4.**
  `telescope`: for factors of norm at most `1`, `‖∏R̂ₖ − ∏Rₖ‖ ≤ Σ‖R̂ₖ − Rₖ‖` (C.9), every path at
  once; `trace_error`, `cos_error`: loop trace error `≤ 3Σε`, `|cos φ̂ − cos φ| ≤ (3/2)Σε`
  (C.10–C.11); `gauge_path`, `gauge_trace`: frame changes act on a path by its ends and on a loop by
  conjugation, so the trace is invariant (C.7–C.8); `tv_formula`, `tv_le`, `tv_attained`: the readout
  total-variation distance is `(λ/2)|a·(r−r')||b·t|`, at most `λ‖t‖`, attained: `sup TV = λ‖t‖`
  (C.20–C.21); `edge_error_compensated`, `compensated_mean_error`: `‖RR̂ᵀ − 1‖ ≤ ‖R − R̂‖` and the
  compensated signed-cycle mean error `≤ 2λ√n ε` (C.25). Not here: Hoeffding, Procrustes and Theorem
  C4 (probabilistic), and (C.14), which the Information lane takes as `UnreadEntropy`.
- `ObeliskV6/Analysis/HolonomyTemperature` (Mathlib, a reading: a crossed cell's state is the
  crossing square's holonomy, normalised): **a square fixes a temperature, not an area.** The
  normalised `diag(x, 1/x)` has odds `x²` (`square_odds`), Bloch length `(x² − 1)/(x² + 1)`
  (`square_bloch`) and log-odds `2 log x` (`square_logOdds`), the tunnelling rate of
  `TunnellingHolonomy.square_rapidity`: the square's rapidity is its state's inverse temperature.
  `bw_iff_cross_ratio`: `β = 2π` exactly at `x = e^π`. `equilibrium_square`, `equilibrium_square_bw`:
  the equilibrium balance at `β = 2 log x`, Jacobson's at `x = e^π`. **On the area per crossing:** no
  holonomy fixes it (`CutHolonomy`, closed route), and from the entropy side `u = 4 ln 2 · Għ` per
  cell is Jacobson's definition of `G` (`CutBits.quarter_iff`), not an output. A prediction needs an
  independent curvature–energy law in cell units (Regge or Plebański on the graph of cells) giving a
  second `G` to compare: **Next**, scoped by an exact engine scan first.
- `ObeliskV6/Analysis/NonlinearEquilibrium` (Mathlib, a reading: the cut's area element scales as
  `f⁻²` for `g = η/f²`): **entanglement equilibrium to the nonlinear null equation, and exactly at
  second order.** `area_second_variation`: on a stationary cut `(f⁻²)'' = −2f''/f³`, so
  `A''/A = −R_kk` (Raychaudhuri at zero expansion and shear, exact in the conformally flat sector;
  the classical formula `R_kk = 2(k·∂)²f/f` is used, not proved). `nonlinear_null_equation`,
  `einstein_null`: Jacobson's pointwise Clausius relation `−ηA'' = (2π/ħ)T_kk A` on every null
  direction gives `f'' = (π/(ħη))T_kk f`, and with `η = 1/(4Għ)`, `f'' = 4πG T_kk f`: the exact
  null–null Einstein equation for `η/f²`, nothing linearised. `sgen_second_order`: `ΔS_gen = ηΔN +
  Δ⟨K⟩ − D(σ‖p)` to all orders; `sgen_max_iff`: with the linear balance, the vacuum is a maximum
  exactly when the second-order area term does not exceed the relative entropy. **Cited, the two
  continuum steps:** (a) null–null for all `k` to `G_ab + Λg_ab = 8πG T_ab`: the algebraic half is
  `NullVacuum.null_forces_eta` (proved), the differential half is the contracted Bianchi identity
  with `∇ᵃT_ab = 0` (Jacobson 1995, 2016); (b) outside the conformally flat sector, loop holonomies
  converging to the Riemann tensor (Regge 1961; Cheeger–Müller–Schrader 1984) or the Plebański form.
  Second-order gravity side: canonical energy (Hollands–Wald 2013; Lashkari–Van Raamsdonk 2016).
- `engine/information/check.py` (in the full gate): exact χ² identity on 45 hidden laws at
  `n = 3, 4, 6`; the parity law of five fair bits (one cell `κ(0,5) = 1` bit, all others 0; cut
  price 1 bit for `m < 5`); the order-parameter tables.
- The decision dictionary (boundary = where information has zero value) is proved by the Games lane
  (`Readings.Games.MeasureGuess`, joined to `BaseNorm`).

Next:
- **Trace-norm layer in Lean** (`ObeliskV6/Analysis/Information/TraceNorm.lean`): `½‖X‖₁` for real
  symmetric matrices as the largest `tr(ΠX)` over projections `Π` (Helstrom), contraction under the
  Lüders map, and the triangle inequality. With it, state `LeakRecovery`'s lower bound (the extreme
  pair `(e_m ± e_M)/√2` at half trace distance `cos L`, so every recovery errs by at least
  `(1 − cos L)/2`) and the two-block upper bound (`‖Π₁ρΠ₂‖₁ ≤ ½`).
- **The decoder's upper bound for every number of blocks**: bound the Schur multiplier norm of
  `J − M`, `M_jk = cos((θ_j − θ_k)/2)`, by `1 − cos L`. It holds numerically at two to four blocks,
  and no proof route is found yet.
- **Item 70, von Neumann form**: on a faithful state of a sector, `S(N(ρ)) − S(ρ) = 1` bit exactly
  when `PVP = 0`. One direction follows from `RenyiFactor` (all moments of `N(ρ)` are those of
  `½I₂ ⊗ ρ`) together with the fact, not yet formalised, that moments determine the spectrum. The
  converse needs `ΔS = H(B) − I(R; B)`.
- **Item 94 for every even `n`**: needs the cycle bound `n cos(π/n)`, which `Forms.SignedCycle`
  cites. Then the grouping argument of `CycleBit` should give `r² ≤ (n/(2 cos(π/n))) D` for each
  opposite pair. Also the Gibbs noise rates.
- **Item 76, von Neumann form** (pinching plus joint convexity), and the four-cycle score version.
- **Item 65 at non-integer Rényi orders**, the faithful converse in von Neumann form, and the
  `1 − 1/r` witness.
- **Remaining branch-gaps Information items not started**: 12–17, 24–26, 32, 39, 44–53, 62, 78
  and 80 (`/Users/will/Developer/obelisk-target/emergent-cone/branch-gaps.md`).
- The second-order statement `I(1/n² + εt) = n² Q(t) ε² + O(ε³)` with logarithms.
- `|M|` in the matrix chart as the fourth name of the fold.
- Prefix-sign transform = Kramers–Wannier on the seams (`Bridges.KramersWannierSeams` exists): read
  the seam cells through it.

## Gödel lane: square classes, the diagonal, one form

**Proved (on main):**
- `Bridges.DictionaryForced`: when `2 ≠ 0`, a homomorphism from the Klein group of exchange and
  conjugation into the four sign automorphisms of `k[√p, √q]` that sends exchange to the flip of
  `√p` and conjugation to the flip of `√q` is that dictionary (`dictionary_forced`). The two roots
  are the port class and `J`'s class (`port_root`, `conj_root`). `y ↔ [2]` is the same map as
  `y ↔ [−1]` exactly when `−1 = 2s²` (`same_auto`); over `ℚ` it is not (`rat_not_same`).
- `Forms.Diagonal`, `DiagonalPairs`, `DiagonalBoundary`, `DiagonalDepth`: Lawvere's diagonal on
  directions (escape iff no port); on agents, the interior fixes exactly the apolar pairs
  (`interior_fixes_agent_iff`) and the boundary fixes none (`boundary_fixes_no_agent`); depths
  2, 3, 4, 6 and never 5 over ℚ (`not_depth_five`).
- `Forms.SquareClass` (`port_iff_square`, `escape_iff_not_square`); `SquareOrder` (order from three
  square rules, `port_iff_nonneg`, `rat_disagree`); `Incompleteness` (`obstruction_iff_missing_root`,
  `gauss_still_incomplete`); `GodelBridge` (Lawvere, `int_robinson`, `robinson_defines_Z` with
  `RobinsonHard` cited); `FieldLanguage` (`Z_definable`); `PortDecide` (`hasPort_iff`, a certified
  algorithm); `JointPorts` (`joint_iff_norm`, `pair_differs`: (2,7)_ℚ split, (2,3)_ℚ not);
  `QuaternionSplit` (`split_iff_norm` for every A with A² = d ≠ 0); `CyclotomicCarry`
  (`chi8_decomposition`, `carry_parity`, `phase_carry`); `LagrangianPorts`
  (`lagrangian_iff_square`, toric5, aniso3); `Bridges.OneForm` (locked invariants as the sign of
  det, `nappe_invisible`, `scale_invisible`, `rat_sample_cell`); `Bridges.CycleHolonomy`
  (`odd_cycle`, `even_cycle`), `Bridges.TriangleSense` (`triangle_sense`).
- Branch `godel-agents` (for the integration pass): `Bridges.SymmetryDictionary` (`tt_iff_tm1`,
  `hamilton_iff`, `ordered_no_hamilton`, `f11_two_eq_minus_one`) and `Bridges.DictionaryAnyField`
  (`two_routes`): the derived dictionary is x ↔ [t] (exchange, port class), y ↔ [−1] (conjugation,
  J's port class); the Galois Q₈ needs (−1,−1) split (level ≤ 2), never over an ordered field; the
  spin lift in Cl(0,4) always exists.

**Next** (each precise enough to start cold):
- Restate `BoundaryTwoCategory`'s `galois` field as y ↔ [−1] citing `SymmetryDictionary` (owner:
  fusion lane; `QuaternionFieldAnomaly` is correct over 𝔽₁₁(t) since [2] = [−1] there).
- Memory law for n dualities into Lean: the simplex holds the cross-polytope at full contrast iff a
  Hadamard matrix of order n+1 exists, n+2 states always suffice (paper proofs and small Lean cases in
  the Gödel lane's scratch `memlaw/`; see `obelisk-target/general-theory/NOVELTY.md`); needs a finite
  sum library in core.
- The abelian-blind product formula Ш^n_τ(K × (ℤ/2)^k) ≅ Ш^n_τ(K) ⊕ ⨁ Ш₂^{n+1−d}(K)^{c_d}
  (exact computation, NOVELTY.md); the lower bound for Ш³(Q₈ × ℤ/2) is in
  `Bridges.QuaternionShaThree`, the upper bound in `Bridges.QuaternionShaExact`.
- The pair-port decision procedure via Hasse–Minkowski (cited) to complete the decidability ladder
  above `PortDecide`.
- Two-rung square stratification around `Obelisk/Primitives.lean` (proved without editing
  `Primitives.lean` in `Obelisk.SquareFoundation` and `Bridges.SquareFoundationJoin`): Rung 0 over
  any `[CommRing α]` / `[Field F]` (`hasMeridianPort_iff_isSquare` in every characteristic,
  `nappe_invisible_rung0`, `GradedPt` `ℤ/2` nappe tag), Rung 1 `[OrderedRing α]` recovery of the
  ordered predicates (`inInterior_iff_disc_neg`, `onLateralInterface_iff_disc_zero`,
  `isExteriorSite_iff_disc_nonneg`, `isCell_iff_disc_nonneg`, `order_separates_nappes`,
  `no_order_when_neg_one_square`), three-regime witnesses (`rat_cell_port_split` on `ℚ`,
  `euclidean_cell_has_port`, `zi_rung0_witness` on `ℤ[i]`, `gauss_axis_and_incomplete_pts` on
  `ℚ(i)`), and joins to `Forms.SquareClass`, `Bridges.OneForm`, `Bridges.SetpointRatio`, and
  `Bridges.NappeChoice`.

### Native joint-port computation (branch `claude/native-joint-ports`; plan in `research/native-joint-ports/STATE.md`)
Goal: show that the cells and their joint ports give an observation or representation that a rival
with the same access to the input cannot match at the same cost; an exact impossibility counts.

Proved (`Analysis.Substrate.QueryBudget`):
- `card_le_two_pow`: any yes/no observation model needs `|C| ≤ 2^depth`, so `n` queries for `n`
  bits (`any_lower`).
- `equality_card_le`, `equality_lower`: the compatibility-only oracle needs `2ⁿ − 1` in the worst
  case. `equality_upper` and `coord_upper` show both bounds are met; `separation` states the four
  together.
- `memory_lower`: a memory that answers every future compatibility query correctly has at least
  `2ⁿ` states.

Proved (`Bridges.SetpointRatio`, Lean core):
- `op_sq`, `setpoint_class`: under `FormBoundary.Reads p x z`, `op p x z = J D(p)` has square
  `(r² − (1 − h)²)/4`, in the square class of `(r + (1 − h))/(r − (1 − h))` off `Γ₀`.
- `native_2_7_anticomm`, `cell3_class`, `native_2_3_impossible`: on `r = 1`, depths `7/9` (class `2`)
  and `27/29` (class `7`) are valid `IsCell` points whose operations anticommute; depth `1/2` has
  class `3`, and no rational class-`3` matrix anticommutes with the depth-`7/9` operation.
- `fold_compose`, `ratio_mul` (reading addition: operator multiplication, trace normalisation, and
  folding by `N = uX + vZ` on `u² + v² = 1`): composing depths `(x, y)` gives `(x + y)/(1 + x y)`
  and multiplies `(1 + d)/(1 − d)`.

Proved (`Analysis.Substrate.InertValuationSignature`):
- `inert_even_vp`, `two_inert_primes`: at any prime `p` where `d` is a quadratic non-residue mod `p`
  (`3, 5, 11, 13, 19, 29` for `d = 2`), every nonzero rational norm `u² − d v²` has even `p`-adic
  valuation.
- `sigBit_mul_xor`, `cylRatio_compose_xor`: `p`-adic valuation parity XORs under multiplication and
  under meridian fold composition `(x, y) ↦ (x + y)/(1 + x y)`.
- `sigVec_familyVal`, `family_isNorm_iff`, `future_compat_iff_eq`, `family_memory_lower`: on the
  `n`-prime inert family `familyVal p s · t²`, the signature is `s`, `ℚ(√2)` norms are `s = 0`,
  future compatibility equivalence is `s = s'`, and any sufficient finite memory has `≥ 2ⁿ` states.
- `partner_reads_coordinate_bit`, `native_41_73_partners`: a fixed partner of ratio `q` inert mod
  `p_i` and with `IsNorm q p_j` (`j ≠ i`) reads bit `s i` directly (`IsNorm q (familyVal p s · t²) ↔ s i = false`),
  realised for `(3, 5)` by the native `IsCell` cylinder partners at `h = 1/21` (ratio `41`) and
  `h = 1/37` (ratio `73`).
- `even_odd_dense_depths`, `SignFormula.constant_on_subinterval`, `no_semialgebraic_sigBit`: both
  parity bits are dense in every open depth interval `(d₁, d₂) ⊆ [−1, 1]`, while every finite
  boolean combination of real polynomial sign conditions is constant on a nonempty subinterval, so
  no semialgebraic sign predicate equals `sigBit p (cylRatio x)`.

Outcome against the rival: a tie at `n` queries (`QueryBudget.any_lower` vs `coord_upper`), with
`2ⁿ − 1` vs `n` separating compatibility-only probing from coordinate probing.

## Fusion 2-category lane: next (wrap-up, 11 Dec)

Proved on main: `QuaternionFourClass` (ω = β ∪ a on Q₈ × ℤ/2, nonzero, blind on every abelian
subgroup; `only_blind` under `SpannedBy3`), `QuaternionBoundaries` / `QuaternionSETBoundaries`
(boundary pairs no abelian probe separates; ω glues the (H, ψ) pair, not the toric-code pair, which
S³/Q₈ # S³/Q₈ separates), `QuaternionDomainWall` (`forced_twist`, `forced_zero`: ω is forced by its
nappe-boundary reduction β), `QuaternionFieldAnomaly` (β = ((2,t) + (2,2)) ∪ [2] over 𝔽₁₁(t)),
`QuaternionPartitionFunction` (Z(S¹ × S³/Q₈) = 16 with ω against 40 untwisted:
`twisted_ne_untwisted`), `QuaternionStateSpace` (`kept_iff_abelian`: ω keeps exactly the 16 abelian
flat connections, removes the 24 with image Q₈), `NappeChoice` (`nappe_is_factor`,
`spin_minus_covers_identity`, `theories_differ`, `collapse_hom`: on `(m₁, m₂, δ₁, δ₂)` the linear
group is `⟨F, c⟩ × ⟨nappe⟩`, spin `−1` covers the identity while the nappe moves `(1,1,1,1)`, and
identifying the nappe `t` with `Q₈`'s `−1` collapses `ω`'s pairing on `(S³/Q₈) × S¹` from `−3/2` to
`0` under the quotient `Q₈ × ℤ/2 → Q₈`; other central extensions such as `Q₈ ∘ C₄` are not
compared there).

- landed (11 Dec): `Bridges.SwapPartition` with `SwapPartitionCosetsA` / `SwapPartitionCosetsB`:
  Z(S¹ × S³/Q₈) for the swap-extended Gt is 52 untwisted, 19 with Ω, 19 on Ω + span{σσσa, σaaa, σc̄}.
  Each sum is split into eight blocks of 26 homomorphisms, one `decide +kernel` per block and
  extension: peak memory 2.7 GB (one whole-sum `decide +kernel` took 9 GB), about 2 + 4 + 5.5 minutes.
- done (route A): `Bridges.QuaternionResolution.spanned_by_three` proves `SpannedBy3` for
  `Q₈ × ℤ/2` from `Cited.Comparison.ComparisonH4` (Brown I.7 / III.1: a bar 4-cocycle whose pullback
  along a chain map from a free resolution is a coboundary is one). The resolution (ranks 1, 3, 5, 6,
  7, 9), `d² = 0`, `εd = 0` and a contracting homotopy through `P₃` are kernel-checked on normal forms;
  the chain map `φ(e_j) = s(φ(d e_j))` is proved a chain map in every degree with no table; on `P`,
  `H⁴(ℚ/ℤ)` is `ℤ/2` on three coordinates, hit by `ω, xa3/2, ya3/2`. `only_blind`, `forced_twist`,
  `forced_zero` and `boundary_two_category` are restated there with `ComparisonH4` in place of
  Künneth. Data: `research/abelian-blind-twist/comparison/certificate.py`.
- done: `Bridges.ComparisonTheorem.comparisonH4` proves `Cited.Comparison.ComparisonH4` for every
  finite group (Brown I.7 in degree 4, coefficients ℚ/ℤ): `∂∂ = 0` on the bar resolution from the bar
  contraction; `ψ[u] = σψ∂[u]` a chain map through degree 4; `h[u] = s([u] − φψ[u] − h∂[u])` with
  `∂h + h∂ = id − φψ` through degree 4; then `f = δβ` mod ℤ with `β[u] = η(ψ[u]) + f(h[u])`.
  `spanned_by_three`, `only_blind`, `forced_twist`, `forced_zero` and `boundary_two_category` are
  restated there with no comparison hypothesis.
- proved (`Bridges.QuaternionShaExact`, no hypothesis): Ш³(Q₈ × ℤ/2) = (ℤ/2)³ exactly. The
  degree-3 comparison is proved there from `ComparisonTheorem`'s ψ and h (`comparison_three`). On the
  resolution of `QuaternionResolution`, H³(P; ℚ/ℤ) = (ℤ/2)³ ⊕ ℤ/8 is hit by [aaa]/2, [xaa]/2,
  [yaa]/2 and U, the Q₈ Euler class (a table of eighths, pullback ⅛e₅), with [xxy]/2 = 4U.
  `sha_three_exact`: a 3-cocycle is a coboundary on every abelian subgroup iff on ⟨i⟩ × ℤ/2 alone iff
  it is e₁[xxy]/2 + e₂[xaa]/2 + e₃[yaa]/2; U pairs to 3/4 with Σ[i|iᵖ|i] and [aaa]/2 to 1/2 with
  [a|a|a] + [a|1|a].
- next: the swap makes Ω visible to abelian probes containing an odd element (research script
  `swap_partition.py`: the even order-4 classes 6 → 0); the full kernel of H⁴(Gt) → H⁴(G₊) is not
  computed, so Z = 19 is proved only on the explicit span.

## Repaired and landed from branch `repair4` (11 Dec): guarded on `main`

`Analysis.Junction.QuaternionMarks` and `Analysis.Projective.{CrossRatio, Incidence, SharedPort}` are
now landed and guarded on `main` (`Guardrails/ObeliskV6/Analysis/`), kernel-checked using only the
three standard axioms.
- QuaternionMarks: the old lemma `involutions` ("p is the only involution of the junction group") was
  false; `decide` refutes it. The junction group has seven involutions. The replacement
  `q8_central_involution` is a kernel check over all 32³ triples: a copy of Q₈ in the junction group has no
  central involution but its own −1. `no_embedding` (Q₈ × ℤ/2 does not embed) is reproved from it.
- CrossRatio: `twoPortInvariant` is written with `abs`, because the `|…|` notation did not parse. Proof
  steps that were already finished are trimmed, and `moebius_sub` uses `div_sub_div`.
- SharedPort: proof steps that were already finished are trimmed.

## Referee corrections applied

Module-header clarifications completed across `ExteriorCover`, `BranchCharacters`,
`TunnellingHolonomy`, `CentralRank`, `TwoPortGluing` (`glue_rank` adds `m − 1` cycles and defined
holonomy ratios split `log 2`, with `c = √2 − 1` over `ℝ` in `TwoPortGluingReal`), `PortTransport`
(three-cell flatness vs continuous square curvature `square_trace`), `QuaternionClass` (external
uniqueness and `S³/Q₈` fundamental-class notes marked), `PortRecords` (fixed runs vs adaptive
protocols, and Markov hypothesis of `port_choice`), `SignedCycle` (Fritz 2010 and Budroni–Emary
2014 credited for the sequential reading), `EntanglementEquilibrium` (smooth variation `N` and
equivalence of `MaxVacuumEntanglement` through `equilibrium_iff`), `RenyiFactor` (integer Rényi
orders `α ≥ 2`), `SuperBimodule` (`four_marks` in Lean vs prose eight-dimension minimality),
`Incompleteness` and `GodelBridge` (field diagonal theorem vs Gödel, and `RobinsonHard` cited), and
`QuaternionFourClass` (`2Vect^ω_G` not Morita equivalent to `2Vect_G`, and `centres_differ` under
Décoppet's conjecture).

## Cited, taken as a hypothesis
- `Bridges.IsingExchange.N_sits_at_exchange` takes `Cited.ENO.GradeOneClass`. Not in Lean: the
  Ising fusion category, its ℤ/2 grading, and the grade-1 component as an invertible bimodule
  category (ENO arXiv:0909.3140v2, Section 6, Cor. 1.2, Prop. 10.8, Ex. 9.4).

## Generalizations of earlier small-case checks (and one remaining small-case check)
- `Forms.Hyperbolic`: `Ld_size_all` and `all_are_Ld_all` now prove `|L_d| = n` and exhaustive
  classification `L = L_d` for every `n` (discharging `Cited.ENO.Prop_10_3_cyclic_all`).
- `Forms.PrimeSquare`: `p2_unique_all` now proves uniqueness of the Lagrangian subgroup of
  `(ℤ/p², kx²/p²)` for every prime `p`.
- `Fusion.TermCount`: `homCount_eq_gcd` and `one_term_iff_all` now prove `#Hom(ℤ/m, ℤ/N) = gcd(m, N)`
  and the one-term rule for every `m, N ≥ 1`.
- `Cocycles.Hexagon`: `no_braiding_all` now proves no braiding for `h` on ℤ/n for every `n ≥ 3`, odd or even (ℤ/3 was `no_braiding`), and `braids_iff` proves that `k·h` admits a braiding exactly when `n ∣ 2k` (every `n ≥ 1`, every integer `k`). `braidsG_iff_of_cohomologous` proves that whether a braiding exists depends only on the cochain modulo coboundaries and integers, so any `ω` in the class of `k·h` braids exactly when `n ∣ 2k` (`braidsG_iff_dvd`). `cocycle_is_multiple_of_h` proves that every 3-cocycle on ℤ/n with values in ℚ modulo ℤ is `k·h/n` up to a coboundary and integers, so a 3-cocycle on ℤ/n admits a braiding exactly when `n ∣ 2k` for its `k` (`cocycle_braids_iff_dvd`). In the literature in terms of classes: Galindo–Jaramillo arXiv:1606.01414v4, Theorem 4.8, Corollary 4.9, Remark 4.2.

## Track T: `Cone3D(n)` product-channel & observability (proved for all `n` vs remaining bottleneck)
- **Proved for all `n` in Lean 4 core (`Obelisk.Readings.ProductChannel`, `Obelisk.Readings.Observability`, `Obelisk.Readings.RingChains`, `Obelisk.Readings.ConeReductions`, `Obelisk.Readings.ConeSpectralPBH`, `Obelisk.Readings.ConePBHClosure`, `Obelisk.Readings.ConeJointPBH`)**:
  - `ProductChannel` (all `n = 4m ≥ 4`, all finite `g`): `finePooled_L1_zero` (`Q_fine L_1 = 0`), strict affinity `Q_4 L(g)^2 δ = S_0 + g r_1` (Check R), closed-form nonzero order-2 separation `P1_prep_diff_order_two_nonzero`, block factorization `P2`, and all-order flat tie `P3_flat_all_orders_zero`.
  - **Algebraic observability vs numerical conditioning & rival scope**: `Track T` studies exact algebraic Kalman observability `⋂_{k ≥ 0} ker(R L^k)` for a known generator `L` over `ℚ`. On the half-diagonal two-sided hosts and welded cylinder, `Cone3D(n)` achieves `0` blind dimensions (at tested sizes and in the single-sheet / core-chain theorems below) against `n²` on `FlatMeridian(n)` and `(n − 1)²` on `MatchedCylinder(n)` (`OrderedTable` with full diagonal cells and `WeightedTable` also have `0` blind, whereas `OrderedTableHalfDiagonal` has `C(n, 2)` blind). In floating-point / noisy measurements, full fine-cell Krylov inversion is exponentially ill-conditioned (`κ ~ 9.14^n`), while low-order derivatives (`P1`) and slow continuum pairing modes remain well-conditioned.
  - `FlatMeridian(n)` (all `n ≥ 1`, all finite `g`): `R L(g)^k = K^k R`, dynamic blind space `= ker R` (`flat_iter_autonomous`, `flat_blind_iff_ker_R`).
  - `MatchedCylinder(n)` (all `n ≥ 2, g = 0`): rank freezes at `2n − 1` after `k = 1`, blind dim `(n − 1)^2` (`cylinder_rank_freezes`, `cylinder_first_rung_surjective`).
  - `Cone3D(n)` first two rungs & propagation (all `n ≥ 2, g = 0`): `R L_0 = K R + D`, order-1 odd surjectivity and even darkness (`cone_first_rung_odd_surjective`, `cone_even_ker_dark_order1`), plaquette propagation from distance `d` (`extPlaq_propagates`, `intPlaq_propagates`), and order-2 even / `W_1` closure (`even_order2_full_rank`, `cone_second_rung_W1_full_rank`: the `n − 1` even diagonal vectors lie in `ker R ∩ ker(R L_0)` and their order-2 bond images are linearly independent). The count `rank [R; R L_0; R L_0^2] = 3n − 2` is the hand combination of that with the first rung; it is not itself a Lean statement, and is `exact over Q at sizes` `n = 2..8` (`engine/arena/check_certs.py`).
  - **Core Lemma `(M-ring)`** (all `b ≥ 1`, `n = b + 1 ≥ 2, g = 0`): single-chain cyclicity of `s` for both core ring chains `T_E` and `T_I` (`ring_TE_cyclic`, `ring_TI_cyclic`), 2-adic spectral coprimality `gcd(charpoly(T_E + 4I), charpoly(T_I + 4I)) = 1` (`ring_charpoly_coprime`), and full joint Krylov rank `2b` (`ring_pair_observable`).
  - **Exact M2 reductions (`Obelisk.Readings.ConeReductions`, `proved for all n`)**:
    - Exact Schur reduction on `T_n = I ⊔ O` with invertible lower-triangular outer sensor block `P_O` (`det(P_O) = 2^{−(n−1)}`, `POInvApply_triPI_eq`, `schur_eigen_reduction`, `schur_coprime_excludes_nonzero_eigenvector`): any `P`-blind eigenvector `(C v = λ v, P v = 0)` on `T_n` reduces to an eigenvector of the `n(n − 1)/2 × n(n − 1)/2` Schur operator `S_C = C_II − C_IO P_O^{-1} P_I` with the same eigenvalue `λ` (and cannot exist when `gcd(χ(C), χ(S_C)) = 1`).
    - Exact sheet split (`L0_E_eq_sheetLE`, `L0_I_eq_sheetLIT`, `finePooled_eq_triP`) and exact Krylov–defect row-space / linear-independence equivalence (`cone_krylov_rowSpace_equiv`, `cone_krylov_linear_indep_equiv`).
    - Two-sheet `λ = 0` closure on `Cone3D(n)` (`∀ n ≥ 2`): `ker(L_0) ∩ ker(R) = {0}` via exact `2 × 2` boundary determinant `(n − 1)^2 / 16 > 0` (`cone_L0_ker_cap_finePooled_eq_zero`).
  - **Unconditional Single-Sheet PBH Closure for BOTH Sheets (`Obelisk.Readings.ConeSpectralPBH`, `Obelisk.Readings.ConePBHClosure`, `proved for all n ≥ 2`, arbitrary integral domain `α` with `RatHom α`, including `ℚ, ℝ, ℂ` and `λ = 0`)**:
    - Exact bond-coordinate `R L_0 = K R + D` identities (`bondCoord_coneDE_density`, `bondCoord_coneDIT_density`), Schur-lift outer-row defect compatibility (`schur_outer_defect_compat_LE`, `schur_outer_defect_compat_LIT`), and maximal-index two-cell boundary closure (`sheetLE_blind_max_j_eq_zero`, `sheetLE_pbh_n4`).
    - **Full `sheetLE` single-sheet PBH for all `n ≥ 2`** (`sheetLE_pbh_all`, `sheetLE_pbh_rat_all`): summing the density eigenvalue equations across each row `p` telescopes all horizontal fluxes to zero; combined with `coneDE = 0` and `triP(n − 1) = 0`, the row sums `S(p)` satisfy a 1D balance whose only solution is `S ≡ 0` for every `λ` (including `λ = 0`), forcing `x(p, p) = 0` everywhere on the diagonal and `v = 0` on `T_n` via `sheetLE_prefix_zero_succ`.
    - **Full `sheetLIT` single-sheet PBH for all `n ≥ 2`** (`sheetLIT_pbh_all`, `sheetLIT_pbh_rat_all`): exact column mirror on `C(q) = ∑_{p=q}^{n-1} y(p, q)` with `coneDIT = 0` and `triP(0) = 0`, forcing `C ≡ 0`, `y(q, q) = 0` on the diagonal, and `v = 0` on `T_n` via `sheetLIT_suffix_zero_pred`.
    - **Exact two-sheet `Cone3D(2)` PBH over `ℚ`** (`cone_pbh_n2`, via exact Bezout identity `(3λ + 7)(3λ² + 23λ + 40) − (3λ + 11)(3λ² + 19λ + 24) = 16`).
    - **Formal Two-Sheet Reduction Eliminating Simplicity `(S1)` (`Obelisk.Readings.ConeJointPBH`, `proved for all n ≥ 2`)**: `triP_eq_raw_masses` (bin `k` of `triP` equals half the sum of raw row mass `k` and raw column mass `k` with zero diagonal correction), `sheets_pbh_of_one_zero` / `sheets_pbh_of_one_zero_E`, `sheets_pbh_of_disjoint` (polymorphic over `[Lean.Grind.CommRing α]` with `RatHom α` + integral domain), and `cone_pbh_of_sheet_disjoint` (for `Cone3D(n)`, `L_0 v = λ v ∧ finePooled v = 0 ∧ (λ = 0 ∨ no shared sheet eigenvalue at λ) ⇒ v = 0`, formally removing simplicity `(S1)`).
  - **From blind eigenvectors to blind vectors over time (`ObeliskV6.Analysis.KrylovPBH`, on Mathlib; `proved for all n ≥ 2` given the hypothesis `SheetsDisjoint n`, and with no hypothesis at `n = 2, 3, 4`)**:
    - `cone_blind_over_time_eq_zero`: let `n ≥ 2` and suppose no nonzero complex number is an eigenvalue of both sheet operators (`SheetsDisjoint n`; this is `(S2)` stated over `ℂ`). Then a rational two-sided vector `v` with `finePooled n (L_0^k v) = 0` on every bin, for every `k`, is zero on every valid site. `cone_blindFlag_all_eq_zero` says the same with `ConeBlindFlag`: a vector in every `W_k` is zero.
    - `sheetsDisjoint_two` proves the hypothesis at `n = 2` over `ℂ` (the Bezout identity of `cone_pbh_n2`), so `cone_blind_over_time_eq_zero_two` has no hypothesis.
    - `ObeliskV6.Analysis.KrylovPBHSmall`: `sheetsDisjoint_three` and `sheetsDisjoint_four` prove the hypothesis at `n = 3, 4` (each sheet's eigen-equations combined by adjugate rows into `λ f(λ) x = 0`, degrees 5 and 9, then an integer Bézout combination of the two `f`; generated by `engine/arena/certs/s2/gen_lean.py`), so `cone_blind_over_time_eq_zero_three` and `cone_blind_over_time_eq_zero_four` have no hypothesis.
    - Generic parts: `eq_zero_of_forall_pow_mem_ker` (over an algebraically closed field, in finite dimension: if no eigenvector of `L` lies in `ker R`, no nonzero `v` has `R L^k v = 0` for every `k`) and `rational_blind_eq_zero_of_complex_pbh` (the same for a rational operator, from its complex eigenvectors at `λ ≠ 0` and its rational kernel at `λ = 0`). Detailed balance is not used.
    - **For `n ≥ 5` the theorem is conditional.** `SheetsDisjoint n` is proved in Lean at `n = 2, 3, 4` and checked exactly at `n = 3..25`. This says nothing about how many steps `k` are needed (the staircase below).
    - Engine gate run before the Lean (`check_certs.py` `check_pbh_krylov_gate`): Lean's `L0` and `finePooled` are the arena generator and sensor, not their transposes (`exact`, `n = 2..6`, `Cone3D` and `FlatMeridian`); on `Cone3D(n)` hypothesis and conclusion hold at sizes (`n = 2..5`); on the rival `FlatMeridian(n)` both fail (`n = 2, 3, 4`: `ker R` has dimension `n²` and `L_0` carries it into itself).
- **Exact computational certificates (`exact over Q at sizes`)**:
  - `engine/arena/certs/pbh/` (`verify_schur.py`, `REPORT.md`): at `g = 0`, `det(P_O) = 2^{−(n−1)}`, `gcd(χ(L_E)/x, χ(S_E)) = 1` and `gcd(χ(L_I^T)/x, χ(S_IT)) = 1` over `ℚ` at `n = 2..18`. Each of these compares one sheet with its own Schur operator. This script does not compare the two sheets with each other; an earlier version of this line said it did.
  - **`(S2)` itself**, `gcd(χ(L_E)/x, χ(L_I^T)/x) = 1` over `ℚ`: `engine/arena/certs/s2/newton_probe.py` at `n = 3..25` (each size certified by a gcd of degree 0 modulo the prime `2^31 − 1`, which divides neither leading coefficient), and `engine/arena/certs/conespectral/verify.py` at `n = 2..7` (SymPy, with squarefreeness of each sheet).
  - `engine/arena/certs/allg/` (`ALLG.md`, `allg_main.py`, `verify_witness.py`): `Cone3D(n)` observability matrix `O_{n+2}(g)` has full column rank `N = n² + n` for **every rational partner strength `g ∈ ℚ`** (`exact over Q at sizes` `n = 4, 5, 6`, via irreducible `ℚ[g]` minor determinants of degrees `31, 57, 96` with no rational roots; plus symbolic `ℚ(g)` rank `6, 12` at `n = 2, 3`).
- **Remaining open bottleneck & concrete obstructions (`conjectural` for general `n`; `exact over Q at sizes` `n ≤ 25` for `(S2)` and `n ≤ 18` for the single-sheet Schur condition, both at `g = 0`; `n ≤ 6` for all `g ∈ ℚ`; `modular-exact at sizes` `n ≤ 14`)**:
  - **What remains open for general `n`** (Gap #1 single-sheet PBH `(S3)` is **CLOSED** for both sheets for all `n ≥ 2`, and simplicity `(S1)` is **eliminated** by `cone_pbh_of_sheet_disjoint`):
    1. **`(S2)` is the one named gap for `n ≥ 5`.** In Lean it is `ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n`. Given it, `cone_blind_over_time_eq_zero` gives no blind vector over time on `Cone3D(n)`, and `cone_pbh_of_sheet_disjoint` gives the eigenvector form. Nothing else between the proved theorems and those two statements is open. The statement itself: **Two-sheet joint PBH for `n ≥ 3`** (`L_E u = λ u, L_I^T v = λ v, triP(u + v) = 0, λ ≠ 0 ⇒ u = v = 0`): equivalently, excluding cross-sheet cancellation at a shared nonzero eigenvalue `λ` — which follows directly from **`(S2)`** (`gcd(χ(L_E)/x, χ(L_I^T)/x) = 1`, verified `exact over Q at sizes` `n = 2..25`) via `cone_pbh_of_sheet_disjoint` (or via a direct non-spectral / 2D joint-PBH proof).
    2. Full `Cone3D(n)` Krylov staircase `min(n + k(n − 1), n(n + 1))` for `k ≥ 3` and Core Lemma `(M)` for general `n` (and `allg` for general `n`).
    3. **The averaged-faces joint lemma (open target; it would prove the grid theorem at every `n` without `(S2)`).** Give the sheets ring weights `0 < r_0 < r_1 < … < r_{n−1}` and face weights `f_k = (r_k + r_{k+1})/2` (the grid: `r_k = 2k + 1`, `f_k = 2k + 2`; every taper `ε ∈ (0, 1]`). Claim: `λ ≠ 0`, `L_E u = λu`, `L_I^T v = λv`, `triP(u + v) = 0` imply `u = v = 0`. Known: it holds exactly at the size-4 taper where `(S2)` fails (`engine/arena/certs/s2/taper_joint4.py`), and along the whole size-3 taper (no shared eigenvalue there); a numeric search at `n = 3, 4` finds no failure inside the family, only approaches to `r_k = r_{k+1}`. It needs the face values (closed route 9: faces `(3, 3)` give a blind pair), and it needs strictly increasing rings (two equal rings make each sheet blind on its own). At `n = 3` the failure set lies on two curves in the rings `(1, a, b)` of degrees `(32, 19)` and `(48, 37)`; brute elimination is closed (route 10). Where a structural proof should start: `engine/arena/certs/s2/REPORT.md`, last section.
  - **Proved mathematical obstructions (do not reopen failed proof templates)**:
    1. **Fixed-prime congruences to separate the sheets.** **2-adic / fixed-prime modular separation fails on 2D sheets**: `χ(L_E)/x ≡ χ(L_I)/x (mod 2)` (`n = 2..5`), and `χ(S_E)` / `χ(S_IT)` factor with small factors mod small primes `p`, so fixed-prime congruences cannot prove `S2` for all `n`.
    2. **Symmetry and interlacing of the Schur operator.** **`S_C` is non-symmetric and non-interlacing**: the Schur update `− C_IO P_O^{-1} P_I` has rank `≤ n − 1`, is supported on row `p = n − 2`, and couples boundary indices globally, breaking self-adjointness, Sturm eigenvalue interlacing, and global interval separation (`engine/arena/certs/pbh/REPORT.md`).
    3. **Rayleigh bounds, mass balance, moments and Green's form.** **Rayleigh bounds, uncoupled 1D mass balance, raw-mass `triP`, higher flat moments, and raw Green's form do not close two-sheet joint PBH**: at `n = 6`, the `sheetLE` spectrum reaches `≈ −7.59`; the coupled 1D mass-balance system `(S, C, δ)` alone has `2n` equations in `3n − 1` unknowns; `triP_eq_raw_masses` shows `triP` weights cells by raw mass (not `1/vol`) and is annihilated by mean-zero 2-cycles; higher `q`-moments along flat rows do not close because vertical flux introduces a new moment field; raw Green's form `(L_E u)·v − u·(L_I^T v)` does not cancel into a pure boundary/sensor form; and for `n = 3..6` both `χ(L_E)/x` and `χ(L_I^T)/x` are full-degree `n(n + 1)/2 − 1` irreducible polynomials over `ℚ` (with strictly higher `(2n − 1)`-adic denominators on `L_E` than `L_I^T`, e.g. `5² vs 5¹`, `7³ vs 7¹`, `11⁵ vs 11¹`).
    4. **Outer-layer deletion as an induction step.** **Outer-layer deletion is not an induction step** (`exact over Q at sizes` `n = 4, 5, 6`, `g = 0`; `engine/arena/check_certs.py` `check_outer_layer_deletion_fails`): deleting every site with an index `n − 1` does not leave `Cone3D(n − 1)`. Off the diagonal the inner block of `L_0` equals the smaller generator, so no scalar can repair it, and on the inner face the diagonals differ by the deleted link (at `n = 4`, site `("E", 2, 0)`: `−3` against `−9/5`). The Schur complement of the outer block adds return paths between non-neighbours (into `("I", 0, n − 2)` from `("I", 2, n − 2)`: `16/159` at `n = 4`, `104/3033` at `n = 5`, against `0`). The inner bins of the sensor still read outer sites. Not proved for every `n`.
    5. **Radial chain modes as eigenvectors of the grid.** **The free radial chain's modes (the Legendre recurrence) are not eigenvectors of `Cone3D`** (exact at `n = 4`, `g = 0, 1, 4`, symbolic in the eigenvalue; `check_legendre_not_eigenbasis`): lift a non-constant mode of the free radial chain to the grid as a density of radius alone, with eigenvalue `λ ≠ 0`. At the interior half of the cell at `A`, `("I", 0, 0)`, which has no radial link, the lift is nonzero and `L u = 0`; at `("E", 0, 0)` the rate is `λ`, and at `("I", 0, 1)` it is `(1 + g) λ`. So the lift is not an eigenvector at any of the three partner strengths. Off the diagonal the radial departure rates do equal the free chain's; on a diagonal half they are twice it.
    6. **Moving primes to separate the sheet spectra.** **A prime in `(n, 2n − 1]` does not separate the two sheet spectra, by Newton-polygon slopes or by residues** (`exact over Q at sizes` `n = 3..25`, `g = 0`; `engine/arena/certs/s2/newton_probe.py`, `REPORT.md` and log beside it; `n = 3, 4, 5` rerun by `check_certs.py` `check_s2_bertrand_prime_route_fails`). The kill rules were written into the script before its first run. Write `f_E = χ(L_E)/x`, `f_I = χ(L_I^T)/x`. *Slopes:* at every `n` in `3..25` and every prime `p` in `(n, 2n − 1]` (83 pairs), both `f_E` and `f_I` have roots of `p`-adic valuation `−1` and roots of valuation `0`, so no such prime separates the two root sets by valuation. First witness `n = 3`, `p = 5`: root valuations `{−1: 2, 0: 2, 1: 1}` on `f_E` and `{−1: 1, 0: 4}` on `f_I`. The different powers of `p` in the denominators recorded in obstruction 3 (`5²` against `5¹`) are these counts; they are not a separation. *Residues:* at 73 of the 83 pairs the residual polynomials at valuation `0` have a common factor over `F_p` (at `n = 3`, `p = 5`: both numerators have the root `−1` modulo 5). The 10 pairs where every shared valuation has coprime residual polynomials all have `p = 2n − 1` (`n = 6, 7, 9, 10, 12, 15, 16, 19, 22, 24`); `p = 2n − 1` is prime and still fails at `n = 3, 4, 21`; and at every `n` with `2n − 1` composite (`5, 8, 11, 13, 14, 17, 18, 20, 23, 25`) no prime in the interval works. This is not obstruction 1: there one prime was fixed for all `n`; here the prime moves with `n`. What would reopen it: an invariant finer than the first-order residue at one prime, or a different family of primes. Not proved for every `n`.
    7. **Spectra kept apart along the whole taper.** Give the ring weight `n + ε(2p + 1 − n)` and the face weight `n + ε(2p + 2 − n)` (`ε = 1` is `Cone3D(n)`, `ε = 0` makes the two sheets equal; the interior sheet at `ε` is the exterior sheet at `−ε` after `(p, q) → (n − 1 − q, n − 1 − p)`, checked symbolically at `n = 2..8`). The route was an argument monotone or continuous in `ε` that keeps the two spectra apart for every `ε` in `(0, 1]`. It fails at `n = 4` (`exact over Q`): `σ_4(t)`, `t = ε²`, the resultant of the two sheets' polynomials with its factor at `ε = 0` removed, changes sign exactly once on `(0, 1)`, at `t ∈ [456711249011/2^40, 913422498023/2^41]` (`ε ≈ 0.6444970607`). Every mass of both pencils is positive there and `λ = 0` is not a root, so at that taper the two sheets of size 4 share the nonzero eigenvalue `λ ≈ −4.10646`. Any argument valid at every taper in `(0, 1]` would exclude this, so none proves `(S2)`. At `n = 3` there is no such root. Witness: `engine/arena/certs/s2/taper_root4.py` (log `taper_root4.log`), from Rule B2 of `engine/arena/certs/s2/taper_probe.py`. At that shared taper the joint statement (`L_E u = λu`, `L_I^T v = λv`, `triP(u + v) = 0`, `λ ≠ 0 ⇒ u = v = 0`) still holds, `exact over Q`: the 2×2 determinant `J` of the two sheets' readings (adjugate columns, bins 0 and 1) has `Res_λ(f_E, J)` coprime to the factor of `σ_4(ε²)` at `ε*`, and `λ*` is a simple eigenvalue of each sheet (`engine/arena/certs/s2/taper_joint4.py`, gcds modulo `2^61 − 1` and `2^89 − 1`, log `taper_joint4.log`). So `(S2)` fails there and the joint statement does not: the joint statement is strictly weaker, and the averaged-faces lemma of route 9 holds at that point. The matched control is route 9's faces-`(3, 3)` pair, where the faces are not averages and a blind pair exists.
    8. **A resultant of one sign along the taper.** In the same taper family, if `σ_n(t)` had all coefficients of one sign it would have no positive root, and `(S2)` would hold at every real taper by positivity. It fails at `n = 3` (`exact over Q`): `σ_3` has degree 22 in `t` with coefficients of both signs, and 3 real roots in `(1, (3/2)²)`. Witness: Rule B3 of `engine/arena/certs/s2/taper_probe.py` (log `taper_probe.log`).
    9. **The joint statement from graph and positivity.** Route A in its weight-free form: derive the joint statement (`L_E u = λu`, `L_I^T v = λv`, `triP(u + v) = 0`, `λ ≠ 0 ⇒ u = v = 0`) from the shape of the two sheets, the sensor, the ring weights `2k + 1` and positivity of the face weights, without their values. It fails at `n = 3` (`exact over Q`): with the grid's rings `(1, 3, 5)`, faces `(3, 3)` in place of the grid's `(2, 4)`, and `λ = −2`, the stacked matrix has rank 11 of 12, and its kernel vector has both parts nonzero (the two sheets cancel on the sensor). With the grid's faces the same `λ` gives full rank. So a proof of the joint statement must use the face values. Two equal rings are excluded too: rings `(2, 4, 4)`, faces `(3, 4)`, `λ = −6` make each sheet blind on its own. Witness: `engine/arena/certs/s2/joint_weights.py` (log `joint_weights.log`). What survives is in `engine/arena/certs/s2/REPORT.md`: faces equal to the average of the two neighbouring rings, rings strictly increasing.
    10. **Brute elimination of the averaged-faces lemma.** At `n = 3`, rings `(1, a, b)`, faces averaged: `Res_λ(f_E, f_I)` has, beside trivial linear factors, one factor `D` of degree 32 in `a` and 19 in `b`; `Res_λ(f_E, J)` (`J` the 2×2 determinant of bins 0 and 1 of the two adjugate-column readings, degree 9 in `λ`) has a main factor `T` of degree `(48, 37)`. A blind pair lies on `D = T = 0`. Deciding the real points with `1 < a < b` needs `Res_b(D, T)`, of degree about 2100 in `a`: modular work certifies only that it is nonzero, recovery over `ℚ` needs thousands of primes, and a cylindrical decomposition does not finish in a Wolfram call. Do not retry elimination at `n = 3` or above. Witness: `engine/arena/certs/s2/elim3_sheets.py` (log `elim3_sheets.log`) and `engine/arena/certs/s2/elim3.wl`.

## Dynamics: indivisible processes (Barandes)
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Divisible`).** A stochastic table on a finite set,
  a process given by its tables, *divisible* (every earlier time joined to every later one by a
  stochastic table), *indivisible*, and *semigroup*; a semigroup of stochastic tables is divisible
  (`Semigroup.divisible`), one table iterated is a semigroup (`iterate_semigroup`). What an earlier
  table has forgotten (two equal columns) no table brings back (`no_join_of_columns`). The 2×2 law:
  `sym2 a · sym2 b = sym2 (ab)` and `sym2 μ₁ → sym2 μ₂` is divisible exactly when `μ₂ = c μ₁` with
  `|c| ≤ 1` (`sym2_divides_iff`). The two-cell witness (v3 canon 4.7): `I → [[½,½],[½,½]] → swap`,
  every table stochastic, no table at all joins the last two (`twoCell_indivisible`); its divisible
  counterpart `k ↦ sym2 (r^k)` (`geomProcess_divisible`); the classical four-state cycle with labels
  `0,0,1,1` reproduces all three tables (`cycle_reproduces`) while its hidden process is divisible.
- **Proved in Lean core (`Obelisk.Readings.Dynamics.PooledReading`).** On `FlatMeridian(n)` the pooled
  reading is a semigroup of its own (`flat_reading_semigroup`, from `flat_iter_autonomous`) and
  closes (`R L = M R`, `flat_reading_closes`). On `Cone3D(n)`, every `n ≥ 2`, `g = 0`, two states
  share a reading and not the next one, so no map `M`, linear or not, has `R L₀ = M R`
  (`cone_no_reading_step`).
- **Proved in Lean core (`ObeliskV6.Bridges.DefectShadow`).** The Kramers–Wannier defect at 3 and 4
  sites: the shadow `|V|²` of `V = 2^{−N/2} D` is uniform, the shadow `½|V²|²` of `V² = (1 + η)T`
  is not, so no table joins them and the shadow process `1, |V|², ½|V²|²` is indivisible
  (`defect_shadow_indivisible_three/four`); the invertible `η` divides (`eta_shadow_divides_*`).
  The defect's shadow carries no information at one time; its memory is in the lag.
- **Proved in Lean core (`ObeliskV6.Bridges.DefectShadowAll`): the same on every chain.** For every
  `N`, `Σ_{x < 2^N} (−1)^{Σ_j x_j w_j}` is `2^N` when every `w_j` is even and `0` otherwise
  (`char_sum`); reindexing the cyclic sum (`rotate_sum`, `DD_term`) gives `D · D = 2^N (1 + η) T`
  (`DD_eq`): the defect squared reaches exactly `T s` and `η T s` (`wt_even_iff`). So the shadow of
  `V` is uniform and stochastic (`shadow_stochastic_all`), the halved shadow of `V²` sends `s` to
  `T s` and `η T s` with chance `½` each and is stochastic (`shadowTwice_stochastic_all`), and on
  every chain of at least two sites no table joins them (`no_join_all`): the shadow process is
  indivisible (`defect_shadow_indivisible`). On one site both shadows are uniform.
- **Exact certificate (`engine/dynamics/divider.py`, gate `engine/dynamics/check.py`).** With the
  rational step `P = I + hL` in place of `e^{tL}`, the read process `G(k) = R P^k J` and its only
  candidate divider `G(t) G(s)^{-1}`, all in `Fraction`: pooled reading and fold both divisible on
  `FlatMeridian` (n = 4; pooled also n = 8), both indivisible on `Cone3D` (n = 4: pooled entry
  ≈ −0.0078, fold ≈ −1.52; n = 8 pooled ≈ −0.0019 at `h = 1/32`, s = 32, t = 36; exact fractions in
  `certs/divider.json`). Rivals: `Cone3DExactArea` and `MatchedCylinder` are indivisible for both
  readings, `OrderedTableHalfDiagonal` divisible for both, `WeightedTable` indivisible pooled and
  divisible folded. So the indivisibility separates the flat host from the curved and two-rate
  hosts, not the grid host from the cylinder. The fold's fibre `(0,1)` partners escape at rates `4` and
  `3` on `Cone3D(n)` for `n = 3..8` (`3` and `5/3` at `n = 2`); every fibre's rates agree on
  `FlatMeridian`.
- **Proved in Lean core (`Obelisk.Readings.Dynamics.FoldMemory`).** On `Cone3D(n)`, every `n ≥ 3`,
  the partners of fibre `(0,1)` escape at rates exactly `4` and `3` (`cone_fibre01_rates`; `3` and
  `5/3` at `n = 2`), partners are never linked, and so no share `0 < w < 1` meets the fibre condition
  a Rogers–Pitman preparation needs (`cone_fold_no_preparation`): no nondegenerate preparation makes
  the grid's fold evolve on its own, at any size. On `FlatMeridian` every share meets it
  (`flat_fold_preparation`).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Lumpable`).** A pooled reading closes (one table
  on the blocks carries it from every start) exactly when the table is strongly lumpable
  (Kemeny–Snell), `lumpable_iff_closes`.
- **Proved in Lean core (`ObeliskV6.Bridges.DefectShadow`, on `KramersWannierSeams` and
  `MirrorFusion`).** The defect's shadow is blind to the seams: `X_j D` and `D Z_j Z_{j+1}` have the
  same uniform shadow for every site (`seam_shadow_blind_three/four`). The mirror `L` is
  non-invertible but positive, and its process is divisible (`mirror_shadow_divisible`): what makes
  the defect's shadow indivisible is its signs, not its non-invertibility alone.
- **Proved in Lean core (`ObeliskV6.Bridges.FusionShadow`), beyond `ℤ/2`.** The character transform of
  a fusion ring (the unitary `U_{ak} = χ_k(a)/‖χ_k‖` carrying labels to the eigenbasis of the fusion
  rules, the map the duality defect acts by) casts an indivisible shadow: for `Rep(S₃)` and for
  `Rep(D₄)` (`Fusion.tyKlein`) the characters are checked against the ring, are orthogonal, the shadow
  `χ_k(a)²/‖χ_k‖²` is stochastic, and no table joins it back to the identity
  (`repS3_shadow_indivisible`, `tyKlein_shadow_indivisible`). Fibonacci and Ising, whose characters
  are irrational, are exact over `ℚ(√5)` and `ℚ(√2)` (`engine/dynamics/fusion_shadow.py`): Ising's
  shadow is singular; Fibonacci's is invertible and its only divider back is
  `[[1 − φ, φ], [φ, 1 − φ]]`, whose negative entry is `1 − φ = −1/φ`, the Galois conjugate of the
  quantum dimension. Next on this line: the lattice realisations of the `Rep(S₃)` and Fibonacci
  defects (the golden chain) with their shadows over time, and a statement for every fusion ring
  with a non-invertible label.
- **Proved in Lean core (`ObeliskV6.Bridges.FlowShadow`): the dynamics of each part.** For a
  traceless `A` with `A² = s·I`, `p·I + q·A` on `p² − s q² = 1` is a group (the flow up to
  reparametrising; `flow_mul`, `flow_inv`). Exterior: one port stretched by `p + qr > 1`, the other
  shrunk by `1/(p + qr)` (`exterior_attract_repel`); boundary: every direction moves toward the one
  port (`boundary_moves_to_port`); interior: no port, and the flow passes `−I`. The shadow (entries
  squared, columns normalised) is stochastic for every invertible matrix. **Interior, every basis:**
  only a permutation can be joined back to the identity (`return_only_permutation`), so the interior
  flow's shadow is indivisible as soon as it leaves the permutations (`interior_indivisible`).
  **On the line `A_c = [[0, 1], [c, 0]]`:** the rotation `c = −1` divides from one point to another
  exactly when `|p₂² − q₂²| ≤ |p₁² − q₁²|` (`rot_divides_iff`): divisible up to the eighth turn and not
  across it (`rot_witness`); the duality `c = 1` (`ext_divides`) and the nilpotent `c = 0`
  (`bnd_divides`) divide from every earlier point to every later one. For every `c ≥ 0` the shadow is
  divisible along the flow (`ReadingDivides.Ac_divisible`), and for every `c < 0` the process
  `I, P, −I` through a rational point is indivisible (`ReadingDivides.Ac_interior_indivisible`; the
  interior lemma uses only the return to `−I`); the sweep over rational `c` is
  `engine/dynamics/flow_shadow.py`. In another basis the exterior and boundary shadows can fail to
  divide (one pair of 276 for the boundary conjugated by `[[2, 1], [1, 1]]`): divisibility outside
  is a statement in the basis of the ports; indivisibility inside holds in every basis. Joins: the
  rotation's shadow at the identity, eighth and quarter turn is `twoCell`; the eighth turn is the
  `ℤ/2` character transform's shadow; the eight signed words of `X`, `Z` have permutation shadows and
  traces `2, −2, 0, 0, 0`, the line `m` of `Rep(D₄)`.
- **Proved in Lean core (`ObeliskV6.Bridges.ShadowFunction`): what holds for every `f(|·|)` shadow
  and what requires squaring.** For any even positive-off-zero weight `IsShadowFn f` (`f 0 = 0`,
  `f(−x) = f x`, `f x > 0` for `x ≠ 0`), column normalisation is stochastic (`shadowF_stochastic`),
  sends any nonzero-diagonal matrix to `idT` (`shadowF_diag`), and makes any return process
  `idT → shadowF f n M → idT` through a column with two nonzero entries indivisible
  (`shadowF_no_return`, `shadowF_return_indivisible`; instantiated for interior rotations
  `interior_rotation_indivisible_any_f`, `Rep(S₃)` `repS3_indivisible_any_f`, and `Rep(D₄)`
  `tyKlein_indivisible_any_f`). What requires squaring: under `fAbs(x) = |x|`, `Rep(S₃)`'s vector
  `(1, 1, −2)` no longer lies in the shadow kernel (`repS3_kernel_depends_on_squaring`, row `0`
  gives `1/12`) and the `(4/5, 3/5)` rotation bias moves from `7/25` to `1/7`
  (`rot_shadow_bias_depends_on_squaring`); under `fPeak` (`10` at `±4/5`, `x²` elsewhere), the
  step `(12/13, 5/13) → (4/5, 3/5)` divides under `|·|²` yet fails to divide under `fPeak`
  (`rot_divides_depends_on_squaring`).
- **Proved in Lean core (`ObeliskV6.Bridges.ReadingShadow`): which readings see a flow as
  divisible.** Write the generator in the reading as `[[a, b], [c, −a]]` and let `F` be its
  fixed-direction quadratic. Along the flow `p I + q A`, `perm = 1 − 2 q² F(e₀) F(e₁)`
  (`perm_flow`), and the shadow is singular exactly where `perm = 0` (`shadow_singular_of_perm`,
  `shadow_regular_of_perm`); across that point no table at all joins (`fails_across`). For rational
  ports, `F(e₀) F(e₁) = χ · (square)` with `χ` the cross-ratio of the two reading directions with the
  two ports (`sign_is_cross_ratio`). So: a reading the ports separate (`χ < 0`), or that contains a
  port, never collapses (`never_singular`); a one-sided reading (`χ > 0`) collapses at exactly
  `q² = 1/(2 F(e₀) F(e₁))` and is indivisible across it (`exterior_reached`); the boundary collapses
  in every reading off its port and never in one through it (`boundary_reading`); the interior
  collapses in every reading before its half turn (`interior_reached`). The collapse is the reading
  seeing its own image as harmonic: `perm M = 0` is `χ(Mu, Mv; u, v) = −1`. Exact certificate
  `engine/dynamics/reading_shadow.py`: over 93 rational readings of the three parts, divisible on
  every tested pair exactly when `F(e₀) F(e₁) ≤ 0`, and the first failure always lies past the
  collapse. **Divisibility is proved in Lean (`ObeliskV6.Bridges.ReadingDivides`):** two 2 × 2
  stochastic tables whose column masses are nested intervals divide (`nested_divides`); along the
  flow, ordered by `q`, a reading with `F(e₀) F(e₁) ≤ 0` sees the masses nest, so the shadow
  process is divisible (`separated_divisible`); with `F(e₀) F(e₁) > 0` and a rational collapse
  point, the process through it is indivisible (`collapse_fails`, `one_sided_indivisible`), and for
  an exterior or boundary flow so is the whole process along the flow
  (`one_sided_flow_indivisible`). On `A_c`: divisible for every `c ≥ 0` (`Ac_divisible`); for every
  `c < 0`, the interior's collapse is at `p² = ½`, never rational, and `I, P, −I` is indivisible
  (`Ac_interior_indivisible`).
- **Proved in Lean core (`ObeliskV6.Bridges.UnitaryShadow`): the interior over `ℚ(i)`.** A
  Hermitian `H = [[w, z], [z̄, −w]]` (`w² + |z|² = 1`) flows by the unitary `U = c I − i s H`; its
  shadow (squared moduli) is `sym2 (c² − s² + 2 s² w²)` (`shadow_is_sym2`). The ports of `H` are
  `(z, 1 − w)` and `(z, −1 − w)` (`ports`), and the complex cross-ratio of the reading with them is
  the real number `χ = −(1 − w)/(1 + w)`, with `w = (1 + χ)/(1 − χ)` (`cross_ratio`, `w_of_chi`).
  Read at its ports (`w² = 1`) the shadow is the identity at every time (`eigen_reading_divisible`);
  read anywhere else two flow points have no stochastic divider (`off_eigen_indivisible`). A real
  reading of a real interior element is harmonic to its conjugate ports (`χ = −1`, `w = 0`) and gives
  the rotation shadow (`real_reading_is_harmonic`). So the interior is an ordinary process only in the
  reading the reals do not have. Certificate `engine/dynamics/unitary_shadow.py`.
- **Proved in Lean core (`ObeliskV6.Bridges.SharedPortShadow`): two agents sharing a port.** Read with
  the shared port as the first direction, every word in their flows (and their commutator's flow) is
  upper triangular, so `perm = det = 1` (a determinant-one matrix fixing the first direction has
  permanent one): the shadow never collapses (`never_collapses`). The shadow is `[[1, x], [0, 1 − x]]`
  with `x` the squared sine of how far the second reading direction has moved toward the shared
  port (`upper_shadow`), and it divides exactly when `x` does not fall back (`bndT_divides_iff`): a
  single flow and the commutator's flow always divide; a composite of two flows can push and pull
  back, and then it does not (`engine/dynamics/shared_port_shadow.py`: 34 of 256 rational pairs).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Selection`): the replicator as one step.** One
  generation of selection `s ↦ s f₁/f̄` has the replicator's cubic as its fixed-direction form
  (`selection_wedge`), and `(sel s − s*) f̄ = (s − s*)(f̄ + κ s (1 − s))` exactly (`step_identity`).
  Where `f̄ + κ s (1 − s) < 0` the step jumps across `s*` (`overshoot`), and then no
  order-preserving map squares to it: the step is no step of any flow on the mixes
  (`no_order_preserving_root`; witness `(−1/4, 1, 1, −1/4)`, `hawk_dove_witness`). It needs `κ < 0`
  (the game's cross-ratio `χ = p/q < 0` with the interior point stable) and a payoff scale; the
  three-strategy case (rock–paper–scissors, which conserves `x₁ x₂ x₃`) is not done here.
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Closure`): exact reduction and its obstruction.**
  A reading `R` with lift `J` (`R J = 1`, `P = J R`) closes under an operation `Φ` (`R Φ = M R`)
  exactly when `R Φ = R Φ J R` (`closes_iff_obstruction`), which is the obstruction
  `Ω = P Φ (1 − P)` read through `R` (`obstruction_through_R`); `P Φ = P Φ P` implies it
  (`closes_of_exact`). For the pooling of a partition it is Kemeny–Snell lumpability
  (`closes_pool_iff_lumpable`), and closing under each allowed operation gives closing under every
  composite (`closes_word`). An indivisible process on `n` readings is not the powers of any table on
  those readings (`indivisible_not_chain`), so it needs more classical states than readings; the
  quarter-turn's shadow at full contrast is no two-state chain and is the reading of the four-state
  cycle (`twoCell_memory`). The first memory threshold is attained: the triangle
  `(−1, −1), (1, −1/3), (−1/3, 1)` holds the diamond of the four preparations `±X, ±Z` at contrast
  `2/3` (`triangle_holds_diamond`). Done: no triangle holds it above `2/3`
  (`Analysis.Memory.TriangleDiamond`). Two reflections needing arbitrarily many states together is proved
  (`Analysis.Memory.ReflectionMemory`). The quarter-turn's three-state bound `3 r² ≤ 1` is now
  proved (`Dynamics.MemoryCost`).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Observed`): a Markov whole with an observed part
  that is not.** The full state `(x, u)`, `x ∈ ℤ/3`, `u ∈ {1, −1}`, step `(x, u) ↦ (x + u, −u)`, is a
  permutation of six states, so divisible (`hidden_divisible`); the observed `x`, prepared with `u`
  uniform, leaves its start uniformly and returns surely (`observed_tables`: `(J − I)/2`, then `I`),
  and no table joins those (`observed_no_divider`): the observed process is indivisible and no
  three-state chain (`observed_not_chain`). Read as an agent `x` and a stateful environment `u`, the
  agent's own sequence is not Markov. A consolidation keeps what a deterministic step needs exactly
  when it is lumpable for it (`descends_iff_lumpable`), and then for every later sequence
  (`Closure.closes_word`); an invariant of every step is carried by the present state with no register
  (`invariant_persists`, `invariant_closes`). Not done: the `κ` bound on the return threshold.
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Consolidation`): the coarsest consolidation a step
  keeps, and a holonomy kept by the present state.** A consolidation finer than `q` that a step `T`
  descends to keeps `q` of every later state (`closed_refines_orbit`), so the coarsest such is the
  reading of `q` along the future. Two of the four distinctions (sixteen states) with the braiding
  `B (x, y) = (2x − y mod 4, x)` (`B⁴ = 1`, `B² ≠ 1`, `braid_order`) and the rail counts (nine
  values, `rails_count`): the full twist `B²` descends to the rail counts (`twist_descends`), `B` does
  not (`braid_not_descends`, the pairs `(is, neither)`, `(neither, is)`); the reading of the next four
  rail counts is closed under `B` with thirteen values and is the coarsest closed one
  (`orbit_descends`, `orbit_count`, `coarsest_closed`). For `n = 2..7` distinctions under the full twist
  of any pair the minimal exact counts are `9, 56, 233, 972, 3981, 16144` against `(n + 1)²` rail
  counts (exact, `engine/dynamics/consolidation.py`). On a triangle of edge signs every gauge move keeps
  the holonomy and the gauge orbits are the holonomy classes (`gauge_keeps`, `gauge_orbits`); the
  walk moving at a uniform vertex is lumpable for the holonomy and the identity on it
  (`walk_lumpable`, `walk_keeps_holonomy`): one bit kept at every step with no register.
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Agents`): agents coupled to an environment.** For
  a product step `A ⊗ B` the first part's reading is lumpable with mass `A b x` into reading `b`
  (`isolated_blockMass`, `isolated_lumpable`): isolation as factorisation makes the agent's own
  sequence a chain, while a stateful environment can make it no chain (`agent_not_chain`, from
  `Observed`). Two agents and one environment bit: agent 2's next bit depends on the environment alone
  (`relay_reads_environment`), yet after two steps it holds agent 1's bit from every start
  (`relay_channel`): a one-bit channel through the environment between agents that never read each
  other. A chain read every `k` steps is a semigroup (`sampled_semigroup`); the reset to one state is
  stochastic, idempotent, divisible, and keeps nothing (`reset_idem`, `reset_divisible`,
  `reset_forgets`). Action and feedback kernels are in `Dynamics.Policy` (below).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Policy`): actions, policies and feedback, and when
  a merge is exact under them.** One stochastic table `K a` per action and a policy `π a j`: the step
  `Σ_a π a j K a` is stochastic (`policyT_stochastic`) and the same at every step, so the agent's own
  sequence is a chain given its state, action and feedback; feedback read from the agent's own state
  is again a policy (`feedback_is_policy`). The mass into a block under the policy is the policy's
  average of the actions' masses (`policy_blockMass`), so a merge lumpable for every action is exact
  under every policy that reads only the merge (`merge_exact`), and then for every later input
  sequence (`Closure.closes_word`): the behavioural-equivalence criterion for a merge. The condition
  on the policy is needed (`policy_reads_hidden`: two blocks, actions stay and swap, each lumpable;
  the policy that stays in state `0` and swaps in `1` is not).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.MemoryCost`): the quarter-turn's memory cost
  against what indivisibility costs.** The `X` reading of a `±X` preparation under the noisy
  quarter-turn `(x, z) ↦ (−r z, r x)` is indivisible for every `λ, r ≠ 0` (`turnX_indivisible`), and
  no stochastic `P` gives it as `Pᵏ` applied to the reading at time `0` (`turnX_not_chain`); no
  two-state model holds the diamond at `λ ≠ 0` (`two_states_fail`). A three-state
  model that prepares the diamond at `λ ≠ 0` has `3 r² ≤ 1` (`three_states_bound`), proved without the
  cited spectral region: the diamond makes the three means affinely independent
  (`diamond_nondegenerate`), so the table has trace `1` and trace of its square `1 − 2 r²`
  (`trace_one`, `trace_sq`), and a nonnegative table has trace of its square at least `1/3`
  (`trace_sq_ge`). Three states suffice for `0 ≤ r ≤ 1/2` on the triangle of
  `Closure.triangle_holds_diamond` (`three_states_suffice`), four for every `r ≤ 1`, `λ ≤ 1`
  (`four_states_suffice`). So with the diamond at contrast `1/2` the memory cost is three on `0 < r ≤ 1/2`
  (`cost_is_indivisibility_at_half`) and one more above `1/√3` (`cost_exceeds_indivisibility_at_three_quarters`):
  the fourth state is the trace bound's. The threshold is exact (`three_states_iff`): three states
  carry the turn exactly when `3 r² ≤ 1`, by the triangle `(0, 1), (∓1/(2r), −1/2)` on
  `1/2 ≤ r ≤ 1/√3` (`wide_suffices`); so with the diamond at `1/2` a classical model needs three
  states exactly when `3 r² ≤ 1`, and four always suffice (`cost_is_indivisibility`: the reading is
  indivisible, no two-state model exists, and the three-state threshold).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.CommonPort`): two-state tables share one port,
  and the order effect it fixes.** A two-state stochastic table keeps `ker 1ᵀ` with eigenvalue
  `r = K₀₀ − K₀₁` (`kernel_line`) and acts on the mass of reading `0` as `x ↦ r x + K₀₁`
  (`affine_form`, `is_affT`); every affine contraction `x ↦ r x + (1 − r) c` with `r, c ∈ [0, 1]` is
  the stochastic table `affT r c` (`affT_stochastic`, `affT_acts`). So hyperbolic maps of the line
  are realised by two-state tables in one frame exactly when they share their repelling point, put at
  `(1, −1)`. The two orders of two such tables differ on every input by
  `(1 − r_A)(1 − r_B)(c_B − c_A)` (`order_effect`, `order_effect_mix`), `(1 − r_A)(1 − r_B)` with the
  attracting points at the two readings (`order_effect_corners`), while both orders have trace
  `1 + r_A r_B` (`same_trace`): the spectrum does not tell the orders apart. The commutator squares to
  zero (`commutator_sq_zero`). A two-state table with a stochastic inverse is the identity or the swap
  (`stochastic_inverse`).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Sufficiency`): response sufficiency forces a
  scalar anticommutator.** In a basis where the sharp reading `U = diag(±1)`, in any dimension: if
  `V² = I`, `V` is not a multiple of `I`, and every state on either `U` sector gives `V` the same mean,
  then `UV + VU = 2 κ₀ I` (`sufficient_forces_anticomm`, through `cross_entry`); conversely
  (`anticomm_gives_sufficient`); and then a state on the sector `a` gives `V = b` with chance
  `(1 + a b κ₀)/2`, symmetric in `a, b` (`sector_mean`, `response_law`). Over `ℚ`; the Hermitian
  case over `ℚ(i)` is the same entrywise argument (Niestegge 2020 has the general form).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.Switching`): polarity signs cost one bit per
  independent loop.** Signs on the six links of four ports (sixty-four labellings); reversing a
  port's polarity flips its three links. Every flip keeps the three triangle products through port
  `0` (`flip_keeps`); two labellings have the same three products exactly when a set of flips joins
  them (`loops_complete`); there are `8 = 2^{b₁}` classes, `b₁ = 6 − 4 + 1` (`loops_count`); and any
  compaction keeping every loop's product takes eight distinct values (`memory_bound`), which the
  loop products attain. Switching classes of signed graphs are Harary's. A count of ones over two
  agents descends under exchanging them and under toggling both (`swap_descends`,
  `toggleBoth_descends`), not under toggling agent `1` (`toggleOne_not_descends`).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.ParityProcess`): a Markov whole whose memory is
  one bit no coalition sees.** Three agents, each multiplying its own sign by its own input from a
  shared port with law `(1 + λ par s)/8`: the step `(1 + λ par i par j)/8` is stochastic and local
  (`step_stochastic`, `step_local`); the parity is lumpable with chain `(1 ± λ)/2`
  (`parity_chain`, `parity_lumpable`); for `λ ≠ 0` two states have the same next law exactly when
  their parities agree, so the least deterministic predictive state is one bit
  (`predictive_classes`); the next value of any one or two agents is uniform whatever the present
  (`single_uniform`, `pair_uniform`, `pair_uniform'`) and independent of the next parity
  (`pair_and_parity`). The process is Rosas et al.'s; the local implementation through a shared port
  is the reading's. For `n = 2..6` agents and every proper coalition the same holds, while the whole
  coalition fails it, with `λ = 0` as null control (exact, `engine/dynamics/parity.py`).
- **Proved in Lean core (`Obelisk.Readings.Dynamics.FrameHolonomy`): when two-port transport is
  binary.** Frame changes keeping two ports and the interval between them are `t ↦ ± t + s` in the
  logarithmic chart (`Frame`, `comp_act`); recalibrating the reference by `a` shifts a loop's
  calibration by `(1 − η) a` (`recalibrate`), so translations cannot be removed; two reflections
  compose to the translation by their difference (`two_reflections`); and a finite family of loop
  frames has a common fixed point, so recalibrates to signs alone, exactly when its translations and
  its products of two reflections are zero (`binary_iff`). The likelihood-ratio filter's success
  `e^{−n|s|}` is not built.
- **Proved in Mathlib (`ObeliskV6.Analysis.Information.LiftChain`): reconstructing a whole from a
  reduction.** For a reduction `q` and a positive law `r` on its classes lifted evenly over each
  class, `D(p ‖ lift r) = D(p ‖ lift (push p)) + D(push p ‖ r)` (`lift_chain`), and the first term is
  `H(push p) + Σ p log |q⁻¹(q x)| − H(p)` (`lift_loss`). On path laws this is
  `D(P_X ‖ R_B↑) = D(P_X ‖ P_B↑) + D(P_B ‖ R_B)`. The irreversibility bound
  `I(X_t; B_{t+1} | B_t) ≤ Σ_X − Σ_B` under its conditional-independence hypothesis is not built.
- **Exact certificate (`engine/dynamics/port_loops.py`): closed port loops apply an internal
  holonomy.** On `ℂ² ⊗ ℂ²` with `U = Z⊗I`, `V = X⊗I`, `W_z = Y⊗Z`, `W_x = Y⊗X` (pairwise
  anticommuting), the selected loop `U+ → V+ → W_z+ → U+` is `8^{−1/2} |0⟩⟨0| ⊗ e^{−iπZ/4}`: chance
  `1/8` whatever the internal state, and a quarter-turn about `Z` on it; with `W_x` it is
  `e^{−iπX/4}`; the two return maps have commutator `iY` and satisfy `R_X R_Z R_X = R_Z R_X R_Z`;
  discarding the record (all eight outcome paths) is the full dephasing instead; the constant-projector
  loop is the identity (null control). Entries in `ℚ(i)` with the `√2` factors tracked separately.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.TriangleDiamond`): the classical memory threshold
  `2/3` (BM-001).** Three states in the square whose mixtures give the four diamond points
  `(±λ, 0), (0, ±λ)` force `λ ≤ 2/3` (`triangle_bound`), and for `0 ≤ λ` three states suffice
  exactly when `λ ≤ 2/3` (`three_states_iff`). The states are not collinear
  (`MemoryCost.diamond_nondegenerate`); every diamond point is then on the inner side of each edge
  (signed area = weight × triangle area); one vertex is extreme in two adjacent directions; a
  quarter turn and a cyclic relabelling make it the lowest-leftmost; four exact rational certificates
  write `λ (2/3 − λ)` as a nonnegative combination of products of the hypotheses (`ring` checks
  each; `engine/memory/check.py` re-expands them exactly, null control `λ (3/4 − λ)`).
- **The Hadamard lane: classical states for `n` anticommuting dualities at full contrast.** The
  `2n` preparations `±eᵢ` held as mixtures of `k` points of the cube `[−1, 1]ⁿ`.
  * Proved (on main): `Analysis.Memory.HadamardStates.states_iff_hadamard`: `n + 1` states suffice
    exactly when a Hadamard matrix of order `n + 1` exists; `no_hadamard_odd`, `even_needs_more`
    (`n + 1` never suffice for even `n ≥ 2`; `n = 2` is `TriangleDiamond` at contrast `1`).
  * Proved (on main): `Analysis.Memory.HadamardToric.holds_structure` (every `n`: the `(n+1)`-state
    model is forced, `±1` responses, rows with dot product `−1`, mixtures `(1 + s Vⱼᵢ)/(n+1)`);
    `minimal_model_is_toric` (`n = 3`: the toric code's double-braid table on `1, e, m, f`);
    `lagrangian_supports` (the `e` and `m` preparations are supported on the two Lagrangian
    subgroups of `Forms.Hyperbolic`, `f` on `{1, f}`, not Lagrangian); `anyon_fourStates`.
  * Proved (on main): `Analysis.Memory.HadamardSylvester.rows_closed` (rows of a normalised order-8
    Hadamard matrix close under entrywise product: triple sums in `{−8, 0, 8}`, Parseval) and
    `minimal_model_seven` (`n = 7`: the character table of `(ℤ/2)³`).
  * Proved (on main): `Bridges.BoundaryCharacters` (core, `decide`): `ab = (galois, nappe)` is
    the abelianization of `G = Q₈ × ⟨nappe⟩` (`ab_hom`, `ab_onto`, `ab_kernel`, `commutator`); the
    characters `G → ℤ/2` are exactly `g ↦ u · ab(g)` (`char_classification`, `chars_from_ab`);
    `twist_misses_charges` (slant of `ω` along the trivial flux is `0`). `Analysis.Memory.BoundaryShadow.
    minimal_model_is_boundary_shadow`: the eight-state model of seven dualities is the table of the
    eight characters of the boundary group on seven fluxes with distinct nonzero abelianized classes,
    and the states biject onto the characters.
  * Proved (on main): `Analysis.Memory.HadamardStatesZeroMod4` (`zero_mod_four`, `one_mod_four`,
    `no_hadamard_two_mod_four`) and `Analysis.Memory.HadamardStatesExact` (`holds_mono`,
    `not_holds_of_le`, `exact_zero_mod_four`, `exact_one_mod_four`, `exact_two_mod_four`,
    `holds_iff_of_hadamard`): given a Hadamard matrix of the stated order (`4t`, `4t`, `4t + 4`),
    `k` classical states hold `n` anticommuting dualities at full contrast exactly when `k ≥ n + 2`
    for `n ≡ 0, 1, 2 (mod 4)`, and exactly when `k ≥ n + 1` if a Hadamard matrix of order `n + 1`
    exists.
  * Proved (on main): `Analysis.Memory.HadamardStatesNine` (`holdsFull_nine_eleven`,
    `no_hadamard_ten`, `ten_states_fail`, `holdsFull_ge`, `eleven_least`): eleven classical states
    in `{−1, 0, 1}⁹` hold nine anticommuting dualities at full contrast, ten cannot (no order-10
    Hadamard matrix), and eleven is the least.
  * Proved (on main): `Analysis.Memory.HadamardRounding`, `Analysis.Memory.FourStatePolygon`,
    `Analysis.Memory.CommonFaceGram`, `Analysis.Memory.FourStateOperationalBound`: entrywise sign
    rounding of an `m`-state simplex at contrast `λ ≥ 1 − 1/m²` yields an exact Hadamard matrix;
    four-state operational word agreement closes at length two (56 entries) and reduces to an
    invariant ≤4-gon; three hidden states fail outside the disc while four suffice; and quotient
    orthonormal coordinates satisfy `Gram_q = SᵀS − zzᵀ`.
  * For five coordinates the sharp six-state contrast is `3 − 4√3/3`.
    `Analysis.Memory.HadamardSix.holdsAt` verifies the
    [attaining table](research/record-cutoffs/six_simplex.json) in Lean, and
    `Analysis.Memory.HadamardPrimalDual` (`holdsAt_iff_hullBetween`, `primal_dual_cross_dot`,
    `hadamardSix_hullBetween`, `hadamardSix_cross_dot`) proves the cross-polytope hull equivalence
    `l B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ` and the general `(n + 1)`-state identity `q_j · v_k = −c` (`j ≠ k`).
    The [unrestricted upper bound and equality classification](research/record-cutoffs/six_sharp.md)
    are a mathematical proof with a [separate exact checker](research/record-cutoffs/six_sharp.py).
    It covers arbitrary bounded response vectors and all ten preparations. At equality the table
    is unique up to relabeling states and signed coordinate permutations. Primal and dual rows
    coincide and distinct vertices have inner product `−λ`. The upper proof is outside the Lean
    inventory. Earlier arguments cover [cyclic simplexes](research/record-cutoffs/six_simplex.md),
    [specified weights](research/record-cutoffs/six_weights.md) and
    [local rigidity](research/record-cutoffs/six_local.md).
  * Numerical (`~/Developer/obelisk-target/general-theory/nlaw/`) estimates include
    `λ₅(4) ≈ 0.671532` and `λ₇(6) ≈ 0.690`. Open sub-threshold items include whether
    `λ₅(4)` is the root of its candidate degree-11 polynomial and whether at the `k = n + 1`
    optimum every pair of distinct points has equal dot product `−λ` in general.
  * Proved (on main): `Analysis.Memory.NonInvertibleCharge` joins `ConeSign.quaternion_lift` to
    `minimal_model_is_toric`. `ρ` (`rho_hom`, `rho_faithful`, `rho_minus`) is the 2-dim irrep of
    `Q₈` over `ℤ[√−1]`; `√−1 · ρ(i, j, k)` are three anticommuting traceless involutions
    (`quantum_dualities`); `ρ` read through the blades of the quaternion lift is a faithful
    representation of the reflection extension (`blades_are_units`, `cone_rep`, `cone_rep_faithful`).
    The four maps `χₐ(g) = M(a, unit of g)` (`M` the toric braiding) are all the homomorphisms
    `Q₈ → {±1}` (`one_dim_classification`), and are the characters of `G = Q₈ × ⟨nappe⟩` that
    ignore the nappe (`lin_is_boundary_char`). Fusion on characters: `ρ ⊗ ρ = χ₁ + χₑ + χₘ + χ_f`
    (`rho_rho`), `χₐ ⊗ ρ = ρ` (`lin_rho`), orthonormality and `4 · 1² + 2² = 8`
    (`orthogonality`, `dimensions`). `minimal_model_is_one_dim_irreps`, `charge_join`: the four
    states of every four-state model of three dualities at full contrast biject onto the four
    1-dim irreps, with `Vⱼₖ εₖ = χ_{ℓ j}(uₖ)`, and `χ_ρ(g)² = Σⱼ χ_{ℓ j}(g)`: the cheapest
    classical model is the set of fusion channels of the non-invertible charge with itself.
  * **Next:** state the twisted charge content under `Cited` (Kong–Tian–Zhou, Adv. Math. 360
    (2020) 106928, the centre of `2Vec^π_G`), with the exact theorem number checked, and read
    `ρ` as the non-invertible charge of that centre.
    Later: `n = 11` (order-12 Hadamard is unique but no group's character table: where the join to
    abelian sandwich data stops).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.BoundaryMemory`): the simulator model and response
  scaling.** The four preparations, three gate words `I, A, B` and two probes, the target
  `(1 + λ u_i L_g e_c)/2`, the admissible common three-state models (any row-stochastic `P, U, V`,
  readout in `[−1, 1]`, nothing centred or stationary), the 24-probability error and the distance
  `dist a b λ` as their infimum. `dist a b λ ≤ 2λ · dist a b (1/2)` (`dist_scale`), so the
  `(1 − 2λ) ε` term of BM-010's design gap is response scaling (`gap_from_half`), and the gap forces
  `λ = 1/2` at equality (`optimum_needs_half`).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.CommonMemory`): the sharp three-state boundary
  `a⁻² + b⁻² ≥ 4` for the two gates `a S₀`, `b S₁`.** A common three-state model carrying both gates
  exists only when `a⁻² + b⁻² ≥ 4` (`common_memory_bound`), from the matrix inequality: nonnegative
  row-stochastic `3 × 3` `U, V` with `tr U = tr V = tr UV = 1` have
  `1/𝒜 + 1/ℬ ≥ 4`, `𝒜 = (tr U² − 1)/2`, `ℬ = (tr V² − 1)/2`, with no common stationary law
  (`stochastic_bound`). Route: transposition coordinates place each quotient in one regular triangle,
  `RᵀR = I + ττᵀ` contracts it to a centred triangle in the unit disk holding `(a, 0)` and `(0, b)`,
  and its edge normals cannot lie in the narrow cone `a⁻² + b⁻² < 4` allows (`quotient_bound`,
  `edge`, `no_three`). Sharp along the whole arc: the transposition mixtures of
  `boundary_attained` give `1/𝒜 + 1/ℬ = 4` for `1/3 ≤ t ≤ 1`. **Sufficiency at the model level
  (`ObeliskV6.Analysis.Memory.CommonMemorySuff`):** a balanced triangle carries every linear gate by
  its barycentric table `(1 + 2 vᵢᵀ M vⱼ)/3`; at a boundary point the triangle with `2θ₀` pointing at
  `(−u, −v)` makes both tables nonnegative, and it dominates every `(a, b)` with `a⁻² + b⁻² ≥ 4`.
  So for `0 < a, b ≤ 1` and `0 ≤ λ ≤ 1/2` a common three-state model holding the diamond exists
  exactly when `a⁻² + b⁻² ≥ 4` (`common_memory_iff`). **Four states always suffice**
  (`ObeliskV6.Analysis.Memory.CommonMemoryFour`): the axis diamond `(±1, 0), (0, ±1)` carries both
  gates at every `0 ≤ a, b ≤ 1` by endpoint mixtures `(1 ± a)/2`, `(1 ± b)/2`, and holds the
  preparation diamond up to contrast `1`. For `0 < l ≤ 1/2` the least number of states is therefore
  `3` on the boundary locus and `4` off it (`least_common_memory`, `minimum_off_cone`); at `a = b = 1` this is
  the undamped pair. One and two states cannot hold the diamond at `l ≠ 0`. Not yet in Lean:
  FR 28's relaxed witness with the cross term (`Δ² > 16 𝒜 ℬ 𝒞²`, robust to `ε = λ/375`).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.DesignGap`): BM-010's design gap from two named
  certificates.** Monotonicity of `dist` in each gate strength (BM-006's gate contraction: mix the
  gate with a reset to the averaged preparation; `dist_mono_a`, `dist_mono_b`) is proved for
  uncentred, nonstationary competitors. With response scaling it gives inequality (1),
  `ε* − dist a b λ ≥ (1 − 2λ) ε* + (λ/25000) max{(L − a*)², (U − a*)²}`, for every design in the
  domain (`design_gap`), from two named hypotheses: `CentralEnvelope` (the 60 Krawczyk slabs and
  `r'' < −431/500`) and `ExteriorBank` (BM-006's construction bound `Bext`); the exterior
  comparison is `norm_num`. With the peak value `dist(a*, b*, 1/2) = ε*` as a third hypothesis,
  `DesignOptimum` follows (`designOptimum_of_certificates`).
- **Computer-assisted, not in Lean: BM-009 and BM-010.** `BoundaryMemory.DesignOptimum` states
  BM-010's theorem: the unique maximising design is `(a*, b*, 1/2)` on `a b = 1/√3`
  (`a* ≈ 0.7603086`, `b* ≈ 0.7593631`) with distance `ε* ≈ 0.004858763`, and
  `ε* − dist a b λ ≥ (1 − 2λ) ε* + (λ/25000) max{(L − a*)², (U − a*)²}`; at that design exactly two
  best simulators up to symmetry. BM-009 is the balanced design `a = b = 3^{−1/4}` with
  `ε ≈ 0.0048587366` (now known not optimal). Their proofs rest on the pinned BM-006 to BM-008
  results, interval Krawczyk root certificates (60 slabs, 59 joins), and 230 / 228 rational
  linear-programming certificates; they replay exactly in `engine/memory/check.py` but are not
  kernel-checked. What would bring them into Lean: the root isolation of `F = G = H = 0` as interval
  arithmetic over `ℚ`; the 228 dual certificates as rational data checked against an explicit
  linear relaxation of the model (the relaxation itself must first be proved to contain every
  model in the coarse boxes); the gate-confinement and image-confinement implications; BM-006's
  monotonicity (gate contraction toward the averaged preparation). Open from BM-010: an explicit
  global stability constant.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.ReflectionMemory`): two reflections that are cheap
  alone cost the order of their product together (branch-gaps item 77).** If one stochastic table
  carries a rotation by `θ` with `cos (kθ) ≠ 1` for `0 < k < m`, and some state has a nonzero mean, the
  model has at least `m` states (`states_ge`): a state of largest norm can only go to states of that
  norm (strict convexity of the squared norm), so its orbit consists of states. The reflections
  across the `X` axis and across the axis at `π/m` compose to the rotation by `2π/m`, so one model
  carrying both has at least `m` states (`two_reflections`). Either reflection alone is a
  permutation of an inscribed triangle (`one_reflection_three`), and the regular `m`-gon carries both
  by `j ↦ −j`, `j ↦ 1 − j` (`polygon_carries`, `two_reflections_exact`). Not built: the damped
  `3 + 3 → 4` example and the robust 16-entry certificate; the continuous-time law is `SpiralMemory`.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.PairNeedsFour`): every word passes alone, yet the
  pair needs four states (branch-gaps item 78).** Every word in `A = a·diag(1, −1)` and
  `B = b·[[0, 1], [1, 0]]` is `aⁱ bʲ` times one of the eight symmetries of the square (`word_type`),
  and `AB` is the quarter-turn of strength `ab` (`AB_turn`), which alone has a three-state model
  exactly when `3 (ab)² ≤ 1` (`Dynamics.MemoryCost.three_states_iff`, for rational strength). By the
  sharp boundary `CommonMemorySuff.common_memory_iff`, no common three-state model exists wherever
  `a⁻² + b⁻² < 4` (`pair_needs_four`), in particular everywhere on `ab = 1/√3` with `a, b < 1`
  (`boundary_needs_four`), at `a = b = 3/4` (`three_quarters_needs_four`), and on all of
  `3/4 ≤ a, b ≤ 1` (`region_needs_four`), which contains BM-003's whole separation region; BM-003's
  1,246-box exact rational interior certificate is therefore not needed in the kernel. Not built: the three-state models of the other word types (identity,
  half-turn, reflection) in `ℝ`, and the rank/nonnegative-rank 3 statement for the history-to-future
  matrix.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.ExteriorCover`): the exterior bank is a finite
  corner check.** A fixed model's prediction does not move and each target is affine in `a` or in
  `b`, so error at most `B` at three corners of a rectangle gives it on the whole rectangle
  (`err_rect`); such a model bounds the distance on the product boundary over
  `[max(a_L, c/b_U), min(a_U, c/b_L)]` (`dist_on_boundary`), and `DesignGap.ExteriorBank` follows from
  any finite list of such models covering the exterior range (`exteriorBank_of_bank`).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.ExteriorBankProof`): BM-010's exterior bank, checked
  in the kernel.** `DesignGap.ExteriorBank` holds with no hypothesis (`exteriorBank`): BM-006's 575
  exact rational models in two cover chains (`ExteriorBank1a`–`1c`, `2a`–`2d`, data as BM-006
  records them) and its endpoint patch model are each checked admissible and within `B` at three
  corners of their rectangles, and their boundary intervals checked to chain over
  `[c_hi, 377/500]` and `[383/500, 1]`, by `decide +kernel` on a Boolean check in exact rational
  arithmetic (`ExteriorCheck.checkEntry`, with soundness `checkEntry_sound`), at most twenty models
  per evaluation. `DesignOptimum` now follows from the peak value and the central envelope alone
  (`designOptimum_of_peak_and_central`). Still computer-assisted: the central envelope (BM-010's 60
  interval slabs at 85-digit precision, on BM-007's reconstruction) and the peak value (BM-009's 228
  LP certificates).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.ReversibleArchitecture`): BM-011's forced reversible
  architecture, from its gate classification.** BM-011 (computer-assisted on BM-010) classifies
  every minimiser on `b = c/a`, `377/500 ≤ a ≤ 383/500`, `λ = 1/2`: after a common relabelling of
  the states its gates are `T(z_U)`, `T(z_V)` of one form with a strictly positive law
  `(p, q, ρ)` and `z_U ≠ z_V`. That classification is the named certificate `GateClassification`.
  Proved from it: every `T(z)` satisfies detailed balance for `(p, q, ρ)`
  (`tgate_detailed_balance`) and keeps it stationary (`tgate_stationary`), two different ones do not
  commute (`tgate_noncommute`, commutator entry `(ρ/p)(z − w)`), so the two gates of every
  minimiser share a strictly positive stationary law, are reversible with respect to it, and do not
  commute (`minimisers_reversible`), although competitors were arbitrary stochastic gates.
  Computer-assisted and not stated here: BM-011's minimax curve `d(a, c/a, 1/2) = r(a)/4` and its
  uniform linear stability.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.SpectralInheritance`): an exactly reproduced
  response exponent is an eigenvalue (BM-002 section 5.1, discrete time).** If a model repeating one
  transition matrix `T` reads `p Tⁿ w = λ zⁿ` for every `n` with `λ ≠ 0`, then `χ_T(z) = 0`
  (`charpoly_root`, by Cayley–Hamilton) and `T v = z v` for some `v ≠ 0` (`eigen`, `eigen_real`); no
  stochasticity, irreducibility or diagonalisability is used.
- **Next, the memory line (Dynamics lane, recorded at wrap-up on 11 December).**
  - The continuous-time spectral inheritance: the exponent `μ` of `p e^{tQ} w = λ e^{μt}` is an
    eigenvalue of the generator `Q` (characteristic differential operator, or sampling plus spectral
    mapping), so that `SpiralMemory`'s count rests only on the cited sector inequality.
  - Item 78 against BM-003: three-state models in `ℝ` for each single word type (identity, half-turn,
    reflection, quarter-turn of strength `ab ≤ 1/√3`), and the rank and nonnegative rank `3` of the
    full predictive matrix.
  - Item 80: BM-005's general-`s` family (`λ ≤ 1/(2√D_s)`), the failure point above `s_c`
    (`s = (14 + √82849)/400`), and the linear stability rate.
  - Item 77: the damped `3 + 3 → 4` example and the robust 16-entry certificate.
  - Item 72: the `U(r)` frame gauge on a wiring graph, the equivalence of `ν` with the leakage `ℓ`,
    and the PSD-completion criterion.
  - BM-011: its minimax curve `d(a, c/a, 1/2) = r(a)/4` as a theorem from named certificates.
  - At the back: discharging DesignGap's central envelope (BM-010's 60 slabs) and peak value
    (BM-009's 228 LP certificates) in the kernel.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.SpiralMemory`), from a cited sector inequality: the
  classical cost of a continuous spiral (BM-002 formula (2), branch-gaps item 77 in continuous
  time).** For `v(t) = v(0) e^{−γt} R(ωt)`, `γ > 0`, `ω ≠ 0`: the regular `k`-gon with the cycle
  generator `q₊ (C − I) + q₋ (C⁻¹ − I)` carries the spiral (`polygon_carries`); its rates are
  nonnegative exactly when `|ω|/γ ≤ cot (π/k)` (`rates_nonneg_iff`, `polygon_generator`); that
  condition is `k ≥ π / arctan (γ/|ω|)` (`cot_iff`), so the least admissible `k ≥ 3` is
  `max {3, ⌈π / arctan (γ/|ω|)⌉}` (`least_count`); and a `k`-state generator with eigenvalue
  `−γ + iω` has `k ≥ π / arctan (γ/|ω|)` (`states_ge_of_sector`). Cited, not proved:
  `SpiralCited.GeneratorSector` (Davies, arXiv:1001.1693v1, Theorem 9, after Dmitriev–Dynkin). Not
  built: BM-002's spectral inheritance (an exactly reproduced response exponent is an eigenvalue of
  the model's generator).
- **Proved in Mathlib (`ObeliskV6.Analysis.Information.LoopTrace`): loop traces see the spread of the
  anticommutator, not its sign (branch-gaps item 72, the trace certificate).** For Hermitian involutions
  `A, B` with triangle returns `L = (1 − iA)/√2`, `F = L_A L_B` and `C = (AB + BA)/2`: the Hermitian
  part of `F` is `(1 − C)/2` (`re_F`); `tr (F² + (F²)ᴴ) = tr (C² − 2C − 1)` (`trace_F_sq`);
  `ν = (1 + Re τ(F²))/2 − (Re τ F)² = ¼ (τ(C²) − τ(C)²)` (`nu_eq_var`); `ν = 0` exactly when `C` is a
  multiple of the identity (`nu_zero_iff`); and `B ↦ −B` flips `C` while leaving `(AB)²` unchanged
  (`commutator_blind`). Not built: the `U(r)` frame gauge on a wiring graph, the equivalence with the
  leakage `ℓ`, and the PSD-completion criterion.
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.PrepReadoutDuality`, `GramHalf`): two pieces of
  branch-gaps item 80.** The preparation/readout duality: for a model with positive stationary law
  `π`, centred preparations `W`, centred responses `Q` in `[−1, 1]` and stationary row-stochastic
  gates, `W* = QᵀΠ/λ`, `Q* = λΠ⁻¹Wᵀ`, `T* = Π⁻¹TᵀΠ` is again admissible on the same states
  (`dualT_stochastic`, `dualW_admissible`, `dualQ_admissible`), its table on a word is the transpose of
  the original's on the reversed word (`dual_word`), and applying it twice gives the model back
  (`dualT_dualT`, `dualW_dualQ`, `dualQ_dualW`); any number of states, any word. The general Gram
  inequality: for coefficient vectors of two gates in the fixed quotient triangle and any twists,
  no `g > 1/2` has `G ⪰ g I` (`gram_half`), because along the vertex direction where the summed
  barycentric weights are smallest the Rayleigh quotient is at most `1/2` (`vertex_direction`).
- **Proved in Mathlib (`ObeliskV6.Analysis.Memory.OptimalWitness`): BM-005's lower bound, the distance
  of the witness table from every three-state model (branch-gaps item 80).** For `0 < s ≤ 1` and
  `λ > 0`, every admissible common three-state model (no stationarity, symmetry or ideal relation
  assumed) misses some entry of the table of `I, sS₀, sS₁` by at least `λ r_s / 2`,
  `r_s = (4s + 1 − √(4s² + 8s + 7))/6` (`lower_bound`, `dist_ge`); at `s = 3/4` that is
  `λ (8 − √61)/24`, `(8 − √61)/48` at `λ = 1/2` (`witness_lower`). The route: the contrasts factor
  through the gate's matrix on zero-sum rows (`contrast_factor`), the Gram form in trace form is the
  quotient Gram matrix (`gq_expand`, `q2_comb`) and is capped at `1/2` (`gram_stochastic`), the
  determinant bound (`det_bound`) makes it at least `(s − 2r)²/((1 + r)² + r²)`, and
  `2(s − 2r)² ≤ (1 + r)² + r²` forces `r ≥ r_s` (`rs_le`). BM-004's robust corollary follows with
  the sharp constant: at `a = b = 3/4` no three-state model matches all 24 probabilities within
  `λ/375` (`robust_three_quarters`). The matching construction is
  `OptimalConstruction`: BM-005's equal-error model, every entry in `ℚ(√3, r_s)` written as
  `a + b√3 + c r + d√3 r`, misses all 24 probabilities by exactly `r/4` (24 identities reduced by
  `σ² = 3`, `48 r² − 64 r + 1 = 0`) and is admissible (bilinear corner bounds), so
  `dist (3/4) (3/4) λ = λ (8 − √61)/24` for `0 < λ ≤ 1/2` (`dist_eq`). Still open from item 80: the
  general-`s` family, the failure point above `s_c`, and the linear stability rate.
- **Proved in Mathlib (`ObeliskV6.Analysis.Information.LumpEntropy`): the entropy test for strong
  lumpability.** For a chain with step `K` (rows nonnegative, summing to one), a reduction `q`, and
  any one law of the present state with full support: `H(Z_{t+1} | Z_t) = H(Z_{t+1} | X_t)` exactly
  when the chain is strongly lumpable for `q` (`entropy_test`); no aperiodicity or stationarity.
  The gap is the conditional mutual information `I(Z_{t+1} ; X_t | Z_t)`
  (`Conditional.condEnt_coarse_sub`), and it vanishes exactly when the next block reads the present
  state only through its block, by Gibbs's equality case for nonnegative laws
  (`relEnt_eq_zero_nonneg`).
- **Next.** The coarsest closed partition (refine the target partition until it is lumpable). The two
  exits where the fold is memoryless (weight `r²`, angular order `½`) as a residual identity in
  `Analysis`. The continuous-time divider of
  `e^{tL}` (not rational): an interval-certified bound.

## Checked forgetting: what a component must remember for a boundary contract, and what ports cost together

Lane: the Obelisk language note (`~/Developer/obelisk-target/language/lang.pdf`; write-up
`EXPLORATION.md` and exact checks `checks.py` beside it). The checker and the
`authorization-workflow.json` fixture the note names are not on this machine; the fixture is rebuilt
in `checks.py` §1 and in `MemoryKinds`.

- **Proved** (`Obelisk.Readings.Dynamics.Interface`, core): a component is a Moore machine whose
  actions may be refused, seen through `view` (output and permissions). `Equiv` is the coarsest
  relation constant on the view and closed under actions (`equiv_coarsest`), with quotient
  `quotient` (`quotient_represents`). `compose_valid`: a faithful replacement is valid in every
  environment that uses only the boundary contract; `network_valid`: replacing every component of a network
  with Moore reads (a delay on every cycle) keeps every view; `instant_loop_unsound`: without the
  delay it fails. `bits_mul`, `bits_prod`: bits add. `extension_iff`: the exact break criterion for
  an extended boundary contract; `shortest_replay`, `stable`: a least separating word, and refinement stops
  at the first level that splits nothing. All classical (Myhill–Nerode, bisimulation congruence,
  compositional minimisation, circular assume–guarantee).
- **Proved** (`ObeliskV6.Bridges.SharedPortMemory`, core): two involutive port transports `A`, `B`
  with the component's state a port vector. `port_alone` (one bit each), `share_both_flat`
  (commuting: the loop squares to 1), `share_one_square`, `share_one_iter`, `off_port_moved`,
  `share_one_unbounded` (sharing exactly one port: `(AB)^{2n}v = v + n s [A,B]v`, pairwise distinct
  from every start off the shared port), `on_port_still` (a start on it is fixed), `orbit_closed`
  (a loop of order `m` costs at most `2m`), `quarter_turn`, `star_memoryless`, `triangle_four`,
  `triangle_lines` (a star of cells costs nothing, a triangle four vectors and two lines).
- **Proved** (`ObeliskV6.Analysis.Memory.PortHolonomy`): the per-port accounting, the new part.
  With `N` the normal closure of the loops `a b a⁻¹ b⁻¹`: `commute_mod`, `hol_cover`,
  `card_le_holonomy` (`|G| ≤ |A| |B| |N|`), `hol_le_commutator`, `card_le_flat` (commuting ports:
  `|G| ≤ |A| |B|`), `orbit_le`; `heisenberg_sharp`: `H₃` mod 3 attains it (3, 3, 27, `|N| = 3`).
- **Proved** (`ObeliskV6.Bridges.Information.PortCost`, core): the cost read by the memory
  invariant `𝓘`. `shares_one_iff_g` (exactly one shared port iff `[A,B] ≠ 0` and `g = ±1`),
  `shares_one_iff_inv` (with `g ≠ 1`: iff `𝓘 = 0`), `g_ne_one_of_inv`, `cost_three`, `cost_four`,
  `cost_six` (`𝓘 = 1, 2, 3`: at most 6, 8, 12 states), `port_cost` (the ledger in one statement).
- **Proved** (`ObeliskV6.Analysis.Memory.PortCostWindow`): both backends by one invariant for
  `a·S₀`, `a·S_{π/m}`. `refl_refl`, `loop_pow`, `loop_order`, `deterministic_cost` (undamped: at most
  `2m` states, `𝓘 = 4cos²(π/m)`, `inv_undamped`), `index_wins`, `bisector_wins` (the index placement
  of the regular `k`-gon is better for `k ≤ m ≤ 2k`, the bisector one for `m ≥ 2k`), `window_rule`
  (damped: `k` states whenever `𝓘 ≤ 4cos²(π/k)`, any `m ≥ k`), `better_rule`,
  `port_cost_two_backends`.
- **Proved** (`ObeliskV6.Analysis.Memory.MemoryKinds`): for a deterministic contract with `n`
  classes, `bits_needed`, `classical_ge` (a classical stochastic memory needs `n` states) and
  `quantum_ge` (`n` nonzero Hermitian matrices with pairwise products `0` need dimension `n`); the
  approval workflow: `approval_index` (6), `approval_bits` (3), `boolean_fails` (replay `select v2`),
  `hankel_relation`, `hankel_rank_five` (signed linear dimension 5).
- **Open, next step.** Necessity of the `k`-gon rule above `k = 3`: show that a common `k`-state
  model of `a·S₀`, `a·S_{π/m}` forces `a·cos(max(π/m, π/k − π/m)) ≤ cos(π/k)` (numerical optima
  match it at `m = 4, 5, 6, 8, 10, 12`; `k = 3` at `m = 4` is BM-004 / `MemoryIndex`). Then the
  per-port cost of two damped ports is exact in both backends. After it: the network version
  (a bound on per-edge certificates by the holonomy of each independent cycle, cycle rank
  `E − V + 1`, a tree costing nothing), and porting the `.obl` draft's hydrated migration (old
  checkpoint plus an external store) into `Interface`; that draft's own Lean
  (`Obelisk/Compiler/CheckedForgetting.lean` in "Obelisk Master Synthesis …" in `~/Downloads`)
  does not compile (32 errors under Lean 4.36).
- **Proof gaps.** `quantum_ge` takes orthogonal supports (`ρᵢρⱼ = 0`) as its hypothesis; the step
  from perfect distinguishability to orthogonality is not formalised. The tree case of
  `network_valid` (instantaneous reads on a tree) is not stated separately.

## Cited, with no Lean statement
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
- Lattice points of a rational circular cone (`research/cone-lattice-deficit/`): the count loses
  `κ(a)·T^{3/2}` against the volume terms, with `κ` in closed form (`κ ≈ 2.1764` at slope 1). A
  proof sketch and exact counts to `T = 20,000`; re-checked at five slopes on 7 December. Not in
  Lean. Related results exist (lattice points in 3D bodies with lines of zero curvature: Krätzel,
  Nowak, Popov); whether this formula is among them is not checked. It needs two structures the
  invariants do not have: a round cross-section (`x² + y²`) and a lattice. A lattice fixes the
  ratio of radial and vertical units, which `Obelisk/ScaleGauge.lean` proves is a choice of unit;
  so the slope that the deficit singles out is a fact about that choice, not about the boundary.

## Structure
- Two more sums beside `Sums.S`: `Tables.S` (over `Int`; `Tables.S_eq_Sums` states they are
  equal) and `Fusion.Convolution.S` (weaker assumptions). `Cocycles.Hexagon.hex2` repeats
  `Cocycles.BraidedZ2.hexOK` in another encoding.
- The blueprint chapters follow the layers of `ObeliskV6/`. `Obelisk/` has no blueprint chapter.
- Guard generation is now in-repo via `scripts/guardgen.py` (which appends `#print`,
  `#print axioms`, and `#check` guards non-destructively without touching existing entries).
- The same fact under two names: `Readings.Block` and `Readings.MatrixChart` both give
  `2 · det = permAt − 2`; `Readings.Block.tie_iff_det_zero` and `Analysis.Bethe.ratio_eq_two_iff`
  both state the 2×2 tie.

## Not yet carried into this repository

Results, candidates and questions from obelisk-v1 to v5, the v5 research notes and the open pull
requests. Nothing here is proved in this repository unless a module is named. Tags: *cited*
(established mathematics), *candidate* (a formal candidate join), *reading*.

### Symmetry and fusion
- The Pontryagin-square / discrete-theta data of the gapped boundary conditions (Lagrangian subgroups of `A ⊕ Â`).
  Only the counts are here (`Forms.Hyperbolic`, `Forms.Bilinear`).
- The signed swap `(a, α) ↦ (α, −a)` and the plain swap are in `Readings.Block` for one copy of
  `ℤ/n`. For a general finite abelian `A`: not done.
- Chirality: `Cocycles.Z3.mirror_not_relabelling` covers `n = 3`, and `Cocycles.Cyclic` now
  proves the general-`n` relabelling law `relabel_h_cohomologous_sq` (`a ↦ ka` scales `h` by `k²`),
  exact order `h_order_exact`, and `chiral_iff_no_sqrt_neg_one`. That every 3-cocycle with
  values in ℚ modulo ℤ is a multiple of `h` up to a coboundary is now
  `Cocycles.Hexagon.cocycle_is_multiple_of_h`.
- Open constrained chain end-response (formerly PR #3, now closed and ported into
  `Obelisk/Readings/Pairing/Chain.lean` `EndResponse`): proves `even_orders_vanish` for all `L`
  and closed-form responses at orders `2L + 1`, `2L + 3`, `2L + 5` (with `L ≤ 7` checks). Its
  allowed band comes from a ratio rule (`ρ = 2`).
- Spin boundaries as self-dual codes in `(ℤ/4)^{2d}` (formerly PR #2, now closed and landed in
  `research/code-boundaries/` with Orbit 475's all-weight Witten index `Z₁₁ = 288` proved in
  `ObeliskV6/Forms/SpinOrbit475.lean`); two supersymmetric
  boundaries compared; *candidate*: the junction of two boundaries `C, D` has squared size
  `4^d / |C ∩ D|`, which is 2 for the pair studied, the squared size of `N` in Lemma 3. Its source
  paper (arXiv:2612.06187) was not read in full here.
- A fermion target with a checkable count (arXiv:2011.11165: one boson-only order and two
  fermion-only orders), cited only on the PR #3 branch.
- Which braided structures on ℤ/2 are symmetric, and the one fermion: now in Lean
  (`Cocycles.SymmetricZ2`, from a 6 December report on arXiv:2411.05907 Theorem B). Theorem B
  itself stays cited.
- **Proved** (`Bridges.MirrorFusion`): on the half-turn quotient the mirror is the dimension-2
  line of `Rep(D₄)`. With `L f = f ∘ s1 + f ∘ (s1 sy)` on half-turn-even functions,
  `L² = 2(1 + T_{sx})` (`mirror_square`), and `1, T_{sx}, T_{sy}, T_c, L` represent the whole
  fusion ring `Fusion.tyKlein` (Tambara–Yamagami over `ℤ/2 × ℤ/2`, `m ⊗ m = 1 + a + b + ab`;
  `rep_D4`). At a point off the axis exactly one branch lies below `A` (`one_branch_below_A`): the
  body stopping at `A` is what makes the mirror single-valued on it. Source: v3 seat-07 report T4
  (5 Dec). **Next:** the same operator on the grid `Cone3D(n)` continued above `A`, and its
  commutator with the grid's generator against the sealed-cylinder rival (the seat-07 report's
  step 2); the twisted sector (`b = T_{sy}` acting as `−1`), where the other irreducible
  representations of the ring live.
- **Toward the fusion 2-category** (`Cited.FusionTwo`, `Bridges.TwoCategory`). A pointed datum is
  the case `A = Vect`, `H = 1` of Theorem A of arXiv:2411.05907 (quoted verbatim in the module): a
  finite group `G` and a class `π ∈ H⁴(BG, ℂ×)`, which by Example 1.6 gives `2Vect^π_G`. The datum
  `(ℤ/2 × ℤ/2, π)` of `Cocycles.Z2xZ2` has nonzero class (`klein_nontrivial`). Under Corollary E
  (components ↔ double cosets `H\G/H`), the inclusion `⟨sy⟩ ↪ D₄` of `MeridianSymmetry` gives three
  connected components (`meridian_components`); the mirror's line lives in the `wall` component.
  **What the first model needs:** (1) the 2-category itself: objects `G`-graded, 1-morphisms
  graded vector spaces, the associator 2-cell from `π` and the pentagonator checked as the
  4-cocycle condition, all as finite data `decide` can close; (2) a choice of `G` read off the
  boundary (the Klein group, the normalizer of the half-turn, is the candidate) and of `π`;
  (3) the inclusion `H ↪ G` with `H = ⟨sy⟩` and the homotopy between the anomaly of `ρ` and
  `π|_H` (Theorem A's last datum), which fixes which `π` are allowed; (4) the fusion rules of
  Corollary E's components, to compare with `Bridges.MirrorFusion.rep_D4`.
- **Proved** (`Bridges.TwoCategoryDatum`): a full Theorem A datum read off the meridian:
  `A = Vect`, `H = ⟨sy⟩ ↪ G = Klein` (the normalizer, identified with the `ℤ/2 × ℤ/2` of
  `Cocycles.Z2xZ2` by `toSym`), `ρ` trivial, `π` the nonzero class, and `π|_H = 0` on the nose
  (`pi_vanishes_on_H`) as the homotopy. Under Corollary E it has two components
  (`klein_components`); `⟨sy⟩ ↪ D₄` has three, and the extra one is the mirror's `wall`.
- **Proved** (`Fusion.Dimensions`): exact quantum-dimension characters in `ℤ[√2]`, `ℤ[φ]`, `ℤ[√n]`:
  Ising `(1, 1, √2)`, Fibonacci `(1, φ)` with `φ² = 1 + φ`, `Rep(S₃)` `(1, 1, 2)`, `Rep(D₄)`
  `(1, 1, 1, 1, 2)`, `TY(ℤ/n)` `(1, …, 1, √n)`; global dimensions `4, 2 + φ, 6, 8, 2n`. The
  unbiased pairings of `TY(ℤ/n)` have squared overlap `1/d_m² = 1/n` (`ty_unbiased`): the angle
  `cos² = 1/n` of a rank-one form equals `1/d_m²` of `TY(ℤ/n)`, both being `1/n`: a match of
  numbers, with no map between them (`angle_matches_ty_number`). **Next:** the recoupling matrix
  of `TY(ℤ/n)` as a character table over `ℤ[ζ_n]` and its unitarity, which is the cited step.
- **Computed exactly** (`engine/sandwich/code_boundaries.py`, in the full gate): the two-block
  code boundaries of `(ℤ/4)^4`: 67 self-dual codes (45 odd, 22 even); the annulus counts
  `|C ∩ D|` over the 2025 ordered odd pairs are 1, 2, 4, 8, 16 with multiplicities 432, 720, 612,
  216, 45; the residual fusion `A(C) = K^⊥/K` (`K` the bosonic part of `C`) is the same for all
  45: `ℤ/2 × ℤ/2` with `q = 0, 0, 0, 1/2`, the anyons `1, e, m, f` of the ℤ/2 toric code. In Lean
  (`Forms.CodePair`): GTVW and an Enriques code are both self-dual spin boundaries, they meet in
  8 words spanned by `1313, 0022`, and their junction labels `0011`, `0202` anticommute.
  The Ramond overlap (supertrace) is `±|C ∩ D|` on all 2025 pairs, negative on 432, with sign
  `(−1)^(rank C + rank D + log₂|C ∩ D|)` (engine certificate), and in Lean (`Forms.RamondSign`)
  it separates two boundaries the count ties: from the Enriques code, GTVW gives `+8` and another
  spin boundary `−8`. Four blocks (`engine/sandwich/four_block.py`, in the full gate, pure
  Python, seconds): the residues number 1, 135, 1575, 2025, 270 by rank, the lifts of one residue
  per rank are counted directly (1, 2, 8, 64, 1024; even 1, 1, 2, 8, 64), giving 382,185 odd and
  36,766 even codes, and the 935 catalogue orbits add up to the odd counts rank by rank.
  The orbit count 935 itself, by a second method (`engine/sandwich/four_block_orbits.py`,
  Burnside over `G₄`, order 6144, 105 conjugacy classes): 935 orbits, 8, 91, 378, 458 by rank, as
  the catalogue's union-find; it takes about 30 minutes, so the gate compares the stored output
  with the catalogue. **Next:** a faster replay (the classes split by residue rank); the junction
  size `4^d / |C ∩ D|` as a fusion-ring statement.
- **Proved** (`Bridges.PlanarCode`): on the distance-3 planar code, the swap `Φ` (`exch` on edge
  coordinates) carries every `X` check onto a `Z` check and conversely, and `Z̄` onto `X̄`; with
  transversal Hadamard it is a code symmetry acting as logical Hadamard, the `e ↔ m` exchange of
  the ℤ/2 toric code; alone it is not (`phi_alone_not_symmetry`). **Next:** every `L`, not by
  `decide`.
- **The ladder above `n = 2`** (`Cocycles.Ladder`, `Bridges.Ladder`). Degree by degree, the class
  of a pointed fusion `k`-category lives in `H^{k+2}`: the sign `XZ = −ZX` is a nonzero class in
  degree 2 (`Bridges.SignedWords.omega_not_coboundary_Q`), `Cocycles.Cyclic`/`Z3` give degree 3, `Cocycles.Z2xZ2.pi`
  degree 4 (the datum of `Bridges.TwoCategoryDatum`), and `π₅ = a₁⋯a₅/2` on `ℤ/2` is a nonzero
  class in degree 5 (`pi5_not_coboundary_Q`), the pointed datum of a fusion 3-category. The
  junction labels of `Forms.CodePair` anticommute exactly as `X, Z` (`junction_is_pauli`). With
  `cos² = 1/n` for rank one in every dimension (`Bridges.SignedWords.rank_one_angle`), Ising's `N`
  realises rung 2, `TY(ℤ/3)` rung 3, `Rep(D₄)` and `TY(ℤ/4)` rung 4, `TY(ℤ/5)` rung 5, and
  Fibonacci and `Rep(S₃)` none (`rung_rings`). Three exterior elements: Jacobi is an identity
  (`jacobi`); the Cartan 3-cocycle `tr(A[B,C])` (`4 det`, `triple_is_det`) vanishes for three
  elements with a common port (`star_triple_zero`) and is `−8` for a triangle of shared ports
  (`triangle`). **Next:** a fusion 3-category datum `(ℤ/2, π₅)` read off the boundary (which `ℤ/2`,
  and its inclusion); the `n = 3` rung's anticommuting generators (three pairwise-anticommuting
  involutions need `4 × 4`; their signed words form an extraspecial group whose multiplier
  extends `sign2`); the Cartan form on `sl₃` for three exterior elements of the `n = 3` model.
- **Degree 5 from the derivation's own classes** (`Bridges.LadderFive`). From `ω` and `σ` by cup
  products and `Sq¹` the degree-5 candidates are `c₁ = ω ⌣ Sq¹ω` and `c₂ = σ ⌣ Sq¹ω`, both
  5-cocycles mod 2. `c₂/2 = δ((σ ⌣ ω)/4)` mod integers (`c2_trivial`); `c₁/2` is not a
  coboundary over `ℚ/ℤ` (`c1_not_coboundary_Q`, by a 44-term mod-2 6-cycle). Both vanish on all
  three `ℤ/2` subgroups (`c1_restrictions_vanish`): every cyclic subgroup is a boundary for `c₁/2`,
  and neither restricts to `π₅`, which needs a degree-1 class. The Cartan triple on the signed
  words is `4 ×` the triple product of `ω`'s commutator sign (`cartan_support`) and defines no
  class in `H³` (`cartan_not_cocycle`). **Next:** whether `c₁/2` (or `π₅` with a chosen
  character) is the class the boundary carries; the four-block codes.
- **Which `n` has a degree-5 class seen only by all its generators** (`Bridges.LadderN`,
  `Bridges.LadderThree`, `research/essential-classes/`). For every `n` the sign of `n`
  anticommuting generators is a 2-cocycle on `(ℤ/2)ⁿ` and `c₁/2 = (ω ⌣ Sq¹ω)/2` is nonzero
  (`LadderN.c1_not_coboundary`). At `n = 3` it is seen by exactly the four Klein subgroups whose
  generators anticommute and is zero on the three through `γ₁γ₂γ₃` (`LadderThree.sees_12` …
  `blind_34`, kernel-checked). The exact count (`research/essential-classes/essential.py`): a class
  over `ℚ/ℤ` vanishing on every proper subgroup first occurs in degree `2ⁿ − 2`, once (degree 2 at
  `n = 2`, 6 at `n = 3`, 14 at `n = 4`); in degree 5 only `n = 2` has one, `LadderFive`'s `c₁/2`.
  So the sandwich side, in the degree of 3+1D anomalies, selects the pair, while the tomography
  count of T1 (`LocalTomography`) selects `n = 3`. The degree-6 class at `n = 3` is written out
  (`Bridges.LadderSix`): `ỹ/2` with `y = det[x; x²; x³] = Σ_σ x_{σ1} x_{σ2}² x_{σ3}³` mod 2, a
  cocycle (`cocycle`), not a coboundary over `ℚ/ℤ` (`not_coboundary`, a 351-tuple mod-2 7-cycle,
  the shuffle product of `[γ₁]`, `[γ₂|γ₂]`, `[γ₃|γ₃|γ₃|γ₃]` closed up), and zero on every proper
  subgroup (`vanishes_on_proper`). On six of the seven Klein subgroups `ỹ` is zero as a cochain;
  on the even words `ker(x₁ + x₂ + x₃)` it is `δ((c₁ + 2κ)/4)`, the Bockstein of `LadderFive`'s
  `c₁`. **Proved** (`Analysis.LadderBound`, `Analysis.LadderBoundDischarge`): under cited
  `QuillenPolynomial` (with the rational half `H^{>0}((ℤ/2)ⁿ; ℚ) = 0` proved by averaging in
  `rational_exact` and `BocksteinExponentTwo ↔ IntegralExponentTwo` in `bocksteinExponentTwo_iff`),
  every nonzero `ℚ/ℤ` class on `(ℤ/2)ⁿ` vanishing on every proper subgroup has degree `≥ 2ⁿ − 2`
  (`ladder_bound`, `ladder_bound_bock`), its Bockstein in degree `2ⁿ − 1` is the product `L`
  of all nonzero linear forms (`ladder_reading`, `Sq¹ det[x; x²; x³] = L` at `n = 3`), and two
  such classes differ by a coboundary (`ladder_unique`). **Next:** prove
  `Sq¹ det[x; x²; …; x^{2ⁿ⁻²}; x^{2ⁿ⁻¹−1}] = L` for every `n ≥ 3` and discharge
  `IntegralExponentTwo` for `m ≥ 2`.
- **The boundary's own degree-5 class** (`Bridges.LadderBoundaries`). `c₁/2` is carried only by
  the pair of dualities: nonzero on `ℤ/2 × ℤ/2`, zero on each of `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`
  (`carried_by_pair`), each trivialised by the zero cochain, with no relative degree-4 datum
  between two of them; `π = ω ⌣ σ` is likewise trivial on all three (`pi_on_subgroups`: zero on
  `⟨X⟩`, `⟨Z⟩`, `δ(abc/4)` on `⟨XZ⟩`), so it is not a difference of two such boundaries. Pulled back
  to the signed words (`D₄`, signs kept) `c₁/2` is a coboundary, `δ((η ⌣ Sq¹ω)/2)`
  (`dihedral_pullback_trivial`; `ω` is the extension class, `omega_is_delta_eta`): it lives only
  in the projective pair. In the commuting law the words carry no sign and the class is zero
  (`comm_class_zero`). **Next:** the non-pointed part: a 3-category with a non-invertible object
  (the mirror line of `Rep(D₄)`) over this datum; boundaries that are not subgroups.
- **Non-invertible objects over the degree-5 datum** (`Bridges.LadderSurface`, `Cited.HigherDefects`).
  One level down the duality object exists: the commutator sign of `ω` is a symmetric
  nondegenerate bicharacter (`chi_symmetric`, `chi_bicharacter`, `chi_nondegenerate`), the
  requirement of the Tambara–Yamagami classification (Bhardwaj–Tachikawa §5.6, cited), so
  `TY(ℤ/2 × ℤ/2, χ_ω, ±1/2)` exists (`ty_exists`), with the fusion ring `tyKlein` of the mirror.
  One level up the datum is a 0-form symmetry in `3+1` dimensions. The subgroups on which the
  anomaly `c₁/2` vanishes, and which can therefore be gauged on all of spacetime, are exactly
  `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩` (`carried_by_pair`); the whole group cannot be gauged. The swap, shear and
  3-cycle generators of `GL(2, 𝔽₂)` preserve `c₁/2` (`swap_preserves`, `shear_preserves`,
  `cycle_preserves`). The mirror exchanges `⟨X⟩ ↔ ⟨Z⟩` and fixes `⟨XZ⟩` (`swap_on_boundaries`).
  (Corrected 10 December after the referee's report: an earlier text counted three condensation
  defects, which no theorem supports.) **Next:** the same datum as a 1-form symmetry, where Shao's
  (6.8) holds and `χ_ω` supplies the self-duality.
- **The mirror extends the degree-5 class** (`Bridges.MirrorExtension`). On
  `D₈ = (ℤ/2 × ℤ/2) ⋊ ℤ/2` (the mirror acting by the swap; `mirror_conj`) the 2-cocycle `w`
  restricts to `ω` exactly (`w_restricts`), and `c̃ = w ⌣ Sq¹w` is a 5-cocycle mod 2
  (`ct_cocycle`, by the Leibniz rule) that restricts to `c₁` as a cochain (`ct_restricts`). So
  `c₁/2` is a restriction from `D₈`: every Lyndon–Hochschild–Serre obstruction to extending it
  along the mirror (the differentials out of `E^{0,5}`) vanishes, with no group computed.
  `c̃/2` is not a coboundary (`ct_not_coboundary_Q`) and vanishes on `⟨X⟩`, `⟨Z⟩`
  (`ct_on_boundaries`). It gives the pointed `3Vec^{c̃/2}_{D₈}`, `ℤ/2`-graded with even part
  `3Vec^{c₁/2}_K`, in which the mirror is an **invertible** object. **Citation gap:** extension
  theory for fusion 3-categories is announced (Johnson-Freyd–Reutter; Décoppet arXiv:2403.03211
  before Thm 3.11: "A more general version of the next result has been announced"), not published,
  and no verbatim sentence that `nVec^ω_G` is a fusion `n`-category for `n = 3` has been quoted yet.
  **Next:** the non-pointed version: gauge `⟨X⟩` in `3Vec^{c̃/2}_{D₈}` (`c̃` vanishes on it as a
  cochain), the 3-categorical analogue of `Bridges.MirrorTwoCategory`'s Tambara–Yamagami defect;
  it needs a group-theoretical theory of fusion 3-categories, which is not yet in the literature
  read.
- **The mirror in a fusion 2-category** (`Bridges.MirrorTwoCategory`, `Cited.FusionExtensions`).
  Two boundaries (see "Obstructions already found") and what is true. The symmetric class
  `πₛ = π + swap*π` is invariant (`piS_swap`), nonzero (`piS_not_coboundary_Q`) and extends to
  `D₈` as `π̃ = w ⌣ x ⌣ x` (`pt_cocycle`; restriction `πₛ + δBs` mod 2, `piS_extends`). With
  `H = ⟨X⟩ ⊂ D₈`: every odd element conjugates `X` to `Z` (`conj_odd`, `conj_H`), one double
  coset (`one_double_coset`), `H ∩ ⟨Z⟩ = e` and `H⟨Z⟩ = K` (`exact_factorization`), normal
  closure `K` (`closure_is_K`), `π̃|_H = 0` as a cochain (`pt_on_X`). Under Décoppet–Yu
  Props. 5.3.4 and 5.3.7 (cited, arXiv:2306.08117), `C(D₈, ⟨X⟩, π̃, 0)` has a Tambara–Yamagami
  defect `D` with `D □ D = V_[e] ⊞ V_[Z]` (`mirror_ty_defect`, `mirror_ty_fusion`); its even part
  has two components (`even_components`). **Next:** the Drinfeld centre. `C(D₈, ⟨X⟩, π̃, 0)` is a
  gauging of `2Vect^{π̃}_{D₈}`, so its centre is the `D₈` Dijkgraaf–Witten theory, not the `K`
  one; find which gapped boundaries of it are the three Lagrangians `⟨X⟩, ⟨Z⟩, ⟨XZ⟩`, and whether
  `D □ D^♯` sums the three condensation objects there (here it has two summands, `e` and `Z`).
  Two facts bound that search (`pt_on_XZ`, `XZ_central`): `π̃` vanishes as a cochain on `⟨XZ⟩`
  (and `H⁴(ℤ/2; ℚ/ℤ) = 0` in any case), so no 4-class obstructs `⟨XZ⟩`; and `⟨XZ⟩` is normal in
  `D₈` while every odd element conjugates `X` to `Z` (`conj_odd`). **Proved:** up to conjugacy in
  `D₈` the three lines of `K` are exactly two classes, `{⟨X⟩, ⟨Z⟩}` and `{⟨XZ⟩}`, and up to
  conjugacy in `K` they are three (`lines_count`; `X_conj_Z`, `XZ_self_conj`, `conjK_iff`); `D₈`
  has five involutions in three classes, the third `{m, m·XZ}` outside `K`
  (`involution_classes`). The count of three is the `K` theory's, the count of two the `D₈`
  theory's. **Proved** (`Bridges.MirrorGappedBoundaries`): `D₈` has ten subgroups in eight
  conjugacy classes (`subgroups_complete`, `conjugacy_classes`); `π̃` is trivialised over `ℚ/ℤ` by an
  explicit 3-cochain on eight of them, `{e}`, the five of order two, `C₄` and `⟨XZ, m⟩`
  (`trivialised_Q`), and obstructed exactly on `K` and `D₈` (`K_obstructed`, `D8_obstructed`); on
  every anomaly-free subgroup every flux slant on its centraliser there is a coboundary
  (`boundary_fluxes_vanish`), so the detection of `MirrorFluxSectors` is bulk-only.
  The eight anomaly-free subgroups form six `D₈`-conjugacy classes (`SwapGappedBoundaries.six_classes`).
  **Proved** (`Bridges.SwapGappedBoundaries`): lifted to the swap-extended `(Gt, Ω)`, `Gt` has 54
  subgroups (`subgroups_complete`); `Ω/2` is trivial over `ℚ/ℤ` on exactly 37 (explicit 3-cochains,
  `free_trivial`) and obstructed on 17 (eight closed integral 4-cycles pairing to an odd multiple of
  `1/2`, `obstructed`; `classification`). Of the full preimages of the ten `D₈` subgroups only those of
  `{e}, ⟨X⟩, ⟨Z⟩, ⟨XZ⟩` survive (`preimage_status`); every mirror-containing one is obstructed, and the
  mirror boundaries survive only on lifts meeting `N` in a proper subgroup (`lift_table`). Six
  obstructed subgroups have order 4 and are abelian.
  **Proved** (`Bridges.MirrorBoundaryCount`, `Bridges.MirrorConeDefect`): under Décoppet–Yu
  Lemmas 3.1.4 and 3.4.3 (`MinimalBoundaryClassification`), the `D₈` theory with `π̃` has
  **14** minimal gapped boundaries `(H, ψ)` across the six anomaly-free subgroup classes
  (`boundary_count`: `{e}` 1, `⟨X⟩ ~ ⟨Z⟩` 1, `⟨XZ⟩` 2, `⟨m⟩ ~ ⟨XZ·m⟩` 2, `C₄` 2, `⟨XZ, m⟩` 6;
  23 trivialisations complete via integral `H³` certificates, 9 gluings, loop-sum separation,
  and `dΩ_g = π − Ad*_g π` mod 1). On the quaternion lift (`Bridges.MirrorConeDefect`), `LadderSurface.chi`
  equals the `Q₈` commutator sign of `ConeBoundaryGroup.toQ` (`chi_eq_cone_comm`), every odd swap
  element `u ∈ Gt` conjugates `{±toQ(g)}` to `{±toQ(sw g)}` (`odd_conj_cone_lift`, exchanging the
  two ordered `π̃` probes while fixing their mod-2 sum on `XZ`), and condensing `H = ⟨X⟩`
  separates `D □ D = V_[e] ⊞ V_[Z]` by the `X`-commutator sign (`X_boundary_identifies_iff_comm_sign`).
- **The signed words as a ℤ/2 1-form symmetry's sandwich** (`Bridges.OneFormSandwich`,
  `Cited.OneFormDefects`). Under the stated choice (words = surfaces of the `4+1`d Symmetry TFT, `X`
  electric, `Z` magnetic), `ω` gives the linking `χ` and the quadratic refinement `q(a) = ω(a,a)`
  (`q_refines`; `q(XZ) = 1/2`). The `χ`-Lagrangians are `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`; the `q`-Lagrangians
  only `⟨X⟩`, `⟨Z⟩`, with `⟨XZ⟩` the spin one, matching `Forms.Hyperbolic` and `Forms.Bilinear`
  (`matches_forms`). The mirror preserves `χ` and `q` (the duality); the 3-cycle preserves `χ`
  only (the triality, on spin manifolds); together they generate the six permutations of the
  three boundaries (`s3_relations`). Cited: the three global forms of su(2) and the spin
  dependence (Aharony–Seiberg–Tachikawa), the duality and triality fusion rules (Choi–Córdova–
  Hsin–Lam–Shao (1.4), (3.11); Kaidi–Ohmori–Zheng (5)). **Next:** the fusion rules themselves as
  finite data (the coefficients `U(1)₂`, `𝒰`) and which condensation defect `𝒞₀`, `𝒞₁` is which of
  the three; the general `ℤ/N`.
- **The spin boundary is the interior duality** (`Bridges.SpinBoundary`). `W(a)² = (−1)^{2q(a)} I`
  (`word_square`): as traceless elements `X`, `Z` have `A² = +1` (exterior, two real ports) and `XZ`
  has `A² = −1` (interior, none) (`traceless_sign`). So the bosonic boundaries `⟨X⟩`, `⟨Z⟩` are the
  exterior dualities and the spin boundary `⟨XZ⟩` the interior one. On the octahedron of
  `Forms.ComplexChange` the duality `H = [[1,1],[1,−1]]` swaps the `X`, `Z` port pairs and fixes
  the `Y` pair, and is real; the triality `T = [[1,1],[i,−i]]` cycles `X → Z → Y` and moves a real
  port off the real slice (`duality_on_ports`, `triality_on_ports`, `triality_not_real`): the real
  derivation sees the duality. **Next:** the same for `n` cells (words in `n` anticommuting
  pairs, the sign of the square as `q` on `(ℤ/2)^{2n}`).
- **A light cone from an interior duality generator** (`Bridges.DualityResponse`,
  `Cited.PremetricLightCone`). A traceless `A = [[a, b], [c, −a]]` acting on the doublet `(F, H)`
  of 2-forms preserves a response `H = κF` exactly when `bκ² + 2aκ − c = 0` (`invariance_iff`),
  and then `(bκ + a)² = (a² + bc)·1` (`completion`): an interior generator gives a complex
  structure `J² = −1`, an exterior one an involution, a boundary one with `b = 0` no response.
  The wedge pairing on 2-forms is symmetric of signature `(3, 3)` (`wedge_signature`), and a
  Lagrangian response graph is a wedge-self-adjoint `κ` (`lagrangian_is_selfadjoint`). The
  Minkowski star is such a `J` (`minkowski_star`), the Euclidean star the exterior control
  (`euclid_control`); under Rubilar's closure-and-symmetry theorem (cited) the interior case gives
  a Lorentzian conformal structure (`light_cone_from_interior`). The finite version: `XZ` is `S`
  in `SL(2, ℤ)` (`X`, `Z` have determinant `−1`), acting mod 2 as the mirror; `(ST)²` mod 2 is the
  triality cycle. **What it does not fix:** the conformal factor: the Hodge star on 2-forms in
  four dimensions is conformally invariant, so flat space and a de Sitter patch give the same
  response; scale and curvature are not determined. **Next:** the general wedge-self-adjoint
  `J` with `J² = −1` (the cited reconstruction, in Lean for a family); the response selected by
  emergence, not only admitted. On the `SL(2, ℝ)` action: Arbalestrier–Argurio–Galati–Paznokas
  (arXiv:2510.19551 §5.1.1, quoted in `Cited.PointedBraided`) state it on the Symmetry TFT's two bulk
  2-forms; its action on the boundary doublet `(F, H)` used here remains this repository's
  definition (no source found stating it there).
- **The four distinctions as four states** (`Bridges.FourStates`; the lattice order is an added
  structure). No commutative merge respects both dualities (`no_equivariant_merge`). The
  two-faced merge `R(x, y) = (x ⊓ y, x ⊔ y)` sends `(is, is not)` to `(neither, both)`, is
  idempotent, conserves each rail, and satisfies the set-theoretic Yang–Baxter equation on all 64
  triples (`R_yang_baxter`); it loses exactly one distinction (`R_loses_one`). The braiding
  `B(x, y) = (2x − y, x)` of the dihedral quandle `R₄` is invertible, satisfies the braid
  relation, has order 4 and 8 Hopf-link colourings; its inner group is the Klein four-group of
  the two dualities (`inner_is_klein`), the projective group of `Bridges.SignedWords`. Toric
  code: only `is ↔ is not` is a fusion symmetry (`d1_is_em`); `both ↔ neither` moves the unit
  (`d2_moves_unit`), which blocks "neither = vacuum". Holonomy round a ring is gauge-invariant
  (`holonomy_gauge_invariant`): memory kept in the present state. The boundary of a fusion
  2-category carries its braiding on the unit `ΩC` (cited, `Cited.FusionTwo`); in
  `Bridges.TwoCategoryDatum` `A = Vect`, so that braiding is trivial there. **Next:** the
  linearised `R₄` braiding as a Yetter–Drinfeld braiding over `ℤ/2 × ℤ/2` and its double
  braiding against the linking sign `χ`.
- **The four states carry the e–m linking; the toric code on the unit** (`Bridges.ToricDatum`).
  With *is*, *is not* over the electric surface `X` and *neither*, *both* over the magnetic `Z`,
  the double braiding of `R₄` is trivial exactly when `χ = 0` (`monodromy_is_linking`): two states
  over each boson, mutual sign across. `q(a) = ω(a, a)` is ENO's hyperbolic form on
  `ℤ/2 ⊕ (ℤ/2)*`, nondegenerate, with the toric code's spins (`toric_metric`); `toricDatum` is the
  Theorem A datum with that metric group as `A` in place of `Vect`, `H = ⟨sy⟩ ↪ Klein`, `ρ`
  trivial, `π` nonzero and `π|_H = 0`. Both gaps are now closed (`Bridges.ToricAction`,
  `Cited.PointedBraided`): `ρ(sy) = e ↔ m` (the mirror) preserves `q` and is a homomorphism; the
  twisted `H³` and `H²` of `ℤ/2` with coefficients `A` vanish (`kernel_eq_image`), so by
  Barkeshli–Bonderson–Cheng–Wang the action fractionalizes uniquely; `toricRhoDatum` is the datum
  with that `ρ` (`H = ⟨sy⟩` unchanged); and under Drinfeld–Gelaki–Nikshych–Ostrik Prop. 2.41
  (Joyal–Street) the metric group is the toric code's (`toric_category`). **Next:** the resulting
  2-category's fusion of its components with the mirror acting.
- **The mirror's twist defects on the toric code** (`Bridges.TwistDefects`, `Cited.TwistDefects`).
  The twisted sector of `e ↔ m` has two defects `σ±` (one for each fixed anyon, `1` and `f`);
  Bombin's eq. (6) holds for the table (`twist_is_bombin`), which is a fusion ring equal to
  `Ising ⊠ Vec(ℤ/2)` (`twist_is_ising_times_vec2`). `d_σ = √2`, global dimension 8 (`twist_dim`);
  `σ±` realise rung 2 (`twist_rung`): `cos² = 1/2 = 1/d_σ²`, as for Ising's `N` in `1+1`.
  Forgetting the `ℤ/2` label is a fusion-ring homomorphism onto Ising sending `σ±` to the duality
  line `N` and `f` to `η`, preserving dimensions (`Bridges.TwistIsing`: `onto_ising`,
  `dim_preserved`): the derivation's `cos² = 1/2` is on Kramers–Wannier's line by a theorem.
  **Cited** (`Cited.TwistDefects.GaugedMirror`, Barkeshli–Bonderson–Cheng–Wang arXiv:1410.4540
  §XI.I.2, quoted from the PDF): gauging the mirror gives `Ising ⊠ Ising‾` for `κ_σ = 1` and
  `SU(2)₂ ⊠ SU(2)₂‾` for `κ_σ = −1`.
  In the derivation's words, under this citation (`Bridges.GaugedMirror`):
  * `(ψ, ψ)` is the gauge charge, and `(1, ψ) ~ (ψ, 1)` is the interior word `XZ`;
  * `(σ, σ)` (dimension 2) is `X + Z`, merged by the mirror;
  * the four anyons with one `σ` are the defects `σ±`.

  Lagrangians that survive:
  * one bosonic modular invariant, `{(1,1), (ψ,ψ), (σ,σ)}` (`bosonic_lagrangian_unique`), which lies
    over the exchanged pair `⟨X⟩, ⟨Z⟩`;
  * one fermionic condensable set of abelian anyons, `{(1,1), (ψ,ψ), (1,ψ), (ψ,1)}`
    (`fermionic_lagrangian_unique`), which lies over the spin Lagrangian `⟨XZ⟩`.

  **Next:** cite the existence of the diagonal Lagrangian algebra, and the `κ_σ = −1` side
  (`SU(2)₂`).
- **The coherence sign across the boundary** (`Bridges.ConeSign`). On a pair of root lines, conjugation
  fixes the ordered pair outside the boundary (positive discriminant) and exchanges it inside (negative
  discriminant). On the ordering line, the sign line of the ordered cover, the inside eigenvalue
  over the outside one is `−1` for both extensions (`ordering_ratio`). At a real diagonal point the
  spin lifts of exchange and conjugation are `e₃e₄`, `e₂e₄`: quaternionic (`quaternion_lift`), with
  `w₂ = a² + ab + b²` irreducible over `𝔽₂` (`w2_tangent`, `w2_irreducible`). The normal link is
  `L(4,1)`. On its `ℤ/4` the linking form is `xy/4`, refined by the lattice `[4]` to `q = x²/8`
  (`qf_refines`). The central winding is a fermion (`central_fermion`) and a boson after mirror
  doubling (`doubled_boson`). Its character is `(−1)^x` (`central_character`), with two
  extensions over reflection (`two_extensions`).
  **Next:** cite the Thom isomorphism and the self-intersection formula. With them, the module's
  §5 derivation becomes a theorem: `H³(𝒴, 𝒰; U(1)) ≅ ℤ/2`, the Gysin image of the sign character is
  `(−1)^{a³}`, and the cubic response equals the sign holonomy `(−1)^{∫_Z a}` along the curve where
  a configuration meets the boundary. Then build a finite check of `ℝP³` with a cubic of `−1`.
- **The central winding condenses in the mirror double** (`Bridges.WindingCondensate`). On `ℤ/4`,
  each odd `k` gives a form `q = k x²/8` refining the linking form, and the central winding `2` is a
  fermion in each (`central_fermion_all`). In the field and its mirror, `(2, 2)` is a boson
  (`diagonal_boson`). `H^⊥` is the eight same-parity pairs (`perp_iff`), and `H^⊥/H` with the
  induced form is the toric code's metric group for every `k` (`condensed_is_toric`,
  `toQuot_hom`, `toQuot_kernel`). The sectors whose twist depends on the refinement are exactly the
  confined ones (`sensitive_iff_confined`). The form-preserving automorphisms of the double are
  exactly the four sign changes, and the form-reversing ones are those sign changes composed with the
  swap (`Bridges.WindingReversal`: `isoms`, `antiIsoms`; together a dihedral group of order 8).
  Reversing one field's winding acts on `H^⊥/H` as the mirror `e ↔ m` (`rev_is_em`). Reversing
  both acts trivially (`both_trivial`), and so does the swap (`swap_trivial`). **Next:** the
  Frobenius–Schur sign of the resulting defect, which the metric data leave free
  (`ConeSign.cubic_odd`).
- **Anomalies that no abelian subgroup sees** (`Bridges.QuaternionClass`). One method serves
  every finite group with a sign character twisting `ℚ/ℤ`. An integral cycle whose boundary cancels
  in pairs, paired to a non-integer, shows that a class is nonzero (`not_coboundary_of`,
  `pair_delta`). Quarter-valued tables trivialize the class on subsets (`blind_of_sub`). If every
  commuting triple lies in one of three subgroups, then every abelian subgroup does
  (`in_one_of_three`).
  * On `Q₈`, the spin lift of the two meridian reflections: `x ∪ x ∪ y / 2` is nonzero in
    `H³(Q₈; ℚ/ℤ)`, through an eleven-term cycle, and is a coboundary on `⟨i⟩`, `⟨j⟩` and `⟨k⟩`
    (`abelian_blind`, `torus_blind`).
  * On `E = ℤ/4 ⋊ ℤ/4`, which maps onto `Q₈` (`Twisted.toQ_hom`), with the elements of odd
    `s`-exponent acting by inversion: `(α ∪ ν)/2` is nonzero in `H³(E; ℚ/ℤ_α)`, through a
    thirteen-term twisted cycle. It is a coboundary on the three maximal abelian subgroups, two of
    them only through quarter values (`Twisted.abelian_blind`).
  Exact linear algebra outside Lean finds that, with no twist, no class of order 2 on `E` is
  nonzero and invisible to every abelian subgroup; with the twist by `α` exactly one is, and it is
  this class. On the boundary: every abelian subgroup of the symmetry can be gauged and the whole
  group cannot, and only a non-commuting configuration detects the anomaly.
- **The junction between the two boundaries carries the compensator, and Kramers forces `U² = P`**
  (`Analysis.Junction.Compensator`, branch-gaps item 87, FB 44). On the four-junction return space
  `Hom(I_e, D̄ D D̄ D)` (dimension 2), the two endpoint absorptions anticommute
  (`absorb_anticomm`), and no rescaling removes the sign (`absorb_rephase`). The two boundary charge
  groups together are blind to the channel (`both_boundaries_blind`). The quarter-turn rotation
  `Q = (1 + XZ)/√2` has `Q² = f`, `H Q H = −Q f` (the compensating law `q ↦ q f`), and `X Q X = Q⁻¹`
  (dihedral of order 8). `X Q = H`, and `±H` is the only exchange-invariant symmetric involution
  with channel value 1 (`invariant_detector_unique`). One q-type endpoint cannot carry `T² = P`
  (`single_qtype_obstruction`), and one Majorana Kramers pair reverses its own parity
  (`kramers_pair_reverses_parity`). On two complementary pairs (`ℂ⁴`, Jordan–Wigner),
  `T² = P` (`T_sq`), and the transfer `U = B₁(P₊ − iP₋)` reverses both relative parities, keeps
  `P`, commutes with `T` and has `U² = P`, `Uⁿ = P^⌊n/2⌋ U^(n mod 2)`. **Every** unitary with those
  properties squares to `P` (`transfer_sq_forced`). **Next:** the no-go for an abelian compensator
  on `ℂ² ⊗ K` for any multiplicity space `K` (the commutant argument).
- **A closed gate field for the transfer: two central squares and eight dimensions**
  (`Analysis.Junction.GateCochain`, branch-gaps item 88, FB 45). Asking the transfer `U` of
  `Junction.Compensator` to be the product of an electric and a magnetic gate that commute and are
  exchanged by time reversal (an abelian lift of `⟨e, m⟩`): the central kernel has rank at least 2
  (`central_kernel_rank_two`; with one central parity the square of `f` vanishes,
  `one_parity_not_enough`), and `ℤ/4 ⊕ ℤ/4` attains it (`two_squares_attain`). On the Fock space
  `ℂ⁴` no such factorisation exists (`no_factorization_on_fock`: on the line `−1` of `U`, the two
  gates have eigenvalues `λ` and `λ̄`, and `|λ|² ≠ −1`). On `ℂ⁴ ⊗ ℂ²`, with one two-state
  reference, `E₀ = 1 ⊗ Q₊ + U ⊗ Q₋` and `M₀ = U ⊗ Q₊ + 1 ⊗ Q₋` commute, multiply to `U ⊗ 1`, are
  exchanged by time reversal, have central squares whose product is `P ⊗ 1` and which keep
  `P_A` and `P_B`, and `ℤ/4 ⊕ ℤ/4` acts faithfully (`gates_faithful`). **Next:** eight as the
  minimum for any space carrying both parity sectors with these relations; the cochain statement
  (the closed field `d(m̂ τ̂)` and the criterion `Sq¹ν ∈ b ⌣ H³` for a binary response to lift).
- **Covariance forces central rank; q-type seams need their marking**
  (`Analysis.Junction.CentralRank`, branch-gaps item 89, FB 46). With `N = n + 2` Majoranas and
  `n` even: every subspace of `𝔽₂^N` containing `𝟙`, invariant under the permutations keeping the
  marked pair `{0,1}`, and meeting `V_N` nontrivially, contains the pair
  (`invariant_contains_pair`). So a lift whose square map kills `𝟙`, has an invariant kernel and
  does not kill the marked pair is injective on `V_N` (`square_map_injective`): rank at least
  `N − 2`. Full permutation covariance with a fixed nonzero square is impossible
  (`full_covariance_fails`). For `4 ∣ N` the bound is attained on `L_N/⟨𝟙⟩`
  (`square_map_attained`, `one_mem_L`); for `N ≡ 2 (mod 4)` it is open. Seams, in any
  `ℚ`-algebra: a single grading carries the sewn sector `Π₊` to `Π₋`
  (`parity_flips_marking`), vanishes between sewn states (`sewn_parity_vanishes`), and the
  controlled compensator becomes the projection `Q₊Π₊` there (`controlled_compensator_projects`).
  On the even sector of the four-Majorana space, `S₀ = iγ₁γ₃` and `S₁ = −iγ₂γ₄` have
  `S₀S₁ = P`, are exchanged by `T`, `U P₊ = S₀ P₊`, and `S₀` is the harmonic recoupling of the
  anticommuting pair `(S₀ ± P_A)/√2` (`harmonic_is_S0`). **Next:** the gauge law of markings on a
  graph (`z ↦ z + δg`, holonomies invariant, `|E| = (|V| − c) + b₁`) joined to
  `Bridges.ToricAction`.
- **The q-type seam: no square root of parity, the pivotal one, four marks, and the group of
  order 32 on eight dimensions** (`Analysis.Junction.SuperBimodule`, branch-gaps item 92, FB 49).
  On `Cl₁`, no even automorphism and no conjugate-linear grading-preserving map squares to parity
  (`no_square_root_of_parity`, `grConj_sq_ne_parity`), while the super anti-automorphisms
  `γ ↦ ±iγ` square to parity (`gr_superAnti_iff`, `superAnti_sq`) and their conjugate-linear
  versions square to the identity (`grConj_superAnti_sq`); the odd identification
  `j(x) = α(x)γ` has `j² = −1` (`odd_iso_sq`). With `Q₈` acting on marks and a sign character
  with `s(−1) = −1` on each stabiliser, every stabiliser is the centre (`stabilizer_central`) and
  every orbit has at least four marks (`four_marks`). The group `G` of order 32 (`ℤ/4 ⊕ ℤ/4` with
  `t(x, y)t⁻¹ = (−y, −x)`, `t² = p`) has the quaternion relations (`quaternion_relations`), a
  sign cocycle on the four cosets of `⟨ê, p⟩` (`sign_cocycle`), and a faithful signed-permutation
  representation on eight dimensions (`R_mul`, `R_faithful`) in which `p` is parity (`R_p`) and
  every mark keeps its q-type algebra (`R_gamma`). **Next:** the non-invertible super-bimodule
  junction (balanced composition, harmonic recoupling, both adjunctions); the no-go for the
  transfer as an even equivalence 2-cell; the two closure conventions; the even Picard group of
  `Cl₁` (cited, not formalised). The identification of the four marks with the four normal rays
  is not made.
  **Next:** the Pin⁺ 3-manifold with `w₁ = α` whose fundamental class is the twisted cycle; cite
  `H⁴(Q₈; ℤ) ≅ ℤ/8`; the order-4 class `ξ` with `2ξ` this class; the `3+1`-dimensional analogue in
  `H⁴(G; U(1))` as a fusion 2-category datum.
- **The `Q₈` class in the sandwich** (`Bridges.QuaternionSandwich`, citing `Cited.DijkgraafWitten`:
  Ostrik, Example 2.1, and Coste–Gannon–Ruelle, Eqs. (5.15), (5.21)). For subgroups of `Q₈`, the
  class is trivial exactly on the proper ones (`trivialOn_iff`). So, under Ostrik, `Vec^{Q₈}_ω`
  and `Vec^{Q₈}` both have a module category over every abelian subgroup, and only `Vec^{Q₈}` has
  one labelled by all of `Q₈`, the boundary that gauges the whole group (`boundaries`). The two
  boundaries agree on every abelian probe and differ only there. No anyon twist changes:
  * every `β_a` is trivialized on `C(a)` with `ε_a(a) = 0` (`beta_trivial`);
  * at `a = ±1` this is forced (`central_rigid`).
  **Next:** cite the vanishing of the Schur multipliers, which gives the 6 against 5 gapped
  boundaries and the inequivalence of the two centres; the S-matrix; the same for the twisted
  class on `ℤ/4 ⋊ ℤ/4`.
- **One bit escapes the Wilson charges** (`Bridges.WilsonLift`, branch-gaps item 85).
  `E ×_K G_f` (order 32) splits as `E × ℤ/2` (`fibre_split`). In the toric-code charge module
  `𝒲 = {1, e, m, f}`, with conjugation exchanging `e` and `m`:
  * conjugation `b` lifts (`b_lifts`, since `b ∪ b = δs`), and exchange `a` does not
    (`a_no_lift`, by a two-term 2-cycle);
  * the markings `ε₁ = ∂(0, r_J b)` and `ε₂ = ∂(r_H b, r_J b)` lift: `b ∪ r ∪ b` is an explicit
    coboundary on `J` and on `H` (`lift_one`, `lift_two`);
  * the branch-circle sign `ε₃ = ℓ∂(r_H, 0)` does not: `(b r_H, 0)` is not a restriction from `E`
    modulo coboundaries, by a three-term 3-chain of `E` bounding 2-cycles on `H` and `J`
    (`branch_obstruction`). The same holds for the other representatives
    (`branch_obstruction_J`, `branch_obstruction_both`).
  So `ℛ/ℛ_Wilson = ℤ/2`. **Why `b` acts as `e ↔ m` (`Bridges.WilsonChoice`):** the mod-2 characters
  of `E` are `{0, a, b, ab}` (`chars_of_E`); on the commutator 2-cycle `[F | C] + [FC | F]`, both
  `a ∪ a` and `ab ∪ ab` pair to `1`, so `b` is the unique nontrivial character whose `e ↔ m`
  symmetry self-lifts to a closed Wilson charge (`b_unique_self_lift`), and also the unique
  character of `E` nonzero on both ray stabilisers `H` and `J` (`b_unique_on_both_stabilisers`,
  since `a|_H = 0` and `ab|_J = 0`). **Next:** the Bockstein count giving
  `H³(𝒳, 𝒰; U(1)_b) ≅ ℤ/4² ⊕ ℤ/2²`, with excision cited.
- **The response depends on the lift through fermion parity** (`Bridges.LiftVariation`, item 84).
  * On `ℤ/2 × ℤ/4 × ℤ/2`, `t(j + 2λ) + t(j) + λ² = δ(λ⌊j/2⌋)` (`bockstein_identity`), so
    `Ω(a, j + 2λ) − Ω(a, j) = aλ² + δ(…)` (`variation`).
  * On `E`, the Pin⁺ class `a² + ab = δ(r + ab)` (`pin_class_trivial`), and the response is
    lift-independent for every character `λ` (`lift_invariant_E`).
  * On `G_eff = ℤ/2 × ℤ/4`, `a³` pairs to `1` with the `RP³` cycle (`a_cubed_detected`), so
    `j ↦ j + 2a` changes the response (`lift_changes_response`).
- **Two Klein bottles that the full group cannot tell apart** (`Bridges.KleinBackgrounds`, item 86).
  * `K_H = [R|C] + [RC|R]` and `K_J = [R|FC] + [F³C|R]` are integral twisted 2-cycles.
  * `N = −[F|F|C] + [F|F|FC] + [F|F²C|F²]` has `∂N = K_H − K_J` (`N_boundary`).
  * Every `U(1)_b` 2-cocycle of `E` gives them the same amplitude (`full_group_blind`), while
    `b ∪ r` reads `1` on each (`relative_sign`).
  * `w₂ = b² = 0`, so the bordism is Pin⁺. **Next:** cite the Serre spectral-sequence injection
    (`H^{1,2,3}(BSpin; 𝔽₂) = 0`) for the universal Pin⁺ no-go; the exported fermionic charge `L₃`.
- **`ΘMΘ⁻¹M⁻¹ = U⁻¹` in the junction group** (`Bridges.CrossedJunction`, item 91).
  * `G = (ℤ/4² ⋊ ℤ/4)/⟨(−2f̂, 2)⟩` has order 32, with `t² = P = f̂²`
    (`G_group`, `t_sq`, `U_sq`).
  * `t m̂ t⁻¹ m̂⁻¹ = f̂⁻¹` (`commutator`), and `t ê t⁻¹ = m̂⁻¹` (`conj_gates`).
  * `G/⟨f̂⟩ ≅ ℤ/4 × ℤ/2` (`quotient_abelian`, `pi1_orders`).
  * The curvatures `±f̂` and `ê − m̂` both square to `P` (`curvature_reversing`,
    `curvature_preserving`).
  * The genus-one bundle: `χ ∘ φ_* = −χ` (`chi_reversed`), `C F^k C⁻¹ = F^{−k}`
    (`mapping_torus`), and its boundary Klein bottles are `K_H`, `K_J` (`boundary_klein`).
  **Next:** the 32-dimensional operator model (the turns give no matrices, and the fusion-qubit
  part of `Θ` must square to `+1`); a cellular model of the bundle for `p_!𝔬₄ = sℓ`.
- **The branch characters and the kernel of `i_!`** (`Bridges.BranchCharacters`, item 81).
  `Hom(E, U(1)) ≅ ℤ/2 ⊕ ℤ/4`: the homomorphisms `E → ℤ/8` are exactly `α λ_F + k λ_C`
  (`chars_classified`, `hom_determined`). With the Thom–Gysin inputs `i_! λ_F = 0` and
  `i_! λ_C = 2ξ + γ_C` (not formalized), the kernel is `⟨λ_F⟩` and the image `⟨Λ⟩ ≅ ℤ/4`
  (`gysin_kernel`, `Lambda_order`). The detectors read `λ_F(F) = −1` on the open mapping torus
  (`open_detector`) and `λ_C(C) = i` on the `C`-mapping torus (`torus_detector`).
  **Next:** cite the Thom isomorphism and the Gysin sequence, and make `i_!` a theorem.
- **Kramers seams on a relational graph** (`Bridges.SeamClasses`, item 90), for every finite graph.
  * The edge parity `d = z₀ + z₁` is gauge-invariant (`d_invariant`), and `T` acts by
    `([z₀], d) ↦ ([z₀ + d], d)` (`T_action`).
  * A compensated reversal with `δg = d` fixes every label (`compensated_fixes`).
  * On an even graph every coboundary has an even number of nonzero edges (`handshake`,
    `eulerian_even`), so odd total parity obstructs it (`odd_parity_obstructs`).
  * The transgressed family `z₀ = z₁ = θ` has `d = 0` (`realisation`).
  **Next:** the transgression `z_Φ = Φ*ε₃ / [Σ, ∂Σ]` with fibre integration cited, and the
  Stokes identity for the gate field.
- **The Kummer carry of the field is the anomaly no abelian probe sees** (`Bridges.KummerAnomaly`,
  item 115, with the Gödel lane). On `E = Gal(𝔽₁₁⁴(t^{1/4})/𝔽₁₁(t)) = ℤ/4 ⋊ ℤ/4`, the carry
  `W = ((−1)^b Ĩ(h) − Ĩ(gh) + Ĩ(g))/4` of the twisted Kummer character satisfies `W ≡ ν (mod 2)` at
  every pair (`carry_is_nu`). So `(α ∪ W)/2 = (α ∪ ν)/2` modulo `ℤ` (`kummer_anomaly`), and the class
  is nonzero in `H³(E; ℚ/ℤ_α)` and a coboundary on every abelian subset
  (`kummer_not_coboundary`, `kummer_abelian_blind`). The quaternion algebra `(2, t)` in
  `Br[2] = H²` and the anomaly share the carry `W`, one twisted Bockstein apart.
  The Gödel lane's `Forms.CyclotomicCarry.E` is this `E` (`Galois.toE_mul`, `Galois.toE_onto`),
  and its twisted coboundary `db bE Iz` is the carry numerator (`Galois.carry_matches`).
- **Three blind anomalies of `Q₈ × ℤ/2`** (`Bridges.QuaternionShaThree`, for the Gödel lane).
  `[x x y]/2`, `[x a a]/2` and `[y a a]/2` are independent and nonzero in `H³(Q₈ × ℤ/2; ℚ/ℤ)`
  (`independent`). Three integral 3-cycles, of four, fifteen and eighteen terms, each pair to `1/2`
  with exactly one class. Each class is a coboundary on every abelian subset (`blind_xxy`,
  `blind_xaa`, `blind_yaa`); four of the nine trivializations need quarter values. So the blind
  part of `H³` contains `(ℤ/2)³`. **Next:** the upper bound, which is the Gödel lane's Smith-form
  computation.
- **The swap extends the boundary 2-category and lifts the mirror** (`Bridges.SwapExtension`).
  * `σ = (i ↔ j)` is an outer automorphism of `Q₈ × ℤ/2` of order 2 covering the field exchange
    `x ↔ y` (`sigma_aut`, `sigma_outer`, `sigma_covers_swap`). It preserves `ω`:
    `σ*ω + ω = δ(θ ∪ a)` mod 2 (`sigma_preserves_omega`).
  * `Gt = (Q₈ × ℤ/2) ⋊ ⟨s⟩` has order 32 (`Gt_group`). With `H = ⟨i⟩ × ℤ/2`, `H\Gt₋/H` is one
    double coset, `sHs⁻¹ = ⟨j⟩ × ℤ/2`, and `H ∩ sHs⁻¹ = N = ⟨−1, nappe⟩`. `ω` is trivial on `H`
    (`omega_trivial_on_H`), because `H` is abelian.
  * Modulo `N` the data are `MirrorTwoCategory`'s `(D₈, ⟨X⟩)`: the quotient is a homomorphism with
    kernel `N`, sends `s` to the mirror and `sHs⁻¹` onto the fusion support `[e, Z]` of `D □ D`
    (`to_mirror`). The mirror defect is the image of the swap sector of `C`.
  **Next:** the extension of `ω` from `Q₈ × ℤ/2` to `Gt` (σ-invariance is the necessary condition);
  the odd sector `Mod(Vect^ξ_N)` and its fusion, with the Décoppet–Yu formula quoted.
- **The fusion 2-category of the boundary, as one datum** (`Bridges.BoundaryTwoCategory`).
  `C = 2Vect^ω_{Q₈ × ⟨nappe⟩}`: 16 invertible simples with the group law, associator `ω = β ∪ a`
  (cocycle, nonzero, abelian-blind), and the two stated identifications as fields (`nappe` and
  `galois`, `x ↔ [t]`, `y ↔ [2]`). The chain field → `β` → `ω` is in the header; `beta_from_field`
  cites `QuaternionFieldAnomaly`. `boundary_two_category`, under Faddeev, Witt, Künneth
  (`SpannedBy3`), Décoppet 5.3.9 and his Rem. 5.3.5: the `Q₈`-extension exists; `C` is not Morita
  trivial while every abelian sub-2-category is; the centres differ; `ω` is the unique blind twist
  and is forced by the nappe-boundary reduction. `swap_extends`: the swap preserves `ω` and `ω` extends.
  `theories_differ`: `Z(S¹ × S³/Q₈)` is `16` with `ω` and `40` without (`QuaternionPartitionFunction`),
  so the theories differ unconditionally; Rem. 5.3.5 is kept only for inequivalence of the centres.
- **The twist extends over the swap** (`Bridges.OmegaExtension`). `Gt = (Q₈ ⋊ ⟨s⟩) × ⟨nappe⟩`
  (`Gt_split`). An explicit `ℤ/2` 3-cocycle `c̄` on `Q₈ ⋊ ⟨s⟩` (a 4096-bit table) restricts to
  `x ∪ x ∪ y + δη` on `Q₈` (`cbar_cocycle`, `cbar_restricts`). So `Ω = c̄ ∪ a` is a 4-cocycle on
  `Gt` (`Omega_cocycle`) restricting to `ω + δ(η ∪ a)` (`Omega_restricts`, `Omega_extends`). The
  obstruction in `H²(ℤ/2; H³)` vanishes. With the swap the anomaly becomes visible to abelian probes
  that contain an odd element: on `Gt`, `Z(S¹ × S³/Q₈)` is `52` untwisted and `19` with `Ω`, and the
  order-4 classes of `Q₈ × ℤ/2` drop out because their centralizers meet the swap sector (the fusion
  lane, `research/abelian-blind-twist/swap_partition.py`; `19` for every extension in the span it
  tested). **Next:** the odd sector `Mod(Vect^ξ_N)` and its fusion,
  quoting Décoppet–Yu Cor. 5.1.6.
- **The swap defect's fusion support, and its odd sector** (`Bridges.SwapFusion`). The even part
  over `H \ G₊ / H = {H, jH}` is covered by odd times odd (`even_cosets`, `odd_odd_even`). The labels
  `[f]`, `f ∈ sHs⁻¹`, are both cosets (`support_is_conj`), and modulo `N` they map to `[e]` and
  `[Z]`, the support of the mirror's `D □ D` (`support_to_mirror`). The odd sector `Mod(Vect_N)`
  has at least five simple objects at `ξ = 0` under Ostrik (`N_subgroups`, `odd_sector_simples`),
  six with the Klein `ψ`, against one for a TY defect. **Open:** the multiplicities in `D □ D`; the
  2-categorical fusion of the simples of `Mod(Vect^ξ_N)` has no verified source here, and `ξ` is not
  computed.
- **The swap sector is twisted, with three simple objects** (`Bridges.SwapTwist`). The slant of `Ω`
  along `s` on `N = ⟨−1, nappe⟩`, with the correction `ψ + s*ψ`, is a nonzero class in
  `H³(N; ℚ/ℤ)` (`xi_cocycle`, `xi_nonzero`, a four-term integral cycle). It vanishes on `1`, `⟨−1⟩`
  and `⟨n⟩` and not on `⟨−n⟩` (`xi_vanishes`, `xi_nonzero_on`). So under Ostrik the odd sector
  `Mod(Vect^ξ_N)` has module categories exactly over those three subgroups (`odd_sector_three`):
  three simple objects, against one for a TY defect and six untwisted. The other extension
  `Ω + σ ∪ a³` exchanges `⟨n⟩` and `⟨−n⟩` and gives three again (`other_extension`). **Open:**
  the identification of this cochain with Décoppet–Yu's `ξ_s` (§5, not read verbatim).
- **Proved: a 4+1D anomaly of `Q₈ × ℤ/8` that no abelian subgroup sees**
  (`Bridges.QuaternionFiveClass`). `ω₅ = (x ∪ x ∪ y)/2 ∪ t₈`, with `t₈` the carry of `ℤ/8`, is a
  5-cocycle (`om5_cocycle`, cup of cocycles), nonzero (`om5_nonzero`: the Tor cycle `U × [g] + cyc4 × V` with `∂U = 8 cyc4`, closed
  piece by piece, pairs to `1/2`), and a coboundary on every abelian subset, diagonals included
  (`om5_abelian_blind`: commuting elements have commuting `Q₈` parts). Integrally it is
  `4u ⊗ e₈ ≠ 0`. **Next:** the field side (a constant extension of degree 8 gives `ℤ/8` by
  Frobenius; over `𝔽₁₁`, `√2` is constant, so the compositum is a fibre product over `ℤ/2`, and a
  disjoint choice is needed); a closed 5-manifold and `Z` for `ω₅` against `0`; uniqueness under a
  cited Künneth step; the datum `3Vect^{ω₅}`.
- The fold as a condensation defect: `C² = |G| C` in the group ring is already
  `Fusion.Convolution.C_sq` (for `ℤ/2`, `C² = 2C`), and `D·D = (1 + η)T` is
  `Fusion.KramersWannier.square_three/four`, so the fold `1 + η` is the square of the duality
  defect up to translation. **Next:** the (d, q) rule for half gauging (Shao, arXiv:2308.00747
  eq. 6.8) as a cited statement; `Bridges.Exchange` joined to the planar code (Φ with Hadamard is
  e–m duality), as an exact certificate at `L = 3`.
- **Proved** (`Fusion.Rings`): one specification for fusion rings (unit, duality, based, associative,
  Frobenius reciprocity, each a Boolean check closed by `decide`), with the shared test rings
  `Vec(ℤ/n)` (`n ≤ 5`), Ising, Fibonacci, `Rep(S₃)`, `TY(ℤ/n)` (`n ≤ 5`) and `TY(ℤ/2 × ℤ/2) =
  Rep(D₄)`. Ising's encodings in `Fusion.Ising` and `Readings.NonInvertibility` are one ring
  (`Fusion.ising_agrees`, `Bridges.FusionRings.ising_two_encodings`; it is `TY(ℤ/2)`,
  `ising_eq_ty`), and every fusion ring is a `FusionRules`, with the two notions of invertible
  equal (`Bridges.FusionRings.pairingDim_eq_one_iff_invertible`). **Next:** `TY(A)` and `Vec(A)`
  for every `n` (not case by case); the quantum dimensions as a character of each ring.
- Bulk from boundary through the enriched centre (arXiv:2606.19137), and the question whether two
  histories with the same boundary shape that a later probe tells apart are the same state.
- `Readings.CliffordCube` now carries the explicit operational representation and physical
  composition hierarchy (`Analysis.Substrate.CliffordCubeMatrix`,
  `OperationalMatrixRepresentation`, `CliffordSignLaw`, `CliffordSignProjections`,
  `CliffordChoiSignLaw`, `CliffordWords`, `CliffordMultiplierChannel`, `CliffordQ8FusionJoin`,
  `CliffordRetentionHierarchy`, `CliffordRetentionRoots`, `CliffordForgettingDefect`,
  `CliffordForgettingSVD`, `CliffordMemoryBound`, `CliffordNativeOperations`): every
  finite-dimensional affine reciprocal model embeds into the `D = 2^d` balanced Clifford cube
  carrier preserving its state cone, valid effects, and all finite adaptive sharp-test histories;
  first-order-forgetting CPTP transformations `x ↦ Mx` exist iff `‖M‖_* ≤ 1` (with measure-and-prepare
  attainment in any SVD frame pair and isotropic ceiling `1/d`); degree-`k` uniform retention `p_{d,k}`
  is attained at `k`-root grid polynomials (`p_{d,1} = 1/d`, `p_{d,2} = (a+b)/(d+ab)`,
  `p_{d,d-1} = 1 − 1/d`); the physical forgetting defect is `½(((2m+1)C(2m,m))/4^m − 1)`
  (`m = ⌊d/2⌋`); factorisation through an `m`-dimensional quantum memory forces
  `log₂ m ≥ (d/2)(1 − h₂((1+p)/2))`; and at `d = 2` the doubled sign projections match the four
  `Q₈` fusion channels of `ρ̄ ⊗ ρ`, making the fermion word `Y = iXZ` necessary whenever `p > 1/2`.
- Whether the setpoint matchings of `Readings.SetpointPairing` and the fusion channels of
  `Readings.NonInvertibility` can live in one model. A hand argument says not with depths as
  labels: `P` needs `ℓ c = dual (ℓ a)`, `Q` needs `ℓ d = dual (ℓ a)`, and `c ≠ d`. With one label
  on every line the depths are lost. So calling both "pairing information" is an analogy. Not in
  Lean.

### Locality and dynamics
- Lieb–Robinson on the fields. `Readings.Locality` and `Readings.CellTouching` are about cells.
  The analytic bound for a given interaction graph (*cited*: Lieb–Robinson; Hastings) is not in
  Lean. Which graph the fields give is open: the setpoint-only rules give no commutator cone
  (`CellTouching`); a ratio rule gives one (`ScaleCone`). *Candidate*: `ρ` is a unit of the
  rescaling toward `A`, as the slope is, and not a free parameter.
- No law of time is chosen by the invariants (heat transport and unitary evolutions are carried only
  as declared readings in `Obelisk/Readings/` and `engine/`).

### Readings that need a metric or a measure
- The boundary turns by `(2 − √2)π` once round the axis, concentrated at `A`; the two holonomy
  axes (normal to the boundary, generator) agree exactly at slope 1. *Candidate*: this is the number of
  the gauge at `A`. Rival: a flat ring with a flux at `A`, separated by the spacing of exponents.
- At `A`: solid-angle ratio `1 + √2` between the two fields; the contact at `A` reflects with
  amplitude `tan(π/8)` (`R² = 3 − 2√2`); scaling exponents `4.40533, 8.44711`.
- The shape from the gradient of the boundary: `xz` carries zero flux through `x² + y² = k²z²`
  exactly when `k² = 1`. Now in Lean as a reading (`Readings.SealedJordan.only_unit_law_seals`,
  `sealed_iff`; v5 PR 71). Not shown: that a boundary which seals some mode must be a cone.
- Volume laws: `(1 − h)/r` uniform on the exterior cells (so `−log` of it is `Exp(1)`); slice
  areas and `cone : exterior : cylinder = 1 : 2 : 3`; departure density `π(1 − d²)`; exterior
  centroid. Now in Lean as a reading (`Readings.VolumeLaws`), except the `Exp(1)` form.
- The cell measure: `y dx dy`, or `du dv/(v − u)²`. The second is unchanged by rescaling toward
  `A`, the first picks up `c³`.
- Real or complex entries: real symmetric 2×2 (as in `Readings.MatrixChart`) or Hermitian 2×2,
  whose determinant is the `3+1` Minkowski form. Done for both: the real slice (`Bridges.FormBoundary`)
  and the Hermitian forms (`Bridges.HermitianStrata`, `Bridges.LorentzCone`).

### Fold and information
- The general fold identity: for inverse metric `[[α, β], [β, α]]` the hidden term is
  `α(x F_y − y F_x) + β(x F_x − y F_y)`; in invariant form `F_y/y − F_x/x = 2(x² − y²) ∂_p Φ`.
- Arena tests named but not run: a polarity ring at two depths; one interior–exterior link at the
  cell at `A` against mid-boundary (`1/n` against `1/log n`); refinement toward `A` for the exponent
  `4.405`; the fold in the angular sectors `m = 1/2, 0, 3/2`.
- The fold as `|M|` in the matrix chart; the folded heat table is indivisible (Barandes's sense;
  exact at `n = 4` for the rational step, see "Dynamics");
  no partner split makes the fold Markov, and the residual is a difference of inverse-square
  potentials; the two exceptions are weight `r²` and angular order `1/2` (a sign flip once round
  the axis).
- `Analysis.FoldBit`'s loss is the relative entropy of coherence in the `Z` basis (*cited*:
  Baumgratz–Cramer–Plenio 2014). *Candidate* readings: Landauer cost of erasing coherence (Singh
  et al. arXiv:1506.08186); entropic uncertainty (Korzekwa et al. 2014).
- Done: the decision dictionary (`Readings.Games.MeasureGuess`, proved; see "Games between the two
  fields").
- Kinematic space (Czech et al., arXiv:1505.05515) already has intervals as points, the two null
  arms and the mixed second difference (`Obelisk.Plaquette`, `Obelisk.BandInversion`). What it
  does not have: the fold as a conditional expectation (`Analysis.FoldBit`), a norm of the closed region `C` that is
  not quadratic (`Obelisk.BaseNorm`), a boundary shape that is an output (`Obelisk.ScaleGauge`), and a
  topological interior (not here).

### Statements about the invariants from obelisk-v1 to v3 (no metric needed)
- Now in Lean (carried from v5): recovery on fibres (`Obelisk.Recovery`), blindness that lasts
  (`Readings.BlindEvolution`), the gain-free cross-ratio (`Obelisk.EndpointGains`), the dual
  norms (`Obelisk.DualNorms`), the interior-gradient change (`Readings.InteriorGradients`), the
  volume laws and Archimedes (`Readings.VolumeLaws`), the sealed `xz` mode
  (`Readings.SealedJordan`, `Readings.SealedApex`).
- Crossings plus nestings depend only on the two endpoint lists; crossing minus nesting vanishes
  for every product density on the staircase.
- The flat fold law with half-weight boundary cells (v1 `TheWall.lean`; false with whole cells).
- The mirror as a sheared swap of boundary data, the shear set by ring weight; on the equal-half
  two-sided host, ring weight suffices for pooled readings to separate pairings (anisotropic flat
  rates or full-weight diagonal tables also separate, so ring weight is sufficient rather than
  globally necessary across all conventions).
- Which cells act on the interior (activation).

### Bethe permanent and L-gct-086
- The 4×4 bound "every complex level space has dimension ≤ 5" (L-gct-091): open in four cases
  `r = 0, …, 3` (`r = dim(L ∩ DC)`). About 27,000 numerical searches found no 6-dimensional
  space; `r = 2, 3` are weakly tested. Suggested route: sharpen the special-element argument of
  L_gct_214. Record facts used: L_gct_214 (`≤ 6`), L_gct_216 (DC level spaces `≤ 3`), L_gct_217
  (row-centred `≤ 5`), L_gct_197 (a row-centred 5 exists).
  - `r = 0`: `L` maps one-to-one into the totals part `M` (dimension 6), so `dim L = 6` only if
    `L` is the graph of a linear map `M → DC`. To prove: no such graph is level.
  - `r ≥ 1`: turn the searches into proofs. First get an `r = 2` search that finds the known
    5-dimensional `r = 2` spaces more than 1 time in 260; for `r = 3`, first settle whether any
    5-dimensional level space has `r = 3` (0 found in 260).
  - Observed, not proved: every 2-dimensional DC level space found (120 of 120) has row and column
    spaces of dimension 2 and generic rank 3; every 3-dimensional one found (11 of 600) has a zero
    row or a zero column; every 5-dimensional level space found with no constraint (29) has
    `r = 0`. The first-order extension direction of the L_gct_197 space (a row-constant matrix)
    fails at second order.
  - Scripts, logs and calibration: `research/l-gct-086/`.
- The `2n − 3` families (hook, U, X): level for every `n` (exact check `n ≤ 7`), and maximal
  beyond `n = 5` (exact at `n = 4, 5`). At `n = 3` there are also complex level lines, for example
  `Aᵢⱼ = uᵢ − uⱼ` with `u = (ω, 1, ω²)` (`research/l-gct-086/checks/level_spaces_086_check.py`).
- The permanent of a single cycle (`w₁ + w₂`).
- Row and column rescaling `A ↦ D₁AD₂` leaves `per/bethe` and `ad/bc` unchanged (hand proof:
  both `per` and `bethe` gain the factor `det D₁ · det D₂`). Not in Lean.
- Owner's choice: whether to open a PR to the open-goat record with Theorems A and B.
- Note on the equality case: it is a condition on `M(A)`, not on `A`. `J₂ ⊕ J₂` with one extra
  entry at row 1, column 3 has `per = 4`, `bethe = 1` (ratio `√2⁴`) but does not split. A line in
  one session's chat gave the wrong condition ("every plaquette zero"); `J₄` (ratio 2.9596 < 4)
  and `[[1, 2], [2, 3]]` (1.75 < 2) refute it. No file held that line.
- The block in the boundary's own unit `[[1 − h, k·r], [k·r, 1 − h]]`, `k = 1/m`: `bethe = baseNorm²`
  and `per/bethe = 2` exactly on `r = m(1 − h)` at every slope (hand check; *candidate*).

### From obelisk-v5's pages (obelisk-v5 main `cfbdb4f`, private)
All of these need a field law, a metric or a host, which v6's invariants do not give. Grades are
v5's: *proved on paper*, *computed* (arena hosts or continuum, replays in obelisk-v5 `arena/`).
- Single-port ceiling (*proved on paper*; classical: Stieltjes, Cauer, Gantmacher–Krein,
  Gauss–Radau, *cited*): one reciprocal port with a zero atom is reproduced by a positive chain
  of `⌈k/2⌉ + 1` nodes (equal heat reads) or `k + 1` (any `k` linear reads). Lean core:
  `Readings.Ceiling`. A block chain (block Lanczos, hand proof) also covers different send and
  read sites, so those separate the grid host only from a restricted rival class.
- Two-site cell (*computed*): drive one setpoint, read the other; some cells have non-real
  transfer zeros on every connected host (`−4.382 ± 0.519i`, `−1.019 ± 0.303i` on `Cone3D(4)`,
  pads 1→2). Positive chains and trees with point pads have only real zeros. Flat sheets share
  it, so it shows "not 1-D", not "cone". Next: a declared planar-network rival class
  (Curtis–Ingerman–Morrow) or a two-port ceiling.
- The coupling at `A` as one family (*computed*): conductivity contrast `κ` keeps a
  non-integer exponent that moves with `κ` (slope 1, sector one: 0.892739 at `κ = 2`, 0.726275 at
  `κ = 100`); a finite contact conductance flows to the sealed exponents (crossover at `ρ ~ R`); a
  bounded δ flows to welded; the scale-free `c/ρ` gives 1.1438 at `c = −1` and turns complex past
  `c* ≈ 0.337`. Near the weld, three sector exponents tell δ, series resistance and contrast apart;
  the three-sector invariant tends to 5/6 near equal conductivity, between 5/8 and 10/9.
- Sealed exponents at slope 1 (*computed* four ways; Kondratiev, Kozlov–Maz'ya–Rossmann, *cited*):
  interior `m = 0, 1, 2`: 4.40533, 2, 3.63324; exterior: 3.61178, 0.72179, 1.77561; flat 2, 1, 2.
  Interior `m = 1` is 2 only at slope 1 (*proved on paper*). *Candidate, possibly new*: slope 1 gives the only
  circular cone with a nonconstant harmonic-polynomial sealed mode of degree ≤ 2. With a fixed-value
  top face, sector one gives 2 for sealed and welded alike.
- Sealed fold memory (*proved on paper*, smooth): the fold-safe class is the functions of distance
  from `A`, constant at the outer face; only constants off slope 1; a nonzero δ contact leaves only the
  zero drive. Energy ratios 27/1445 and 133/7481 on all three hosts. v5's decisions 6–7 hold for
  the amplitude (Rogers–Pitman) fold only; under the volume-weighted fold, weight `r²` still leaks.
- To prove: the sealed pooled cone–flat gap 0.0028389 is positive.
- Grazing: the echo's `k^(−1/4)` is the law of grazing `A` (a 50° cone gives the same), not a slope-1
  signature (Babich–Dement'ev–Samokish–Smyshlyaev 2000, *cited*). Lead:
  `Δθ_graze(α) = 2π − 2 arccos(−cot²α)` reads the half-angle without depth; needs a frozen test.
- Did not survive in v5: `α` as a cone effect; the counts 19/71/271 as a fingerprint; the
  scan-line kernel as an effect of the point `A`; the sealed cylinder as a rival.
- Write, reset, return (*exact at stated size*): the unwritten cells 12 and 34 read opposite
  preferences on the grid host; held-out prediction of a fifteenth write; the native bulk cap (0 against
  ≥ 1/3888) is erased by every instantaneous endpoint-port host. The four-bin opposite signs
  vanish at 8, 16, 32 bins.
- v3's one sealed matched-rival memory test (`hysteretic_relation`) failed: Kalman and echo-state
  rivals won 5 of 5. v3's `gradient_budget_probe` predicts exponent 1 on the grid host, 0 on the
  cylinder: not pre-registered.
- v5's decision menu (items 1–23: contact, clock, isotropy, `A`, top face, body, direction on Γ,
  continuation past `A`, zero weight, measures, instruments, the comparison rule, nonlinear or
  active laws, noise, what counts as interaction): obelisk-v5 `decisions.md` (private). Nothing there
  is picked.
- Unmerged v5 branches (results pending ratification in v5; all on GitHub in obelisk-v5):
  - `codex/return-identification`: a four-pad rival matches every isolated two-pad sweep but
    moves the joint current contrast from −1/3 to −2/5 (the missing reading is a mutual
    conductance); a signed four-bin pairing contrast on the boundary, strictly positive on the grid host under
    the homogeneous normal-dipole law and zero at leading order for flat sheets and cylinders with
    remote grounded outer faces; the opening of the grid host from two pads on the boundary; one empty-pad calibration fixes
    a uniform contact stiffness. The blind trial's coarse-to-fine forecasts failed.
  - `codex/capacity-blind-run`: blinded capacity dry run at four bins; settling qualification
    caught both slow-ballast controls; both cone hosts exceeded the connected interval.
  - `codex/one-pulse-thermal-cut`: an all-time upper bound for a calibrated connecting path and a
    lower bound for separated pads; one remote thermometer separates connected from sealed with a
    sharp minimum heat budget (insulated model).
  - `codex/old-pad-exterior-ceilings`: a passive exterior skin reproduces every raw return of the
    switched positive-contact model; ceiling 3.000001 per unit heat at either pad (16, 32 bins).
  - The encounter loop (*computed*, 5 December; unreviewed). Two results on one task (one unknown
    qubit; whether X or Z is wanted is told only after the write). They use different hosts and
    different baselines, so both can hold, and neither shows a cone host beating coherent memory.
    Both are simulations. The memory baseline of (2) keeps its coherence while it waits: storage
    dephasing and loss are not modelled, so the negative holds only against an ideal memory.
    (1) First: on the equal-half cone host, one selected policy scores 75.13 % against the 75 %
    ceiling for measuring early and keeping one classical bit. The same file names an ideal intact
    quantum memory (85.36 %) as the stronger rival (`backup/codex-encounter-loop-20261205`,
    `arena/encounter_loop/README.md`). (2) Second, citing (1): on MonotoneNull (not a cone), with
    13 noisy simulated devices, ordinary coherent two-mode memory (83.18 %) won all 2,496 matched
    accuracy/resource comparisons. No cone host was in that matched comparison. At 2,000 calibration
    counts every native fit there beat the 75 % early-measurement ceiling. (2) is in the owner's Codex research folder
    (`2026-12-04-obelisk-loop/MATCHED-COMPARISON-VERDICT.md`), not in any commit.
  - `codex/four-block-pairing` (pushed 7 December): the four-block odd ℤ/4 gluing codes, 935 orbits,
    7 with perfect matchings in both chiralities, and a boundary-pair join. Only the
    supersymmetric stratum had a fresh reviewer.
  - `codex/edge-parity` (pushed 7 December): walk parity for cube and strict mirror edges, now
    `Obelisk/Readings/EdgeParity.lean`.
  - `backup/codex-encounter-loop-20261205` (unreviewed snapshot): a direct four-pad imprint
    survives write/reset/hold/return on all eight hosts but loses to a calibrated immediate
    receiver; one open cross probe reveals the hidden coupling bit; cone hosts keep more history
    directions than flat ones (44 against 24) but a small generic receiver dominates; a balanced
    four-mode encoding keeps 8/9 of the input after one write/reset on every host.
  - `backup/codex-setpoint-ports-20261205`: a later snapshot of `codex/return-identification`.
  - `claude/foundations`: a record of the owner's earlier statements and a 19-item ballot of
    standing labels, unsettled. v6 takes none of them.

### From obelisk-v3's open pull requests #16–#22 (notes on private obelisk-v5 branch `archive/v6-private-notes-20261207`; not merged in v3)
v3's geometry, not the locked invariants. Agent work of 5 December; none reviewed.
- #19: on either hemisphere, v3's Mapping A is a volume-preserving bijection from the Bloch
  half-ball onto the cell domain; Hilbert–Schmidt qubit states push forward to uniform volume, two
  to one. *Computed* (Jacobian check). Same family as `Readings.VolumeLaws`.
- #20, the fold-bit theorem: Mapping A is the quotient by `τ(ρ) = XρᵀX`; the forgotten bit (the
  sign of `z`) has accessible information exactly `f(D)` for every measurement (*argued*:
  Levitin); many-copy rates factor into a radial part and a vertical part,
  `Tr ρ^s τ(ρ)^{1−s} = 1 − D² G_s(r)`. Not the fold of `Analysis.FoldBit`, which removes the `X`
  component instead.
- #22: one involution `g ↦ −g` explains three sign ceilings (gauge: blind; time reversal: the
  sign is the arrow of time; reflection: the sign is the even–odd dependence); cost law
  `f(T) ≤ I ≤ f(√(1−F))` (*argued*). Sealed real-data test (USGS, 19 sites): *mixed*, as forecast.
- #18 and #21: in `(log r, log D)` the rescaling toward `A` is a translation, the swap a mirror, and they
  commute: the symmetry is `(scalings) × ℤ/2`, not dihedral. Now in Lean:
  `archive/ObeliskArchive/V3/Canon/LogChart.lean`, `archive/ObeliskArchive/V3/ApexLadder.lean` (ladder
  periodicity, Mellin dilation). Not in Lean: the Mellin–Poisson law and the hiding bound (a
  summed readout sees the phase at `A` only at about `e^{−π²/ℓ}`), *computed* to `5e−14`.
- #17: one *computed* result besides the figures. After evolution under v3's `H_A`, the intensity
  on the axis near `A` follows `I ∝ ρ^{−2.06}` over three decades (slope −2.07 and −2.06 at
  `u = 0.15, 0.3`), which matches `|g|²` for the mode at `A`, `g = χ(ρ)/(Ωρ)`. The evolved state is
  ill-conditioned (it differs between two machines), so no cell fraction is claimed.
- #16: tooling checks of v3's engine (gradients, rendering, a Fock-space check). No result.
- A claim made in a 4 December session and in no repository: for the Bures measure, the reference
  diffusion is Brownian motion on `S⁴` projected to the Bloch ball, so purity has codimension 2 and
  is never reached. *Not checked.*

### From Will's Mac folders (sweep of 7 December; archived on obelisk-v5 `archive/mac-folders-20261207`)
Notes found only on the Mac (Downloads, Documents, Desktop, Developer). Agent work; none reviewed.
Paths are under `tree/` on that branch.
- Order 3 (`Downloads/order3-contextuality-holonomy.md`, v3-era): pairwise data is blind on three
  sites. Three finite cores are now in Lean, `ObeliskV6/Cocycles/OrderThree.lean`: the pairwise
  marginal map on `{0,1}³` has kernel exactly the parity line; three fair bits and a XOR triple
  have equal pairwise marginals; the 3-cycle sign product is gauge-invariant and a cycle with
  product `−1` cannot be gauged trivial (ESTABLISHED LITERATURE: Abramsky–Brandenburger; Toulouse).
  Not in Lean: the double-commutator holonomy term, `κ₃ = 1` bit, surface-code weight 3. The
  note's rule "every lab test must work at order ≥ 3" was a v3 proposal and is not adopted.
  *Open:* whether the pairing question of `Readings.SetpointPairing` (equal one-body records) is
  decided by order-3 data.
- The folding defect on an axisymmetric grid (`Downloads/Folding Defect on an Axisymmetric
  Grid — Research Report.md`, 4 Dec, exact sympy checks in the report): the recurrence is the
  Krall–Frink Bessel recurrence; `Af = fAᵀ` is Taussky–Zassenhaus; `B = 0` is Kemeny–Snell strong
  lumpability (ESTABLISHED LITERATURE). The continuum kernel of `B` is the functions of the
  spherical radius, which agrees with v6's "fold-safe class = functions of distance from `A`"
  above. On the grid: dark modes lie on an algebraic hypersurface in the weights `q`; at `n = 3`
  it is exactly `Δ²q = 0` (*computed*, exact gcd). Sign-definite discrete curvature of `q` forcing
  `ker B = constants` has a **hand proof** for every `n ≥ 3` on the equal-half split-diagonal
  stencil (v5 `origin/main:reviews/research-frontiers/folding-dual-proof.md`, 4 Dec, re-derived
  independently in `folding_dual.py`): pass to currents on the unit-square faces, where the face
  form is `xᵀKx = Σ_{i<j}(tᵢ − tⱼ) x_{ij}²` with `tᵢ = q_{i+1} − qᵢ`, definite when the slopes are
  strictly monotone; affine `q` leaves `1 + ⌊(n−1)/2⌋` dark. "Not affine" is not enough for
  `n ≥ 4`. **Next:** show the Downloads report's single-diagonal model is the same operator as the
  equal-half model, then put the face identity in core Lean; its faces are the 2-cells of
  `Readings.IntervalCochains`. The dimension count rules out full rank in the single-diagonal model.
- Cone-shadow audit (`Downloads/Product-Projection Dynamics and Cone-Shadow Audit.md`, literature
  audit): the Hilbert–Schmidt shadow of qutrit states is a circular cone of slope `1/√3` (30°),
  self-dual about the centroid `I/3`; self-duality about its vertex needs slope 1 under the
  Euclidean pairing (ESTABLISHED LITERATURE: Goyal et al.; Bengtsson–Weis–Życzkowski; Zhou–Chen).
  By `ScaleGauge`, which slope is self-dual depends on the unit that pairs height with radius, so
  this is a statement about that pairing, not a reason for slope 1. The audit found no published
  link between relative-entropy projection onto product states and reflection in a Lorentz cone.
  Also: continuous-time local generators keep product states; synchronous discrete-time mixtures
  make correlation at every finite step (Guo–Bai–Du–Li 2014).
- Fourth complex mode (Perplexity briefs in Downloads; the bracket is from turn-master-1
  `VON_A127`): v3's full-pair objective has `10.001174053854020 < F₃(3) < 10.001174053854021`
  (*computed*, reviewed in that session). `F₄(3) = F₃(3)` is **proved in v3**, by hand with
  replayed rational and outward-interval certificates and an independent audit marked PASS (v3
  `origin/main:theory/acquisition/eta3-four-mode-equality.md`, status proved-theorem; audit
  `reviews/20261124-eta3-four-mode-equality-audit.md`; canon ruling R-048, 24 Nov): the fourth mode
  adds nothing, and equality forces an unused fourth eigenline. Not in Lean. **Next:** port its
  certificate bundle (`engine/coherent_bridge/certificates/eta3_four_mode_equality/`) to `engine/`
  with its five replay scripts in the gate.
  The full-pair ceiling itself is in `archive/ObeliskArchive/V3/Acquisition.lean`.
- v3 engine audits (`Downloads/l2-l3-realization-audit.md`, `noisy-memory-contract.md`,
  candidate models): in v3's engine the activation reading never used `A` (two axioms gave
  identical activations), and the memory write and the activation reading used different notions
  of an active cell when footprints overlap (share 0, write term 0.062). The noisy-memory note
  separates a moment-driven memory (no chance switching) from a sample-path memory and gives
  finite-horizon retention bounds. Both concern v3's engine, not the invariants.
- Acoustic bench (`Downloads/obelisk-exterior-evidence/`): a frozen physical protocol. Its runs
  record no capture or an invalid capture (9 of 24 timing marks). No physical result exists.

### From quantum-obelisk and meridian (read 7 December)
- quantum-obelisk (`claude/nice-mayer-kr5tpr`, `physics/stochastic_kw.py`): the lattice
  Kramers–Wannier defect on a periodic Ising chain. Now exact in Lean for 3 and 4 sites,
  `ObeliskV6/Fusion/KramersWannier.lean`: `D†D = 1 + η`, `D` kills `η`-odd states,
  `D² = (1 + η)T`, `[H, D] = 0` at criticality (ESTABLISHED LITERATURE). `|D|²` is uniform, so the
  stochastic shadow of the defect carries no single-time information; exactly there its shadow
  process is indivisible (`Bridges.DefectShadow`), so the information is in the lag. The same file's Barandes check (a
  unitary's `|U_ij|²` gives a stochastic map that is indivisible only for some time pairs) is
  *computed* for one qubit only.
- quantum-obelisk (`physics/lightcone_phi4.py`): a light-cone box scheme for 1+1D `φ⁴`, second-order
  convergent; the discrete stress-energy flux is not conserved cell by cell (`O(h²)` residual).
  *Computed*. No link to the invariants is claimed.
- quantum-obelisk (`claude/great-carson-90rwii`, `notebooks/sharp_bounds_notebook.py`): corrects an
  earlier sharp-bound claim. The resolvent-kernel supremum tends to `π`, not
  `((1 + √2)/2)²`. *Computed*; the earlier claim is in no repository read so far.
- meridian (`MEANING.md`, `notes/`): ArkenOS's orienting board of October–November, not Obelisk
  mathematics. Its 1,269-file
  `collection/` was not read file by file.

### Empirical tests in obelisk-v2's lab (21–23 November; never merged)
The code is on obelisk-v2 branch `archive/mac-local-20261207` under `tree/lab/`; the results
were found in Codex's session memory (obelisk-v5 `archive/mac-agent-folders-20261209`,
`tree/.codex/memories/MEMORY.md`). All *computed*, by agents; none reviewed.
- One-sector L3 census (`lab/one_sector_census`): an 8-sector ring, weights in `{0, 1/8, 1/4}`,
  four opposite-pair sums and one addressed local return, over all 4,801 ambiguous
  configurations with equal probe budgets. Adaptive choice recovered L3 in 1,046/4,801; fixed
  probes 305/4,801. A matched Bayesian policy with the same access tied on all 314 signatures.
  126 signatures (2,455 scaffolds) can never be resolved with one address.
- Operativity reading (`lab/operativity_readings`): a valid zero reading is evidence; a blocked
  reading is not (prior union `0` then local `+1` settles at `(3/7, −1/7)`; blocking the union
  gives `(1/2, 0)`). In a Gaussian realisation the matched Bayesian solver ties the feedback
  loop, so any advantage has to come from what is acquired, not from inference.
- Disjoint-patch feedback loop (`lab/constraint_field`): local relaxation equals sequential
  Gaussian conditioning (46 checks, largest gap `5.4e−10`).
- Oxford battery inverse (`lab/battery_inverse`): six voltage readings, five unseen cells, 150
  discharges. Field ensemble RMSE 9.71 mAh against 13.82 conventional; cell-level sign-flip
  `p = 0.19`. The gain follows the charge-based representation; removing the cell-overlap term
  moved 9.71 to 10.28, and a conventional solver given the same constraints reproduced the field.
- IANA time-zone replay (`lab/alpha_research`): v2's cone-certificate procedure tied an
  ordinary interval reconciler (6,589 range calls each). The remaining headroom over a simple
  historical learner is at most 3.9%. That review found evidence for feedback under overlap and
  for higher-order observability.
- No hand-inserted cone term beat matched rivals; this does not test emergent geometry.
- Cross-check against the v3 ledger. obelisk-v3 `lab/PRIOR_RUNS_LEDGER.md` (also on its branch
  `archive/mac-local-20261207` at `tree/lab/`) lists 42 v1/v2 suites whose fixtures it holds and 10
  rows taken from Codex transcripts whose fixtures it does not hold. The battery figures above
  (`13.82 → 9.71 mAh`) are in the second group (row 47, marked unverified there); its own
  `battery_inverse/` row (row 4) records a null. Not re-run here. The same ledger records three
  mechanism suites as passing that the list above leaves out: `boundary_babbling/` (mirror
  spin-echo, 83.9% against 3.5%), `complement_acquisition.py` (29/29) and
  `constraint_field_reference/` (61/61). Those are ledger entries, not results of this repository.
- How to read these tests. In Obelisk the geometry is not a part added to a model: it emerges from the
  fields, the boundary and the setpoints, and it constrains the system. These tests
  instead inserted cone terms by hand and asked what each term adds to accuracy (an ablation). A
  null result there says nothing about the emergent geometry. *Open:* tests that derive the
  geometry from the invariants and measure what it forbids or forces, not what a hand-inserted
  term adds.

### Candidate laws from obelisk-v1 to v3 (each answers an open choice; none is forced)
- The qubit chart (v3 `Lenses/QubitChart.lean`, no Mathlib): squared coherence `= d·(r + D)`;
  full dephasing lands on the radial setpoint; the vertical setpoint encodes purity; rescaling toward `A`
  is depolarizing. `Analysis.FoldBit` uses a chart of this kind.
- The positive-matrix cone (v1 `ConeStateSpace.lean`, v3 `StokesMatrix.lean`): a point is in the
  closed region `C` exactly when `½[[t + z, x], [x, t − z]]`, `t = 1 − h`, is positive (`Readings.MatrixChart`
  has the determinant form). The two pictures meet through the mirror: a cell's squared coherence
  `(r² − D²)/4` is its mirror partner's determinant.
- The one-bit setpoint ledger: returned + lost + mixedness = 1 bit (rests on the chart).
- The native lobe profile (two peaks at the two setpoints); it fills only `r ≤ 2(1 − h)`.
- The square-root join `B = Q√G` for contact and clock (v3 `PolarBridge.lean`).
- The extension at `A` with one real parameter `α`: no bounded internal term changes `α`;
  rescaling toward `A` acts as `α ↦ α/c`. Every interior and boundary point carries the same family, so
  `A` is not special in having it, and a finite `α` is not a heat law in the declared volume.
- Mediated memory M1–M5 (stiffness `F − B H⁻¹ Bᵀ`; a write is readable at the same port exactly
  when `Bᵀ v ≠ 0`), reflection memory R1–R3 (one involution out and back needs exactly
  `rank(I − Q²)` hidden coordinates; R1 in v3 Lean), the reciprocal constraint field (its settled
  state is the Kalman posterior).
- Wedge landing (v1 `ShadowKernel.lean`): now **proved** in `Readings.IntervalCochains`
  (`shadow_running`, `shadow_kernel_iff`), with the two landings together blind exactly to the
  squares (`both_landings_iff_squares`).
- Three rings and Berry curvature: windings `0, +1, −1`; needs a declared orientation.

### Obstructions already found (recorded so they are not rerun)
- **Square holonomy trace without link calibration.** Scaling a shared port vector by `μ ≠ 0`
  (`Bridges.TransportScale.transportMu`) cancels out of the triangle's quarter-turn curvature
  (`triangle_sq_mu`: `H² = −1` for all nonzero link scales `(μ, ν, ρ)`), but changes the four-cell
  square's trace: on the rational ports `(1, 0), (0, 1), (1, 1), (1, −1)` (consecutive brackets
  `1, −1, −2, 1`), scaling the first link gives `trace2 = 5/2` at `μ = 1` and `trace2 = 2` at
  `μ = 2` (`square_scale_moves`). Four-cell curvature requires either the vector calibration `μ = 1`
  of `PortTransport` or a link-scale gauge ratio.
- **Shadow thresholds and kernels without squaring.** Return indivisibility (`idT → shadow → idT`)
  holds for every even positive-off-zero entrywise weight `IsShadowFn f`
  (`Bridges.ShadowFunction.shadowF_return_indivisible`), but the `Rep(S₃)` shadow kernel and the
  interior rotation's step-to-step divisibility threshold genuinely require `|·|²`: under
  `fAbs(x) = |x|`, `shadowF fAbs 3 repS3Mat` sends `(1, 1, −2)` to `(1/12, 1/12, −1/6) ≠ 0`
  (`repS3_kernel_depends_on_squaring`), and under `fPeak` (`10` at `±4/5`, `x²` elsewhere) the
  step `(12/13, 5/13) → (4/5, 3/5)` fails to divide (`rot_divides_depends_on_squaring`).
- **Two-setpoint admissibility as a Lagrangian condition.** Under
  `FormBoundary.Reads p x z`, `TwoSetpointAdmissible p` is the positivity pair `0 ≤ h ≤ 1 ∧ StateOK x z`
  (`Bridges.TwoSetpointForm.twoSetpointAdmissible_iff`), not `D(p)` admitting a Lagrangian line:
  `(r, h) = (1/2, 1/4)` is admissible with `4 det D = 5/16 > 0` and no Lagrangian line
  (`admissible_not_lagrangian`), while `(r, h) = (5/4, 1/4)` has `4 det D = −1` and rational
  Lagrangian lines yet fails `StateOK` (`lagrangian_not_admissible`). What holds instead: each of
  the two projected setpoints has `det = 0` (rank-1 boundary form), and admissibility requires both
  projected setpoint forms to be positive semidefinite (`InCone`).
- **Generic Riemann curvature from port-to-port transport.** Any transport carrying the ports of one
  cell onto the ports of the next has holonomies that keep the base cell's port set
  (`Bridges.PortStabiliser.compose_keeps`), so what it produces is decided by the port count.
  **What it gives**, positively: exactly the algebraically special Petrov types, with the cells' ports
  as principal null directions. Two ports: type D (`PortStabiliser.two_fixed_diagonal`;
  `Bridges.AbelianStokes.even_cycle_is_boost`, `Bridges.CycleHolonomy.even_cycle`, `odd_cycle`);
  one port: a shear, types II, III, N (`PortStabiliser.one_fixed_parabolic`); three or more ports:
  flat up to a finite twist (`three_fixed_scalar`, `cycle_three_scalar`, `swap_three_scalar`). The
  shape is that of Goldberg–Sachs (the ports as the shear-free null congruence). Frame transport with
  fixed cell frames is flat outright (it telescopes, `Analysis.TransportRobustness.gauge_path`).
  What it rules out: generic type I curvature from any port-to-port transport.
- **The triangle's quarter turn fixing Newton's constant.** With Regge's action per hinge
  `Aε/(8πGħ)` set to one bit per crossing cell, `A/(Għ) = 8π ln 2/ε`, while the entropy side gives
  `4 ln 2` per cell (`CutBits.quarter_iff`). The quarter turn as a deficit `π/2` gives `16 ln 2`
  (factor 4); the triangle's rotation on the forms, `π` (`PortTransport.triangle_sq`,
  `SelfDualHolonomy.triangle_on_forms`), gives `8 ln 2` (factor 2). Two triangles per crossing cell
  (two crossing words, `AreaLawN.area_law_half`) give `ε = 2π` and exactly `4 ln 2`, but that is the
  conical (Euclidean) form of the same entropy, whose period is Bisognano–Wichmann's `β = 2π`: a
  consistency with the `2π`, not a second `G`. What is open: an independent curvature–energy law in
  cell units.
- **Loop size fixing the area per crossing.** No holonomy of the transport between cells sets the
  unit of area: the square's cross-ratio has degree `0` in every port
  (`Bridges.CutHolonomy.cross_scale`), and every holonomy commutes with the rescaling of a cell's
  forms (`Bridges.CutHolonomy.hol_commutes_scale`), while the area of a cut scales with the cell
  scale squared (`Analysis.Information.CutBits.cutArea_rescale`). So the `2 log 2` Planck areas per
  crossing word of `EntanglementEquilibrium`'s matching cannot come from holonomy, whatever the loop
  size. What is open instead: a datum with a scale (the trace normalisation of target (ii), or the
  `2π` of T3 through the first law).
- **A Tambara–Yamagami swap defect over Q₈ × ℤ/2.** No defect whose odd sector is `2Vect`
  extends `C = 2Vect^ω_{Q₈×ℤ/2}` by the swap. Décoppet–Yu's Prop. 5.3.4 needs `H` and `gHg⁻¹` to
  factor the 16-element group exactly, so `|H| = 4`, but every subgroup of order 4 contains
  `(−1, 0)` (`Bridges.SwapExtension.order4_contains`, `ty_route_closed`). The witness is `(−1, 0)`.
  What is open instead: the extension with a larger odd sector (`Bridges.SwapExtension`).
- **A blind 4+1D anomaly on Q₈ × ℤ/2.** No class of `H⁵(Q₈ × ℤ/2; U(1))` is missed by every
  abelian subgroup. By Künneth, `H⁶(Q₈ × ℤ/2; ℤ) ≅ (ℤ/2)⁶`, and restriction to `⟨u⟩ × ℤ/2` acts
  componentwise, with every component seen. In particular `ω ∪ a` is zero: it is `4u ⊗ e` in
  `ℤ/8 ⊗ ℤ/2`. Witness: `4u ⊗ e = 0`. What is being tried instead: `Q₈ × ℤ/8`
  (branch `sandwich-fix`, not yet compiled).
- **Galois cohomology of 𝔽_q(t) in degree three.** The field `𝔽_q(t)` has
  cohomological dimension 2, so its Galois cohomology vanishes in degree ≥ 3 and cannot itself carry
  the anomaly. The source that works is the cohomology of the finite Galois group: the field supplies
  the characters and their carries, and the anomaly sits one degree (or two) above, as in
  `Bridges.KummerAnomaly`.
- **A mirror object over the Klein datum.** A mirror object over the Klein datum with a `Vect`
  unit, the first item of the target T4, does not exist. The witness is
  `Bridges.MirrorTwoCategory.mirror_moves_pi`: the swap does not preserve `π`, since
  `(swap*π − π)/2` is not a coboundary over `ℚ/ℤ`. So the mirror is not a symmetry of `2Vect^π_K`,
  invertible or not. Independently, over a `Vect` unit every simple object is invertible
  (Johnson-Freyd–Yu Theorem A, quoted in `Cited.FusionExtensions`).
  What is true, conditional on Décoppet–Yu Props. 5.3.4 and 5.3.7: the symmetric class `πₛ`
  extends to `D₈`. For `(D₈, ⟨X⟩, π̃, 0)` the conditions of Prop. 5.3.4 are computed and checked
  (`d8X_conditions`, `d8X_cocycle`), so gauging `⟨X⟩` makes the mirror a Tambara–Yamagami defect
  (`mirror_ty_defect`), with `D □ D = V_[e] ⊞ V_[Z]` (`mirror_ty_fusion`).
- **The mirror preserving the Klein datum's π.** The swap does not preserve `π = ω ⌣ σ`:
  `(swap*π − π)/2` is not a coboundary over `ℚ/ℤ` (`Bridges.MirrorTwoCategory.mirror_moves_pi`;
  detector `J` at `(X, Z)`: `0` for `swap*π`, `1` for `π`). In mod-2 terms `π = x₁x₂³/2`,
  `swap*π = x₁³x₂/2`. What is true: `πₛ = π + swap*π` is invariant, nonzero, and extends to `D₈`
  (`piS_extends`). One degree up the mirror does preserve `c₁/2` (`LadderSurface.swap_preserves`)
  and extends it (`MirrorExtension.ct_restricts`).
- **A single twist defect squaring to everything.** The mirror `e ↔ m` of the toric code has two
  twist defects, not one with `σ × σ = 1 + e + m + f`: `σ± × σ± = 1 + f` and `σ± × σ∓ = e + m` (Bombin arXiv:1004.1838 eq. (6);
  `Bridges.TwistDefects.four_classes_split`). What is true: the sum of the four classes is
  `σ₊ × σ₊ + σ₊ × σ₋`; a single object with that square has dimension 2 and is the `Rep(D₄)` line of
  `Bridges.MirrorFusion`, one level down.
- **Shared ports to force projective structure.** Shared-port incidence alone does not force the
  projective structure. Any bijection of directions induces a bijection of pairs that keeps which
  pairs share a port. Witness (`Forms.VonStaudt.incidence_not_enough`): exchanging `[2 : 1]` and
  `[3 : 1]` breaks the harmonic quadruple `(∞, 1; 0, 2)`; over the reals, `x ↦ x³` is a continuous
  witness. What holds instead: keeping harmonic quadruples forces it (`von_staudt`).
- **The angle as the duality surface's dimension.** `cos² = 1/2` is the dimension of the duality
  line one level down (`d_N² = 2`), but not of the `3+1`-dimensional duality surface: the
  analogue of `d²` in Kaidi–Ohmori–Zheng's rule is `|H₂(M₃, ℤ/2)| / |H⁰(M₃, ℤ/2)|`, which is
  `1/2, 1/2, 1, 1, 4` on `S³, L(3,1), ℝP³, S¹ × S², T³` and never `2`
  (`Bridges.SpinBoundary.surface_ratio`). What is true: the surface's square is a sum over the
  condensation defect's surfaces with `|H₂(M₃, ℤ/2)|` terms.
- **A fusion rule forcing memory between operations.** A fusion rule among channels does not by
  itself force any state to be kept between uses: each use can run on a fresh resource that is then
  discarded, and every fusion identity still holds. Witness, exact: the normalised Ising algebra as
  stochastic tables on four states, `G² = 1`, `G D = D G = D`, `D² = (1 + G)/2`, `D` not invertible,
  `1, G, D` independent; the process `1, D, D²` is divisible, joined by `D` itself
  (`Readings.Dynamics.Closure.ising_stochastic`, `ising_independent`, `ising_divides`). The boundary
  it draws: memory needs a statement about what is retained between operations (and, for
  indivisibility, the signs of the operation, `Bridges.DefectShadow`), not a fusion rule.
- **⟨XZ⟩ as a Lagrangian of the quadratic function.** With the refinement `q(a) = ω(a, a)` that
  `ω` gives, `⟨XZ⟩` is not a Lagrangian: `q(XZ) = 1/2` (`Bridges.OneFormSandwich.quadratic_lagrangians`).
  What is true: it is Lagrangian for the linking pairing `χ` (`chi_lagrangians`) and is the spin
  Lagrangian, the boundary that needs a spin structure; the triality that moves it preserves `χ`
  and not `q` (`cycle_preserves_chi_not_q`).
- **A duality object over the 0-form datum.** A Tambara–Yamagami-type duality object (a
  single-system defect from half gauging) over `(ℤ/2 × ℤ/2, c₁/2)` read as a 0-form symmetry in
  `3+1` dimensions does not exist: Shao (arXiv:2308.00747, eq. 6.8) requires `q = (d − 2)/2`, and
  `q = 0`, `d = 4` fails (`Cited.HigherDefects.zero_form_in_four`). What is true: the subgroups that can
  be gauged are the three anomaly-free ones, `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`; a duality
  object needs the group as a 1-form symmetry (`one_form_in_four`), where `χ_ω` is the needed
  identification with the dual (`Bridges.LadderSurface.chi_nondegenerate`).
- **The swap classes restricted to π₅.** No degree-5 class built from `ω` and `σ` by cup products
  and `Sq¹` restricts to `π₅` on a `ℤ/2` subgroup: the two candidates vanish on all three
  (`Bridges.LadderFive.c1_restrictions_vanish`, `c2_restrictions_vanish`). What is true: `c₁/2` is
  the one nonzero class they give, and `π₅` needs a character `x₁`, `x₂` or `x₁ + x₂`.
- **The Cartan triple as a group cocycle.** `tr(W(a)[W(b), W(c)])` on the signed words is not a
  3-cocycle of `ℤ/2 × ℤ/2` at the scale where it is not integer (`cartan_not_cocycle`). What is
  true: it is `4 ×` the product of the commutator signs of `ω` on the three pairs
  (`cartan_support`).
- **A cell's two setpoints as its two contacts.** The two contacts of an exterior form (the
  tangent rank-one forms at its roots) are not the cell's two setpoints. Witness
  (`Bridges.FormBoundary.cell_contacts_witness`): the cell `(x, z) = (1, 0)`, `h = 1/5` has radial
  setpoint `(4/5, 0)` at height `1/5`, vertical setpoint at height `0`, and contacts
  `(16/25, ±12/25)` at height `1/5`. The exact boundary: the four coincide exactly on `Γ₀`
  (`boundary_all_one`). What holds instead: the contacts lie on the radial setpoint's level circle
  and straddle it (`contacts_straddle`); the vertical setpoint is the comparison at `h_max`.
- **The swap sign as the 4-cocycle.** The sign by which the lifts `X`, `Z` fail to
  commute is a degree-2 class on `ℤ/2 × ℤ/2` (`ω(a, b) = a₁b₂`, `Bridges.SignedWords`); `π` of
  `Cocycles.Z2xZ2` has degree 4, so they are not the same class. What holds instead:
  `π = ω ⌣ σ` (`pi_eq_cup`), with `σ(c, d) = c₂d₂` the multiplier of the lift through `XZ`.
  Likewise the Klein group of `Bridges.TwoCategoryDatum` (`±1, ±Z`) is not the projective Klein
  group of the swaps (`datum_klein_not_projective`).
- **Rank strata skip codimension two.** The proposal that the rank strata of symmetric `n × n`
  forms give defects of every codimension fails: rank `≤ r` has codimension
  `(n − r)(n − r + 1)/2`, so the strata have codimension 1, 3, 6, … (for `n = 2`: the boundary
  cone, codimension 1, then the point `A`, codimension 3). Witness: `n = 2`, no stratum of
  codimension 2. What is true: the signature strata `(p, q)` are ordered by `p ≤ p'`, `q ≤ q'`
  (each is in the closure of the next by `diag(…, s, …)` with `s → 0`); codimension-2 defects
  need another source.
- **Jacobi gives no associator.** The proposal that the Jacobi identity restricted to the strata
  is where a 3-cocycle enters fails: Jacobi holds identically (`Bridges.Ladder.jacobi`). What is
  true: the Cartan 3-cocycle `tr(A[B,C])` is the degree-3 datum of three elements; it is zero on
  a star of shared ports and nonzero on a triangle (`star_triple_zero`, `triangle`).
- **Overlaps to tell the region from a cylinder.** Overlaps cannot tell the closed region `C` from a cylinder: a volume-preserving cylinder twin `(r, D) ↦ (R r/D, D³/3R²)`
  reproduces them. Geometry enters only through gradients.
- **Geometry as the source of memory.** Geometry does not force memory; endpoint-only transport is a flat cocycle.
- **Coherence from amounts alone.** Amounts alone cannot make coherence (v1 `FoldBridge.lean`).
- **The point A as a prescribed value.** A point has zero capacity in three dimensions: `A` cannot enter as a prescribed value.
- **Joining the Archimedes map to the fold.** The Archimedes map and the fold do not join.
- **Memory from hysteresis, conservation or shape.** Hidden memory is not hysteresis; conservation does not fix the boundary; memory is not from the
  shape (straightening the boundary keeps it).
- **Joint laws from pairwise tables and local charts.** A hidden site can reverse an observed loop sign; order `m` needs `m` synchronized
  coordinates; consistent pairwise tables can have no joint law; local charts do not fix joint
  states.
- **Real charts, co-moving readouts and arc averaging.** A real 3D chart cannot serve pairs of cells. The "slope 1 in Hilbert space" of an equal-norm
  isometric pairing is not the boundary's. A model whose modes live only inside has no mirror
  operator. A co-moving readout cancels the law it reads. Statics do not fix memory. Arc
  averaging kills harmonics. The fold forgets at most one bit.
- **One-cell readings to tell the region apart.** Every reading of one cell's two setpoints is a function of the cell's two eigenvalues, so no
  one-cell reading can tell the closed region `C` from anything else. The sealed cylinder rival was the closed region `C` itself.
- **Spectrum of axisymmetric fields on the boundary.** Axisymmetric fields on the boundary are isospectral to a flat disk of radius `√2`.
- **A partner split that makes the fold Markov.** No positive partner split makes the fold Markov; the residual is a difference of
  inverse-square potentials; the two ways out are weight `r²` and angular order `1/2`.
- **Fold theorem with a no-flow hypothesis.** An earlier fold theorem used `r = 1` as a no-flow hypothesis; that hypothesis puts in a sealed outer face, so
  the proof does not stand as written.
- **Pairing information as a non-invertible label.** With pairings read as configurations of cells (as the Lean invariants define them), pairing
  information does not need a non-invertible label: two admissible preparations with the same
  endpoint record differ in pairing, with no label (`Readings.Counterexamples`,
  `fourBin_paired_pooled_witness`, on the flat slice, where the joint test `x·y` separates them;
  general case on the cells: `Readings.SetpointPairing`). `Readings.NonInvertibility` equates "pairing information" with
  "non-invertible label" only for pairings read as vectors of a fusion space. Which reading
  Obelisk uses is open.
- **Rotation without a directed term.** Boundary-cone dynamics of 12 November, a v1-era model of opposed groups on a cone, not the v6
  invariants (claude.ai documents "Obelisk Part 3" and "Part 4", with `obelisk_testbed_v2.py`
  and `v3.py`; in the owner's Claude data export). The run outputs in the chat show no rotation
  without a directed term; the count of 215 runs is from the chat's summary and was not
  recounted. With no directed term, a contested seam did not rotate around that cone. It pinned, or it went around
  about once and the system collapsed. Rotation needed a directed bias (threshold 0.3 to 1.0). So
  attention moving away from exhausted seams does not by itself drive a cycle in that model.
- **Heat and information flow as class functions.** Seam heat and information flow are not functions of the cohomology class (classical cochain
  model on `(ℤ/3)³`, 8 December; float; computed in an arkenOS session on private obelisk-v5 and not
  re-run here, except the rank). `δ : C² → C³` has rank 6 over `ℚ` and over `𝔽₃` (re-checked,
  exact), so a class has `3⁶ = 729` representatives mod 3. The odd part of the partial-relaxation
  heat takes different values on representatives of one class (from `−0.0417` to `+0.0507` between
  30 representatives of the zero class and all 729 of another), and one coboundary flips its sign
  (`φ → ψ → φ` at `λ = 0.3`: `−0.0152` to `+0.0176` under `f(x, y) = x`). The two-temperature
  information flow on the traced ends (Horowitz–Esposito, one-way form) also moves inside one class
  (`−0.0932` to `−0.0265` under the same coboundary at `β = (1, 2)`) and is zero at equal
  temperatures. The loop sum is a class function, and it cancels on return. This is the route
  `AGENTS.md` closes as "coboundary-variant classical cochain seam-heat averages". Not ruled out:
  an observable of the class that is neither this heat nor the loop sum.
- **The product law from reversible transport.** Reversible transport does not give the product law (9 December). The arena generator is
  reversible against the cell volumes (`exact over Q at sizes`, `Cone3D(n)`, `n = 2..8`,
  `g = 0, 1/4, 1`; `check_detailed_balance`), so `diag(1/vol)` is an inner product in which `L` is
  self-adjoint. That inner product is on functions of cells, whose product is pointwise: with three
  or more cells the square of a general `x` is not in `span(e, x)`, so it is not the quadratic law of
  `Analysis.Substrate`. The carré du champ of the host returns the conductance-to-volume ratios that
  were put into it (`2(k + 1)/(2k + 1)` radially, `1` vertically), so reading equal scales off it is
  circular. The host sees the cross-section only through the ring weight. So the cross-meridian
  bilinearity that `Analysis.Substrate` assumes cannot come from this transport; see the scope note
  under "Readings in Analysis" and `no_bilinear_mul_for_l1PlanewiseSquare`. (The pointwise-product
  and carré du champ steps are an arkenOS paper argument of 9 December with exact checks at
  `Cone3D(3)` and `Cone3D(6)`; only the reversibility is re-checked here.)
- **Held-out wins over matched rivals.** Empirical: no held-out win over matched rivals on four comparisons (v3); cone labels lost to
  generic ones (v2); the setpoint pair tied its rotated copy; classical beat quantum 30 of 30.

- **Neutral data fixing the associator sign.** The neutral data do not fix the defect associator
  sign (`Bridges.ConeSign`). Stacking the class `abc` leaves every associator with an even degree
  unchanged (`cubic_neutral`), and so it leaves the neutral sector and any condensate in it
  unchanged. It is `−1` on three odd defects (`cubic_odd`), so it flips the odd recoupling and the
  Frobenius–Schur sign.
- **Field-exchange symmetry forcing the sign.** Exact symmetry of the two fields does not force
  the sign. `p(a)p(b)p(c)`, with `p` the total parity, is a 3-cocycle (`symCubic_cocycle`) and is
  invariant under exchanging the fields (`symCubic_exchange`). It is nontrivial on each single
  reversal (`symCubic_single`) and trivial on the simultaneous one (`symCubic_diagonal`).

- **Local tomography picking three among all spin factors.** "Two copies of the spin factor
  `V_n` are spanned by local products exactly when `n = 3`" is false at `n = 1`: `V_1 = ℝ ⊕ ℝ` is
  the classical bit, and its composite (`famDim 0 4 = 4 = 2²`) is locally tomographic
  (`Bridges.LocalTomography.spin_family_iff`: `n = 1` or `n = 3`). That count is a formula in
  `k = n − 1` and describes a composite only at `k = 0, 1, 2, 4`; what is true is the three exact
  counts below, of which only the complex one (`n = 3`) misses nothing. The cited reduction
  (Barnum–Wilce) assumes a qubit, which is `V_3`, so it does not select `n = 3` by itself.
  Counts of the Kronecker composite (`real_counts`, `complex_counts`, `quaternion_counts`; exact
  ranks in `engine/emergence/tomography.py`): missing `1` at `n = 2`, `0` at `n = 3`, `100` at
  `n = 5` (composite `136`, the real symmetric `16 × 16` matrices; local products `36`).

- **Shared ports gluing local round cones.** Contexts that are each round and share ports need
  not make one round cone. Witness: `U = Z ⊗ I`, `V = X ⊗ I`, `W_A = Y ⊗ Z ⊗ I`, `W_B = Y ⊗ I ⊗ Z`
  on `ℂ² ⊗ ℂ⁴`: each triple `(U, V, W_A)`, `(U, V, W_B)` anticommutes pairwise and is round, every
  edge of the context graph has an exact fair response, and there is no `W_A`–`W_B` edge; but
  `W_A W_B = I ⊗ Z ⊗ Z` commutes and squares to `I`, so the combined cone is
  `t ≥ √(x² + y² + (|z| + |w|)²)` (`engine/emergence/check.py`, `cert_shared_ports`). What holds
  instead is item 70 of the sweep: one bit on every pair, with the seed's two sectors, forces all
  pairs to anticommute (Information lane).
- **Winding from the invariants alone.** The integer winding and the infinite
  deformation module found on the real projective space of traceless matrices come from
  projectivisation, which identifies `A` with `−A` at `t = 0`; the cylinder of positive amplitudes
  keeps them apart, and on positive rays the winding and the module disappear. Witness: the
  identification `A ~ −A` itself. What holds on the corrected domain (a Klein-bottle mapping torus
  detecting the collective class, a third relative sign at the ray stabiliser) is not yet in Lean.
- **A near-one-bit average bounding the worst direction.** An average entropy gain close to one
  bit does not bound the worst-case recovery. Witness: `A = P(Q₊ − Q₋)P = diag(1, 0, …, 0)` on a
  code of rank `r` gains `1 − 1/r` bits (`0.9999` at `r = 10⁴`), yet its optimal recovery error stays
  `(1 − 1/√2)/2 ≈ 0.146`. What holds: exact one bit on a faithful state is exact (`P Q± P = ½ P`).
- **The common-memory normal-cone bound at other angles.** The edge-normal argument that gives
  BM-004's `a⁻² + b⁻² ≥ 4` (normals of a centred triangle in the unit disk avoid two cones of
  half-angle `arccos(1/(2|p|))` around the held points) does not give the three-state bound at
  other angles. Witness: reflections at axes `0` and `π/6` (holonomy `R(π/3)`), `a = b`. The sector
  argument still allows `a` up to `1`, but the true three-state bound is `a = 1/√3`
  (`𝓘 = 3a² = 1`). At `g = 0` the two cone conditions happen to coincide. What holds: sufficiency
  at every angle, `Analysis.Information.MemoryPolygon`. Necessity at a general angle needs the
  inscribed-triangle structure, not only the edge distances.
- **The classical-memory invariant as the causal action.** BM-012's pencil invariant
  `𝓘(A, B) = tr([A, B]²) / (2 det(B − A))` is not, in general, the causal action
  `L = ½ max(q, 0)` of `Analysis.Information.CausalAction` (`[A, B]² = qI`), nor `q`, nor `2L`.
  Witness: a commuting pair has `𝓘 = q = 0`, yet Finster's action on the spectrum of `AB` is `200`
  (`[[2, 1], [0, 3]]` and its square plus `I`); and the BM-012 path at `π` uniform, `s = 1`,
  `z = (1/4, 1/2)` has `𝓘 = 1`, `q = −3/16`, `L = 0`. What holds is the join
  `Bridges.Information.MemoryInvariant`: the two read one commutator square,
  `q = 𝓘 · det(B − A)`. On dualities `𝓘 = 2(1 + g)` and `q = 𝓘(𝓘 − 4)`, so the action is
  `½ max(𝓘(𝓘 − 4), 0)`. On rank-one projectors `𝓘 = tr(PQ)`, the transition probability. The
  realizable regime `det(B − A) < 0 < 𝓘` has `q < 0`. Exact replay:
  `engine/information/memory_vs_action.py`.
- **The tunnelling decay equal to the Hilbert distance.** `−log T = η` with
  `η = log((1 + √R)/(1 − √R))` (the Hilbert distance from `ω` of the state of Bloch length `√R`) is
  false for every barrier: `−log T = 2 log cosh(η/2)`, and `η − 2 log 2 < −log T < η`
  (`Analysis.Tunnelling.neg_log_bounds`). Witness: one barrier site, `E = 1`, `V = 4` gives
  `T = 3/19`, `η = 2 log((4 + √19)/√3) ≈ 3.149`, `−log T = log(19/3) ≈ 1.846`. What is true: the
  rates agree, `η_N/N → 2κ` and `−log T_N/N → 2κ` with `cosh κ = |E − V|/2`
  (`gap_distance_rate`, `gap_rate`); the gap is the exterior stratum of the step's own form
  (`stepForm_det`).

- **Predicates, rescaling and the swap forcing the chart.** These three do not force the chart:
  the curved reading `(t, m) = (d², r²)/(r + d)` rescales toward `A`, commutes with the swap, reads
  the axis as `ω` and respects every predicate, yet is not the chart
  (`Bridges.ChartForced.curved_witness`). What holds: adding compatibility with mixtures and the
  comparison with `ω` forces it (`chart_forced`).

The entries below come from the research pass of 10 December over seventeen programs (Finster,
Mannheim, Barandes, Maudlin, Friston, Hoffman, Fields, Levin, Deacon, Bach, Chaitin, Wolfram,
B. Steinberg, Woit, Freed, Schreiber, Lahav). The short list of paths and the three syntheses it
came from are in `research/thinkers-2026-12-10/`.

- **A pointed Lagrangian overlap at the harmonic angle.** No pair of transverse Lagrangians of a
  metric group realizes `d² = 2`. For `L ∩ L′ = 0` in `A`, the stabiliser states satisfy
  `|⟨ψ_L | ψ_L′⟩| = 1/√|A|` and `|A| = |L|²`. So the loop weight they realize is `d = |L|`, an
  integer, and `c = 2/d² − 1` lies in `{1, −1/2, −7/9, …}`, never `0`. This is Freed's perfect-square
  test (Freed–Moore–Teleman arXiv:2209.07471, Examples 5.27 and 5.30). The boundary it draws: the
  harmonic angle of the boundary lives on the non-invertible `TY(ℤ/2)` line, or on the space before
  doubling. Any statement that the vacuum's angle is a Lagrangian overlap must say which of the two
  it is on.
- **A perfect Lagrangian on four cells.** No Lagrangian of `(ℤ/2 × ℤ/2)⁴` is maximally entangled
  across every 2|2 cut. There are `3 · 5 · 9 · 17 = 2295` Lagrangians, and none of them qualifies,
  because no four-qubit state is absolutely maximally entangled (Higuchi–Sudbery 2000). What is
  true: a perfect Lagrangian exists on six cells (the hexacode). So "one bit per crossing cell"
  saturates on every cut only from six cells.
- **A finite Lagrangian as the Bisognano–Wichmann vacuum.** No stabiliser state is the thermal
  vacuum at `β = 2π`. Every reduced state of a stabiliser state is flat on its support. A thermal
  state at finite nonzero `β` with a non-constant modular Hamiltonian is not flat. What is true: the
  finite sandwich selects a gapped boundary condition with `β = 0` (`VacuumWords`). The `2π` has to come from
  the positive generator (`FiniteWedge.bw_iff`, `NullEnergy`).
- **The 2π from antilinear or order data.** The antilinear half fixes nothing. `J = swap ∘ K`
  satisfies `J² = 1`, `Jψ_p = ψ_p` and `JΔJ = Δ⁻¹` for every Schmidt odds `p`, so `J` and the
  `iπ` normalisation exist at every temperature. Finster's time-direction functional vanishes at
  `f = 2n`, so at `n = 1` his Lagrangian supplies no orientation either. What is true: the period is
  fixed only by positivity of the null generator (half-plane holomorphy; Borchers, CMP 143 (1992) 315).
- **An entropic arrow orienting time.** Coarse entropy does not orient the generator. Take a
  permutation `T` and a start `P` that is flat on each block of the reading. Then for every integer
  `k`, positive or negative, `S_coarse(T^k P) ≥ S_fine(T^k P) = S_fine(P) = S_coarse(P)`. So the
  coarse arrow points away from the preparation time in both directions. Wolfram's and Friston's
  arrows also vanish for block-permuting readings and for flows with no circulation. What is true:
  an orientation is a sign datum, `±J₋` (`DualityOrientation`), fixed by positive energy
  (`NullEnergy.one_sign`).
- **Unsigned frameworks as a source of memory.** No framework built from non-negative or order data yields indivisible memory, a time orientation or the `Q₈` class. A
  process whose steps are row-monomial (each row has at most one nonzero entry: monoid actions,
  Pauli-type steps, chamber walks on a face monoid) has a multiplicative shadow:
  `|(VW)_ij|² = |V_ik|² |W_kj|²` for the single `k` that occurs. So every such process is divisible.
  By Krohn–Rhodes, the reset layers of any finite dynamics are of this kind. The frameworks built
  only from non-negative or order data all live there:
  - Hoffman's Markov kernels;
  - Gabora–Bach autocatalytic closure;
  - Deacon's constraint counts;
  - Chaitin's Kraft weights;
  - Steinberg's face monoid of the meridian.

  None of them can represent indivisible memory, a time orientation, the commutator sign `ω` or the
  `Q₈` class. What is true: those all sit in group layers with a nontrivial extension class. The
  Lean statement (`shadow_mul_of_rowMonomial`) is the first step of Path 5 in the short list. It
  sharpens "A fusion rule forcing memory between operations" above.
- **Graded or degree-2 data separating D₄ from Q₈.** Neither graded-set (fusion-level) data
  nor Krohn–Rhodes group complexity separates `ℤ/2³`, `D₄` and `Q₈`:
  - graded-set data: Margolis–Saliola–Steinberg, Theorem 2.34;
  - group complexity: three `ℤ/2` factors for both.

  Zhang twists (Hazrat–Mesyan–Steinberg) are degree-2 data and cannot realize `π = ω ⌣ σ`, which
  has degree 4. What is true: the class shows only in the multiplication, the spins and the
  associators, so the Drinfeld-centre route has to compute spins.
- **Free-energy minimisation alone selecting the Ising line.** Minimising free energy drives the
  two duality signs to align, `κ → 1`. That is `n = 3`, where the response noise `1 − 1/d²` is
  zero, not `n = 4`. The duality requirement, Tsirelson saturation and the rank-one response sit at
  `κ = 0`. What is true: `{3, 4}` is the pair of extremes of one parameter. Noise is least only at
  `n = 3`, and the contextual budget `2|sin 2θ|` is largest only at `n = 4`. Selecting `n = 4` needs
  the two reciprocal dualities as input. The conical boundary sits where the alignment noise is
  greatest.
- **One CHSH ceiling for each level.** There are two, and both are correct:
  - `2√(2 − κ²)` when both parties' settings are tied to a pairing;
  - `2√(1 + √(1 − c²))` when only one party's settings are, with the Bell state.

  They agree only at `c ∈ {0, ±1}`. Witness at `c = −1/3`: `2.7487` against `2.7877`. Every
  statement of the CHSH value at level `n` must say which parties are constrained.
- **Fisher length as the distance to the boundary.** Fisher length along a cell, `arcsin m`,
  reaches the boundary at the finite value `π/2`. The Hilbert length `2 artanh m` diverges there
  (`HilbertDisk.hilbert_eq_dmax`). So a Laplace or Gaussian treatment of a Markov blanket puts the
  boundary at a finite distance and loses the horizon. Rapidity is the length to use.
- **Privacy as "only apparent" in general.** Lahav's claim that frame-relative privacy is only
  apparent holds on `Cone3D(n)`. There the blind space is `0` and the privacy depth of a plaquette
  is its order-distance to the seal, plus one. It fails on `FlatMeridian(n)`, where `n²` dimensions
  stay blind for every number of steps (`flat_blind_iff_ker_R`). The boundary: privacy belongs to
  the pair of sensor and dynamics, not to the state. The claim for every `n` waits on `(S2)` for
  `n ≥ 5`.
- **Identifications from the research pass.** None of these holds. Each is recorded so it is not reused:
  - "Hopf invariant `2 = d²`": the `2` is `H([ι, ι]) / H(h)`, a property of the Whitehead square,
    not a quantum dimension.
  - "Cordova–Freed–Teleman rationality selects `n ∈ {3, 4, 6}`": their theorem controls a gerbe
    class, not whether the two mirrors generate a finite group (that is `PairingInfinite`).
  - Finster's two `τ`'s, the flip `τ = 4` and the radius `τ = d`, are different quantities.
  - Wolfram's `45° = 1/√2 = 1/d` is the same identity as Finster's `sin α = 1/τ` at `τ = d`. Being
    an angle, it belongs in a reading.
  - Schreiber's level 2 does not select the Obelisk sign; level 1 already reduces to `D₈`.
  - Fields' web weights are not Gram weights.
  - RAF percolation thresholds do not transfer to `3r² ≤ 1`.
  - Categorical cone–cocone diagrams of Fields, Friston and Levin are limit diagrams. They share
    Obelisk's word, not its object.

- **The class of two as structural.** Witness: in 𝔽₁₁, −2 = 3², so [2] = [−1]
  (`SymmetryDictionary.f11_two_eq_minus_one`); over ℚ, −2 is not a square
  (`rat_two_ne_minus_one`). The derived character is y ↔ [−1] (conjugation); the tie of y to the
  quarter turn h² = 2 is a coincidence of 𝔽₁₁. Closed: do not build on y ↔ [2] outside 𝔽₁₁.
- **Gödel entering where square classes outnumber signs.** Euclidean fields (two square
  classes) have an undecidable theory (Ziegler 1982), and so do the constructible reals
  (Mazur–Rubin–Shlapentokh 2024); ℝ is decidable by real closure. Corrected in `GodelBridge`.

### Further checkable statements (from a literature pass on causal fermion systems)
- For `n = 1`, `H = ℂ²`: `F = {x : det x ≤ 0}`; the lightlike class is empty.
- **Proved** (`Bridges.CausalCommutator`, definitions quoted from Finster–Kleiner in
  `Cited.CausalFermion`): at spin dimension one over `ℝ²`, `F` is the exterior and boundary of the
  cone of binary forms. For exterior `X`, `Y` and `A = JX`, `B = JY`, Finster's Lagrangian is
  `L(adj X, Y) = ½ max(0, q([A, B]))`, timelike exactly when `q([A, B]) > 0`, and for involutions
  `L = 2 max(0, g² − 1)`: positive exactly for separated port pairs. `L/W² = 2^{−H₂} − 1/2`, zero
  at one bit. On four ports `(∞, 0, 1, −k)` the summed action `8(k + 1/k + k² + 1/k²)` is least,
  `32`, exactly at the harmonic quadruple. **How the two notions differ:** Finster's causal classes
  are relations between two points and there are no lightlike pairs here; the border between his
  timelike and spacelike separation is `q([A, B]) = 0`, the derivation's shared-port relation, not
  the null boundary (`det X = 0`), whose forms are points of `F`. **Next:** the causal action
  principle itself (minimising over measures) on finitely many ports; the `n = 1` complex case.
- Divisibility of 2×2 symmetric stochastic maps (now proved, `Dynamics.Divisible.sym2_divides_iff`);
  for a non-invertible fold, decide divisibility by linear programming,
  and find the smallest indivisible fold of a divisible process for `N = 2, 3`.
- For finite causal fermion systems with `n = 1` on `N` points, whether the causal relation is a
  2D order.
- The Benincasa–Dowker action and the ordering fraction on the interval order of an `N`-chain.
- `S = (c/3) log sin((y − x)/2)` gives non-negative conditional mutual information on every cell,
  additive over rectangles.
- The pole order is invariant, so the b-sphere form (`m = 1`) and the log-barrier Hessian
  (`m = 2`) are not related by a smooth change of coordinates.

### Findings about sources (cited, not proved here)
- The emergent-fermion classification ("Theorem B") rests on a result its authors list as in
  preparation; it can only be cited. Three SymTFT papers put the fermions on the outer boundary
  and keep the bulk bosonic. No source found has the swap exchange a bosonic side and a fermionic
  side.
- Derived dynamics of the boundary between two phases (a stochastic field-theory derivation): the
  fluctuations inside the phases are as large as those of the boundary, so the boundary cannot be
  treated alone. A source for the exterior, not for the core.
- A boundary's shape alone does not give the bulk; the boundary must carry its record.
- Chirality as a fold: for `σ² = 1`, the fold `E(x) = (x + σxσ)/2` erases `1 − H(p)` bits of
  handedness (one bit for a pure handedness). The classical form is
  `Analysis.Information.Shannon.fold_loss_two`; `Analysis.FoldBit` has the qubit form.

### Sources read and not yet used in a module
- Okada–Tachikawa, arXiv:2403.20062: a non-invertible symmetry acts on local operators as a
  completely positive map; Kramers–Wannier in Kraus form (`D(X_i) = √2 Z_{i−1} Z_i`). The nearest
  published form of "the fold is a quantum channel".
- Jones–Naaijkens–Penneys–Wallick, arXiv:2307.12552: from axioms on nets of projections, a
  boundary net of algebras and a canonical channel from boundary states to bulk states, with no
  Hamiltonian; for the toric code the boundary recovers `Z(Hilb(ℤ/2))`.
- Information loss in generalized symmetry breaking; entanglement asymmetry for higher and
  non-invertible symmetries; SymTFT for mixed states with non-invertible symmetries; topological
  holography for fermions; (3+1)D orders with only a `ℤ/2`-charged particle; 3+1D bosonic
  topological orders in which some point excitations are fermions; string condensations in 3+1D
  and Lagrangian algebras; gapped (2+1)d phases with non-invertible symmetries. Listed with
  identifiers in the twelve-source note of 6 Dec; only KOZ (arXiv:2209.11062), BDSY
  (arXiv:2408.13302) and JHEP06(2026)083 are cited in modules.
- No paper found that derives a causal cone from symmetry alone.

### Choices that are the owner's (not decided here)
- Contact at the boundary: sealed, or exchange (mass or amplitude); may the fields join at `A`
  alone; may an instrument compare across cells (joint port).
- Zero-departure cells: weight zero, half or full.
- Orientation about the axis: may one be declared (headed or unoriented).
- Law of time: heat, wave or unitary.
- Whether the boundary continues past `A`.
- A pairing is both a configuration of cells and a vector of a fusion space, and loop counting
  is the map between them (`Bridges.PairingGram`): on two cells the two non-crossing pairings
  are "each cell's own setpoints" and "across the cells", gluing gives `2, 1, 1, 2` loops
  (`loops_table`), the normalised overlap squared is `1/d²` (`overlapSq_eq`), and the constant
  of the channel-sign law is `2/d² − 1` (`gramC_eq`), the same `twoChanC` of
  `PairingClifford` (`Analysis.Substrate.PairingGramJoin`, `twoChan_anticomm_loops`). On three
  cells the Gram determinant is `d⁵(d − 1)⁴(d + 1)⁴(d² − 2)` (`gram_three_det`).
  **Proved at all sizes (`d = √2`)** (`Readings.Pairing.PairingIsing*`,
  `Bridges.PairingIsingGram`, `PairingIsingRank`, `PairingIsingSectorJoin`,
  `PairingPlanarCompleteness`, `PairingIsingBraid`, `PairingJonesMemory`,
  `Analysis.Substrate.PairingIsingRealJoin`, `PairingBraid`): the `A₃` path vectors satisfy
  `⟨E_m(p), E_m(q)⟩ = δ^{loops(p,q)}` (`δ² = 2`) for every valid non-crossing pair on `2m`
  endpoints, making the real `√2` loop Gram matrix positive semidefinite of exact rank `2^(m−1)`
  with radical `ker E_m`; the three charge sectors `1, σ, ψ` compose across all planar cup-cap
  diagrams with kernel generated by the three-strand Jones–Wenzl projector `f₃`; Kauffman
  bracket crossings satisfy the braid and `8`-th root relations over `ℚ[ζ₁₆]`; and under
  `Cited.JonesIndex` all-size loop-Gram positivity restricts `I = 4/d²` to
  `(0, 1] ∪ {sec²(π/k) : k ≥ 4}` (`I = 2` at Ising). What the two
  readings still say differently: on the first, pairing information needs no non-invertible
  label (`Readings.Counterexamples`, `Readings.SetpointPairing`); on the second, it needs one
  (`Readings.NonInvertibility`).
- Cone-free mathematics (the acquisition-price programme of v3: two-port law `1 + η²`,
  threshold `2√2`, the small-gap theorem; v2's B1–B12; pairs against triples): in this
  repository or beside it.

### Questions the invariants leave open
- The header of the locked `Obelisk/Primitives.lean` was reworded with the owner's sign-off on
  9 December 2026: it names the boundary `r = 1 − h` and no angle. It still lists the point `A` as
  one of the invariants; whether `A` is one is the owner's question.
- Is the setpoint rule one of the invariants, or the picture of the table statement? What do the setpoints
  measure: geometry, or totals?
- Boundary roughness; an interior that is topological and an exterior with emergent dynamics: no
  statement here.

## Post-drain reconciliation (11 Dec 2026)

**Landed on `main` since the unified audit (guarded and checked under standard axioms):**
- **All-size Ising pairing & operational joins:** `PairingIsingGram`, `PairingIsingRank`, `PairingPlanarCompleteness`, `PairingIsingBraid`, `PairingSelection` ($1 < d < \varphi$ vs $d = 3/2$), `PairingIsingRealJoin`, `PairingAdaptiveProtocol`.
- **Gapped boundaries, dictionary & ladder tower:** `MirrorGappedBoundaries`, `MirrorBoundaryCount`, `MirrorFluxMajoranaJoin`, `QuaternionFieldDictionaryJoin` ($\mathbb{F}_{11}(t)$), `LadderExponentTwo`, `LadderQuillen`, `LadderSqOne` ($2^n - 2$ cocycle existence and uniqueness).
- **Information, Clifford forgetting & multi-region records:** `VonNeumannOneBit`, `PauliAreaLawN`, `OperationalMatrixRepresentation`, `CliffordChoiSignLaw`, `CliffordForgettingSVD`, `CliffordMemoryBound`, `CliffordForgettingDefect`, `EightEndpointJointRecord` ($29 + 35 = 64$), `QuantumMemoryCutCoherence`, `HistoryTelescoping`, plus `research/causal-boundary-rigidity/` (4-qubit carrier bounds, qutrit separation, Petersen obstruction).
- **Tunnelling, memory ladder & Krylov PBH:** `TunnellingComplex`, `TunnellingHilbert`, `HermitianHilbert` ($\mathbb{H}^3$ isometry, loxodromic screw, $U(4)$ Halmos dilation), `MemoryBisector`, `MemoryShift`, `MemoryExtremal`, `KrylovPBHFive`, `KrylovPBHSix`.
- **Tooling & engines:** `scripts/wall.py` structural hypothesis/certificate tracking (including inline `BM010PeakValue` and `--audit-external`), `SatBridges`, `dup_helpers.baseline`, `joins --full-coverage`, `gapped_boundaries.py`, `ising_pairing_gram.py`, `four_state_hadamard.py`, `clifford_retention.py`, and `tunnelling_controls.py`.

**Open audit & compositional targets (handed to MacBook Claude Cloud & Codex):**
1. **General System O normal form:** prove $\forall U, V,\ UV = -VU \implies (U, V) \simeq (Z \otimes I_m, X \otimes I_m)$ and full commutant beyond `SystemOMultiplicity`.
2. **All-size Pauli spectral entropy:** connect `PauliAreaLawN.lagrangian_cut_entropy_bits` to $S(\operatorname{tr}_B\rho) = (|A| - \dim L_A)\log 2$ with actual partial trace.
3. **Clifford composition `§§6–7`:** `CliffordChoiEntropy` and `CliffordApproxMemoryBound` scoped explicitly to the constructed multiplier channel $\Lambda_\mu$ (retaining the $U_\pm = (I \pm \Gamma_1\Gamma_2)/\sqrt{2}$ composition counterexample) and full transfer operator.
4. **Clifford-to-$Q_8$ multiplicity & braiding:** retain the multiplicity-$4$ factor $(\rho \otimes \rho) \otimes I_4$ on the 16D doubled cube and separate character matching from braided topological spin.
5. **Calibrated holonomy memory quotient:** join infinite orbits to observable distinguishability and enforce $t_i/t_j = \pm 1$ across odd generators $R(t_i)$.
6. **All-rank Ladder Dickson (`LadderDickson.lean`)** & **Ising horizontal gluing (`PairingHorizontalGluing.lean`)**, plus the **observable-algebra lattice (`CliffordWordAlgebra` → `WiringInformation`)** and **21-module Compositional Descent Track**.
