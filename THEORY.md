# The general theory: what is proved

As of 10 December 2026. Corrected over six referee rounds; 22 claims narrowed, 14 tags changed.

Lean names are on `origin/main` as of 10 December 2026. Formulas are short; the statements are the theory's own.

---

## 1. What the theory is

Obelisk is a metric-free theory of the boundary between two fields. It starts from four
distinctions (is, is not; both, neither) and two dualities, each exchanging one pair. Put on a
projective line, these force a harmonic quadruple and two anticommuting involutions $X, Z$. From
that pair, with positivity and one comparison against the state both dualities keep, comes a single
remainder form $D = \rho - h\,\omega$. Its signature strata are exactly the invariants of
`core/Obelisk/Primitives.lean`: the interior field where $D$ is positive definite, the boundary
$\Gamma_0$ where it has rank one, the exterior field where it is indefinite, and the point A where
it vanishes. Under the chart of P4 ($h$ enters linearly as the weight of $\omega$, and $r$ is the
length of $(x, z)$), the boundary $r = 1 - h$ is the rank-one locus of the remainder. With the third generator $Y = iXZ$ the same remainder lives on the $2\times 2$ Hermitian forms.
There the strata are the causal classes of Minkowski space and the boundary is the future light
cone. The light cone is also the null cone of the duality response, and positive energy fixes its
orientation. The same two dualities are the data of a SymTFT sandwich. Their sign is a nontrivial
2-cocycle, and its cup product with the sign of $XZ$ is the 4-cocycle of a fusion 2-category datum.
With $\mathrm{Sq}^1$ it gives a degree-5 class carried only by the pair. The maximal commuting sets
of one copy are the three gapped boundaries, and the interior duality $XZ$ is the spin boundary.
So the invariants side and the sandwich side are two readings of one boundary, joined by the one
pair $X, Z$.

---

## 2. Axioms

The ground field is $\mathbb{Q}$, or $\mathbb{Q}(i)$ where complex scalars are used; the kernel
checks everything over these. Two axiom systems give the main theorem; a third gives its real
slice by a different road.

### System P (projective), the one the Lean development follows

- **P1. The line.** The four distinctions are four distinct points of the projective line
  $\mathbb{P}^1$. *Stated choice.*
- **P2. The dualities.** Each duality is a projectivity. It exchanges its own pair and fixes both
  points of the other pair. *Stated choice.*
- **P3. Positivity.** A state is a symmetric form $\rho$ that is positive semidefinite with
  normalised trace. Positivity also picks the positive-definite half of the double cone over the
  negative one. *Stated choice (positivity convention).*
- **P4. Comparison against the invariant state.** A state is compared with
  $\omega = \tfrac12 I$, the unique normalised form both dualities keep, through the remainder
  $D = \rho - h\omega$ with $0 \le h \le 1$. A point $(r, \theta, h)$ of the invariants is read
  with a pair $(x, z)$ with $r^2 = x^2 + z^2$. *Stated choice (the normalisation and the chart).*

P1–P4 give the main theorem (Section 3). Some groups of corollaries use more:

- **P5. Complex scalars.** Work over $\mathbb{Q}(i)$ with $Y = iXZ$, and read a point with
  $(x, y, z)$. *Stated choice.* Used for 3+1.
- **P6. Composition.** $n$ copies of the two-direction space compose by the tensor product, with
  the words acting copy by copy. *Stated choice.* Used for many cells.
- **E. Energy sign.** Physical responses have positive energy density
  (`ObeliskV6.Cited.EnergySign.PositiveEnergy`, from Itin–Hehl). *Cited.* Used only to fix the
  orientation of the light cone.
- **S. Sandwich identifications.** Examples: the words are the surfaces of a $\mathbb{Z}/2$
  1-form symmetry's sandwich, with $X$ electric and $Z$ magnetic; and the junction labels of two
  gapped boundaries are realised by $X$ and $Z$. *Stated choices*, one per join, each named in its
  module header. Some sandwich corollaries also take cited facts as hypotheses.
- **R. Readings.** Each adds one declared structure: a payoff (games), a time and a chance table
  (dynamics), or logarithms (information).

### System O (operational): the alternative to P1–P2

- **O1. Two sharp binary observables.** $U, V$ are self-adjoint with $U^2 = V^2 = I$, neither a
  multiple of $I$, on a real or complex inner-product space.
- **O2. Equal next-port probabilities.** For each outcome $a$ of $U$, every internal state
  compatible with $a$ gives the same probabilities for the next outcome of $V$. This holds
  exactly when $UV + VU = 2\kappa I$ for a scalar $\kappa$, and then
  $P(b \mid a) = (1 + ab\kappa)/2$ and the transition is reciprocal. (This is the source's
  block-matrix argument; the general form is Niestegge's.)
- **O3. Each duality exchanges the other's outcomes:** $P(b \mid a) = \tfrac12$. This forces
  $\kappa = 0$, so $UV = -VU$, and $(U, V)$ is $(Z, X)$ up to conjugation.

O1–O3 replace P1–P2. With P3–P4 they give the main theorem and every corollary downstream of the
anticommuting pair. The ports of $Z$ and $X$ are then a harmonic quadruple as a consequence
(`ObeliskV6.Forms.PortCrossRatio.distinctions_cross_ratio`), not a premise. O1–O2 alone keep
$\kappa$ free. The two-channel lines of quantum dimension $d$ realise exactly this family, with
$\kappa = 2/d^2 - 1$ (`Obelisk.Substrate.cliffRep_mul`). The law is round exactly at $\kappa = 0$
(`ObeliskV6.Forms.HarmonicQuadruple.round_iff`), which is $d^2 = 2$, the Ising line
(`Obelisk.Substrate.twoChanC_zero_iff`). So O3 is the operational form of choosing Ising.

**Which theorems need which system.** Two theorems are specific to P:
- the forcing of the fourth distinction (`ObeliskV6.Forms.HarmonicQuadruple.neither_forced`);
- the forcing of the lifts up to scale (`ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced`, `ObeliskV6.Forms.HarmonicQuadruple.second_swap_forced`).

Two things are specific to O: the probability reading of $\kappa$, and the $\kappa$-family with its
Ising selection. Everything else uses only $X^2 = Z^2 = I$, $XZ = -ZX$ and P3–P4, so it holds in
either system.

### System Q (the quadratic law): the real slice by another road (Mathlib)

- **Q1.** A unital commutative real algebra in which $x^2 \in \mathrm{span}(e, x)$ for every $x$
  (`Obelisk.Substrate.QuadraticLaw`; the version without a postulated trace is
  `Obelisk.Substrate.SubspaceQuadraticLaw`).
- **Q2.** It is formally real (`Obelisk.Substrate.FormallyReal`).
- **Q3.** Its special automorphism group is nontrivial and abelian.

Then the algebra has dimension 3
(`Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian`). It is the spin factor of the
real slice, with the round positive cone (`Obelisk.Substrate.cylinder_iff_polar`) and
$\cos^2 = \tfrac12$ between a unit idempotent and $e$ (`Obelisk.Substrate.unit_idempotent_cos_sq`).
Q gives the real-slice main theorem without the projective line. Dropping "abelian" from Q3 allows
dimension 4 (`Obelisk.Substrate.abelian_needed`), the spin factor of 3+1. Q does not see the
harmonic quadruple or the ports as eigenlines, so the derivation corollaries need P or O.

---

## 3. The main theorem

**Theorem (the invariants are the signature strata of one remainder).** Assume P1–P4 (or O1–O3
with P3–P4).

1. **The pair.** The dualities lift to $Z = \mathrm{diag}(1, -1)$ and
   $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, with $XZ = -ZX$. Every symmetric form is
   $tI + xX + zZ$, and every state is $\rho = \tfrac12(I + xX + zZ)$ with $x^2 + z^2 \le 1$.
   *Referee's note:* the lifts are forced up to a nonzero scale, given $M$ invertible; the state
   statement is `ObeliskV6.Bridges.FormBoundary.stateOK_iff`, and "every symmetric form is
   $tI + xX + zZ$" is the definition of `Form`, not `ofForm_toForm`.
2. **The remainder.** For $0 \le h \le 1$, $D = \rho - h\omega$ satisfies
   $4 \det D = (1-h)^2 - x^2 - z^2$.
3. **The strata.** Read a point $p = (r, \theta, h)$ with $(x, z)$, $r^2 = x^2 + z^2$. Then:
   - $p$ is the point A exactly when $D = 0$;
   - $p$ is in the interior field exactly when $D$ is positive definite;
   - $p$ is on $\Gamma_0$ exactly when $D$ has rank one;
   - $p$ is an exterior site exactly when $\det D \le 0$ below A, and strictly outside exactly
     when $D$ is indefinite;
   - $p$ is in the closed region $C$ exactly when $D \succeq 0$;
   - $p$ is a cell exactly when it is an exterior site whose $\rho$ is a state.
4. **Ports.** Through $JD$ with $J = XZ$, the strata are counted by fixed directions. An exterior
   element whose $-\det$ is a square in the ground field has two ports (over $\mathbb{R}$, every
   exterior element); the boundary has exactly one (`BinaryForm.rank_one_one_root`); the interior
   none; A every direction. Over $\mathbb{Q}$ the hypothesis is needed: the remainder at $r = 1$,
   $h = \tfrac12$ read with $(x, z) = (1, 0)$ has $\det = -3/16$ and no rational port.
5. **Shape.** Rescaling about A scales the remainder, so its zero set is a ray from A. Conversely,
   any boundary that no rescaling toward A can tell apart from itself is a ray: the boundary is
   conical.
   *Referee's note:* a boundary given as a graph and homogeneous of degree one under rescaling
   toward A is a ray, which is immediate.
6. **Setpoints.** The vertical setpoint is $h_{\max} = 1 - r$, the largest removable share of
   $\omega$, so $\rho = h_{\max}\,\omega + (1 - h_{\max})\sigma$ with $\sigma$ pure. The radial
   setpoint is the boundary at the cell's own level and meridian.
   *Referee's note:* for $r > 0$, $\rho = h_{\max}\,\omega + (1 - h_{\max})\sigma$ with $\sigma$ of
   rank one; "meridian" here is the direction of $(x, z)$, not the locked $\theta$.
7. **3+1.** With P5 and the reading $(x, y, z)$, $r^2 = x^2 + y^2 + z^2$, the six biconditionals
   hold for the Hermitian remainder itself: the interior field is $D$ positive definite, $\Gamma_0$
   is $D$ of rank one ($D = ww^\dagger$ up to a positive factor), the exterior is $\det D \le 0$
   below A and $D$ indefinite off the boundary, $C$ is $D \succeq 0$, A is $D = 0$, and cells are
   exterior sites with $\rho$ in the Bloch ball. The boundary is a cone over a sphere.

So every definition in the locked file (`Obelisk.apex`, `Obelisk.InInterior`,
`Obelisk.OnLateralInterface`, `Obelisk.IsExteriorSite`, `Obelisk.InCone`, `Obelisk.IsCell`) is
equivalent, under the chart P4, to a signature condition on one form.

**Lean.**
- Parts 1–2: `ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced`,
  `ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute`,
  `ObeliskV6.Forms.Traceless.ofForm_toForm`, `ObeliskV6.Forms.BinaryForm.four_det_remainder`.
- Part 3: `ObeliskV6.Bridges.FormBoundary.pointA_iff`, `ObeliskV6.Bridges.FormBoundary.interior_iff`,
  `ObeliskV6.Bridges.FormBoundary.interface_iff`, `ObeliskV6.Bridges.FormBoundary.exterior_iff`,
  `ObeliskV6.Bridges.FormBoundary.strict_exterior_iff`, `ObeliskV6.Bridges.FormBoundary.inCone_iff`,
  `ObeliskV6.Bridges.FormBoundary.isCell_iff`.
- Part 4: `ObeliskV6.Forms.Traceless.exterior_two_ports`,
  `ObeliskV6.Forms.BinaryForm.rank_one_one_root`,
  `ObeliskV6.Forms.Traceless.boundary_image_eq_kernel`, `ObeliskV6.Forms.Traceless.interior_no_port`,
  `ObeliskV6.Forms.Traceless.zero_all_ports`, `ObeliskV6.Forms.NoRationalPort.no_rational_port`,
  `ObeliskV6.Forms.NoRationalPort.remainder_exterior`.
- Part 5: `ObeliskV6.Bridges.FormBoundary.boundary_is_ray`,
  `Obelisk.ScaleGauge.contraction_invariant_is_cone`.
- Part 6: `ObeliskV6.Bridges.FormBoundary.vertical_is_hmax`,
  `ObeliskV6.Bridges.FormBoundary.radial_is_level_boundary`, `ObeliskV6.Forms.BinaryForm.decomposition`.
- Part 7: `ObeliskV6.Bridges.HermitianBoundary.four_det`,
  `ObeliskV6.Bridges.HermitianStrata.interior_iff`, `ObeliskV6.Bridges.HermitianStrata.interface_iff`,
  `ObeliskV6.Bridges.HermitianStrata.interface_square`, `ObeliskV6.Bridges.HermitianStrata.exterior_iff`,
  `ObeliskV6.Bridges.HermitianStrata.strict_exterior_iff`, `ObeliskV6.Bridges.HermitianBoundary.inCone_iff`,
  `ObeliskV6.Bridges.HermitianBoundary.pointA_iff`, `ObeliskV6.Bridges.HermitianBoundary.isCell_iff`.

**Status: JOIN.** The geometry is classical: binary forms and $2\times 2$ Hermitian forms as
Minkowski space (Gauss; Penrose–Rindler), and $h_{\max} = 2\lambda_{\min}$ as the largest weight of
the maximally mixed state. The real slice is anticipated nearly line for line by Berthier,
"Geometry of color perception. Part 2", J. Math. Neurosci. 10 (2020) 14: the real Pauli pair spans
$\mathbb{R} \oplus \mathbb{R}^2$ with the Minkowski form, the state cone is the closed future light
cone, the states are the disc, and the Hilbert metric makes it the Klein disc (prior-art no. 9).
In metric-plane geometry (Bachmann 1959; Struve–Struve 2010) the absolute comes from involutions
but the hyperbolic case is chosen by an axiom; here positivity selects it. The new part is the dictionary that turns each locked invariant into a
signature stratum; the prior-art check found no source for it.

---

## 4. Corollaries

Tags:
- **CLASSICAL**: known; the credit is given.
- **NEW**: no source found.
- **JOIN**: known pieces, new connection.
- **CITED**: rests on a cited hypothesis stated in a `Cited` module.

A prior-art check (cited below as "prior-art no. *k*") covered eight results. For those eight the
tags follow its verdicts. For every other corollary the tag is this document's own reading, and NEW
there means only that no source is known.

### 4.1 The derivation

**C1. The fourth distinction is forced.** With is $= 0$, is not $= \infty$ and both $= 1$, the
duality fixing 0 and $\infty$ forces neither $= -1$. The four points are a harmonic quadruple, and
the two dualities are $x \mapsto -x$ and $x \mapsto 1/x$.
`ObeliskV6.Forms.HarmonicQuadruple.neither_forced`, `ObeliskV6.Forms.HarmonicQuadruple.cross_ratio`,
`Obelisk.Distinctions.four_harmonic`. **CLASSICAL** (harmonic conjugation and projective
involutions; von Staudt).

**C2. The sign.** The two dualities commute as maps of the line and anticommute as matrices, with
$(XZ)^2 = -I$. The eight signed words form the dihedral group of order 8.
`ObeliskV6.Forms.HarmonicQuadruple.swaps_commute_projectively`,
`ObeliskV6.Forms.HarmonicQuadruple.XZ_sq`, `ObeliskV6.Forms.HarmonicQuadruple.word_dihedral`.
**CLASSICAL** (the Pauli/dihedral central extension).

**C3. The invariant state and the square law.** The only symmetric form both lifts keep is a
multiple of $I$, which forces $\omega = \tfrac12 I$; and $(aX + bZ)^2 = (a^2 + b^2) I$. The boundary
conic is not forced here: it is the determinant form $t^2 - x^2 - z^2$ of $tI + xX + zZ$, and
positivity (P3) forces it, since the eigenvalues are $t \pm \sqrt{x^2 + z^2}$ by the square law. In
the commuting law the boundary is a square pyramid, and an explicit point separates the two.
`ObeliskV6.Forms.HarmonicQuadruple.invariant_form_iff`, `ObeliskV6.Forms.HarmonicQuadruple.square_round`,
`ObeliskV6.Forms.HarmonicQuadruple.cone_not_pyramid`. **CLASSICAL** (Clifford algebra; the
pyramid control is this theory's own).

**C4. Changes of directions and their square law.** A traceless $A$ has
$A^2 = (x^2 + z^2 - t^2) I$. The Killing form is $4\,\mathrm{tr}(AB)$, of signature $(2,1)$, so the
Lorentzian form comes from the commutator alone. The fixed-direction quadratic of $JQ$ is the value
of $Q$: ports are roots. A square-zero element has invertible flow $I + sA$.
`ObeliskV6.Forms.Traceless.mul_self`, `ObeliskV6.Forms.Traceless.killing_eq`,
`ObeliskV6.Forms.Traceless.fixPoly_ofForm`, `ObeliskV6.Forms.Traceless.flow_invertible`.
**CLASSICAL** ($\mathfrak{sl}(2,\mathbb{R}) \cong \mathbb{R}^{2,1}$).

**C5. Shared ports are commutators of square zero.** Two exterior elements share exactly one port
iff $[A,B] \ne 0$ and $[A,B]^2 = 0$, and the shared port is $\ker [A,B]$. Every nonzero square-zero
element is such a commutator. So the boundary has two equal descriptions.
`ObeliskV6.Forms.SharedPort.shares_one_iff`, `ObeliskV6.Forms.SharedPort.boundary_iff_commutator`.
**CLASSICAL** (Shemesh 1984 with Cayley–Hamilton; parallel geodesics in $\mathbb{H}^2$, prior-art
no. 1).

**C6. Cross-ratio of four ports.** $\mathrm{tr}(AB)^2 / (\mathrm{tr}A^2\,\mathrm{tr}B^2) =
((1+\chi)/(1-\chi))^2$, and $[A,B]^2 = (\mathrm{tr}(AB)^2 - \mathrm{tr}A^2\,\mathrm{tr}B^2) I$.
`ObeliskV6.Forms.PortCrossRatio.crossInv_eq`, `ObeliskV6.Forms.PortCrossRatio.sq_comm`.
**CLASSICAL** (the invariant of two geodesics).

**C7. Shared, linked, neither.** The square of the commutator of two excitations is their
resultant. It lies on the boundary when a port is shared, in the interior when the pairs
interleave, and outside otherwise. The two pairs of distinctions are linked.
`ObeliskV6.Bridges.ExcitationJoin.commutator_trichotomy`, `ObeliskV6.Bridges.ExcitationJoin.interleave_iff`,
`Obelisk.SharedPorts.distinctions_linked`. **CLASSICAL** (parallel, intersecting and ultraparallel
geodesics).

**C8. Harmonic conjugation is the response, and only it.** An exterior element acts on directions
as harmonic conjugation in its two ports. It is the unique line-covariant, port-symmetric,
non-identity response. Over $\mathbb{Q}$, a bijection keeping harmonic quadruples is projective.
Incidence of shared ports alone is not enough.
`ObeliskV6.Forms.HarmonicResponse.harmonic_response`, `ObeliskV6.Forms.HarmonicResponse.response_unique`,
`ObeliskV6.Forms.VonStaudt.von_staudt`, `ObeliskV6.Forms.VonStaudt.incidence_not_enough`.
**CLASSICAL** (von Staudt; the fundamental theorem of projective geometry).

**C9. The boundary as envelope; the modular group.** The forms wired to one port fill a plane that
touches the boundary along one ray, so the boundary is their envelope. The boundary flows
$T = I + N_1$ and $U = I + N_2$ generate $\mathrm{SL}(2, \mathbb{Z})$, and $S = TU^{-1}T$ is the
inverse of the interior generator $XZ$.
`ObeliskV6.Forms.BoundaryResponse.wired_touches_once`, `ObeliskV6.Bridges.ModularCover.generate_SL2Z`,
`ObeliskV6.Bridges.ModularCover.S_is_dual`. **CLASSICAL**.

**C10. The rung $n = 3$.** For traceless $3 \times 3$ matrices, $A^3 = sA + dI$, and the
discriminant is the squared product of root differences. Odd dimension has no port-free interior,
and the boundary is strictly larger than the nilpotent elements. Sharing one port makes the
commutator singular, and sharing two makes it square to zero.
`ObeliskV6.Forms.TracelessThree.cayley_hamilton`, `ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes`,
`ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent`, `ObeliskV6.Forms.TracelessThree.share_two_square_zero`.
**CLASSICAL** (Cayley–Hamilton and the discriminant; elementary).

### 4.2 Three and one

**C11. The Pauli algebra and Hermitian forms.** Over $\mathbb{Q}(i)$, $X, Y, Z$ square to $I$,
pairwise anticommute and satisfy $XYZ = iI$. The Hermitian forms are $tI + xX + yY + zZ$ with
$\det = t^2 - x^2 - y^2 - z^2$, and the real slice is what conjugation fixes.
`ObeliskV6.Forms.Hermitian.pauli_relations`, `ObeliskV6.Forms.Hermitian.det_herm`,
`ObeliskV6.Forms.Hermitian.conj_fixed_iff`. **CLASSICAL** (Penrose–Rindler, prior-art no. 8).

**C12. Minkowski causal classes.** $Q \mapsto gQg^\dagger$ with $\det g = 1$ keeps $\det$, and
$\pm g$ act alike. The interior field is the future timelike cone, the exterior is spacelike, the
boundary is the future light cone and the point A is the origin. A future null form is
$ww^\dagger$, with the spinor unique up to phase.
`ObeliskV6.Bridges.LorentzCone.lorentz_det_one`, `ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef`,
`ObeliskV6.Bridges.LorentzCone.spacelike_iff`, `ObeliskV6.Bridges.LorentzCone.null_is_square`,
`ObeliskV6.Bridges.LorentzCone.spinor_unique`. **CLASSICAL** (Penrose–Rindler, prior-art no. 8).

**C13. The octahedron.** Over $\mathbb{C}$ there is no interior. A real exterior element has two
real ports; a real interior element has two conjugate ports, which conjugation swaps. The ports of
$Z, X, Y$ are three mutually harmonic pairs, the six vertices of an octahedron. The shared-port
theorem holds verbatim over $\mathbb{C}$.
`ObeliskV6.Forms.ComplexChange.real_interior_ports_swap`, `ObeliskV6.Forms.ComplexChange.octahedron`,
`ObeliskV6.Forms.ComplexChange.shares_one_iff`. **CLASSICAL** (mutually unbiased bases of a qubit).

**C62. The diagonal.** A change of directions $f$ defeats every self-description (in no family
$\varphi : R \to R \to \mathrm{Dir}$ is $r \mapsto f(\varphi(r,r))$ a member) exactly when it moves
every direction; this is Lawvere's argument in $\mathbf{Set}$. For a traceless $A$ over $\mathbb{Q}$
it means $A$ has no port: $A^2 = sI$ with $s$ not a rational square. The interior duality
$J = XZ$ does; the boundary, $A = 0$ and the exterior dualities $X$, $Z$ do not; an exterior element
with irrational ports does over $\mathbb{Q}$, and a square root removes it. Over $\mathbb{Q}(i)$, $J$
fixes the conjugate pair $[1 : \pm i]$, and no fixed direction of a rational interior element is
conjugation-invariant.
`ObeliskV6.Forms.Diagonal.escape_iff_moves_all`, `ObeliskV6.Forms.Diagonal.escape_iff_no_port`,
`ObeliskV6.Forms.Diagonal.escape_iff_not_square`, `ObeliskV6.Forms.Diagonal.interior_escape`,
`ObeliskV6.Forms.Diagonal.boundary_not_escape`, `ObeliskV6.Forms.Diagonal.exterior_rational_escape`,
`ObeliskV6.Forms.Diagonal.J_fixed_pair`, `ObeliskV6.Forms.Diagonal.interior_fixed_not_real`.
**CLASSICAL** (Lawvere 1969; Yanofsky 2003; eigenvectors of $2 \times 2$ matrices). That the
interior plays the role of negation in the diagonal argument is a reading; nothing about
provability is proved.
On agents (unordered pairs of directions, C54) the obstruction does not survive: every change with
$A^2 \ne 0$ is, up to scale, an involution of the directions, so it leaves the agent $\{d, Ad\}$ in
place, and $J$ defeats self-description on directions but not on agents. With $(Ap) \wedge q =
\mathrm{tr}(\mathrm{ofPorts}(p, q)\,A)$, $A$ swaps $p$ and $q$ exactly when the agent's element
anticommutes with $A$; for $J$ these are the pairs with $p_u q_u + p_w q_w = 0$, the agent of $Z$
among them. This keeps C62's **CLASSICAL**: $A^2 = sI \ne 0$ makes $A$ an involution of the
directions, so $\{d, Ad\}$ is fixed.
`ObeliskV6.Forms.DiagonalPairs.pair_not_escape`, `ObeliskV6.Forms.DiagonalPairs.J_directions_not_agents`,
`ObeliskV6.Forms.DiagonalPairs.wedge_app`, `ObeliskV6.Forms.DiagonalPairs.swap_iff_trMul`,
`ObeliskV6.Forms.DiagonalPairs.J_fixes_agent_iff`, `ObeliskV6.Forms.DiagonalPairs.J_fixes_Z_agent`.

### 4.3 The light cone from duality

**C14. An interior generator gives a light cone.** A traceless generator keeps the response
$H = \kappa F$ exactly when $b\kappa^2 + 2a\kappa - c = 0$. Then $(b\kappa + a)^2 = a^2 + bc$, so an
interior generator gives $J^2 = -1$. The Hodge star of the metric of $\det Q$ (and of its negative)
is $J_-$. A diagonal metric whose Hodge star is $J_-$ is a multiple of $\mathrm{diag}(-1,1,1,1)$, so
its null cone is $\det Q = 0$; for a general metric this uniqueness is Rubilar's deduction of the
metric from the constitutive tensor, quoted in `Cited.PremetricLightCone` and not used as a
hypothesis. The step usually
cited from Penrose–Rindler is a theorem here: the two halves of $J_-$ carry the two spinor actions.
`ObeliskV6.Bridges.DualityResponse.invariance_iff`, `ObeliskV6.Bridges.DualityResponse.completion`,
`ObeliskV6.Bridges.LorentzCone.hodge_of_det`, `ObeliskV6.Bridges.LorentzCone.det_is_eta`,
`ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_minus`,
`ObeliskV6.Bridges.StarConformal.diag_star_unique`, `ObeliskV6.Bridges.StarConformal.diag_star_exists`.
**JOIN** (premetric electrodynamics,
Obukhov–Hehl and Rubilar, prior-art no. 6; the new connection is that the response's null cone is
the remainder's boundary).

**C15. The three kinds of generator.** The same equation treats all three kinds:
- interior: a complex structure;
- exterior: a product structure, where the Euclidean star is the control;
- boundary: a nilpotent response.

`ObeliskV6.Bridges.DualityResponse.completion` (the uniform case); instances:
`ObeliskV6.Bridges.DualityResponse.exterior_no_J`, `ObeliskV6.Bridges.DualityResponse.boundary_b_zero`,
`ObeliskV6.Bridges.DualityResponse.euclid_control`. **CLASSICAL** (the elliptic/hyperbolic/parabolic
classification of $\mathfrak{sl}(2)$ elements by discriminant; Obukhov–Hehl, prior-art no. 6).

**C16. What the 2-form data fixes.** The wedge pairing alone fixes a map of 4-vectors only up to
sign (`lambda_two_id`), and the centraliser of $X, Z$ is the scalars, acting by a positive scale
(`center`, `lorentz_scalar`). That the remaining freedom is exactly Lorentz $\times$ positive scale
$\times$ orientation is the classical stabiliser of the Hodge star, not proved here.
Neither the duality's handedness nor the toric braiding chooses the orientation.
`ObeliskV6.Bridges.SpinorTwoForms.lambda_two_id`, `ObeliskV6.Bridges.SpinorTwoForms.center`,
`ObeliskV6.Bridges.SpinorTwoForms.lorentz_scalar`,
`ObeliskV6.Bridges.DualityOrientation.handedness`, `ObeliskV6.Bridges.DualityOrientation.q_mirror`.
**JOIN**.

**C17. Positive energy fixes the orientation.** The energy density of $\alpha I + \lambda J_-$ is
$\tfrac12\lambda\sum F_k^2$, so of the roots $\pm J_-$ only $J_-$ has positive energy. Along the boost
axis this is $\lambda P_\pm \ge 0$ for the null generators, with $P_\pm \mapsto a^{\pm 2} P_\pm$. Under E
the identification is fixed up to a proper orthochronous Lorentz transformation and a positive
scale.
`ObeliskV6.Bridges.EnergyOrientation.root_selected`,
`ObeliskV6.Bridges.EnergyOrientation.orientation_from_energy`, `ObeliskV6.Bridges.NullEnergy.one_sign`.
**CITED** (the energy sign, Itin–Hehl).
*Referee's note:* this holds with $H$ taken as an ordinary 2-form, so that the energy density is read against a spatial orientation; the last sentence is conditional on the C16 classification.

### 4.4 Many cells

**C18. The symplectic form of the words.** On $n$ cells the commutation sign of two words is
$\sum_i (a_i b'_i + b_i a'_i)$. It is alternating and nondegenerate for every $n$.
`ObeliskV6.Bridges.ManyCells.commSign_eq_symp`, `ObeliskV6.Bridges.ManyCells.symp_nondegenerate`.
**CLASSICAL** (the symplectic picture of the Pauli group; Calderbank–Rains–Shor–Sloane).

**C19. Lagrangians are gapped boundaries.** At two cells the maximal commuting sets are exactly the
15 Lagrangian subgroups, 6 bosonic and 9 fermionic. At one cell they are $\langle X\rangle$,
$\langle Z\rangle$ and $\langle XZ\rangle$: the hyperbolic $L_1$ and $L_2$ and the spin
Lagrangian.
`ObeliskV6.Bridges.ManyCells.lagrangian_count`, `ObeliskV6.Bridges.ManyCells.bosonic_count`,
`ObeliskV6.Bridges.ManyCells.one_cell_hyperbolic`. **JOIN** (stabiliser counting is classical; the
connection is to the sandwich's Lagrangian subgroups).
*Referee's note:* "maximal" and the one-cell spin Lagrangian also need `ObeliskV6.Bridges.ManyCells.no_isotropic_eight`, `ObeliskV6.Bridges.ManyCells.isotropic_extends`, `ObeliskV6.Bridges.ManyCells.one_cell` and both halves of `ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian`.

**C20. Joint fixed directions.** Each Lagrangian and each choice of signs has exactly one joint
fixed direction. It is a product for the 9 product subgroups and entangled for the other 6.
`ObeliskV6.Bridges.ManyCells.stabiliser_rank_one`, `ObeliskV6.Bridges.ManyCells.product_lagrangians`.
**CLASSICAL** (stabiliser states).

**C21. $J \otimes J$, the one relation no local probe sees.** In the real slice the local products
span 9 of the 10 symmetric directions. The missing one is $J \otimes J = -Y \otimes Y$. It splits the
real Bell states into two mixtures with equal local statistics.
`ObeliskV6.Bridges.RelationalCoordinate.strings_9_10`, `ObeliskV6.Bridges.RelationalCoordinate.Q_twice_interior`,
`ObeliskV6.Bridges.RelationalCoordinate.bell_split`. **CLASSICAL** (Wootters 1990;
Hardy–Wootters 2012, prior-art no. 2).

**C22. Which couplings read it.** A coupling keeps the local description closed exactly when it
sends $J \otimes J$ to $\pm J \otimes J$; otherwise exactly one extra coordinate is needed. The
couplings that reach it pair an interior element with an exterior one. With a directed coupling,
35 strings are reachable at three cells, not 36.
`ObeliskV6.Bridges.RelationalCoordinate.completion_iff`, `ObeliskV6.Bridges.RelationalCoordinate.reachers`,
`ObeliskV6.Bridges.RelationalCoordinate.closure_directed`. **NEW** (prior-art no. 2).
*Referee's note:* among couplings generated by one real two-cell word, those that move $J \otimes J$ off its line are exactly $J\otimes X$, $J\otimes Z$, $X\otimes J$, $Z\otimes J$.

**C23. The area law.** For a Lagrangian $L$ on $n$ cells and a cut into $A$ and $B$, the entropy of
the cut is half the number of crossing words. The group projector reduces to the projector of the
subgroup that is kept.
`ObeliskV6.Analysis.Information.AreaLawN.area_law_half`,
`ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj`,
`ObeliskV6.Bridges.Information.AreaLaw.cell_purity`. **CLASSICAL** (Fattal–Cubitt–Yamamoto–Bravyi–Chuang
2004).
The entropy is at most one bit per cell on the smaller side, and this is attained for every number
$k$ of crossing cells by $k$ copies of the two-cell vacuum $\langle XX, ZZ\rangle$. The area of one
crossing is a free unit ($\eta = \log 2/u$, every $\eta > 0$ reached); $S = A/4\ell_p^2$ fixes it at
$u = 4\log 2$ Planck areas per cell.
`ObeliskV6.Analysis.Information.CutBits.bits_le_cells`, `ObeliskV6.Analysis.Information.CutBits.bits_eq`,
`ObeliskV6.Analysis.Information.CutBits.eta_onto`, `ObeliskV6.Analysis.Information.CutBits.quarter_iff`.

### 4.5 The sandwich

**C24. The cocycle on $\mathbb{Z}/n$.** $h(a,b,c) = -a\lfloor (b+c)/n\rfloor$ is a 3-cocycle. A loop
sum kills every coboundary and reads $-ac$ on $h$, so $h$ is not a coboundary over
$\mathbb{Q}/\mathbb{Z}$.
`ObeliskV6.Cocycles.Cyclic.h_pentagon`, `ObeliskV6.Cocycles.Cyclic.loop_value`,
`ObeliskV6.Cocycles.Cyclic.h_not_coboundary_Q`. **CLASSICAL** (the generator of
$H^3(\mathbb{Z}/n, U(1))$; at $n = 3$ it is Kapustin–Saulina's boundary associator, cited).

**C25. The sign is the cocycle of the sandwich.** $W(a) = X^{a_2}Z^{a_1}$ has
$W(a)W(b) = (-1)^{\omega(a,b)}W(a+b)$ with $\omega$ a nonzero class over $\mathbb{Q}/\mathbb{Z}$.
The 4-cocycle is $\pi = \omega \smile \sigma$, with $\sigma = c_2d_2$ the mod-2 class of the lift of
$XZ$ ($\sigma$ itself is a coboundary over $\mathbb{Q}/\mathbb{Z}$).
`ObeliskV6.Bridges.SignedWords.omega_cocycle`, `ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q`,
`ObeliskV6.Bridges.SignedWords.pi_eq_cup`, `ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q`.
**CLASSICAL** (the cohomology of the Pauli/dihedral extension; the join to the sandwich is C27's).

**C26. A fusion 2-category datum.** Take $G$ the Klein group of the meridian,
$H = \langle s_y \rangle$ and $\pi = a_1b_2c_2d_2/2$, whose class is nonzero. $\pi$ vanishes
whenever its first argument is in $H$, so $\pi|_H = 0$ on the nose. With $A = \mathrm{Vect}$,
trivial $\rho$ and the zero 3-cochain as homotopy (one of the two choices,
$H^3(\mathbb{Z}/2, \mathbb{C}^\times) \cong \mathbb{Z}/2$), this is a Theorem A datum of the
group-theoretical kind (Example 1.7); by Corollary E the fusion 2-category it names has
$|H\backslash G/H| = 2$ components. Lean checks $\pi|_H = 0$, the nonzero class and the double-coset
count; the 2-category is not built.
`ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H`, `ObeliskV6.Bridges.TwoCategoryDatum.klein_components`,
`ObeliskV6.Cited.FusionTwo.klein_nontrivial`. **CITED** (Décoppet et al., arXiv:2411.05907,
Theorem A).

**C27. The spin boundary is the interior duality.** In the 1-form sandwich (choice S), $\omega$
gives the linking $\chi$ and its refinement $q$. $\langle X\rangle$, $\langle Z\rangle$ and
$\langle XZ\rangle$ are Lagrangian for $\chi$; only $\langle X\rangle$ and $\langle Z\rangle$ are
Lagrangian for $q$, and $\langle XZ\rangle$ is the spin one. Also $W(a)^2 = (-1)^{2q(a)}$: $X$ and
$Z$ are exterior and $XZ$ is interior. On the octahedron the duality swaps the $X$ and $Z$ pairs,
and the triality cycles $X \to Z \to Y$ and leaves the real slice.
`ObeliskV6.Bridges.OneFormSandwich.quadratic_lagrangians`, `ObeliskV6.Bridges.SpinBoundary.word_square`,
`ObeliskV6.Bridges.SpinBoundary.duality_on_ports`, `ObeliskV6.Bridges.SpinBoundary.triality_on_ports`.
**JOIN** (Aharony–Seiberg–Tachikawa and Choi–Córdova–Hsin–Lam–Shao are cited).
*Referee's note:* under choice S the refinement is fixed by $q(X) = q(Z) = 0$, and then $q(XZ) = 1/2$; that it equals the sign of $(XZ)^2$ is the definition of $q$ from $\omega$.

**C28. The degree-5 class is carried only by the pair.** From $\omega$ and $\sigma$, by cup products
and $\mathrm{Sq}^1$, there is exactly one nonzero degree-5 class,
$c_1/2 = (\omega \smile \mathrm{Sq}^1\omega)/2$. It is nonzero on
$\mathbb{Z}/2 \times \mathbb{Z}/2$ and zero on $\langle X\rangle$, $\langle Z\rangle$ and
$\langle XZ\rangle$. Pulled back to the eight signed words it is a coboundary.
`ObeliskV6.Bridges.LadderFive.c1_not_coboundary_Q`, `ObeliskV6.Bridges.LadderBoundaries.carried_by_pair`,
`ObeliskV6.Bridges.LadderBoundaries.dihedral_pullback_trivial`. **JOIN** (the class is a standard
computation in $H^*((\mathbb{Z}/2)^2)$; the new connection is that it is the boundary's class,
carried by the pair of dualities).
*Referee's note:* of the two candidates $\omega \smile \mathrm{Sq}^1\omega$ and $\sigma \smile \mathrm{Sq}^1\omega$, only $c_1/2 = (\omega \smile \mathrm{Sq}^1\omega)/2$ is nonzero over $\mathbb{Q}/\mathbb{Z}$; "exactly one" is relative to that list.

**C63. An anomaly no abelian subgroup sees.** On $Q_8$, the spin lift of the Klein group of the
cone's two reflections, the class $[x \smile x \smile y/2] \in H^3(Q_8; \mathbb{Q}/\mathbb{Z})$ is not
zero: an eleven-term integral 3-cycle pairs with it to $-3/2$, against every rational 2-cochain.
Its restriction to every abelian subgroup is a coboundary; each such subgroup lies in
$\langle i\rangle$, $\langle j\rangle$ or $\langle k\rangle$, decided over all commuting triples. On
$E = \mathbb{Z}/4 \rtimes \mathbb{Z}/4$, which maps onto $Q_8$ and $D_8$, the class
$[(\alpha \smile \nu)/2]$ with coefficients twisted by the parity $\alpha$ of the $s$-exponent is not
zero (a thirteen-term twisted 3-cycle pairs to $1/2$), and it too vanishes on the three maximal
abelian subgroups. So a $1+1$-dimensional boundary with either symmetry has every abelian subgroup
anomaly-free while the whole group is anomalous, and torus partition functions read nothing.
`ObeliskV6.Bridges.QuaternionClass.not_coboundary`, `ObeliskV6.Bridges.QuaternionClass.abelian_blind`,
`ObeliskV6.Bridges.QuaternionClass.torus_blind`, `ObeliskV6.Bridges.QuaternionClass.Twisted.not_coboundary`,
`ObeliskV6.Bridges.QuaternionClass.Twisted.abelian_blind`. **NEW** for the twisted class on $E$ (an
explicit example by the classical method; not found in three mathematics-only searches). The $Q_8$
class is classical: $H^3(Q_8; \mathbb{Q}/\mathbb{Z}) \cong \mathbb{Z}/8$ and this is its element $4$
(Atiyah 1961; Davighi–Gripaios–Lohitsiri 2022). Computed outside Lean and not claimed here: that the
class is the only such one, that no untwisted class on $E$ does this, and that the detecting cycle is
the fundamental class of $S^3/Q_8$.
In the sandwich (**CITED**: `boundaries` takes Ostrik's classification of module categories as a
hypothesis, and that no anyon twist changes rests on Coste–Gannon–Ruelle's Eq. 5.21, quoted and not
formalised, both in `Cited.DijkgraafWitten`; the $Q_8$ class is classical, so C63's NEW does not pass
to this reading): the class is trivial on a subgroup $H$
exactly when $H \ne Q_8$, so $\mathrm{Vec}^{Q_8}_\omega$ and $\mathrm{Vec}^{Q_8}$ have module
categories over every abelian subgroup and differ only at $Q_8$ itself, which only the untwisted
boundary carries. Every $\beta_a$ has a trivialisation with $\varepsilon_a(a) = 0$, forced to be an
integer at $a = \pm 1$, so no anyon twist changes.
`ObeliskV6.Bridges.QuaternionSandwich.trivialOn_iff`, `ObeliskV6.Bridges.QuaternionSandwich.boundaries`,
`ObeliskV6.Bridges.QuaternionSandwich.beta_trivial`, `ObeliskV6.Bridges.QuaternionSandwich.central_rigid`.

**C76. A 3+1D twist that no abelian subgroup sees.** On $G = Q_8 \times \mathbb{Z}/2$, with $a$ the
projection to $\mathbb{Z}/2$, the class $\omega = [x \smile x \smile y \smile a]/2 \in H^4(G; \mathbb{Q}/\mathbb{Z})$
is not zero (a 44-term integral 4-cycle, the cross product of C63's cycle with the circle of the
$\mathbb{Z}/2$ factor, pairs with it to $-3/2$, against every rational 3-cochain), and its restriction
to every abelian subgroup is a coboundary (each lies in $\langle i\rangle \times \mathbb{Z}/2$,
$\langle j\rangle \times \mathbb{Z}/2$ or $\langle k\rangle \times \mathbb{Z}/2$). The classes
$[x \smile a^3]/2$ and $[y \smile a^3]/2$ are detected by abelian probes, and the three are independent;
with $H^4(G; U(1)) \cong (\mathbb{Z}/2)^3$ (Künneth, not formalised), $\omega$ is the only nonzero class
killed by every abelian subgroup: $Ш^4(G) = \mathbb{Z}/2$. Under Décoppet's criterion
(`Cited.PointedMorita`), $\mathbf{2Vect}^\omega_G$ is not Morita equivalent to $\mathbf{2Vect}_G$, while for
every abelian $A$, $\mathbf{2Vect}^{\omega|A}_A$ is Morita equivalent to $\mathbf{2Vect}_A$: every abelian
sub-sandwich is untwisted, the whole is not. That the two Drinfeld centres differ is Décoppet's
conjecture (Rem. 5.3.5), not claimed.
`ObeliskV6.Bridges.QuaternionFourClass.not_coboundary`, `…abelian_blind`, `…pairing_matrix`,
`…control_detected`, `…invisible_twist`; `ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion`.
**JOIN** (Ш^n is Moravec's, arXiv:2512.17068; the Morita criterion is Décoppet's, arXiv:2211.04917,
proof of Prop. 5.3.9; the class is C63's crossed with $a$; an explicit order-16 degree-4 witness was
not found).

**C29. Non-invertible objects over the degree-5 datum.** One level down, $\omega$'s commutator sign
is the bicharacter of $\mathrm{TY}(\mathbb{Z}/2^2, \chi_\omega, \pm\tfrac12)$. One level up, as a
0-form symmetry in 3+1, the subgroups on which the anomaly $c_1/2$ vanishes, and which can therefore
be gauged on all of spacetime, are exactly $\langle X\rangle$, $\langle Z\rangle$,
$\langle XZ\rangle$ (`carried_by_pair`); the whole group cannot be gauged. The three generators
swap, shear and 3-cycle of $\mathrm{GL}(2, \mathbb{F}_2)$ preserve $c_1/2$.
`ObeliskV6.Bridges.LadderSurface.ty_exists`, `ObeliskV6.Bridges.LadderSurface.swap_preserves`,
`ObeliskV6.Bridges.LadderBoundaries.carried_by_pair`. **CITED** (Bhardwaj–Tachikawa).

**C30. Duality and triality act on the boundaries.** The mirror preserves both $\chi$ and $q$ (the
duality). The 3-cycle preserves $\chi$ only (the triality). $XZ$ is $S$ in
$\mathrm{SL}(2,\mathbb{Z})$, and the mirror is $S$ mod 2.
`ObeliskV6.Bridges.OneFormSandwich.swap_preserves_both`, `ObeliskV6.Bridges.OneFormSandwich.cycle_preserves_chi_not_q`,
`ObeliskV6.Bridges.DualityResponse.S_mod2_is_swap`. **JOIN**.
*Referee's note:* the underlying mathematics is Aharony–Seiberg–Tachikawa (2013), credited here for this corollary; the 3-cycle's preservation of $\chi$ is automatic ($\chi$ is the unique nondegenerate alternating form on $\mathbb{F}_2^2$).

**C31. The fourth distinction selects Ising.** On the pairing space of a line with two fusion
channels, the channel sign of one pairing exchanges the other pairing's channels exactly when
$d^2 = 2$.
`Obelisk.Substrate.Harmonic.ising_selects_harmonic`, `Obelisk.Substrate.twoChanC_zero_iff`. **JOIN**.
*Referee's note:* the recoupling matrix is an input from the literature, as the module header says, and the module is in `Analysis` (real numbers, Mathlib).

**C32. The plane is the line of $\mathrm{Rep}(D_4)$.** The signed words fuse as
$\mathrm{Rep}(D_4)$, with $m \otimes m = 1 + a + b + ab$. In dimension $n$ a rank-one form has
$\cos^2 = 1/n$ against $I$ (`rank_one_angle`); for $n = 2,\dots,5$ this number equals $1/d_m^2$ of
$\mathrm{TY}(\mathbb{Z}/n)$, both being $1/n$ (`angle_matches_ty_number`, an equality of numbers, no map
between them). The two pairs of distinctions are unbiased.
`ObeliskV6.Bridges.SignedWords.characters_fuse`, `ObeliskV6.Bridges.MirrorFusion.rep_D4`,
`ObeliskV6.Bridges.SignedWords.rank_one_angle`,
`ObeliskV6.Bridges.SignedWords.angle_matches_ty_number`, `ObeliskV6.Bridges.SignedWords.distinctions_unbiased`.
**CLASSICAL** (character theory of $D_4$, mutually unbiased bases, $\cos^2 = 1/n$); the numerical
match $\cos^2 = 1/d_m^2$ is recorded as an observation (prior-art no. 7 found no source for it).

**C33. The toric datum.** The double braiding of the four states is trivial exactly when
$\chi = 0$. The mirror acts as $e \leftrightarrow m$ and preserves $q$, and the action
fractionalises uniquely.
`ObeliskV6.Bridges.ToricDatum.monodromy_is_linking`, `ObeliskV6.Bridges.ToricAction.rho_preserves_q`,
`ObeliskV6.Bridges.ToricAction.fractionalization_unique`. **CITED** (Barkeshli–Bonderson–Cheng–Wang;
Drinfeld–Gelaki–Nikshych–Ostrik).
*Referee's note:* precisely, the double braiding of the quandle $R_4$ fixes a pair of states exactly when the surfaces over them (assigned by the parity of the label) have $\chi = 0$.

**C34. The twist defects map onto Ising.** The twisted sector of $e \leftrightarrow m$ has
$\sigma_\pm^2 = 1 + f$, and the six labels form $\mathrm{Ising} \boxtimes \mathrm{Vec}(\mathbb{Z}/2)$
as fusion rings. Forgetting the $\mathbb{Z}/2$ label is a fusion-ring map onto Ising that sends
$\sigma_\pm$ to the duality line, with $d_\sigma = \sqrt2$.
`ObeliskV6.Bridges.TwistDefects.twist_is_ising_times_vec2`, `ObeliskV6.Bridges.TwistIsing.onto_ising`,
`ObeliskV6.Bridges.TwistIsing.dim_preserved`. **CLASSICAL** (Bombin 2010; prior-art no. 7).

**C35. The junction labels are the two dualities.** Under choice S, two words
$x = 0011 \in \text{enriques} \setminus \text{gtvw}$ and $z = 0202 \in \text{gtvw} \setminus
\text{enriques}$ braid with phase $-1$ ($\beta(x,z) = 2$), the same sign as $XZ = -ZX$. Realising
$x \mapsto X$, $z \mapsto Z$ (a choice, consistent modulo the boundaries' intersection, which
contains $2x$) makes the four distinctions the ports of the two realised labels.
`ObeliskV6.Bridges.JunctionPair.junction_phase`, `ObeliskV6.Bridges.JunctionPair.junction_ports`. **JOIN**.

**C36. Gapped boundaries as codes.** GTVW and an Enriques code are self-dual spin boundaries that
meet in 8 words with anticommuting junction labels. On the planar code, the swap with Hadamard is
electric–magnetic duality.
`ObeliskV6.Forms.CodePair.gtvw_self_dual`, `ObeliskV6.Forms.CodePair.labels_anticommute`,
`ObeliskV6.Bridges.PlanarCode.phi_logicals`. **CLASSICAL**.

**C37. Ising's fusion ring.** $N$ has no inverse and no whole-number size, since $d(N)^2 = 2$. The
only nontrivial grading puts $N$ alone in grade 1, and $N$ sits at the exchange.
`ObeliskV6.Fusion.Ising.N_no_inverse`, `ObeliskV6.Fusion.Ising.no_nat_size`,
`ObeliskV6.Fusion.Ising.grading_unique`, `ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange`.
**CITED** for the last step (Etingof–Nikshych–Ostrik); the ring facts are classical.

### 4.6 Information

**C38. The one-bit theorem.** Take a symmetric response law whose collision probability exceeds
$\tfrac12$. Then exactly one response holds a majority, and it is either leaving the probe or
harmonic conjugation; if leaving the probe is not a majority, it is harmonic conjugation. The bound is sharp
at exactly one bit. Every continuous path from the identity to the harmonic response crosses one
bit.
`ObeliskV6.Bridges.Information.OneBit.exists_majority`,
`ObeliskV6.Bridges.Information.OneBit.majority_unique`, `ObeliskV6.Bridges.Information.OneBit.self_inverse`,
`ObeliskV6.Bridges.Information.OneBit.one_bit`, `ObeliskV6.Bridges.Information.OneBit.one_bit_sharp`,
`ObeliskV6.Bridges.Information.OneBitHarmonic.one_bit_harmonic`,
`ObeliskV6.Analysis.Information.OneBitBarrier.barrier`. **JOIN** (the combined statement; each
ingredient is classical, prior-art no. 5).
One bit is also an algebraic relation. Let a port $V = 2Q - 1$ act on the maximally mixed state of a
sector $P$. Its Lüders map raises collision entropy by at most one bit: $\mathrm{tr}\,N(P)^2 \ge
\tfrac12 \mathrm{tr}\,P$. Equality holds exactly when $PQP = \tfrac12 P$, that is $PVP = 0$. One bit
on both sectors of $U$ is $UV + VU = 0$, and conversely.
`ObeliskV6.Analysis.Information.OneBitClifford.one_bit_iff`,
`ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_iff`,
`ObeliskV6.Analysis.Information.OneBitClifford.one_bit_forces_anticomm`,
`ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_of_anticomm`.
**JOIN** (two-projection theory; the one-bit reading of its equality case).

**C72. One bit forces the Clifford relations.** Let ports $U_i = P_i - Q_i$ ($i < n$, $n \ge 2$) be
involutions in any ring, each with a finite $-$ corner. Suppose each $+$ sector gains one bit under
every later port ($P_i U_j P_i = 0$ for $i < j$), and the seed's $-$ sector does too
($Q_0 U_1 Q_0 = 0$). Then every two ports anticommute and every port is balanced ($U_0 P_i U_0 = Q_i$).
That is $n(n-1)/2 + 1$ equalities, with no angle or cone among the premises. The key step is
spreading: a balanced port with a finite corner turns one bit on the $+$ sector alone into one bit
on both. The span is then the spin factor, $(\sum c_i U_i)^2 = \sum c_i^2$, whose positive cone is
round. The seed's second sector cannot be dropped: $U = \mathrm{diag}(1,-1,-1)$, $V = X \oplus (-1)$
has $PVP = 0$ but $UV + VU = \mathrm{diag}(0,0,2)$.
`ObeliskV6.Bridges.Information.SeedClifford.spread`,
`ObeliskV6.Bridges.Information.SeedClifford.one_bit_clifford`,
`ObeliskV6.Bridges.Information.SeedClifford.all_balanced`,
`ObeliskV6.Bridges.Information.SeedClifford.square_law`,
`ObeliskV6.Bridges.Information.SeedClifford.untested_sector_witness`. **JOIN** (isoclinic families
are Clifford representations: Wong 1961, Wolf 1963; Jordan–von Neumann–Wigner for the spin factor;
the count $n(n-1)/2 + 1$ and the finite-corner spreading step were not found). With C38's appended
OneBitClifford sentence, the entropy-to-compression step is proved for the maximally mixed state of
each sector; for general faithful states it is open (T1).
The other direction holds for every state on the sector: if the port is fair and private there
($PQP = \tfrac12 P$), then $\mathrm{tr}\,N(\rho)^\alpha = 2^{1-\alpha}\,\mathrm{tr}\,\rho^\alpha$ for every
integer $\alpha \ge 1$, so the Rényi entropy of every integer order $\alpha \ge 2$ rises by exactly one bit,
faithful or not. (That von Neumann entropy then rises by one bit too follows because the moments fix the
spectrum; this step is stated, not formalised.)
`ObeliskV6.Analysis.Information.RenyiFactor.corner_pow`,
`ObeliskV6.Analysis.Information.RenyiFactor.trace_pow`,
`ObeliskV6.Analysis.Information.RenyiFactor.renyi_gain`.

**C39. The majority theorem.** If every law is symmetric, has collision probability above
$\tfrac12$ and gives leaving the probe at most $\tfrac12$, the majority response of every pair and
probe is the harmonic conjugate. A bijection carrying one such system's majorities to another's is
projective, with either sign of determinant. Since every such majority is the harmonic conjugate,
carrying majorities is the same as carrying harmonic conjugates, and the statement is von Staudt's
theorem.
`ObeliskV6.Bridges.Majority.majority_theorem`. **CLASSICAL** (von Staudt, prior-art no. 5).

**C40. The Hilbert distance.** On positive forms the Hilbert distance is
$D_{\max}(A\|B) + D_{\max}(B\|A)$. From $\omega$ it is $\log\frac{1+r}{1-r}$, and the boundary is at
infinite distance. This is the Hilbert metric without the factor $\tfrac12$, so the disc has
curvature $-\tfrac14$; the Klein model of curvature $-1$ is $\tfrac12\log$ of the cross-ratio
(Berthier 2020, eq. (73)), giving $\operatorname{artanh} r$ from $\omega$.
`ObeliskV6.Analysis.Information.HilbertDisk.hilbert_eq_dmax`,
`ObeliskV6.Analysis.Information.HilbertDisk.hilbert_state_omega`,
`ObeliskV6.Analysis.Information.HilbertDisk.no_dmax_to_boundary`. **CLASSICAL** (the Hilbert
projective metric; Bushell; Reeb–Kastoryano–Wolf).

**C41. The cross-ratio as odds.** On an axis through the ports, the cross-ratio of two states with
the ports is their ratio of odds. Its logarithm is additive, and the log-odds has derivative twice
the Fisher information.
`ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis`,
`ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_deriv_twice_fisher`. **CLASSICAL**.

**C42. Entropies mark the boundary.** Every spectral quantity of a two-state law is a function of
its determinant. For any function of the Bloch length $r$ that is strictly decreasing on $[0, 1]$
(Shannon, collision and Tsallis entropy are proved to be), $\Gamma_0$ ($r = 1 - h$) is equality of
its value at the state with its value at length $1 - h$; likewise the fold's cost is a strictly
decreasing function of $h_{\max} = 1 - r$, and $\Gamma_0$ is $h_{\max} = h$. These are restatements
of $r = 1 - h$, not characterisations by entropy.
`ObeliskV6.Analysis.Information.FormEntropy.entropies_mark_boundary`,
`ObeliskV6.Analysis.Information.BoundaryEntropy.boundary_iff_cost_eq`. **CLASSICAL**.

**C43. The first law.** With $K = -\log\rho_A$: $\Delta S - \Delta\langle K\rangle = -D(\sigma\|\rho_A)$
exactly. On the flat states of the area law, entropy is stationary.
`ObeliskV6.Analysis.Information.FirstLaw.first_law_exact`,
`ObeliskV6.Analysis.Information.FirstLaw.flat_stationary`. **CLASSICAL** (Blanco–Casini–Hung–Myers).

**C44. The boost temperature.** A state of Bloch length $r$ is
$\rho \propto \exp(\ell\,\hat n\cdot\sigma/2)$ with $\ell = \log\frac{1+r}{1-r}$, equivalently the
centre boosted by rapidity $\ell/2 = \operatorname{artanh} r$, along any direction $\hat n$ in the real $(x, z)$ plane ($N = n_xX + n_zZ$, $N^2 = I$). Its
modular Hamiltonian is $-\ell$ times the generator $\hat n\cdot\sigma/2$, and $\ell$ is the Hilbert
distance from $\omega$. Every $\beta \ge 0$ occurs, so the state sets the
temperature, not the boost.
`ObeliskV6.Analysis.Information.BoostTemperature.state_is_boost`,
`ObeliskV6.Analysis.Information.BoostTemperature.modular_is_boost`,
`ObeliskV6.Analysis.Information.BoostTemperature.beta_is_distance`,
`ObeliskV6.Analysis.Information.BoostTemperature.rapidity_half`,
`ObeliskV6.Analysis.Information.BoostTemperature.boost_centre`,
`ObeliskV6.Analysis.Information.BoostTemperature.modular_any_direction`. **JOIN** (the pieces are
classical: the Gibbs form, the Klein distance $\operatorname{artanh} r$ from the centre, and the
Lüders map as a Lorentz boost in Berthier–Provenzi 2022; the identification of $\beta$ with the
distance from $\omega$ and of the modular Hamiltonian with the boost generator was not found, in
the 2020–22 colour papers or elsewhere, prior-art no. 11).
One quantity: distance from $\omega$ and inverse temperature are $\log\frac{1+r}{1-r}$ (the parameter of $g_\ell \propto \rho$; the boost carrying $\omega$ to $\rho$ has rapidity half of it, $\operatorname{artanh} r$; with the Hilbert metric without $\tfrac12$, of curvature $-\tfrac14$, and $\beta$ against $-Z/2$), infinite at the boundary, $2\pi$ exactly at $r = \tanh\pi$: `ObeliskV6.Analysis.Information.FormTemperature.one_quantity`, `...FormTemperature.at_two_pi`.

**C74. Tunnelling.** One step of the tight-binding wave equation is a unimodular $M$ that keeps its
own form $Q_M(v) = \omega(v, Mv)$, with $\det Q_M = 1 - (\mathrm{tr}\,M/2)^2$: an allowed band,
its edge and a gap are the definite, degenerate and indefinite strata of $Q_M$, and for a barrier
step $Q_M$ is a positive multiple of a remainder $\rho - h\omega$ whose cone is the band edge
$|E - V| = 2$. Solving the matching equations, $N$ barrier sites transmit
$T = 4s^2/(4s^2 + V^2 U_{N-1}((E-V)/2)^2)$, one law across the three strata: $R/T$ is bounded in
$N$ in a band, grows as $N^2$ at the edge and as $\sinh^2 N\kappa$ in the gap, with $\cosh\kappa =
|E - V|/2$. With $\eta_N = \log((1+\sqrt{R_N})/(1-\sqrt{R_N}))$, the Hilbert distance from $\omega$
of the state of Bloch length $\sqrt{R_N}$ (and its inverse temperature, C44), $\eta_N/N \to 2\kappa$:
the tunnelling exponent is the growth rate of that distance, and $-\log T_N$ differs from $\eta_N$ by
less than $2\log 2$.
`ObeliskV6.Analysis.Tunnelling.stepForm_invariant`, `ObeliskV6.Analysis.Tunnelling.stepForm_det`,
`ObeliskV6.Analysis.Tunnelling.barrierForm_remainder`, `ObeliskV6.Analysis.Tunnelling.transmission`,
`ObeliskV6.Analysis.Tunnelling.interior_bounded`, `ObeliskV6.Analysis.Tunnelling.edge_law`,
`ObeliskV6.Analysis.Tunnelling.gap_law`, `ObeliskV6.Analysis.Tunnelling.gap_rate`,
`ObeliskV6.Analysis.Tunnelling.gap_distance_rate`, `ObeliskV6.Analysis.Tunnelling.neg_log_bounds`.
**JOIN** (the trace criterion and the disc action are Monzón–Sánchez-Soto, Phys. Rep. 2012; the
$N$-period law is Abelès's and Griffiths–Steinke's; the decay rate $2\kappa$ is classical; the join is
the stratum of the step's own form and the reading of the boost parameter as the Hilbert distance
from $\omega$).

**C45. The fold is the condensation defect.** $C = 1 + \eta$ squares to $2C$. Its action on
operators factors through the fold $E(x) = \tfrac12(x + \eta x\eta)$, which with $\eta = Z$ is the
qubit fold.
`ObeliskV6.Analysis.Information.FoldChannel.cond_sq`, `ObeliskV6.Bridges.Information.FoldDefect.cond_sq_three`,
`ObeliskV6.Analysis.Information.FoldChannel.defect_factors_through_fold`. **CLASSICAL** (the
conditional expectation onto the commutant of an involution; the local action of the
Kramers–Wannier defect is Okada–Tachikawa, checked at $N = 3, 4$ by `local_action_three/four`, not
used as a hypothesis).

**C46. Seam cells.** The cell of an interval is a conditional mutual information. The price of
cutting a chain to memory $m$ is the sum of the cells of span greater than $m$.
`ObeliskV6.Analysis.Information.SeamShannon.cell_eq_cmi`,
`ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_eq_cells`. **CLASSICAL**.

### 4.7 Dynamics

**C47. Divisibility is read by the cross-ratio.** Read the flow $pI + qA$ in a basis $e_0, e_1$.
Its shadow collapses exactly where the permanent $1 - 2q^2F(e_0)F(e_1)$ vanishes, and after the
collapse it does not divide. The sign of $F(e_0)F(e_1)$ is the cross-ratio of the reading with the
ports. So a reading never sees the shadow collapse when the ports separate its two directions or
one of them is a port (`never_singular`). When both directions lie on one side, the shadow
collapses at exactly one value of $q^2$, and from a collapsed point no table joins to any later
uncollapsed point (`fails_across`). So a reading sees the flow as divisible when the ports separate
its two directions or one of them is a port: the shadow process along the flow is then divisible,
every earlier time dividing to every later one. When both directions lie on one side and the
collapse falls at a rational point of the flow, the process through it is indivisible, and for an
exterior or boundary generator the shadow process along the whole flow is indivisible. (A one-sided
reading whose collapse is at an irrational point is not covered.)
`ObeliskV6.Bridges.ReadingShadow.singular_exactly_at`, `ObeliskV6.Bridges.ReadingShadow.never_singular`,
`ObeliskV6.Bridges.ReadingShadow.fails_across`,
`ObeliskV6.Bridges.ReadingShadow.sign_is_cross_ratio`,
`ObeliskV6.Bridges.ReadingDivides.separated_divisible`,
`ObeliskV6.Bridges.ReadingDivides.one_sided_indivisible`,
`ObeliskV6.Bridges.ReadingDivides.one_sided_flow_indivisible`. **NEW** (prior-art no. 4, its strongest
candidate).

**C48. The three parts as flows.** For $A^2 = sI$ the elements $pI + qA$ with $p^2 - sq^2 = 1$ form
a group. The interior's shadow is indivisible in every basis, because the interior flow returns to
$-I$, whose shadow is the identity; the Lean lemma holds for any process that leaves the
permutations and returns. On $A_c$ the shadow process along the flow is divisible for every
$c \ge 0$. For every $c < 0$ there is a rational point $P$ of the flow such that the process
$I, P, -I$ is indivisible; only the interior flow reaches $-I$.
`ObeliskV6.Bridges.FlowShadow.flow_mul`, `ObeliskV6.Bridges.FlowShadow.conic_mul`,
`ObeliskV6.Bridges.FlowShadow.flow_one`, `ObeliskV6.Bridges.FlowShadow.flow_inv`,
`ObeliskV6.Bridges.FlowShadow.interior_indivisible`,
`ObeliskV6.Bridges.FlowShadow.rot_divides_iff`, `ObeliskV6.Bridges.ReadingDivides.Ac_divisible`,
`ObeliskV6.Bridges.ReadingDivides.Ac_interior_indivisible`. **JOIN** (Barandes: unistochastic shadows are
indivisible).

**C49. The unitary interior and the shared port.** The interior's unitary flow is divisible
exactly in readings through its complex ports, and a real reading is harmonic with them. Two
agents on a shared port never collapse *when read with the shared port as the first direction*
(`never_collapses`: a determinant-one matrix fixing the first direction has permanent one).
`ObeliskV6.Bridges.UnitaryShadow.eigen_reading_divisible`,
`ObeliskV6.Bridges.UnitaryShadow.off_eigen_indivisible` (for "exactly"),
`ObeliskV6.Bridges.UnitaryShadow.cross_ratio` (for "harmonic"),
`ObeliskV6.Bridges.SharedPortShadow.never_collapses`. **NEW**.

**C50. Memory cost against indivisibility.** With the diamond at contrast $1/2$, a classical model
of the noisy quarter-turn needs three states exactly when $3r^2 \le 1$, and four always suffice. The
$X$ reading is indivisible at every nonzero $r$, and no two-state model holds the diamond at any
nonzero contrast. The second fact is the diamond's geometry, so it holds independently of the
first.
`Obelisk.Readings.Dynamics.MemoryCost.three_states_iff`,
`Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice`,
`Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible`,
`Obelisk.Readings.Dynamics.MemoryCost.two_states_fail`,
`Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility`. **JOIN** (the threshold is
Dmitriev–Dynkin and Karpelevič; the identification with the indivisibility cost was not found,
prior-art no. 3).

**C64. Three states hold the diamond exactly up to $2/3$.** Three points of the square
$[-1,1]^2$ whose mixtures give $(\pm\lambda, 0)$ and $(0, \pm\lambda)$ exist exactly when
$\lambda \le 2/3$; the triangle $(-1,-1), (1,-1/3), (-1/3,1)$ attains it. Four states always suffice,
so the static memory cost of the four preparations, with no gate, is three states up to contrast
$2/3$ and four above. The four rational certificates are a case split covering every triangle.
`ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound`,
`ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff`,
`Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond`. **JOIN** (a classical three-level system is
a triangle in the response square, as in classical-trit dimension witnesses; the threshold $2/3$ for
the diamond was not found).

**C65. Two gates on three states.** Nonnegative row-stochastic $3 \times 3$ matrices $U, V$ with
$\mathrm{tr}\,U = \mathrm{tr}\,V = \mathrm{tr}\,UV = 1$ and $\mathcal{A} = (\mathrm{tr}\,U^2 - 1)/2 > 0$,
$\mathcal{B} = (\mathrm{tr}\,V^2 - 1)/2 > 0$ have $1/\mathcal{A} + 1/\mathcal{B} \ge 4$, with no common
stationary law assumed. Hence a time-homogeneous three-state model carrying both damped reflections
$aS_0$ and $bS_1$ (one stochastic table per gate, conjugate to the gate by an invertible means matrix)
exists only when $a^{-2} + b^{-2} \ge 4$. The transposition mixtures attain equality in the matrix
inequality along $\mathcal{A} \in [1/3, 1]$. The converse is also proved: for $0 < a, b \le 1$ and
contrast $0 \le \lambda \le \tfrac12$, a common three-state model exists exactly when
$a^{-2} + b^{-2} \ge 4$. A balanced triangle carries each gate by its barycentric table, and the
triangle pointed at a boundary point $(u_0, v_0)$ with $2au_0 \le 1$, $2bv_0 \le 1$ makes both tables
nonnegative.
`ObeliskV6.Analysis.Memory.CommonMemory.stochastic_bound`,
`ObeliskV6.Analysis.Memory.CommonMemory.common_memory_bound`,
`ObeliskV6.Analysis.Memory.CommonMemory.boundary_attained`,
`ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff`,
`ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_iff`. **NEW** (one matrix's spectrum is
Karpelevič and Dmitriev–Dynkin; a joint bound for two matrices tied by $\mathrm{tr}\,UV$ was not
found).

**C77. The exact distance of the witness table.** Take the four preparations at contrast $\lambda$,
the gates $sS_0$, $sS_1$ with equal retention $s$, and the probes $X$, $Z$. Over every admissible
three-state model (row-stochastic preparations, nonnegative row-stochastic gates, responses in
$[-1, 1]$; no stationarity, symmetry or divisibility assumed), the least worst-case error is at
least $\lambda r_s/2$, from the fact that two stochastic $3 \times 3$ gates have quotient Gram form
with least eigenvalue at most $\tfrac12$. At $s = 3/4$ this is exact:
$d(3/4, 3/4, \lambda) = \lambda(8 - \sqrt{61})/24$ for $0 < \lambda \le \tfrac12$, which is
$(8 - \sqrt{61})/48 \approx 0.0039531$ at $\lambda = \tfrac12$. An explicit model over
$\mathbb{Q}(\sqrt3, r)$, $48r^2 - 64r + 1 = 0$, attains it with all 24 errors $\pm r/4$. For other
equal retentions only the lower bound is proved, and unequal retentions are not covered; the point
$3/4$ lies outside C65's region and is not C66's optimum.
`ObeliskV6.Analysis.Memory.OptimalWitness.gram_stochastic`,
`ObeliskV6.Analysis.Memory.OptimalWitness.lower_bound`,
`ObeliskV6.Analysis.Memory.OptimalWitness.witness_lower`,
`ObeliskV6.Analysis.Memory.OptimalConstruction.witness_admissible`,
`ObeliskV6.Analysis.Memory.OptimalConstruction.dist_eq`. **NEW** (the nearest source, Cobucci et
al. 2026, treats preparations only).

**C66. The best two-gate design for three states.** For the four preparations, the gates $aS_0$,
$bS_1$ and two probes at contrast $\lambda$, let $d(a,b,\lambda)$ be the least worst-case error of a
common three-state model. Then $d$ is monotone in each gate strength (mix the gate with a reset to the
averaged preparation), and $d(a,b,\lambda) \le 2\lambda\, d(a,b,1/2)$. Given two named
computer-assisted certificates (a central envelope and an exterior bank) and the peak value, the
design gap
$\varepsilon^* - d(a,b,\lambda) \ge (1-2\lambda)\varepsilon^* + (\lambda/25000)\max\{(L-a^*)^2, (U-a^*)^2\}$
holds on the whole domain, so the optimum $\varepsilon^* \approx 0.0048588$ is reached only at
$\lambda = 1/2$ on $ab = 1/\sqrt3$.
`ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a`, `ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b`,
`ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale`, `ObeliskV6.Analysis.Memory.DesignGap.design_gap`,
`ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates`,
`ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half`. **NEW**, conditional: the monotonicity
and the scaling are proved outright. The exterior bank is now proved outright: 575 exact rational
models are checked in the kernel (`ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank`), so the
gap and the optimum follow from the central envelope and the peak value
(`ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central`). Those two
certificates are not kernel-checked, so C66 stays NEW conditional on them.

**C75. The memory invariant is a transition probability.** For every pair of $2 \times 2$ matrices,
$[A,B]^2 = qI$, and the classical-memory invariant of two gates
$\mathcal{I}(A,B) = \mathrm{tr}([A,B]^2)/(2\det(B - A))$ is $q/\det(B - A)$: the commutator square
over the separation of the gates; it scales as $\lambda^2$ under a common affine change. On two
dualities with $g = \mathrm{tr}(AB)/2$, $\mathcal{I} = 2(1 + g) = -\det(A + B)$, $q = \mathcal{I}(\mathcal{I} - 4)$,
$\mathcal{I}(A,B) + \mathcal{I}(A,-B) = 4$, and $q \le 0$ exactly when $0 \le \mathcal{I} \le 4$, so the causal
action $\tfrac12\max(q,0)$ is $\tfrac12\max(\mathcal{I}(\mathcal{I}-4), 0)$. On two rank-one idempotents
$\mathcal{I}(P,Q) = \mathrm{tr}(PQ)$, the cross-ratio of their images and kernels, which is the
transition probability $|\langle p|q\rangle|^2$ for symmetric projectors, and $q = -\mathrm{tr}(PQ)(1 -
\mathrm{tr}(PQ))$. The memory optimum $\mathcal{I} = 1$ forces $(AB)^3 = I$, realised by the
transpositions $(2\,3)$, $(1\,3)$ of three states: the standard representation of $S_3$. $\mathcal{I}$ is
not the causal action itself: a commuting pair has $\mathcal{I} = q = 0$ (closed route, OPEN.md).
`ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq`, `ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff`,
`ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv`,
`ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three`,
`ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three`. **JOIN** (each identity is
Cayley–Hamilton or the cross-ratio; the join is BM-012's memory invariant read as the transition
probability and as the other side of the causal action's commutator square).

**C51. Closure and lumpability.** A reading closes exactly when its obstruction $P\Phi(1-P)$
vanishes. For a pooling this is Kemeny–Snell lumpability. A merge lumpable for every action is
exact under every policy that reads only the merge.
`Obelisk.Readings.Dynamics.Closure.closes_iff_obstruction`,
`Obelisk.Readings.Dynamics.lumpable_iff_closes`, `Obelisk.Readings.Dynamics.Policy.merge_exact`.
**CLASSICAL** (Kemeny–Snell).
Lumpability is also an entropy equality: $H(Z_{t+1} \mid Z_t) = H(Z_{t+1} \mid X_t)$ exactly when the
chain is strongly lumpable, for any present law of full support.
`ObeliskV6.Analysis.Information.LumpEntropy.entropy_test`.

**C52. Signs, not fusion, make indivisibility.** On every periodic chain of at least two sites, the
Kramers–Wannier defect's shadow process ($1$, $|V|^2$, $\tfrac12|V^2|^2$) is indivisible: $|V|^2$ is
uniform, and $V^2 = (1+\eta)T$ has unequal columns. The normalised Ising fusion algebra, taken as stochastic tables, gives a divisible
process.
`ObeliskV6.Bridges.DefectShadowAll.defect_shadow_indivisible`,
`ObeliskV6.Bridges.DefectShadowAll.DD_eq`,
`Obelisk.Readings.Dynamics.Closure.ising_divides`. **NEW**.
*Referee's note:* the Ising-table divisibility holds for the powers of any stochastic table.

**C53. The swap: invertible above, a relation below.** The exchange of the two fields is an
involution where the angle is kept. On the cylinder it is a relation with $R^3 = R$ and
$R^2 \ne 1$, and it is not lumpable.
`ObeliskV6.Bridges.SwapShadow.R_three`, `ObeliskV6.Bridges.SwapShadow.R_two_not_id`,
`ObeliskV6.Bridges.SwapShadow.swap_not_lumpable`. **NEW**.
*Referee's note:* precisely, the swap of the two magnitudes $r$ and $t$ is an involution that keeps the angle at $r = 0$; on the quotient that forgets the angle at $r = 0$ it is a relation with $R^3 = R$, $R^2 \ne 1$, and in the two-angle, two-level model it is not lumpable.

### 4.8 Games

**C54. Ports as strategies.** An agent is an unordered pair of ports, and a population is a graph
with agents as edges. With independent port states, a second agent's reading, derived from the
incidence of ports, is worth to a Kelly bettor the entropy of the law of the port bet on when the two
agents share that port (one bit at the even law), and nothing when they share no port.
`Obelisk.Games.Agent.two_shared_same`, `ObeliskV6.Analysis.Games.shared_port_worth`,
`ObeliskV6.Analysis.Games.shared_port_half`,
`ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain`,
`ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain_half`,
`ObeliskV6.Analysis.Games.SharedPortKelly.disjoint_gain`. **JOIN** (Kelly 1956 and the value of
side information are classical; reading that value through port incidence is the join).

**C55. The triangle term.** The triple number $\mathrm{tr}(A[B,C])$ is zero on a star and
$-8[a,b][b,c][c,a]$ on a triangle. The cyclic part of a three-strategy zero-sum game is its triangle
sum times rock–paper–scissors. For three agents, the game in which each pair plays through the third
is a coboundary exactly when the triple number vanishes: always on a star, never on a triangle of
distinct ports (`medium_gradient_iff`, `star_gradient`, `triangle_not_gradient`). For a population,
a finite simple graph of agents on ports in general position, the game in which each meeting pair
plays through every third agent meeting both is a coboundary exactly when the graph has no
triangle; without a triangle the game vanishes, and a triangle makes its cyclic sum nonzero.
`Obelisk.Games.triple_star`, `Obelisk.Games.triple_triangle`, `Obelisk.Games.cyc_three`,
`Obelisk.Games.medium_gradient_iff`, `Obelisk.Games.star_gradient`,
`Obelisk.Games.triangle_not_gradient`, `Obelisk.Games.Population.pop_gradient_iff`. **JOIN**.

**C56. The cocycle criterion and the swap split.** A table is a gradient exactly when its triangle
sums vanish. With the vertical field paid $F \circ \Phi$, zero-sum is the same condition as oddness
under $\Phi$, and common interest is even. With guessing paid $1 - h$ and measuring paid
$\max(1 - h, r)$, the replicator rests exactly on the boundary.
`Obelisk.Games.gradient_iff_cocycle`, `Obelisk.Games.zeroSum_iff_odd`, `Obelisk.Games.rest_iff_boundary`.
**CLASSICAL** (the combinatorial Hodge decomposition of Jiang–Lim–Yao–Ye and Candogan et al.; the
swap and measure-or-guess parts are readings, true by definition).

**C57. The cubic of a game.** The two-port replicator is $xy(px + qy)/(x + y)$. Its three rest points
and its pole carry the cross-ratio $p/q$, and stability is the sign of $\kappa = p - q$ (from the
factorisation `rate_at_rest`).
`Obelisk.Games.rest_cubic`, `Obelisk.Games.game_cross_ratio`, `Obelisk.Games.kappa_bracket`,
`Obelisk.Games.rate_at_rest`. **CLASSICAL** (the 2-strategy replicator; Taylor–Jonker 1978;
Hofbauer–Sigmund 1998).

**C58. The one-bit game.** In the game that pays each response its weight under $\mu$ whatever the
population, harmonic conjugation is, below one bit, stable against every other response and no
other response is stable against it (this is C38 as a game). Selection takes the population's share
of the identity below one half (the population's own collision passes $\tfrac12$) within $n$ steps
once $(n + 1)(b - a) \ge a z_0$.
`ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique`, `ObeliskV6.Bridges.Games.ResponseGame.crossing_time`.
**JOIN** (a reading of C38).

**C59. CHSH.** $C^2 = 4 - [A_0, A_1] \otimes [B_0, B_1]$. Tsirelson's bound holds in the real slice,
and the optimum forces each party's settings to anticommute, so they are the two dualities of a
cell.
`ObeliskV6.Bridges.Games.CHSH.chsh_square`, `ObeliskV6.Bridges.Games.CHSH.tsirelson_bell`,
`ObeliskV6.Bridges.Games.CHSH.optimum_anticommute`. **CLASSICAL** (Tsirelson; Landau;
Summers–Werner).
In one system read in sequence (ports as involutions in any ring), the same sum of squares gives
$(U_1 - U_2 + U_3)^2 = 3 - 2S_3$ and, with a central $\sqrt2$, $L_1^2 + L_2^2 = 2\sqrt2(2\sqrt2 - S_4)$.
Where the cycle saturates ($L = 0$), the untested pairs are forced to $C_{13} = -\tfrac12$ (triangle)
and to anticommute (square). The bounds themselves and saturation need positivity in a faithful
state, which is cited, not proved. A cycle with negative sign class has classical maximum $n - 2$,
checked for $n \le 6$.
`ObeliskV6.Forms.SignedCycle.triangle_sos`, `ObeliskV6.Forms.SignedCycle.square_sos`,
`ObeliskV6.Forms.SignedCycle.triangle_saturated`, `ObeliskV6.Forms.SignedCycle.square_saturated`,
`ObeliskV6.Forms.SignedCycle.frustration`. **CLASSICAL** (Fritz 2010, temporal CHSH; Budroni–Emary
2014, the Leggett–Garg bound $3/2$; Braunstein–Caves 1990).
As a game: the referee asks one edge of the signed cycle and the answers win when their product is
the edge's sign. The classical value is $(n-1)/n$ in the negative sign class ($n = 3, \dots, 6$), so
the frustration is the classical defect; the triangle's bound $3/2$ is the value $3/4$ against the
classical $2/3$; and the CHSH game is the negative square. The negative cycle, Mermin's game and the
magic square share one obstruction: every classical variable occurs in exactly two constraints while
the required signs multiply to $-1$. The classical values are decided for $n = 3, \dots, 6$ only; the
triangle's and the square's values are arithmetic, so the quantum values rest on C59's cited
positivity step.
`ObeliskV6.Bridges.Games.CycleGame.cycleSum_wins`, `ObeliskV6.Bridges.Games.CycleGame.classical_value`,
`ObeliskV6.Bridges.Games.CycleGame.triangle_value`, `ObeliskV6.Bridges.Games.CycleGame.chsh_is_square`,
`ObeliskV6.Bridges.Games.CycleGame.cycle_frustrated`, `ObeliskV6.Bridges.Games.CycleGame.mermin_frustrated`,
`ObeliskV6.Bridges.Games.CycleGame.square_frustrated`.

**C73. Sparse data and the untested pair.** Certify two port relations, $c_{12} = a$ and
$c_{23} = b$. The unit-diagonal Gram matrix has $\det G = (1-a^2)(1-b^2) - (c - ab)^2$, so the
untested $c_{13}$ ranges over an interval about $ab$. It is fixed exactly when a certified pair is
at the edge, $(1-a^2)(1-b^2) = 0$. There, in any ring with no nonzero square-zero element,
$U_1 = aU_2$ and $U_1U_3 + U_3U_1 = 2ab$. Fair relations alone fix nothing:
$Z \otimes I$, $X \otimes I$, $Z \otimes Z$ have $c_{12} = c_{23} = 0$, yet
$U_1U_3 + U_3U_1 = 2\, I \otimes Z$ is not a scalar.
`ObeliskV6.Forms.GramCompletion.det_completion`, `ObeliskV6.Forms.GramCompletion.unique_iff`,
`ObeliskV6.Forms.GramCompletion.forced_scalar`, `ObeliskV6.Forms.GramCompletion.fair_not_enough`.
**CLASSICAL** (positive semidefinite completion; Grone–Johnson–Sá–Wolkowicz 1984).

**C60. Mermin.** The real words $XXX$, $XZZ$, $ZXZ$, $ZZX$ win Mermin's game with certainty, while
the classical value is $3/4$. They span a real Lagrangian of three cells.
`ObeliskV6.Bridges.Games.GHZ.no_classical`, `ObeliskV6.Bridges.Games.GHZ.quantum_certain`,
`ObeliskV6.Bridges.Games.GHZ.ghz_isotropic`. **CLASSICAL** (Mermin 1990).

**C61. The magic square and its corner.** The Mermin–Peres square lives in the real slice with
$J \otimes J$ at its corner. With $XZ$ and $ZX$ in the third row, only $J \otimes J$ among the
two-cell words closes it (`corner_forced`), and $J \otimes J$ is no multiple of a product of real
symmetric one-cell readings (`corner_not_local`). So in this square each party reads, on its own two
rebits, the one two-rebit observable that real local tomography of those two rebits misses.
`ObeliskV6.Bridges.Games.MagicSquare.corner_forced`, `ObeliskV6.Bridges.Games.MagicSquare.corner_not_local`.
**JOIN** (the link to local tomography, prior-art no. 2; the square itself is classical).

**C67. Transport between cells and its holonomy.** Two cells $\{x,s\}$, $\{y,s\}$ sharing the port
$s$ are joined by the unique map that keeps the vector $s$, sends $x$ to a multiple of $y$ and keeps
the bracket. A star of three cells is flat. Around any triangle of cells the holonomy has $H^2 = -1$
and $H \ne \pm 1$, whatever the ports: a quarter turn. Around a square,
$\mathrm{tr}\,H = -(x + 1/x)$ with $x$ the cross-ratio $[a,b][c,d]/([a,d][b,c])$, and $H = -1$ at the
harmonic quadruple. For three cells the flat case is the star, where the games triple number
vanishes (C55, C56). Loops of four or more cells carry a cross-ratio the games cocycle does not see:
a four-cycle of ports has no triangle, so its game is a gradient, yet its square of cells is curved
for generic ports.
`ObeliskV6.Bridges.PortTransport.transport_forced`, `ObeliskV6.Bridges.PortTransport.star_flat`,
`ObeliskV6.Bridges.PortTransport.triangle_sq`, `ObeliskV6.Bridges.PortTransport.triangle_curved`,
`ObeliskV6.Bridges.PortTransport.square_trace`, `ObeliskV6.Bridges.PortTransport.square_flat`,
`ObeliskV6.Bridges.PortTransport.star_triangle_games`. **JOIN** (the stated choice: the shared port is
kept as a vector; the holonomy computations are elementary $SL(2)$ algebra, near the cross-ratio
coordinates of $SL(2)$ monodromy).
Over $\mathbb{Q}(i)$ the transports are linear with determinant $1$, so they lie in $SL(2, \mathbb{C})$.
Acting on the Hermitian forms by $Q \mapsto gQg^\dagger$, each keeps $\det Q$, hence the light cone
and every causal class, and carries null rays to null rays. A triangle's holonomy is a Lorentz
transformation of order exactly two: it carries the null ray of $a$ to that of $b$. The harmonic
square acts as the identity.
`ObeliskV6.Bridges.SelfDualHolonomy.det_transport`, `ObeliskV6.Bridges.SelfDualHolonomy.transport_keeps_det`,
`ObeliskV6.Bridges.SelfDualHolonomy.lorentz_outer`, `ObeliskV6.Bridges.SelfDualHolonomy.triangle_on_forms`,
`ObeliskV6.Bridges.SelfDualHolonomy.triangle_moves_null_ray`,
`ObeliskV6.Bridges.SelfDualHolonomy.square_flat_on_forms`. **JOIN** ($SL(2,\mathbb{C}) \to SO^+(1,3)$ on Hermitian forms is classical; the join is that the transport between cells is that action).

**C68. The common information of the parity relation.** Let $n$ agents answer $S \in \{\pm1\}^n$ with
the noisy parity law $P_\lambda(s) = 2^{-n}(1 + \lambda \prod_i s_i)$. Write
$f(a) = \log 2 - h((1+a)/2)$ and $g_n(z) = n f(|z|^{1/n})$. Wyner's common information, the least
$I(S;W)$ over finite shared sources $W$ given which the answers are independent, is
$C_n(\lambda) = \breve g_n(\lambda) - f(\lambda)$, where $\breve g_n$ is the lower convex envelope of
$g_n$ on $[-1,1]$, exactly, for every $n \ge 1$ and $|\lambda| \le 1$. The converse is Jensen's
inequality; the optimal source is a uniformly random sign pattern of product $\operatorname{sign} z$
with conditional means $|z|^{1/n}$, mixed over points $z$. At $|\lambda| = 1$ the sharp parity
relation costs $n - 1$ bits. The envelope is explicit for every $n$. For $n \ge 3$ let $a_n \in (\sqrt{(n-2)/n}, 1)$ solve
$a_n \operatorname{artanh} a_n = n f(a_n)$, and put $\kappa_n = n f(a_n)/a_n^n$. Then
$C_n(\lambda) = \kappa_n|\lambda| - f(\lambda)$ for $|\lambda| \le a_n^n$, and
$C_n(\lambda) = n f(|\lambda|^{1/n}) - f(\lambda)$ above. For $n \le 2$ the curved form holds for
every $\lambda$. And $\kappa_n/n \to \log 2$: in the linear regime the shared randomness per agent
tends to $|\lambda|$ bits.
`ObeliskV6.Analysis.Games.ParityWyner.wyner_explicit`, `ObeliskV6.Analysis.Games.ParityWyner.wyner_two`,
`ObeliskV6.Analysis.Games.ParityWyner.supporting`, `ObeliskV6.Analysis.Games.ParityWyner.kappa_div_tendsto`.
`ObeliskV6.Analysis.Games.ParityWyner.wyner_eq`, `ObeliskV6.Analysis.Games.ParityWyner.wyner_one`,
`ObeliskV6.Analysis.Games.ParityWyner.realize`, `ObeliskV6.Analysis.Games.ParityWyner.sum_fN_ge`,
`ObeliskV6.Analysis.Games.ParityWyner.wyner_line`, `ObeliskV6.Analysis.Games.ParityWyner.wyner_support`.
**NEW** (Wyner 1975 defines the quantity and solves $n = 2$, the doubly symmetric binary source;
Liu–Xu–Chen 2010 extends the definition to $N$ variables; a closed form for the parity family at
$n \ge 3$ was not found in five mathematics-only searches; the Liu–Xu–Chen examples are still to be
opened).

**C69. Communication bounds the dependence agents can create.** If Alice sends $m = f(a)$, the shared
information grows by exactly $H(M \mid B)$, so by at most $\log|M|$. After any protocol of $c$ one-bit
messages, each from either agent and computed from that agent's current view, $I \le I_0 + c$ bits.
Independent fair bits attain the bound.
`ObeliskV6.Analysis.Games.Communication.send_gain`, `ObeliskV6.Analysis.Games.Communication.protocol_le`,
`ObeliskV6.Analysis.Games.Communication.bound_sharp`. **CLASSICAL** (the chain rule; the standard bound
of communication complexity).

**C70. Records of permitted readings.** If two ports have a scalar anticommutator, $NM + MN = 2c$,
then $P_N P_M P_N = \tfrac{1+c}{2} P_N$. So for any fixed run of ports $N_1, \dots, N_T$ in which each
consecutive pair has a scalar anticommutator $c_t$, the record's probability in any state $\varphi$ is
$\prod_t \tfrac{1+c_t}{2}\, \varphi(P_{N_1})$: two preparations that agree on the first reading give
every record the same probability. If the response sees a private state only through the chosen port,
it adds no information beyond the choice. On two cells the section
$tI + x\, Z \otimes I + y\, I \otimes Z \succeq 0$ is the square $|x| + |y| \le t$.
`ObeliskV6.Analysis.Games.PortRecords.compress`, `ObeliskV6.Analysis.Games.PortRecords.pal_eq`,
`ObeliskV6.Analysis.Games.PortRecords.blind_pair`, `ObeliskV6.Analysis.Games.PortRecords.port_choice`,
`ObeliskV6.Analysis.Games.PortRecords.decoder_section`. **CLASSICAL** (two-projection compression;
Lüders sequences; the Markov-chain identity). Adaptive runs are argued in the module header, not
proved.

**C71. Series, parallel and their duality.** Two links with relations of means $c_X, c_Y$ compose in
series (one shared port) to $c_X c_Y$, and in parallel (two shared ports), given agreement, to
$c_X \oplus c_Y = (c_X + c_Y)/(1 + c_X c_Y)$, the addition of rapidities. $D(c) = (1-c)/(1+c)$ is an
involution exchanging the two compositions; on one edge it is the Kramers–Wannier map. Gluing two
connected graphs at $m$ shared vertices adds $m - 1$ cycles, so gluing at two ports adds one cycle.
`ObeliskV6.Bridges.Games.TwoPortGluing.series`, `ObeliskV6.Bridges.Games.TwoPortGluing.parallel`,
`ObeliskV6.Bridges.Games.TwoPortGluing.oplus_assoc`, `ObeliskV6.Bridges.Games.TwoPortGluing.dual_series`,
`ObeliskV6.Bridges.Games.TwoPortGluing.dual_parallel`, `ObeliskV6.Bridges.Games.TwoPortGluing.glue_rank`.
**CLASSICAL**. The module's "exactly one bit, split" is not claimed here: its two ratios are defined
as $2/(1+c)$ and $1+c$, not derived from a law on the cycle. Nor is the self-dual point $\sqrt2 - 1$:
the Lean is over $\mathbb{Q}$, where it does not exist.

**Count:**

| Tag | Number | Corollaries |
|---|---|---|
| CLASSICAL | 40 | C1–C13, C15, C18, C20, C21, C23, C24, C25, C32, C34, C36, C39, C40, C41, C42, C43, C45, C46, C51, C56, C57, C59, C60, C62, C69, C70, C71, C73 |
| NEW | 10 | C22, C47, C49, C52, C53, C63, C65, C66, C68, C77 |
| JOIN | 22 | C14, C16, C19, C27, C28, C30, C31, C35, C38, C44, C48, C50, C54, C55, C58, C61, C64, C67, C72, C74, C75, C76 |
| CITED | 5 | C17, C26, C29, C33, C37 |

77 corollaries in all. C62–C77 were added after the first version and sit in their sections, not in
number order. C66 is NEW only given its two remaining certificates. The main theorem itself is a JOIN.

---

## 5. What a general theory still needs

Each item below is a statement to prove.

### T1. Any number of anticommuting generators: the Clifford theorem

**Statement.** Let $\gamma_1, \dots, \gamma_n$ be pairwise anticommuting with $\gamma_i^2 = I$, and
let $V_n = \mathrm{span}(I, \gamma_1, \dots, \gamma_n)$ with the symmetrised product (the spin
factor of dimension $n+1$). For a normalised positive $\rho = \tfrac1N(I + \sum x_i\gamma_i)$ and
$D = \rho - h\omega$, the spin-factor norm satisfies $N(D) = (1-h)^2 - \sum x_i^2$. Reading a point
with $r^2 = \sum x_i^2$, the six biconditionals of the main theorem hold verbatim. $\mathrm{Spin}(1,n)$
acts preserving $N$, and the strata are the causal classes of $\mathbb{R}^{1,n}$.

**What changes with $n$.** An exterior element has a sphere $S^{n-2}$ of isotropic directions:
two points at $n = 2$, and the circle `ObeliskV6.Forms.Hermitian.Z_isotropic_circle` at $n = 3$.
The ports become the null rays.

**Evidence on main.**
- $n = 2$: `ObeliskV6.Bridges.FormBoundary`. $n = 3$: `ObeliskV6.Bridges.HermitianBoundary`.
- The generators exist for every $n$: Huang's signed matrices square to $|v|^2 I$
  (`Obelisk.CliffordCube.action_square`).
- Next: join `CliffordCube` to the remainder.

**Which $n$.** System Q with abelian $\mathrm{Aut}_1$ forces $n = 2$. The target is the condition
that forces $n = 3$. Prove that for the spin factor of dimension $n+1$, two copies composed by P6
are spanned by local products exactly when $n = 3$. At $n = 2$ one coordinate is missing
(`ObeliskV6.Bridges.RelationalCoordinate.strings_9_10`). This is the Hardy–Wootters /
Masanes–Müller pattern, stated in this theory's terms. On main: among the real, complex and
quaternionic spin factors ($n = 2, 3, 5$), with the tensor composite, the local products miss 1, 0
and 100 coordinates (`ObeliskV6.Bridges.LocalTomography.real_counts`, `complex_counts`,
`quaternion_counts`). The statement for every $n$ remains the target, since the family formula
describes a composite only for $n = 1, 2, 3, 5$.

### T2. Any size of change of directions, and any number of cells

**(a) $n \times n$ changes of directions.** Two statements hold verbatim at every $n$:
- the trace angle, $\cos^2 = 1/n$ for a rank-one form (`ObeliskV6.Bridges.SignedWords.rank_one_angle`);
- the remainder statement: for an $n$-level state $\rho$ and $\omega = I/n$, $D = \rho - h\omega$
  is positive semidefinite exactly when $h \le n\lambda_{\min}(\rho)$. The boundary is the graph of
  $h_{\max} = n\lambda_{\min}$, a cone from A over the boundary of the state space.

**Statement on shared ports.** Let $A, B$ be traceless and diagonalisable, and let them share $k$
eigenlines spanning $W$. Then $W \subseteq \ker[A,B]$, and if $k = n - 1$ then $[A,B]^2 = 0$
(the image lies in $W$).

**What changes for $n \ge 3$.** The converse of the shared-port theorem fails
(`ObeliskV6.Forms.TracelessThree.singular_without_share`). The boundary is no longer the nilpotent
cone: it is the discriminant locus, stratified by Jordan type
(`ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent`, `ObeliskV6.Forms.TracelessThree.regular_nilpotent`). In odd $n$ there is
no port-free interior (`ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes`). In the Lorentzian
sense, the round boundary is special to $n = 2$ (and to $n = 2$ over $\mathbb{C}$). The
general-$n$ boundary is round exactly on the spin-factor slices of T1.

**(b) Any number of cells.** Already for every $n$ on main: the symplectic form, its
nondegeneracy, and the area law. Targets:
- *Word facts.* For every $n$, nontrivial words are traceless, and the partial trace of a word is
  $2^{|B|}$ times its restriction if it lives on $A$, else $0$. This removes the two hypotheses of
  `ObeliskV6.Analysis.Information.StabiliserReduction`, which are checked at 2 and 3 cells.
- *Count.* There are $\prod_{i=1}^n (2^i + 1)$ Lagrangian subgroups on $n$ cells, with the bosonic
  and fermionic split given by $q$.
- *The vacuum at $n$ cells.* Determine the Lagrangians kept by every permutation of cells and by the
  duality exchange. The counts so far are 3 of 15, 1 of 135 and 3 of 2295. Prove that every kept
  state has a flat or a pure cell across every one-cell cut.
- *Reachable strings.* Under undirected couplings, the reachable strings on $m$ cells are exactly
  the even-$Y$ strings, $(4^m + 2^m)/2$ of them.

### T3. The vacuum: the two field-theoretic steps

**(a) Quantisation.** For the free field whose constitutive response is $\alpha I + \lambda J_-$
with $\lambda > 0$, positive-frequency quantisation gives a vacuum $\Omega$. It is invariant under
the proper orthochronous Lorentz group, and the null translation generators $P_\pm$ have
nonnegative spectrum. This is the quantum form of `ObeliskV6.Bridges.NullEnergy.one_sign`.

**(b) Restriction to one cell.** Restrict $\Omega$ to the wedge of one cell. Its modular flow is
the boost at parameter $2\pi$ (Bisognano–Wichmann, taken as a `Cited` hypothesis). So the one-cell
Schmidt odds are $e^{2\pi}$: $p = e^{2\pi}/(1 + e^{2\pi})$, by
`ObeliskV6.Analysis.Information.FiniteWedge.bw_iff`.

**Consequence to state as one theorem.** The single positivity $\lambda > 0$ fixes the orientation
of the light cone (C17) and the inverse temperature $2\pi$ of every one-cell cut. These are the same
gap as the conformal scale left free in C16.

**Two further statements on the same theme.**
- (ii) The crossing count of a cut (C23) equals the area of the corresponding cut of the light
  cone, under a stated volume normalisation that sets the trace.
- (iii) Stationarity. The Lagrangian vacuum is stationary across every cut, with entropy half the
  crossing words (`ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary`). For a
  reduced law that is Gibbs at $2\pi$ against the boost generator (Bisognano–Wichmann, cited), the
  generalised entropy $\eta N + S$ is stationary exactly when $\tfrac12 \log 2\, \delta N =
  -2\pi\, \delta\langle H\rangle$; with $A = uN/2$ this is Jacobson's
  $\eta_A\, \delta A = -2\pi\, \delta\langle H\rangle$ term for term (`equilibrium_iff`,
  `equilibrium_bits`, `equilibrium_area`). At $\beta = 0$ the cut is rigid (`flat_rigid`). Here $N$ is
  read as a continuous variation, and the stationarity hypothesis and the $2\pi$ state are cited
  (`EquilibriumCited`); the step is the finite first law of a Gibbs state, rearranged. **CITED**
  (Jacobson 2016). Still open: the step from the balance on every cut to
  $G_{ab} = 8\pi G\, T_{ab}$ (Jacobson's, cited), and the source of the $2\pi$ state in the cells
  ((a)–(b) above).

### T4. Beyond the pointed datum: the non-pointed fusion 2- and 3-category

**Present on main.**
- The pointed datum: $2\mathrm{Vec}^\pi_G$ with $G$ the Klein group and $\pi = \omega \smile \sigma$
  (C26).
- The degree-5 class $c_1/2$, carried only by the pair (C28).
- $\mathrm{TY}(\mathbb{Z}/2^2, \chi_\omega)$ one level down.
- In 3+1, the three subgroups $\langle X\rangle$, $\langle Z\rangle$, $\langle XZ\rangle$ on which
  $c_1/2$ vanishes and which can be gauged on all of spacetime; the whole group cannot be (C29).
- A non-invertible mirror after gauging $\langle X\rangle$ in $D_8 = K \rtimes \mathbb{Z}/2$: the
  conditions of Décoppet–Yu Prop. 5.3.4 are computed from the group data and hold, and the lift
  $\tilde\pi$ is a 4-cocycle mod 2 (`ObeliskV6.Bridges.MirrorTwoCategory.d8X_conditions`,
  `d8X_cocycle`). Under Props. 5.3.4 and 5.3.7, $\mathcal{C}(D_8, \langle X\rangle, \tilde\pi, 0)$
  has a Tambara–Yamagami defect $\mathcal{D}$ with $\mathcal{D} \,\square\, \mathcal{D} =
  V_{[e]} \boxplus V_{[Z]}$ (`mirror_ty_defect`, `mirror_ty_fusion`). **CITED** (Décoppet–Yu).
- Over the Klein datum itself there is none: the mirror does not preserve $\pi$
  (`ObeliskV6.Bridges.MirrorTwoCategory.mirror_moves_pi`). So the first item of the statement
  below holds only with $D_8$ in place of the Klein group.
- A pointed extension of $c_1/2$ to $D_8$: a 5-cocycle on $D_8$ restricting to $c_1$ and not a
  coboundary over $\mathbb{Q}/\mathbb{Z}$ (`ObeliskV6.Bridges.MirrorExtension`). In it the mirror is
  invertible.

**Statement (2-category).** There is a fusion 2-category $\mathcal{C}$ with the following
properties:
- its invertible objects form the Klein datum of C26;
- it contains a non-invertible object $\mathcal{D}$ that implements the mirror: it swaps
  $\langle X\rangle$ and $\langle Z\rangle$ and fixes $\langle XZ\rangle$;
- $\mathcal{D} \,\square\, \mathcal{D}^\#$ decomposes into the condensation objects of the three
  Lagrangians (on main it is $V_{[e]} \boxplus V_{[Z]}$, proved under the citation; which gapped
  boundaries of the $D_8$ centre are the three Lagrangians is the next join);
- its Drinfeld centre is the 3+1 SymTFT whose gapped boundaries are those three Lagrangians.

**Statement (3-category).** The class $c_1/2 \in H^5((\mathbb{Z}/2)^2; \mathbb{Q}/\mathbb{Z})$
defines a pointed fusion 3-category $3\mathrm{Vec}^{c_1/2}_{(\mathbb{Z}/2)^2}$. Extending it by
the mirror has an obstruction class. The target is to compute it and show it vanishes, using that
every automorphism preserves $c_1/2$ (`ObeliskV6.Bridges.LadderSurface.swap_preserves`). The result
is a non-pointed fusion 3-category whose non-invertible object is the mirror.

**One step at the toric level.** Gauging the mirror on the toric code gives
$\mathrm{Ising} \times \overline{\mathrm{Ising}}$. This is the one stated gap in C34; it is to be
quoted as a `Cited` hypothesis and joined.

**A first non-abelian datum.** The $Q_8$ class and the twisted $\mathbb{Z}/4 \rtimes \mathbb{Z}/4$
class of C63 are anomalies that only a non-commuting configuration detects.

### T5. System O in Lean

**Statement.** For self-adjoint $U, V$ with $U^2 = V^2 = I$, the following are equivalent:
- O2 (equal next-$V$ probabilities for every state compatible with each $U$-outcome);
- $UV + VU = 2\kappa I$.

**Extension to many ports.** For ports $U_i$ with $U_iU_j + U_jU_i = 2G_{ij}I$, the Gram matrix
$G$ has the following properties:
- $G \succeq 0$;
- $G_{ij} = 2P(+ \mid +;\, i \to j) - 1$;
- positivity is $t \ge \sqrt{x^\top G x}$;
- the dimension of the response space is $\operatorname{rank} G$;
- three ports satisfy $1 + 2G_{12}G_{23}G_{31} - \sum G_{ij}^2 \ge 0$.

This gives T1 an operational form: the number of anticommuting generators is the rank of a matrix
of transition probabilities.

### T6. The topology of the two fields

**Statement.** The interior of the closed region $C$ is contractible. The exterior field inside
the cylinder deformation-retracts onto a Möbius band whose edge is $\Gamma_0$ (unordered pairs of
directions, C8 and `ObeliskV6.Forms.PortCrossRatio.share_iff_member`). So no homeomorphism
exchanges the two fields. With the swap's relation (C53), this is the topological form of
"invertible above, a relation below".

### T7. The chart is forced

**Statement.** Take any map from points of the invariants to remainders that does three things:
- it sends the six predicates of the locked file to the six signature conditions;
- it commutes with rescaling toward A;
- it intertwines the swap of the two fields.

Then it is the stated reading $(x, z)$ up to $O(2)$ and a positive scale. This removes P4's chart
from the list of choices and leaves only the comparison with $\omega$. The 3+1 analogue is C16.

`ObeliskV6.Bridges.ChartForced.chart_forced` corrects the statement: a reading that is compatible
with mixtures, respects the predicates, commutes with the swap and reads the axis as $\omega$ is the
stated chart up to a positive scale. Without $\omega$ the boosts qualify, and without mixtures the
curved reading $(d^2, r^2)/(r + d)$ does, so the three conditions above do not force it alone.

### T8. The causal-fermion join

**Statement.** With $A = JX$ and $B = JY$, Finster's causal Lagrangian is
$L(X, Y) = \tfrac12\max(0, q([A, B]))$. It is positive exactly when the two port pairs are neither
shared nor linked. So Finster's timelike/spacelike split is the trichotomy of C7, with the shared
and linked cases both spacelike. Any join must also state the word clash: the boundary here is not
Finster-lightlike.

### T-L. Composition of forgetting: the language of components
A component's coarsest observation-preserving quotient for its interface is a valid replacement in
every environment that respects the interface, on any network whose cycles carry a delay (or a tree);
an interface extension breaks it exactly when the old classes are not closed under the new actions or
not constant on the new observations, decided on the component alone with a shortest replay
(classical: congruence of bisimulation, compositional minimisation, forward completeness). The
Obelisk-shaped part is per-port: certificates computed port by port do not compose, and for
invertible ports the joint memory is at most $|G_A|\,|G_B|\,|N|$, $N$ the normal closure of the loops
$aba^{-1}b^{-1}$ (attained by the Heisenberg group mod 3: 3, 3, 27). For two involutions of the plane
the price is set by shared ports (C5): both shared, at most 4; exactly one shared, the loop is
parabolic and the memory from any start off the shared port is unbounded ($2L+1$ after words of
length $\le L$); none shared, $2\,\mathrm{ord}(AB)$ when finite. Around a star of cells nothing is
remembered, around a triangle 2 bits on port vectors and 1 on lines (C67). For deterministic contracts
classical stochastic and quantum memories both need the full index, while signed linear memory can be
smaller (6 against 5 for the approval workflow). Status: proofs on paper and exact checks
(kept outside this repository); the Lean targets are Theorem 1 and 2 from
`Observed.Descends` and `Closure.closes_word`, Theorem 3′'s parabolic case from `Forms.SharedPort`,
and Theorem 4's classical half.

---

## 6. Dependency picture

```
AXIOMS
  P1 line ─┐
  P2 dualities ─┴─> X, Z with XZ = -ZX  <──  (or) O1 + O2 + O3
                         │
  P3 positivity ─────────┤
  P4 comparison with ω ──┴─> MAIN THEOREM (real slice): invariants = strata of D = ρ - hω
                                │
  P5 complex scalars ──────────>│──> main theorem in 3+1 (cone over a sphere)
  P6 composition of cells ─────>│──> many cells
  E  energy sign (cited) ──────>│──> orientation of the light cone
  S  sandwich identifications ─>│──> joins to the 1-form sandwich, junctions, toric datum
  R  readings (payoff / time+chance / log) ──> games / dynamics / information
  Q1-Q3 quadratic law (Mathlib) ──> real-slice main theorem and dimension 3, without ports

GROUP                     USES
  4.1 derivation           P1 P2 (C1 needs P1-P2 itself; C2-C10 need only X, Z: P or O);
                           C10 drops the 2x2 size
  4.2 three and one        P1 P2 P3 P4 + P5
  4.3 light cone           P1 P2 P5; C17 also E
  4.4 many cells           P1 P2 + P6 (C21-C22 the real slice, without P5); C23 adds R(log)
  4.5 sandwich             P1 P2 (the sign); + S for C27, C30, C33-C35; + cited facts for
                           C26, C29, C33, C34, C37; C24 needs none of the axioms (pure cohomology)
  4.6 information          P1-P4 + R(log); C38-C39 need only the line and the response law
                           (P1 P2, or O); C43-C44 + P6 / P5
  4.7 dynamics             P1 P2 + R(time, chance tables); C47-C49 use the ports (P or O);
                           C50-C53 use the four preparations ±X, ±Z only
  4.8 games                P1 P2 + R(payoff); C59-C61 + P6; C54 C58 + R(log)

WHAT EACH AXIOM BUYS
  P1-P2   the harmonic quadruple, the sign, the ports, the cocycles
  P3      which half; the state disc; cells
  P4      the boundary r = 1 - h itself (without P4 there is the state disc, not the boundary)
  P5      3+1, the octahedron, Minkowski causal classes, the spinor
  P6      Lagrangians as gapped boundaries, J⊗J, the area law, CHSH, Mermin, the magic square
  E       the orientation (and, with T3, the 2π)
```
