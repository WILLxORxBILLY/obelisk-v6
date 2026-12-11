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
  $\kappa = 0$, so $UV = -VU$. In finite dimensions, $U^2 = V^2 = I$ and $UV = -VU$ force
  $(U, V) \simeq (Z \otimes I_m, X \otimes I_m)$ for some multiplicity $m \ge 1$ (counterexample to
  uniqueness at $\dim = 2$: $U = Z \otimes I_2$, $V = X \otimes I_2$ satisfies O1–O3). Recovering
  the elementary two-dimensional pair $(Z, X)$ up to conjugation requires an additional
  **irreducibility** assumption (or explicit restriction to $\dim = 2$, or an operational quotient
  eliminating the multiplicity space $I_m$, which can otherwise carry information invisible to both
  dualities).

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
   - $p$ is a cell exactly when it is an exterior site **and** $\rho$ is a normalized positive state
     ($r \le 1$, i.e. $\rho \succeq 0$ with $\mathrm{tr}\,\rho = 1$; exterior signature alone is not
     enough: at $h = \tfrac12$, both $r = 1$ and $r = 2$ give indefinite $D$, but only $r = 1$ is a
     cell).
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

One form, over any field. Over a field with $2 \ne 0$, a symmetric form $tI + xX + zZ$ is isotropic
exactly when $-\det$ is a square. Over $\mathbb{Q}$ the locked interior, interface and exterior are
$\det > 0$, $\det = 0$ and $\det \le 0$ for the meridian remainder, and a cell is an exterior site
whose two components lie in $[0, \tfrac12]$. The form does not see the nappe ($-M$ has the same
determinant and isotropic directions) or the unit ($kM$, $k \ne 0$, has the same isotropic
directions), and over $\mathbb{Q}$ it does not see the order, which is a separate datum. So what the
form leaves to be stated is a nappe bit, a unit and, over $\mathbb{Q}$, the order.
`ObeliskV6.Bridges.OneForm.isotropic_iff`, `ObeliskV6.Bridges.OneForm.rat_interior_iff`,
`ObeliskV6.Bridges.OneForm.rat_interface_iff`, `ObeliskV6.Bridges.OneForm.rat_exterior_iff`,
`ObeliskV6.Bridges.OneForm.rat_isCell_iff`, `ObeliskV6.Bridges.OneForm.nappe_invisible`,
`ObeliskV6.Bridges.OneForm.scale_invisible`, `ObeliskV6.Bridges.OneForm.rat_sample_cell`. **JOIN**.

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
scalar multiple of $I$ (and trace-one normalisation fixes $\omega = \tfrac12 I$; the integer form
theorem proves scalarity, not unit trace); and $(aX + bZ)^2 = (a^2 + b^2) I$. The boundary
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
discriminant is the squared product of root differences. Over $\mathbb{R}$, odd dimension has no
port-free interior (`ThreeFixed.odd_fixes`; over $\mathbb{Q}$, the companion matrix of $x^3 - 2$
has no rational eigenline), and the boundary is strictly larger than the nilpotent elements. Sharing
one port makes the
commutator singular, and sharing two makes it square to zero.
`ObeliskV6.Forms.TracelessThree.cayley_hamilton`, `ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes`,
`ObeliskV6.Forms.TracelessThree.boundary_not_nilpotent`, `ObeliskV6.Forms.TracelessThree.share_two_square_zero`.
**CLASSICAL** (Cayley–Hamilton and the discriminant; elementary).

**C86. The chart is forced.** On one meridian, read a point at radius $r$ and depth $d = 1 - h$ as
the magnitudes $(t, m)$ of $D = tI + v\cdot(X, Z)$, with $m = |v|$. Suppose the reading is linear
in $(r, d)$ (compatible with mixtures, which already contains rescaling toward A), sends interior
$r < d$ and boundary $r = d$ to $m < t$ and $m = t$, commutes with the swap
$(r, d) \mapsto (d, r)$, $(t, m) \mapsto (m, t)$, and reads the axis $r = 0$ as a multiple of
$\omega$. Then it is $(t, m) = k(d, r)$ with $k > 0$: the stated chart up to a positive scale.
Linearity and the comparison with $\omega$ are both needed. Without the comparison with $\omega$ the boosts
$(ar + bd,\; br + ad)$, $0 \le a < b$, qualify. Without mixtures $(d^2, r^2)/(r + d)$ rescales toward
A, commutes with the swap, reads the axis as $\omega$ and respects the predicates, yet is not the
chart. The direction of $v$ on each meridian ($O(2)$) is not part of the theorem. This settles T7
in corrected form.
`ObeliskV6.Bridges.ChartForced.chart_forced`, `ObeliskV6.Bridges.ChartForced.chart_works`,
`ObeliskV6.Bridges.ChartForced.boost_witness`, `ObeliskV6.Bridges.ChartForced.curved_witness`.
**JOIN** (linear maps preserving a cone are its automorphisms; the operational selection by four
conditions and the two witnesses are the addition).

### 4.2 Three and one

**C11. The Pauli algebra and Hermitian forms.** Over $\mathbb{Q}(i)$, $X, Y, Z$ square to $I$,
pairwise anticommute and satisfy $XYZ = iI$. The Hermitian forms are $tI + xX + yY + zZ$ with
$\det = t^2 - x^2 - y^2 - z^2$, and the real slice is what conjugation fixes.
`ObeliskV6.Forms.Hermitian.pauli_relations`, `ObeliskV6.Forms.Hermitian.det_herm`,
`ObeliskV6.Forms.Hermitian.conj_fixed_iff`. **CLASSICAL** (Penrose–Rindler, prior-art no. 8).

**C12. Minkowski causal classes.** $Q \mapsto gQg^\dagger$ with $\det g = 1$ keeps $\det$, and
$\pm g$ act alike. The interior field is the future timelike cone, the exterior is spacelike, the
boundary is the future light cone and the point A is the origin. Over $\mathbb{Q}(i)$, a future
null form is a positive rational multiple $c\,ww^\dagger$ of a spinor outer product (not always
unscaled $ww^\dagger$, e.g. $\mathrm{diag}(1/3, 0)$ has no rational solution to $a^2 + b^2 = 1/3$;
over $\mathbb{R}/\mathbb{C}$ the factor $\sqrt{c}$ absorbs into $w$), with the spinor unique up to
phase.
`ObeliskV6.Bridges.LorentzCone.lorentz_det_one`, `ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef`,
`ObeliskV6.Bridges.LorentzCone.spacelike_iff`, `ObeliskV6.Bridges.LorentzCone.null_is_square`,
`ObeliskV6.Bridges.LorentzCone.spinor_unique`. **CLASSICAL** (Penrose–Rindler, prior-art no. 8).

**C13. The octahedron.** Over algebraically closed $\mathbb{C}$ there is no interior (standard
algebra, separate from the Gaussian-rational development over $\mathbb{Q}(i)$, where $i$ is not a
square). A real exterior element has two real ports; a real interior element has two conjugate
ports, which conjugation swaps. The ports of $Z, X, Y$ are three mutually harmonic pairs, the six
vertices of an octahedron. The shared-port theorem holds verbatim over $\mathbb{Q}(i)$ and
$\mathbb{C}$.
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
Passing from directions to agents exchanges the roles: a nonzero boundary element leaves no agent in
place, while under $J$ each direction has exactly one partner, $Jd$. A rational change that is not a
multiple of the identity returns every direction after $n$ steps exactly when $U_n(t, \delta) = 0$
(Cayley–Hamilton iterated); depths 2, 3, 4 and 6 occur and 5 does not. Over any field with
$2 \ne 0$, some element defeats every self-description exactly when some element has no square root.
Adjoining $i$ gives $J$ a port but leaves $\begin{pmatrix}0 & i\\ 1 & 0\end{pmatrix}$ defeating every
self-description over $\mathbb{Q}(i)$.
`ObeliskV6.Forms.DiagonalBoundary.roles_exchange`, `ObeliskV6.Forms.DiagonalBoundary.boundary_fixes_no_agent`,
`ObeliskV6.Forms.DiagonalBoundary.J_partner_unique`, `ObeliskV6.Forms.DiagonalDepth.pow_scalar_iff`,
`ObeliskV6.Forms.DiagonalDepth.depth_six`, `ObeliskV6.Forms.DiagonalDepth.not_depth_five`,
`ObeliskV6.Forms.Incompleteness.obstruction_iff_missing_root`,
`ObeliskV6.Forms.Incompleteness.gauss_still_incomplete`. These keep C62's **CLASSICAL**
(crystallographic restriction for $PGL_2(\mathbb{Q})$; Beauville 2010). That 1, 2, 3, 4 and 6 are
all the finite orders is cited, not proved.

**C87. The port layer needs squares, not order.** Over any field with $2 \ne 0$, a traceless $A$ has
a port exactly when $A^2$ is a square, since $(cu - aw)^2 = A^2 w^2 + c\,\mathrm{fixPoly}(u, w)$; $J$
has a port exactly when $-1$ is a square; and $A$ defeats every self-description exactly when $A^2$
is not a square. Under three rules (a sum of squares is a square, $x$ or $-x$ is a square, $-1$ is
not a square) "$y - x$ is a square" is an order, and in it a port exists exactly when $0 \le A^2$ and
the diagonal is defeated exactly when $A^2 < 0$. Over $\mathbb{Q}$ the squares are strictly finer
than the sign: $\begin{pmatrix}0 & 3\\ 1 & 0\end{pmatrix}$ has $A^2 = 3 > 0$ and no rational port. A
certified algorithm decides ports over $\mathbb{Q}$. Cells, setpoints, discriminant $\Delta = (1 - h)^2 - r^2$ and meridian ports extend directly to any
commutative ring or field without order (`Obelisk.SquareFoundation`): in every characteristic
($2 = 0$ included), a point has a meridian port iff $\Delta$ is a square; the $\mathbb{Z}/2$ nappe
tag is invisible at Rung 0 and separated at Rung 1 by any order, while no order exists once $-1$
is a square (`RingZi`, $\mathbb{Q}(i)$). Over $\mathbb{Q}$, valid cells split into those with two
rational meridian ports ($\Delta = 4/9$) and those with none ($\Delta = 5/9$).
`ObeliskV6.Forms.SquareClass.port_iff_square`, `ObeliskV6.Forms.SquareClass.J_port_iff`,
`ObeliskV6.Forms.SquareClass.escape_iff_not_square`, `ObeliskV6.Forms.SquareOrder.port_iff_nonneg`,
`ObeliskV6.Forms.SquareOrder.escape_iff_neg`, `ObeliskV6.Forms.SquareOrder.rat_agree_iff`,
`ObeliskV6.Forms.SquareOrder.rat_disagree`, `ObeliskV6.Forms.PortDecide.hasPort_iff`,
`Obelisk.SquareFoundation.hasMeridianPort_iff_isSquare`, `Obelisk.SquareFoundation.nappe_invisible_rung0`,
`Obelisk.SquareFoundation.isCell_iff_disc_nonneg`, `Obelisk.SquareFoundation.order_separates_nappes`,
`Obelisk.SquareFoundation.no_order_when_neg_one_square`, `Obelisk.SquareFoundation.rat_cell_port_split`,
`Obelisk.SquareFoundation.zi_rung0_witness`,
`ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_port_iff`,
`ObeliskV6.Bridges.SquareFoundationJoin.meridianPort_iff_setpointRatio_square`,
`ObeliskV6.Bridges.SquareFoundationJoin.nappe_grading_matches_factor`.
**CLASSICAL** (discriminants; Euclidean fields, Artin–Schreier 1927).

**C88. $\mathbb{Z}$ is definable in $\mathbb{Q}$.** In the first-order language of fields over
$\mathbb{Q}$, "has a port" and "is a square" are formulas, and so is Julia Robinson's formula. Every
integer satisfies it (proved by induction), and with Robinson's converse (cited) its solutions in
$\mathbb{Q}$ are exactly $\mathbb{Z}$. Alongside: Lawvere's fixed-point theorem; under the square
rules there are exactly two square classes, the signs; and in $\mathbb{Q}$ the numbers 1, 2, 3, 6
lie in four different square classes. Nothing about provability is proved: there is no derivation
system, no coding of formulas by numbers and no provability predicate, and the interpretation of
Robinson's $Q$, essential undecidability and Gödel–Rosser are not formalised.
`ObeliskV6.Forms.GodelBridge.lawvere`, `ObeliskV6.Forms.GodelBridge.two_classes`,
`ObeliskV6.Forms.GodelBridge.rat_classes`, `ObeliskV6.Forms.GodelBridge.int_robinson`,
`ObeliskV6.Forms.GodelBridge.robinson_defines_Z`, `ObeliskV6.Forms.FieldLanguage.eval_portF`,
`ObeliskV6.Forms.FieldLanguage.eval_robinsonF`, `ObeliskV6.Forms.FieldLanguage.Z_definable`;
`ObeliskV6.Forms.GodelBridge.RobinsonHard`. **CITED** (J. Robinson, J. Symbolic Logic 14 (1949);
Lawvere's theorem and the square classes are classical).

**C89. A pair of operations is a quaternion class.** Over a field with $2 \ne 0$, every traceless $A$
with $A^2 = d \ne 0$ is conjugate to $A_d = \begin{pmatrix}0 & d\\ 1 & 0\end{pmatrix}$, and an
operation $B$ with $B^2 = e$ and $AB = -BA$ exists exactly when $e = u^2 - dv^2$: the quaternion
algebra $(d, e)$ splits. Over $\mathbb{Q}$, 2, 3 and 7 are positive non-squares (no port for any one
operation), yet the pair $(2, 7)$ is realised and $(2, 3)$ is not: thus joint realisability is not
fixed by the two individual **binary square/non-square indicators** (whether each operation alone
has a port), even though the quaternion class $(d, e) \in \mathrm{Br}(F)[2]$ **is** a function of
the pair of full square classes $([d], [e]) \in (F^\times/(F^\times)^2)^2$. The harmonic frame satisfies the $D_8$ relations, and involutions with
$0, 1, \infty$ named recover $+$ and $\times$ (von Staudt).
`ObeliskV6.Forms.QuaternionSplit.conj_normal`, `ObeliskV6.Forms.QuaternionSplit.split_iff_norm`,
`ObeliskV6.Forms.JointPorts.joint_iff_norm`, `ObeliskV6.Forms.JointPorts.pair_differs`,
`ObeliskV6.Forms.JointPorts.harmonic_D8`, `ObeliskV6.Forms.JointPorts.add_from_involutions`,
`ObeliskV6.Forms.JointPorts.mul_from_involutions`. **CLASSICAL** (the Hilbert symbol; Lam,
*Introduction to Quadratic Forms over Fields*, ch. III; von Staudt).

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

**C16. What the 2-form data fixes.** Fixing the entire exterior-square action $\Lambda^2 L = I$
($Lv \wedge Lw = v \wedge w$ for all $v, w$) fixes a map of 4-vectors up to sign
(`lambda_two_id`); merely preserving the wedge pairing $(\Lambda^2 L\,F) \wedge (\Lambda^2 L\,G) =
F \wedge G$ does not (every $L \in \mathrm{SL}(4, \mathbb{Q})$, e.g. $\mathrm{diag}(2, 1/2, 1, 1)$,
preserves the pairing). The centraliser of $X, Z$ is the scalars, acting by a positive scale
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
The boundary data in rank two is the port problem. On a plane over a field with $2 \ne 0$ and a
nondegenerate quadratic form $q = Au^2 + 2Buv + Cv^2$, a line is Lagrangian exactly when it is
isotropic, and a Lagrangian line exists exactly when $B^2 - AC = -\det$ is a square: the same square
class that decides the cone's strata. Finite instances over $\mathbb{F}_3$ and $\mathbb{F}_5$: $uv$
over $\mathbb{F}_5$ has two Lagrangian lines, $u^2 + v^2$ has none over $\mathbb{F}_3$ and two over
$\mathbb{F}_5$. Odd characteristic only: the $\mathbb{Z}/2$ toric code needs the quadratic refinement
and is outside. This keeps C19's **JOIN** (Drinfeld–Gelaki–Nikshych–Ostrik 2010;
Davydov–Müger–Nikshych–Ostrik 2013).
`ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_isotropic`, `ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_square`,
`ObeliskV6.Forms.LagrangianPorts.toric5`, `ObeliskV6.Forms.LagrangianPorts.aniso3`,
`ObeliskV6.Forms.LagrangianPorts.iso5`.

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

**C22. Which couplings read it.** Algebraically (`completion_iff` is a row/column closure criterion),
a coupling keeps the local description closed exactly when it sends $J \otimes J$ to $\pm J \otimes J$;
otherwise one extra coordinate is needed (tested dynamically at a nontrivial flow angle, e.g.
$c = 3/5, s = 4/5$ in `reach_iff`; at zero flow no extra readout appears). The couplings that reach
it pair an interior element with an exterior one. With a directed coupling, 35 strings are reachable
at three cells, not 36.
`ObeliskV6.Bridges.RelationalCoordinate.completion_iff`, `ObeliskV6.Bridges.RelationalCoordinate.reachers`,
`ObeliskV6.Bridges.RelationalCoordinate.closure_directed`. **NEW** (prior-art no. 2).
*Referee's note:* among couplings generated by one real two-cell word, those that move $J \otimes J$ off its line are exactly $J\otimes X$, $J\otimes Z$, $X\otimes J$, $Z\otimes J$.

**C23. The stabiliser cut formula.** For a Lagrangian $L$ on $n$ cells and a cut into $A$ and $B$,
the number of independent crossing generators $\dim L / (L_A + L_B)$ is $2(|A| - \dim L_A)$ (for
example, $k$ Bell pairs have $4^k - 1$ nonidentity crossing words, $2k$ independent crossing
generators, and $k$ bits of entropy). Conditioned on the Pauli trace and partial-trace hypotheses
(checked in Lean at 2 and 3 cells; concrete all-$n$ Pauli reduction is open), the group projector
reduces to the projector of the subgroup kept on $A$. Note that this is a rank/entropy formula on a
declared tensor-product cut, not a spatial gravitational area law without a locality structure.
`ObeliskV6.Analysis.Information.AreaLawN.area_law_half`,
`ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj`,
`ObeliskV6.Bridges.Information.AreaLaw.cell_purity`. **CLASSICAL** (Fattal–Cubitt–Yamamoto–Bravyi–Chuang
2004).
The entropy is at most one bit per cell on the smaller side, and this is attained for every number
$k$ of crossing cells by $k$ copies of the two-cell vacuum $\langle XX, ZZ\rangle$. The area of one
crossing is a free unit ($\eta = \log 2/u$, every $\eta > 0$ reached); imposing the comparison
$S = A/4\ell_p^2$ fixes it by convention (not as a prediction) at $u = 4\log 2$ Planck areas per cell.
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
The finite-group anomaly on $Q_8$ matches the Galois dictionary. On the finite quotient
$\mathrm{Gal}(L/\mathbb{F}_{11}(t)) = Q_8$ with $x \leftrightarrow [t]$, $y \leftrightarrow [2]$
(a stated choice; over a general field $k$ of $\mathrm{char}\ne 2$, Witt's $Q_8$-realisation
requires level strictly $2$ and quadratically independent square classes $[t], [-1], [-t] \ne [1]$),
the obstruction $x^2 + xy + y^2$ is a coboundary mod 2 in $H^2(Q_8; \mathbb{Z}/2)$, so
$x \smile x \smile y = (x \smile y + y \smile y) \smile y$ up to a coboundary on $Q_8$, yielding
the nonzero **finite-group** class $\beta \in H^3(Q_8; \mathbb{Q}/\mathbb{Z})$. Note that the
global function field $k = \mathbb{F}_{11}(t)$ has $\mathrm{cd}_2(k) = 2$, so
$H^3(k; \mathbb{Z}/2) = 0$: inflation $q^* : H^3(Q_8; \mathbb{Z}/2) \to H^3(k; \mathbb{Z}/2)$ sends
$\beta$ to $0$ (and $(2, 2)$ splits over $k$ even though $y^2 \ne 0$ on $Q_8$). Thus $\beta$ lives
on the finite group $Q_8$, not as a nonzero degree-3 arithmetic symbol in $H^3(k; \mathbb{Z}/2)$. On
$E = \mathrm{Gal}(\mathbb{F}_{11^4}(t^{1/4})/\mathbb{F}_{11}(t))$ the twisted Kummer carry $W$ of the
fourth root of $t$ is $\nu$ mod 2 at every pair, so $(\alpha \smile W)/2$ is the twisted class:
nonzero, and a coboundary on every abelian subset. The Galois realisation of $E$ is stated, not
formalised. This addition is a **JOIN**: the field readings are new connections, and C63's NEW for
the twisted class does not pass to them.
`ObeliskV6.Bridges.QuaternionFieldAnomaly.w2_dies`, `ObeliskV6.Bridges.QuaternionFieldAnomaly.beta_symbols`,
`ObeliskV6.Bridges.QuaternionFieldAnomaly.symbol_class_nonzero`, `ObeliskV6.Bridges.KummerAnomaly.carry_is_nu`,
`ObeliskV6.Bridges.KummerAnomaly.kummer_not_coboundary`, `ObeliskV6.Bridges.KummerAnomaly.kummer_abelian_blind`.
On $Q_8 \times \mathbb{Z}/2$ in degree 3, the halves of $[xxy]$, $[xaa]$, $[yaa]$ are independent and
nonzero (integral cycles of 4, 15 and 18 terms), and each is a coboundary on every abelian subset, so
the abelian-blind part of $H^3(Q_8 \times \mathbb{Z}/2; \mathbb{Q}/\mathbb{Z})$ contains
$(\mathbb{Z}/2)^3$; equality $\amalg^3(Q_8 \times \mathbb{Z}/2) = (\mathbb{Z}/2)^3$ is now proved
unconditionally in Lean (`ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact`) from the free
resolution and proved comparison theorem, with zero external hypothesis.
`ObeliskV6.Bridges.QuaternionShaThree.independent`, `ObeliskV6.Bridges.QuaternionShaThree.blind_xxy`,
`ObeliskV6.Bridges.QuaternionShaThree.blind_xaa`, `ObeliskV6.Bridges.QuaternionShaThree.blind_yaa`,
`ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact`.

**C76. A 3+1D twist that no abelian subgroup sees.** On $G = Q_8 \times \mathbb{Z}/2$, with $a$ the
projection to $\mathbb{Z}/2$, the class $\omega = [x \smile x \smile y \smile a]/2 \in H^4(G; \mathbb{Q}/\mathbb{Z})$
is not zero (a 44-term integral 4-cycle, the cross product of C63's cycle with the circle of the
$\mathbb{Z}/2$ factor, pairs with it to $-3/2$, against every rational 3-cochain), and its restriction
to every abelian subgroup is a coboundary (each lies in $\langle i\rangle \times \mathbb{Z}/2$,
$\langle j\rangle \times \mathbb{Z}/2$ or $\langle k\rangle \times \mathbb{Z}/2$). The classes
$[x \smile a^3]/2$ and $[y \smile a^3]/2$ are detected by abelian probes, and the three are independent;
that $H^4(G; \mathbb{Q}/\mathbb{Z})$ is spanned by these three classes (`SpannedBy3`) is now proved
unconditionally in Lean (`ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three`, discharging Brown's
degree-4 comparison theorem for every finite group in `comparisonH4` and checking the explicit free
resolution in `QuaternionResolution`), so $\omega$ is the only nonzero class killed by every abelian
subgroup: $\amalg^4(G) = \mathbb{Z}/2$. Under Décoppet's criterion
(`Cited.PointedMorita`), $\mathbf{2Vect}^\omega_G$ is not Morita equivalent to $\mathbf{2Vect}_G$, while for
every abelian $A$, $\mathbf{2Vect}^{\omega|A}_A$ is Morita equivalent to $\mathbf{2Vect}_A$: every abelian
sub-sandwich is untwisted, the whole is not. That the two Drinfeld centres differ follows only under
Décoppet's conjecture (Rem. 5.3.5), below.
`ObeliskV6.Bridges.QuaternionFourClass.not_coboundary`, `…abelian_blind`, `…pairing_matrix`,
`…control_detected`, `…invisible_twist`; `ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three`;
`ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion`.
**JOIN** (Ш^n is Moravec's, arXiv:2512.17068; the Morita criterion is Décoppet's, arXiv:2211.04917,
proof of Prop. 5.3.9; the class is C63's crossed with $a$; an explicit order-16 degree-4 witness was
not found).
Unconditionally (using `ComparisonTheorem.spanned_by_three` with no Künneth or comparison citation),
a 4-cocycle trivial on $\langle i\rangle \times \mathbb{Z}/2$ and $\langle j\rangle \times \mathbb{Z}/2$
is $0$ or $\omega$ up to a coboundary.
`ObeliskV6.Bridges.ComparisonTheorem.only_blind` (discharging the hypothesis of `QuaternionFourClass.only_blind`).
Under Décoppet's conjecture (Rem. 5.3.5), taken as the hypothesis `CentreDetectsMorita`, the Drinfeld
centres of $\mathbf{2Vect}^\omega_G$ and $\mathbf{2Vect}_G$ differ. This addition is **CITED**, and
it rests on a conjecture.
`ObeliskV6.Bridges.QuaternionFourClass.centres_differ`; `ObeliskV6.Cited.PointedMorita.CentreDetectsMorita`.
The twist is forced by the boundary anomaly. Take the nappe (the scalar $-1$, central) as the
$\mathbb{Z}/2$ factor, a stated choice. Then, unconditionally (with no Künneth citation), an
abelian-blind class whose slant along the nappe pairs to a non-integer with the fundamental class of
$S^3/Q_8$ is $\omega$, and one pairing to an integer is $0$. This addition has only the stated choice
of the nappe.
`ObeliskV6.Bridges.ComparisonTheorem.forced_twist`, `ObeliskV6.Bridges.ComparisonTheorem.forced_zero`,
`ObeliskV6.Bridges.QuaternionDomainWall.nappe_central`.
The field gives $Q_8$. Over $\mathbb{F}_{11}(t)$ the obstruction $(2,t) + (2,2) + (t,t)$ has square
residues at $0$ and $\infty$, so under Faddeev's sequence and Witt's criterion
$\mathbb{F}_{11}(\sqrt2, \sqrt t)$ lies in a $Q_8$-extension, while $(2,t)$ alone is not split. This
addition, which also bears on T4's first non-abelian datum, is **CITED** (Faddeev; Witt, cited
faithfully).
`ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8`, `ObeliskV6.Bridges.QuaternionDomainWall.symbol_2t_nonzero`;
`ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols`, `ObeliskV6.Cited.QuaternionEmbedding.WittQ8`.
Boundary pairings. The boundaries of subgroup type $(Q_8, 0)$ and $(Q_8, \beta)$ agree on every
abelian probe. The pairing formula on $S^3/Q_8$, a sum over the 28 homomorphisms $Q_8 \to Q_8$ with
$\sum\beta = -20$, gives $56$ against $-40$ untwisted and $8$ against $8$ with $\omega$, since the
slant of $\omega$ along $t$ is $\beta$ on all four $Q_8$-type subgroups. With toric-code data
fractionalised by $\eta \in H^2(Q_8; \mathbb{Z}/2)$, every $\eta$ is invisible on $\langle i\rangle$,
$\langle j\rangle$, $\langle k\rangle$; the formula gives $224$ against $32$ untwisted on $S^3/Q_8$,
and $18944$ against $512$ on $S^3/Q_8 \# S^3/Q_8$. These are exact values of a stated formula: that
they are boundary pairings, and that $t$ moves a boundary by the slant, are readings, not theorems.
This addition is a **JOIN**.
`ObeliskV6.Bridges.QuaternionBoundaries.untwisted_pairings`,
`ObeliskV6.Bridges.QuaternionBoundaries.twisted_pairings`, `ObeliskV6.Bridges.QuaternionBoundaries.slant_om`,
`ObeliskV6.Bridges.QuaternionSETBoundaries.eta_blind`, `ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_S3Q8`,
`ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_connected_sum`.

**C84. One bit escapes the Wilson charges.** On $E = \mathbb{Z}/4 \rtimes \mathbb{Z}/4$ (C63's group),
with stabilisers $H = \langle F^2, C\rangle$ and $J = \langle F^2, FC\rangle$ of the two kinds of
normal ray, two of the three relative markings lift to closed Wilson-charge cochains. The
branch-circle sign does not: $(b \smile r_H, 0)$ is not the restriction of a 2-cocycle of $E$ modulo
coboundaries on $H$ and $J$, by a three-term 3-chain, and the same holds for its other
representatives. Changing the fourth-order lift changes the branch response by a $\lambda^2$; that
is a coboundary on $E$, since the $\mathrm{Pin}^+$ class $a^2 + ab$ is $\delta(r + ab)$, but not on
$G_{\mathrm{eff}} = \mathbb{Z}/2 \times \mathbb{Z}/4$, where $a^3$ pairs to 1 with the
$\mathbb{RP}^3$ cycle. Two Klein-bottle backgrounds are joined by an integral 3-chain over $BE$;
every rational 2-cochain with integral twisted coboundary pairs equally with both, while
$b \smile r$ reads 1 on each. $\mathrm{Hom}(E, U(1)) \cong \mathbb{Z}/2 \oplus \mathbb{Z}/4$, and,
given the Thom–Gysin inputs $i_!\lambda_F = 0$ and $i_!\lambda_C = \Lambda$ (built into the map
`gysin`), exactly $\lambda_F$ is killed and $\Lambda$ has order 4.
`ObeliskV6.Bridges.WilsonLift.b_lifts`, `ObeliskV6.Bridges.WilsonLift.a_no_lift`,
`ObeliskV6.Bridges.WilsonLift.lift_one`, `ObeliskV6.Bridges.WilsonLift.lift_two`,
`ObeliskV6.Bridges.WilsonLift.branch_obstruction`, `ObeliskV6.Bridges.WilsonLift.branch_obstruction_both`,
`ObeliskV6.Bridges.LiftVariation.variation`, `ObeliskV6.Bridges.LiftVariation.pin_class_trivial`,
`ObeliskV6.Bridges.LiftVariation.lift_invariant_E`, `ObeliskV6.Bridges.LiftVariation.a_cubed_detected`,
`ObeliskV6.Bridges.LiftVariation.lift_changes_response`, `ObeliskV6.Bridges.KleinBackgrounds.N_boundary`,
`ObeliskV6.Bridges.KleinBackgrounds.full_group_blind`, `ObeliskV6.Bridges.KleinBackgrounds.relative_sign`,
`ObeliskV6.Bridges.BranchCharacters.chars_classified`, `ObeliskV6.Bridges.BranchCharacters.gysin_kernel`.
**NEW** (explicit examples, by the classical method of bar chains and pairings, on C63's group; no
source names this obstruction or its detectors). Stated, not proved: excision and the Thom–Gysin
identifications, the Wu-formula form $(-1)^{\int w_2\lambda}$, the mapping-torus realisation of the
chain, the $\mathrm{Pin}^+$ no-go, and the readings $Z = -1$ and $Z = i$ on mapping tori and
$\int \mathfrak{o}_4 = 1$.

**C29. Non-invertible objects over the degree-5 datum.** One level down, $\omega$'s commutator sign
is the bicharacter of $\mathrm{TY}(\mathbb{Z}/2^2, \chi_\omega, \pm\tfrac12)$. One level up, as a
0-form symmetry in 3+1, the subgroups on which the anomaly $c_1/2$ vanishes, and which can therefore
be gauged on all of spacetime, are the trivial subgroup $\{1\}$ and the three nontrivial cyclic
subgroups $\langle X\rangle$, $\langle Z\rangle$, $\langle XZ\rangle$ (`carried_by_pair`); the whole
group cannot be gauged. The three generators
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

**C83. The junction between the two boundaries.** Model the simple junction between the electric and
magnetic boundaries of the toric code (Kitaev–Kong 2012; the q-type junction of Aasen–Lake–Walker
2019) on its two-dimensional return space. The two endpoint absorptions anticommute, and no
rescaling removes the sign. The compensator $Q = (1 + XZ)/\sqrt2$ squares to the fermion label, and
the exchange sends $q$ to $qf$ ($HQH = -QJ_0$). $\pm H$ is the only exchange-invariant detector with
channel value 1. On two Majorana Kramers pairs with time reversal $T^2 = P$, every unitary $V$ that
commutes with $P$ and $T$ and anticommutes with $P_A$ has $V^2 = P$. No commuting electric and
magnetic gates factor this transfer on the four-dimensional Fock space; with one two-state
reference on eight dimensions they do: $E_0M_0 = U \otimes 1$ and $E_0^2M_0^2 = P \otimes 1$. An
abelian lift of $\langle e, m\rangle$ needs a central kernel of rank at least 2, and
$\mathbb{Z}/4 \oplus \mathbb{Z}/4$ attains it; under covariance with $N$ Majoranas the rank is at
least $N - 2$, attained when $4 \mid N$ (for other even $N$ open). On a q-type seam, one grading
swaps the sewing markings and turns the controlled compensator into a projection. No even or
conjugate-linear automorphism of $\mathrm{Cl}_1$ squares to parity, while the super
anti-automorphisms $\gamma \mapsto \pm i\gamma$ do, and $Q_8$ stabilisers of q-type marks are
central, so every orbit has at least four marks. The order-32 junction group has $t^2 = P$ and
$\Theta\mathsf{M}\Theta^{-1}\mathsf{M}^{-1} = \mathsf{U}^{-1}$.
`Obelisk.Junction.absorb_anticomm`, `Obelisk.Junction.Q_sq`, `Obelisk.Junction.H_Q_H`,
`Obelisk.Junction.invariant_detector_unique`, `Obelisk.Junction.T_sq`,
`Obelisk.Junction.transfer_sq_forced`, `Obelisk.Junction.no_factorization_on_fock`,
`Obelisk.Junction.E0_mul_M0`, `Obelisk.Junction.squares_mul`,
`Obelisk.Junction.central_kernel_rank_two`, `Obelisk.Junction.two_squares_attain`,
`Obelisk.Junction.square_map_injective`, `Obelisk.Junction.controlled_compensator_projects`,
`Obelisk.Junction.Seam.no_square_root_of_parity`, `Obelisk.Junction.Seam.superAnti_sq`,
`Obelisk.Junction.Seam.stabilizer_central`, `Obelisk.Junction.Seam.four_marks`,
`Obelisk.Junction.Seam.quaternion_relations`, `ObeliskV6.Bridges.CrossedJunction.t_sq`,
`ObeliskV6.Bridges.CrossedJunction.commutator`. **JOIN** (the junction operators are a model taken
from Kitaev–Kong and Aasen–Lake–Walker, not derived from the categories; Majorana Kramers pairs with
$T^2 = (-1)^F$ are classical; the forced square, the rank bounds and the junction group are this
development's). Not in Lean: that eight dimensions are the least (Lean proves at least four marks,
and two states per mark is the model's $\mathbb{C}^{1|1}$), the rank $N - 2$ for even $N$ not
divisible by 4, and the graded Picard group.

**C85. Kramers seams on a graph.** On any finite graph whose half-edges carry Kramers pairs, the edge
parity $d = z_0 + z_1$ is invariant under $z \mapsto z + \delta g$, time reversal acts by
$([z_0], d) \mapsto ([z_0 + d], d)$, and a compensated reversal $P_gT$ with $\delta g = d$ fixes every
label. On a graph with every vertex of even degree, odd total parity obstructs any such compensation
(the handshake lemma). The transgressed family $z_0 = z_1 = \theta$ has $d = 0$ and seam holonomy
$\sum_{e \in \gamma} \theta_e$.
`ObeliskV6.Bridges.SeamClasses.d_invariant`, `ObeliskV6.Bridges.SeamClasses.T_action`,
`ObeliskV6.Bridges.SeamClasses.compensated_fixes`, `ObeliskV6.Bridges.SeamClasses.eulerian_even`,
`ObeliskV6.Bridges.SeamClasses.odd_parity_obstructs`, `ObeliskV6.Bridges.SeamClasses.realisation`.
**CLASSICAL** ($\mathbb{Z}/2$ gauge theory on a graph; the handshake lemma). The classification of
seams by $H^1 \oplus C^1$ and "$T$-invariant exactly when $[d] = 0$" are stated, not Lean theorems.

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

**C94. Forced identifications and finite labelling orbits across the sandwich.** Across the join
layer: the sign dictionary of exchange and conjugation is the unique group homomorphism matching port
isotropy and complex conjugation; triangle port holonomy satisfies $H^2 = -I$ for arbitrary nonzero
link scales $\mu, \nu, \rho$ while square holonomy moves with scale; Markov indivisibility of
interior rotations, $\mathrm{Rep}(S_3)$, and Tambara–Yamagami $\mathrm{Rep}(D_4)$ holds for every
positive shadow $f(|\cdot|)$ ($f(0) = 0$, $f > 0$ elsewhere), whereas exact divisibility thresholds
and kernel dimensions depend on squaring; $b$ is the unique Wilson character lifting to itself and
vanishing on neither stabiliser; Hermitian transposition is $Y \cdot \mathrm{adj}(Q) \cdot Y^\dagger$
and integrates with congruences as a $\mathbb{Z}/2$-graded group swapping causal halves; and every
remaining finite surface, defect, quandle, crossing, cross-ratio $\tau$, Kramers–Wannier series–parallel
duality, fusion-dimension, shared-seed ($4$ joint states), and symplectic vacuum-word identification
is uniquely forced up to its declared finite symmetry ($e \leftrightarrow m$ or $X \leftrightarrow Z$).
`ObeliskV6.Bridges.DictionaryForced.dictionary_forced`,
`ObeliskV6.Bridges.TransportScale.triangle_sq_mu`, `ObeliskV6.Bridges.TransportScale.square_scale_moves`,
`ObeliskV6.Bridges.ShadowFunction.interior_rotation_indivisible_any_f`,
`ObeliskV6.Bridges.ShadowFunction.rot_divides_depends_on_squaring`,
`ObeliskV6.Bridges.WilsonChoice.b_unique_self_lift`,
`ObeliskV6.Bridges.ConeFieldTranspose.transpose_eq_lorentz_adj`,
`ObeliskV6.Bridges.ConeFieldTranspose.graded_joins_integrable`,
`ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_rat_obstruction`,
`ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty`, `ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight`,
`ObeliskV6.Bridges.ToricLabellingForced.oneForm_aut_eq_id_or_swap`,
`ObeliskV6.Bridges.ToricLabellingForced.over_forced_up_to_em`,
`ObeliskV6.Bridges.ToricLabellingForced.toric_action_forced`,
`ObeliskV6.Bridges.ToricLabellingForced.fourStates_rail_and_quandle_forced`,
`ObeliskV6.Bridges.ToricLabellingForced.signedWords_sym_forced_up_to_swap`,
`ObeliskV6.Bridges.MirrorLabellingForced.gaugedMirror_bosons_forced`,
`ObeliskV6.Bridges.MirrorLabellingForced.twistIsing_hom_forced_up_to_em`,
`ObeliskV6.Bridges.MirrorLabellingForced.tyKlein_aut_orbit`,
`ObeliskV6.Bridges.MirrorLabellingForced.crossing_alternation_forced`,
`ObeliskV6.Bridges.MirrorLabellingForced.crossedJunction_derived_eq_A4`,
`ObeliskV6.Bridges.MirrorLabellingForced.junctionPair_pauli_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.mirrorTwoCategory_x_and_H_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.swapExtension_H_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.spinorTwoForms_eigenvalues_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.selfDualHolonomy_sign_invisible`,
`ObeliskV6.Bridges.RemainingAuditForced.signedCycle_flat_squares_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.nullEnergy_root_sign_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.complexPorts_tau_dihedral_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.twoPortGluing_dual_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.entropicOrder_dims_unique`,
`ObeliskV6.Bridges.RemainingAuditForced.sharedSeed_four_joint_states_forced`,
`ObeliskV6.Bridges.RemainingAuditForced.vacuumWords_klein_symplectic`. **JOIN**.

**C95. Swap-extended partition functions, gapped boundaries, and the 4+1D abelian-blind twist.** On
the order-$32$ swap-extended group $G_t = (Q_8 \times \mathbb{Z}/2) \rtimes \langle s\rangle$, the
closed-manifold Dijkgraaf–Witten sum on $T = (S^3/Q_8 \# S^3/Q_8) \times S^1$ drops from $52$
untwisted to $19$ across all eight extensions $\Omega_c$ of $\omega$, and among all $54$ subgroups
of $G_t$ ($6$ $D_8$-classes above the central kernel), $37$ are unobstructed and $17$ are obstructed
by $\Omega$. One dimension higher, on $Q_8 \times \mathbb{Z}/8$, the explicit $5$-cocycle
$\omega_5 = \tfrac12 x \smile x \smile y \smile \beta_8(a)$ pairs to $1/2 \in \mathbb{Q}/\mathbb{Z}$
on the $\mathrm{Tor}_1$ $5$-cycle while restricting to a coboundary on every abelian subgroup.
`ObeliskV6.Bridges.SwapPartition.thirtytwoZ_split`, `ObeliskV6.Bridges.SwapPartition.partition_Gt`,
`ObeliskV6.Bridges.SwapPartition.partition_coset_000`,
`ObeliskV6.Bridges.SwapGappedBoundaries.classification`, `ObeliskV6.Bridges.SwapGappedBoundaries.six_classes`,
`ObeliskV6.Bridges.QuaternionFiveClass.om5_nonzero`, `ObeliskV6.Bridges.QuaternionFiveClass.om5_abelian_blind`.
**NEW**.

**C96. Setpoint square classes and inert-prime valuation parity.** Off $\Gamma_0$, a cell's meridian
operation $J D(p)$ has square $(r^2 - (1 - h)^2)/4$, lying in the rational square class of the
setpoint ratio $(r + (1 - h))/(r - (1 - h))$; folding composes depths by $(x + y)/(1 + xy)$ and
multiplies setpoint ratios. On $r = 1$, depths $7/9$ (class $2$) and $27/29$ (class $7$) are valid
cells with anticommuting operations, whereas depth $1/2$ (class $3$) admits no rational anticommuting
partner with depth $7/9$. At any prime $p$ where $d$ is a quadratic non-residue mod $p$
($3, 5, 11, 13, 19, 29$ for $d = 2$), every nonzero norm $u^2 - dv^2$ has even $p$-adic valuation,
so valuation parity XORs under depth composition; over $n$ distinct inert primes this forces $2^n$
states for any exact compatibility memory against $n$ coordinate queries, while even- and odd-valuation
depths are both dense in $(-1, 1)$ so no one-dimensional semialgebraic sign formula computes a single
signature bit.
`ObeliskV6.Bridges.SetpointRatio.op_sq`, `ObeliskV6.Bridges.SetpointRatio.setpoint_class`,
`ObeliskV6.Bridges.SetpointRatio.native_2_7_anticomm`, `ObeliskV6.Bridges.SetpointRatio.native_2_3_impossible`,
`ObeliskV6.Bridges.SetpointRatio.fold_compose`, `ObeliskV6.Bridges.SetpointRatio.ratio_mul`,
`ObeliskV6.Analysis.Substrate.QueryBudget.separation`, `ObeliskV6.Analysis.Substrate.QueryBudget.memory_lower`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_even_vp`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_compose_xor`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.family_isNorm_iff`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.family_memory_lower`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.even_odd_dense_depths`,
`ObeliskV6.Analysis.Substrate.InertValuationSignature.no_semialgebraic_sigBit`.
**JOIN** ($p$-adic valuation parity on binary quadratic norm forms and decision-tree / Hankel state
bounds are classical; joining cell setpoint ratios and fold composition to inert-prime XOR signatures
is this development's).

**C97. All-size Ising pairing Gram, planar completeness, selection, and adaptive protocol.** Across
every endpoint count $2m$, the Boolean-path realization of noncrossing pairings has Gram matrix
$\delta^{\mathrm{loops}(p,q)}$ ($\delta^2 = 2$) of exact rank $2^{m-1}$, radical equal to kernel,
and planar completeness modulo the $3$-strand Jones–Wenzl projector $f_3$. At four cells,
positivity selects the Ising value $1 < d < \varphi$ and excludes $d = 3/2$ via an explicit negative
vector. Real $\sqrt{2}$ interval Grams are positive definite, and `AdaptiveProtocol.Representation`
extends to all $2m$ endpoints.
`ObeliskV6.Bridges.PairingIsingGram.pairingGram_eq_loop_power`,
`ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_realize_eq`,
`ObeliskV6.Bridges.PairingPlanarCompleteness.kernel_iff_planar_ideal`,
`ObeliskV6.Bridges.PairingIsingBraid.local_f3_zero`,
`ObeliskV6.Bridges.PairingSelection.four_cell_psd_selects_ising`,
`ObeliskV6.Bridges.PairingAdaptiveProtocol.formalSum_samePredictions_iff_realize_eq`,
`Obelisk.Substrate.PairingIsingReal.intervalGram_posDef`.
**NEW** (planar completeness modulo $f_3$ for the $A_3$ path model, four-cell selection against $d = 3/2$,
and the adaptive operational representation join).

**C98. Minimal $(D_8, \tilde\pi)$ gapped boundaries, mirror-flux Majorana join, $\mathbb{F}_{11}(t)$ dictionary, and $2^n - 2$ ladder tower.** On $(D_8, \tilde\pi)$ there are $14$ minimal $(H, \psi)$ gapped
boundaries, joined directly to two-cell Majorana transport and Klein flux probes. Over
$\mathbb{F}_{11}(t)$, $2 \cdot 4^2 \equiv -1 \pmod{11}$ fires `same_auto` while $\mathbb{Q}$ fails.
At every rank $n$, the $2^n - 2$ ladder cocycle existence and uniqueness are proved unconditionally
from the Bockstein/Quillen/$\mathrm{Sq}^1$ tower (`LadderExponentTwo`, `LadderQuillen`, `LadderSqOne`).
`ObeliskV6.Bridges.MirrorGappedBoundaries.subgroups_complete`,
`ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_flux_majorana_witness`,
`ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_dictionary_coincides`,
`ObeliskV6.Analysis.LadderExponentTwo.ladder_unique_q`,
`ObeliskV6.Analysis.LadderQuillen.ladder_unique_proved`,
`ObeliskV6.Analysis.LadderSqOne.ladder_exists_proved`.
**JOIN**.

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
($Q_0 U_1 Q_0 = 0$). Then every two ports anticommute and every port is balanced ($U_1 P_0 U_1 = Q_0$
at index $0$, and $U_0 P_i U_0 = Q_i$ for $i > 0$).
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
the count $n(n-1)/2 + 1$ and the finite-corner spreading step were not found).
The entropy-to-compression step holds on any faithful state of a sector: for $\rho = B^\top B$,
$\mathrm{tr}\,N(\rho)^2 = \tfrac12\mathrm{tr}\,\rho^2 + \tfrac12\mathrm{tr}(BVB^\top)^2$, so at most one
bit of collision entropy is gained on every state, and gaining exactly one bit on a state whose
support is **exactly** the tested sector (not merely containing it: on full-rank $I/d$, Lüders
pinching leaves the state unchanged even if a proper sector satisfies $PVP = 0$) is equivalent to
$PVP = 0$. With the theorem above, one bit of collision entropy on
faithful states of the sectors forces the Clifford relations; that composition is argued, not one
Lean theorem, and the von Neumann form is open (T1). Near one bit, the collision deficit on the
maximally mixed sector state is $\tfrac12\mathrm{tr}(PVP)^2$, and deficits small enough on both
sectors force $V$'s outcomes to split the space exactly in half. The loop-trace certificate of two
further ports is a quarter of the variance of their anticommutator, zero exactly when the pair is
round.
`ObeliskV6.Analysis.Information.FaithfulOneBit.collision_split_V`,
`ObeliskV6.Analysis.Information.FaithfulOneBit.collision_ge`,
`ObeliskV6.Analysis.Information.FaithfulOneBit.one_bit_faithful`,
`ObeliskV6.Analysis.Information.ApproxBalance.deficit_eq`,
`ObeliskV6.Analysis.Information.ApproxBalance.exact_balance`,
`ObeliskV6.Analysis.Information.LoopTrace.nu_eq_var`, `ObeliskV6.Analysis.Information.LoopTrace.nu_zero_iff`.
These keep C72's **JOIN**.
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

**C43. The first law (finite classical distributions).** For finite classical probability laws on a
shared support with $K = -\log p$: $\Delta S - \Delta\langle K\rangle = -D(\sigma\|p)$ exactly (not
a general noncommuting quantum relative-entropy proof). On the flat laws of the area law, entropy
is stationary under support-preserving perturbations.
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
For any holonomy $P$ between the leads, $1/T = (1 + \cosh d)/2$, with $d$ the hyperbolic distance $P$
moves the lead's form. $T = 1$ exactly when $P$ commutes with the lead's form, exactly when the
chain's form is a multiple of the lead's, which puts a resonant $P \ne \pm1$ in the interior. The
interior is not enough: at $E \ne 0$ an elliptic holonomy with another centre has $T < 1$ (at
$E = 0$ the quarter-turn link is resonant). For $N$ equal links, $R/T$ is
$U_{N-1}(\mathrm{tr}\,H/2)^2$ times that of one. A triangle of cells has $\mathrm{tr}\,H = 0$, and two
in series transmit fully. A square lies in the exterior unless it is harmonic, and a chain of squares
with cross-ratio $x > 0$ tunnels at $2|\log x|$ per loop.
`ObeliskV6.Analysis.TunnellingHolonomy.transmission_general`, `ObeliskV6.Analysis.TunnellingHolonomy.inv_trans_cosh`,
`ObeliskV6.Analysis.TunnellingHolonomy.resonance_iff`, `ObeliskV6.Analysis.TunnellingHolonomy.resonance_interior`,
`ObeliskV6.Analysis.TunnellingHolonomy.elliptic_not_resonant`, `ObeliskV6.Analysis.TunnellingHolonomy.chain_law`,
`ObeliskV6.Analysis.TunnellingHolonomy.chain_gap`, `ObeliskV6.Analysis.TunnellingHolonomy.triangle_trace`,
`ObeliskV6.Analysis.TunnellingHolonomy.triangle_pair_transmits`, `ObeliskV6.Analysis.TunnellingHolonomy.square_stratum`,
`ObeliskV6.Analysis.TunnellingHolonomy.square_rapidity`. This keeps C74's **JOIN** ($T = 1$ as a pure
phase in the lead basis: Monzón–Sánchez-Soto; resonant tunnelling: Tsu–Esaki 1973; the join is the
proportionality of forms and the square's rate).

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

**C99. Real-matrix von Neumann one-bit criterion and all-size Pauli stabilizer reduction.** Over real
matrices, Lüders update at $\eta = \tfrac12$ achieves one bit of von Neumann entropy on faithful
sector states iff the compression vanishes (`vonNeumann_one_bit_faithful_iff`). For every qubit count
$n$, signed Pauli stabilizer representations satisfy the trace identities and reduced-projector
dimension formula `lagrangian_cut_entropy_bits` (final spectral entropy `S(tr_B ρ)` identification
remains open).
`ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit`,
`ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit_faithful_iff`,
`ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits`.
**NEW**.

**C100. Operational matrix representation, Clifford forgetting SVD, and causal cut coherence.** From
balanced operational data, the affine reciprocal model builds the state body and matrix carrier
(`OperationalMatrixRepresentation`). For CPTP maps on Clifford carriers, diagonal Clifford transfers
correspond to a positive sign-cube law (`CliffordChoiSignLaw`), first-order forgetting obeys the
trace-norm / SVD bound (`CliffordForgettingSVD`), and retention of anticommuting generators forces a
dimension lower bound (`CliffordMemoryBound`, `CliffordForgettingDefect`); note that diagonal sign laws
alone do not determine full channel composition (`U_±` counterexample). Eight endpoints separate
into $29 + 35 = 64$ joint records, cut-coherence algebras satisfy $\dim \ge \sum \dim$ over blocks,
finite-history summaries telescope trace distance, and exact finite causal-boundary rigidity
certificates (`research/causal-boundary-rigidity/`) exclude carrier-dimension gaps through four
physical qubits and certify the Petersen obstruction.
`Obelisk.Substrate.Operational.AffineReciprocalModel.capstone_prepare_mem_cone`,
`Obelisk.Substrate.CliffordSign.rawChoi_eq_amplify`,
`Obelisk.Substrate.CliffordSign.forgetting_defect_traceNorm`,
`Obelisk.Substrate.CliffordSign.quantum_memory_bound_opNorm`,
`ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.physical_memory_dim_ge_sum_blocks`,
`ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_trace_dist_le`.
**NEW** (SVD forgetting bound, eight-endpoint $29 + 35 = 64$ record, cut-coherence lower bound, and
finite causal-boundary certificates).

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
of the noisy quarter-turn needs three states exactly when $3r^2 \le 1$ (note that the boundary
$3r^2 = 1$ is irrational and not attainable over $\mathbb{Q}$, where `MemoryCost` is stated; four
states always suffice). The $X$ reading is indivisible at every nonzero $r$, and no two-state model
holds the diamond at any nonzero contrast. The second fact is the diamond's geometry, so it holds
independently of the first.
`Obelisk.Readings.Dynamics.MemoryCost.three_states_iff`,
`Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice`,
`Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible`,
`Obelisk.Readings.Dynamics.MemoryCost.two_states_fail`,
`Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility`. **JOIN** (the threshold is
Dmitriev–Dynkin and Karpelevič; the identification with the indivisibility cost was not found,
prior-art no. 3).

**C64. Three states hold the diamond exactly up to $2/3$ (rational).** Over $\mathbb{Q}$, three
points of the square $[-1,1]^2$ whose mixtures give $(\pm\lambda, 0)$ and $(0, \pm\lambda)$ exist
exactly when $\lambda \le 2/3$; the rational triangle $(-1,-1), (1,-1/3), (-1/3,1)$ attains the
endpoint $2/3$. Four states always suffice, so the static memory cost of the four preparations,
with no gate, is three states up to contrast $2/3$ and four above. The four rational certificates
are a case split covering every rational triangle.
`ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound`,
`ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff`,
`Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond`. **JOIN** (a classical three-level system is
a triangle in the response square, as in classical-trit dimension witnesses; the threshold $2/3$ for
the diamond was not found).

**C78. Full contrast costs a Hadamard matrix.** Let $n$ mutually anticommuting dualities be prepared
at $\pm e_i$ (full contrast) and read by $n$ probes. A classical model with $n + 1$ states holds all
$2n$ preparations exactly when a Hadamard matrix of order $n + 1$ exists; the states are the rows of
$H$, each signed by its first entry, with the first column dropped. Such a model is forced: every
response is $\pm1$, two states have responses with dot product $-1$, and every preparation is the
mixture $w_j = (1 + sV_{ji})/(n + 1)$. So for even $n \ge 2$, $n + 1$ states never suffice; $n = 2$
is C64's failure at contrast 1. For $n = 3$ the forced table, oriented by the first state, is the
toric code's mutual-braiding table: its states are the anyons $1, e, m, f$, its dualities the three
nontrivial anyons, and the preparation $\varepsilon_k e_k$ is the uniform mixture of the anyons
braiding trivially with $k$. Using the toric code's quadratic refinement $q$ (not the
mutual-braiding table alone), for $k = e$ and $k = m$ those form the two bosonic Lagrangian
subgroups, while for $k = f$ they form $\{1, f\}$, which is not Lagrangian. For $n = 7$ the forced
table is the character
table of $(\mathbb{Z}/2)^3$. For odd $n \ge 3$ the statement is open exactly as far as the Hadamard
conjecture is.
`ObeliskV6.Analysis.Memory.HadamardStates.states_iff_hadamard`,
`ObeliskV6.Analysis.Memory.HadamardStates.even_needs_more`,
`ObeliskV6.Analysis.Memory.HadamardToric.holds_structure`,
`ObeliskV6.Analysis.Memory.HadamardToric.minimal_model_is_toric`,
`ObeliskV6.Analysis.Memory.HadamardToric.lagrangian_supports`,
`ObeliskV6.Analysis.Memory.HadamardSylvester.rows_closed`,
`ObeliskV6.Analysis.Memory.HadamardSylvester.minimal_model_seven`. **JOIN** (regular simplices on the
cube's vertices are Hadamard matrices: Schoenberg; Hudelson–Klee–Larman 1996; the order-8 matrix is
unique up to equivalence, Sylvester; that the cube simplex containing $\pm e_i$ is forced to be one,
and the link to memory cost, were not found).

**C79. Rotations cost their order.** If one stochastic table carries a rotation by $\theta$ on the
means of a classical model, with $\cos k\theta \ne 1$ for $0 < k < m$ and some mean nonzero, the
model has at least $m$ states: a state of largest norm can go only to states of that norm. Hence one
model carrying the reflections across axes at angle $\pi/m$ needs exactly $m$ states, and the regular
$m$-gon attains this, while either reflection alone is carried by three states. This is the undamped
case: the tables carry means, not preparations at a contrast. In continuous time, the regular
$k$-gon's cycle generator carries the spiral $v \mapsto -\gamma v + \omega v^\perp$ exactly when
$|\omega|/\gamma \le \cot(\pi/k)$, so $k = \max\{3, \lceil \pi/\arctan(\gamma/|\omega|)\rceil\}$
states suffice. A $k$-state generator having $-\gamma + i\omega$ as an eigenvalue needs that many,
under the cited sector inequality $|b| \le a\cot(\pi/k)$ for $k$-state generators. That a model
reproducing the spiral must have $-\gamma + i\omega$ as a generator eigenvalue is not built.
`ObeliskV6.Analysis.Memory.ReflectionMemory.states_ge`,
`ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections_exact`,
`ObeliskV6.Analysis.Memory.ReflectionMemory.one_reflection_three`,
`ObeliskV6.Analysis.Memory.SpiralMemory.polygon_carries`,
`ObeliskV6.Analysis.Memory.SpiralMemory.rates_nonneg_iff`,
`ObeliskV6.Analysis.Memory.SpiralMemory.least_count`,
`ObeliskV6.Analysis.Memory.SpiralMemory.states_ge_of_sector`;
`ObeliskV6.Analysis.Memory.SpiralCited.GeneratorSector`. **CLASSICAL** for the reflections and the
polygon; the spiral's lower bound is **CITED** (Davies 2010, proof of Thm 9, after Dmitriev–Dynkin
and Karpelevič).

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
Read by the memory invariant (C75), $\mathcal{I}(aS_0, bS_1) = 4/(a^{-2} + b^{-2})$, so for
$0 < a, b \le 1$ and $\lambda \le \tfrac12$ a common three-state model exists exactly when
$\mathcal{I} \le 1$. The count is not a function of the holonomy
or of $q$: $(a, b) = (3/4, 3/4)$ and $(1, 9/16)$ have the same $AB$ and the same $q = -81/64$, yet
$\mathcal{I} = 9/8$ and $324/337$ fall on opposite sides of 1. Every word in $A = a\,\mathrm{diag}(1,-1)$
and $B = b\begin{pmatrix}0&1\\1&0\end{pmatrix}$ is $a^ib^j$ times a symmetry of the square, and $AB$ is
the quarter-turn of strength $ab$, so the composite passes alone on three states exactly when
$ab \le 1/\sqrt3$ (C50). Yet by the sharp boundary the pair needs four states wherever
$a^{-2} + b^{-2} < 4$: on the whole curve $ab = 1/\sqrt3$ with $a, b < 1$, and on the whole square
$3/4 \le a, b \le 1$. "Passes alone" covers the quarter-turn at $ab \le 1/\sqrt3$ only. The pair
result is now one line from `common_memory_iff`. These keep C65's **NEW**.
`ObeliskV6.Analysis.Information.MemoryIndex.three_states_iff`,
`ObeliskV6.Bridges.Information.MemoryLadder.bm004_boundary`,
`ObeliskV6.Bridges.Information.MemoryLadder.same_holonomy`,
`ObeliskV6.Analysis.Memory.PairNeedsFour.word_type`, `ObeliskV6.Analysis.Memory.PairNeedsFour.AB_turn`,
`ObeliskV6.Analysis.Memory.PairNeedsFour.pair_needs_four`,
`ObeliskV6.Analysis.Memory.PairNeedsFour.boundary_needs_four`,
`ObeliskV6.Analysis.Memory.PairNeedsFour.region_needs_four`.
The two-step tables of a three-state model are fixed by its one-step contrasts:
$C_{UV} = C_U C_0^{-1} C_V$ when $\det C_0 \ne 0$, and $\det C_0 \cdot C_{UV} = C_U\,\mathrm{adj}\,C_0\,C_V$
always. This
addition is **CLASSICAL** (realization theory: the Hankel or observable-operator factorisation).
`ObeliskV6.Forms.ContrastComposition.composition_inv`, `ObeliskV6.Forms.ContrastComposition.composition`.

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

**C66. The best two-gate design for three states (on the restricted domain $ab \le 1/\sqrt3$,
$0 < \lambda \le 1/2$).** For the four preparations, the gates $aS_0$, $bS_1$ and two probes at
contrast $\lambda$, let $d(a,b,\lambda)$ be the least worst-case error of a common three-state
model. Then $d$ is monotone in each gate strength (mix the gate with a reset to the averaged
preparation), and $d(a,b,\lambda) \le 2\lambda\, d(a,b,1/2)$. Restricted to the domain
$ab \le 1/\sqrt3$, $0 < \lambda \le 1/2$, given two named computer-assisted certificates (a central
envelope and an exterior bank) and the peak value, the design gap
$\varepsilon^* - d(a,b,\lambda) \ge (1-2\lambda)\varepsilon^* + (\lambda/25000)\max\{(L-a^*)^2, (U-a^*)^2\}$
holds on that restricted domain, so the restricted optimum $\varepsilon^* \approx 0.0048588$ is
reached only at $\lambda = 1/2$ on $ab = 1/\sqrt3$. (Unrestricted optimisation over all $a, b \le 1$
is false: at $(a, b, \lambda) = (1, 1, 1/2)$, $d \ge (5 - \sqrt{19})/24 \approx 0.0267 > 0.0048588$.)
`ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a`, `ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b`,
`ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale`, `ObeliskV6.Analysis.Memory.DesignGap.design_gap`,
`ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates`,
`ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half`. **NEW**, conditional: the monotonicity
and the scaling are proved outright. The exterior bank is now proved outright: 575 exact rational
models are checked in the kernel (`ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank`), so the
gap and the optimum follow from the central envelope and the peak value
(`ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central`). Those two
certificates are not kernel-checked, so C66 stays NEW conditional on them.
Given the classification of the minimisers on $ab = 1/\sqrt3$ at $\lambda = \tfrac12$ for
$377/500 \le a \le 383/500$ (the named certificate
`GateClassification`, computed outside Lean), every minimiser's two gates share a strictly positive
stationary law, satisfy detailed balance for it, and do not commute: the optimal memory is reversible
but not commuting. Lean's own part, detailed balance of the gate form, is short algebra. This
addition is **NEW**, conditional on that certificate.
`ObeliskV6.Analysis.Memory.ReversibleArchitecture.minimisers_reversible`,
`ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_detailed_balance`;
`ObeliskV6.Analysis.Memory.ReversibleArchitecture.GateClassification`.
Exchanging preparations and probes is a symmetry of the models: with $\Pi = \mathrm{diag}\,\pi$, the
time reversal $T^* = \Pi^{-1}T^\top\Pi$, $W^* = Q^\top\Pi/\lambda$ and $Q^* = \lambda\Pi^{-1}W^\top$ give
an admissible model on the same states, whose table on every word is the transpose of the original's
on the reversed word. That the least distance is unchanged by the swap is not proved. This addition
is **CLASSICAL** (time reversal of a stationary chain; Kemeny–Snell).
`ObeliskV6.Analysis.Memory.PrepReadoutDuality.dual_word`,
`ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_stochastic`,
`ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_admissible`,
`ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_admissible`.

**C75. The memory invariant is a transition probability.** For every pair of $2 \times 2$ matrices,
$[A,B]^2 = qI$, and the classical-memory invariant of two gates
$\mathcal{I}(A,B) = \mathrm{tr}([A,B]^2)/(2\det(B - A))$ is $q/\det(B - A)$: the commutator square
over the separation of the gates; it scales as $\lambda^2$ under a common affine change. On two
dualities with $g = \mathrm{tr}(AB)/2$, $\mathcal{I} = 2(1 + g) = -\det(A + B)$, $q = \mathcal{I}(\mathcal{I} - 4)$,
$\mathcal{I}(A,B) + \mathcal{I}(A,-B) = 4$, and $q \le 0$ exactly when $0 \le \mathcal{I} \le 4$, so the causal
action $\tfrac12\max(q,0)$ is $\tfrac12\max(\mathcal{I}(\mathcal{I}-4), 0)$. On two rank-one idempotents
$\mathcal{I}(P,Q) = \mathrm{tr}(PQ)$ and $q = -\mathrm{tr}(PQ)(1 - \mathrm{tr}(PQ))$. With images $u, v$
and kernels $k, l$, $\mathrm{tr}(PQ)$ is the cross-ratio $[k,v][l,u]/([k,u][l,v])$. For projectors
self-adjoint for a symmetric form $G$ it is the Born overlap
$(u^\top Gv)^2/((u^\top Gu)(v^\top Gv))$, at most 1 for $G$ positive definite, since
$(u^\top Gu)(v^\top Gv) - (u^\top Gv)^2 = \det G\,[u,v]^2$; for symmetric projectors ($G = I$) it is
the transition probability $|\langle p|q\rangle|^2$. BM-012's gates are self-adjoint for the variance
form of $\pi$, not symmetric, and there $\mathcal{I} = 2 \cdot 2 \cdot \tfrac14$: the product of the two
defect traces and a transition probability. On undamped dualities, $\mathcal{I} = 2, 3$ force
$(AB)^2 = -I$ and $(AB)^3 = -I$. The memory optimum $\mathcal{I} = 1$ forces $(AB)^3 = I$, realised by the
transpositions $(2\,3)$, $(1\,3)$ of three states: the standard representation of $S_3$. $\mathcal{I}$ is
not the causal action itself: a commuting pair has $\mathcal{I} = q = 0$ (closed route, OPEN.md).
`ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq`, `ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff`,
`ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv`,
`ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc`,
`ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three`,
`ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three`,
`ObeliskV6.Bridges.Information.MemoryInvariant.trace_along`,
`ObeliskV6.Bridges.Information.MemoryInvariant.inv_along`,
`ObeliskV6.Bridges.Information.MemoryInvariant.trace_gproj`,
`ObeliskV6.Bridges.Information.MemoryInvariant.inv_gproj`,
`ObeliskV6.Bridges.Information.MemoryInvariant.gram_gap`,
`ObeliskV6.Bridges.Information.MemoryInvariant.path_gates`,
`ObeliskV6.Bridges.Information.MemoryLadder.duality_order_four`,
`ObeliskV6.Bridges.Information.MemoryLadder.duality_order_six`. **JOIN** (each identity is
Cayley–Hamilton or the cross-ratio; the join is BM-012's memory invariant read as the transition
probability and as the other side of the causal action's commutator square).
$\mathcal{I}$ is invariant under simultaneous similarity, transposition and the pencil, scales by
$l^2$ under lazification, and is a statistic of the measured contrasts; on endpoint defects of rank
one it is $\mathrm{tr}(R_0R_1)$. Every member of the reconstructed path family with zero holding at the
hub has $\mathcal{I} = 1$; that this family is BM-014's global minimiser is cited from
computer-assisted certificates, and $\mathcal{I} \le 1$ is special to the path class: two positive
symmetric stochastic matrices with the uniform law have $\mathcal{I} = 81/25$. For two gates with a
common hub of escape $s$, $\mathcal{I} = s^2 + \kappa(\kappa + sT)/\delta$ with $\kappa$ the return
asymmetry, equal to $s^2$ exactly when $\kappa = 0$ or $\kappa = -sT$; the witnesses are specific
rationals. As a threshold, a hub pair with $s \le 1$ and $\delta < 0$ has
$\mathcal{I} \le 1 + T^2/(4|\delta|)$, and $\mathcal{I} \le 1$ whenever $\kappa(\kappa + sT) \ge 0$.
These keep C75's **JOIN** (trace identities: Humphries–Krattenthaler).
`ObeliskV6.Forms.PencilInvariant.inv_free`, `ObeliskV6.Forms.PencilInvariant.inv_conj`,
`ObeliskV6.Forms.PencilInvariant.inv_tp`, `ObeliskV6.Forms.PencilInvariant.inv_pencil`,
`ObeliskV6.Forms.PencilInvariant.inv_lazy`, `ObeliskV6.Forms.PencilInvariant.inv_overlap`,
`ObeliskV6.Forms.PencilInvariant.family_invariant_one`, `ObeliskV6.Forms.PencilInvariant.not_universal`,
`ObeliskV6.Forms.PathTrace.path_trace`, `ObeliskV6.Forms.PathTrace.scalar_form`,
`ObeliskV6.Forms.PathTrace.witnesses`, `ObeliskV6.Bridges.HubThreshold.hub_threshold`.

**C80. Regular polygons carried by two damped reflections.** Let $A = aS_0$ and $B = aS_{\pi/m}$, so
$\mathcal{I} = 2a^2(1 + \cos(2\pi/m))$. For $3 \le k \le m$, the regular $k$-gon placed at angle
$\pi/(2m) - \pi/(2k)$ is mapped into itself by both gates whenever $a\cos(\pi/m) \le \cos(\pi/k)$, that
is, whenever $\mathcal{I} \le 4\cos^2(\pi/k)$. The $k$-gon with a vertex on the bisector of the two
axes is mapped into itself whenever $a\cos(\pi/k - \pi/m) \le \cos(\pi/k)$. The first placement is
the better one in the window $k \le m \le 2k$, the second for $m \ge 2k$. So
$\mathcal{I} \le 4\cos^2(\pi/k)$ is a sufficient condition for $k$ states everywhere, and the better of
the two placements only inside the window. At $m = 7$, three states carry the pair up to
$\mathcal{I} \approx 1.189$. A polygon is invariant exactly when its polar is. On the necessity side, for any $k \ge 3$ and two points of norms $a, b \in (\cos(\pi/k), 1]$
lying in unit-circle vertex caps $\mathrm{conv}(\{z\} \cup \mathrm{disk}(\cos(\pi/k)))$ separated across
$\mathrm{disk}(\cos(\pi/k))$, the angle-free chord/corner disjunction forces
$\alpha + \beta \le \max(\varphi, 2\pi/k - \varphi)$, giving at equal contraction and $\varphi = 2\pi/m$
($m \ge k \ge 3$) the exact window bound $a \cos(\max(\pi/m, \pi/k - \pi/m)) \le \cos(\pi/k)$; and
for any regular or irregular $k$-gon inscribed in the unit circle whose supporting chords contain a
radius-$a$ regular $m$-gon, the widest gap forces Fejes Tóth's bound $a \cos(\pi/m) \le \cos(\pi/k)$
(reducing an arbitrary non-inscribed stochastic realisation to unit-circle vertex caps remains open,
and that an invariant $k$-gon in the response square gives a $k$-state stochastic model holding the
diamond is a reading).
`ObeliskV6.Analysis.Memory.ContractedPolygon.triangle_pair`,
`ObeliskV6.Analysis.Memory.ContractedPolygon.gram_triangle_bound`,
`ObeliskV6.Analysis.Memory.ContractedPolygon.angular_bound`,
`ObeliskV6.Analysis.Memory.ContractedPolygon.orthogonal_disj_four_le`,
`ObeliskV6.Analysis.Memory.ContractedKGon.kgon_cap_pair_disjunction`,
`ObeliskV6.Analysis.Memory.ContractedKGon.kgon_angular_bound`,
`ObeliskV6.Analysis.Memory.ContractedKGon.kgon_necessity_bound`,
`ObeliskV6.Analysis.Memory.ContractedKGon.convex_kgon_contains_mgon_bound`,
`ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant`,
`ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant_bisector`,
`ObeliskV6.Analysis.Information.MemoryPolygon.index_at_threshold`,
`ObeliskV6.Analysis.Memory.PortCostWindow.window_rule`, `ObeliskV6.Analysis.Memory.PortCostWindow.better_rule`,
`ObeliskV6.Analysis.Memory.PortCostWindow.index_wins`, `ObeliskV6.Analysis.Memory.PortCostWindow.bisector_wins`,
`ObeliskV6.Analysis.Information.MemoryPolar.polar_invariant`. **JOIN** (invariant polygons for
stochastic spectra: Verbeken et al. 2026, the Karpelevič theorem via invariant polygons; polytope
extremal norms: Guglielmi–Wirth–Zennaro 2005, Guglielmi–Protasov 2013; the $k$-gon threshold for two
damped reflections and its window were not found; $4\cos^2(\pi/k)$ is the $A_{k-1}$ Jones index only
as a number; that a polygon is invariant exactly when its polar is, is classical).

**C81. Two ports priced by one invariant.** Each port alone, an involution, keeps one bit:
$A(Av) = v$. For two exterior involutions with $g = \mathrm{tr}(AB)/2 \ne 1$, sharing exactly one port
is $\mathcal{I} = 0$ with $[A, B] \ne 0$; there the loop is parabolic and the joint memory is
unbounded from every start off the shared port (C82). At $\mathcal{I} = 1, 2, 3$ the loop has order
3, 4, 6, and the $2m$ vectors $(AB)^jv$, $(AB)^jAv$ contain $v$ and are closed under both ports. Over
$\mathbb{R}$, undamped reflections at angle $\pi/m$ have $\mathcal{I} = 4\cos^2(\pi/m)$ and the same
$2m$-vector bound for every $m$. With damping, $\mathcal{I} \le 4\cos^2(\pi/k)$ lets an invariant
regular $k$-gon carry both gates (C80). The $2m$ is an upper bound, not shown minimal; for some starts
the orbit is smaller.
`ObeliskV6.Bridges.Information.PortCost.shares_one_iff_inv`, `ObeliskV6.Bridges.Information.PortCost.port_alone_two`,
`ObeliskV6.Bridges.Information.PortCost.cost_three`, `ObeliskV6.Bridges.Information.PortCost.cost_four`,
`ObeliskV6.Bridges.Information.PortCost.cost_six`, `ObeliskV6.Bridges.Information.PortCost.port_cost`,
`ObeliskV6.Analysis.Memory.PortCostWindow.deterministic_cost`,
`ObeliskV6.Analysis.Memory.PortCostWindow.port_cost_two_backends`. **JOIN** (dihedral groups of two
involutions and the trace classification of $SL(2)$ are classical; the join is that one invariant
reads the cost across the deterministic and stochastic memories).

**C82. Composition of forgetting.** The least memory a component needs for its interface is its
quotient by interchange: states that every action word leads to the same outputs and permissions.
That quotient is a valid replacement in every environment that uses only the interface. Local
replacements compose on any network with a delay on every cycle, and without the delay they can
fail (`instant_loop_unsound` exhibits a failing instantaneous loop). An extension breaks the old
memory exactly when the old classes fail to be closed under the new actions or constant on the new
observations, and this is decided on the component alone, with a shortest replay. For invertible
actions with ports $A$, $B$ generating $\Gamma$, $|\Gamma| \le |A|\,|B|\,|N|$, where $N$ is the
normal closure of the loops $aba^{-1}b^{-1}$; commuting ports cost nothing beyond $|A|\,|B|$. The
bound is attained by the Heisenberg group mod 3: 3, 3, 27 (in its regular action; on another action
the orbit can be smaller). For two involutions of the plane, sharing exactly one port makes the
joint vector orbit unbounded from every start off the shared port and trivial on it, while a loop of
order $m$ bounds the orbit size above by $2m$ (`orbit_closed`, an upper bound rather than always
equality; an exact count $2L+1$ requires a trivial stabiliser). Under the vector-preserving
transport choice ($\mu = 1$, `PortTransport`), a star of cells is flat and a triangle has holonomy
of order $4$ on vectors ($H^2 = -I$) and order $2$ on lines. These are T-L's Theorems 1, 2, 3 and 3′.
`Obelisk.Readings.Dynamics.Interface.compose_valid`, `Obelisk.Readings.Dynamics.Interface.network_valid`,
`Obelisk.Readings.Dynamics.Interface.instant_loop_unsound`, `Obelisk.Readings.Dynamics.Interface.extension_iff`,
`Obelisk.Readings.Dynamics.Interface.shortest_replay`, `Obelisk.Readings.Dynamics.Interface.quotient_valid`,
`Obelisk.Readings.Dynamics.InterfaceComposition.moore_network_quotient_sound`,
`Obelisk.Readings.Dynamics.InterfaceComposition.extension_valid_iff`,
`Obelisk.Readings.Dynamics.InterfaceComposition.heisenberg_mod3_holonomy_sharp`,
`Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound`,
`Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five`,
`ObeliskV6.Analysis.Memory.PortHolonomy.card_le_holonomy`, `ObeliskV6.Analysis.Memory.PortHolonomy.card_le_flat`,
`ObeliskV6.Analysis.Memory.PortHolonomy.heisenberg_sharp`,
`ObeliskV6.Bridges.SharedPortMemory.share_one_unbounded`, `ObeliskV6.Bridges.SharedPortMemory.on_port_still`,
`ObeliskV6.Bridges.SharedPortMemory.orbit_closed`, `ObeliskV6.Bridges.SharedPortMemory.star_memoryless`,
`ObeliskV6.Bridges.SharedPortMemory.triangle_four`, `ObeliskV6.Bridges.SharedPortMemory.triangle_lines`.
**CLASSICAL** (Myhill–Nerode; Moore; congruence of bisimulation, Park, Milner; compositional
minimisation, Graf–Steffen 1990; assume–guarantee with delays, Misra–Chandy 1981, Abadi–Lamport 1995;
dihedral groups and the $SL(2)$ trichotomy; Shemesh 1984). The per-port accounting is the framing the
modules add; as a theorem it is one line of group theory.

**C90. Triangle capacity and the saturation face.** Take two traceless gates $L_A$, $L_B$ at the pencil
saturation $\mathcal{I} = 1$, with Gram matrix $G \succeq (2/5)I$. If $q(L_A), q(L_B) \le 1$ and the
capacity $\Xi = A^*B^* \le 1$, the gates have a native three-state realisation: the intrinsic triangle
$w$, $-w/2 \pm (\sqrt3/2)v$, with the stochastic path $T(c_g)$, $c_g = \tfrac12 + k_g/\sqrt3$, acting
on its vertices as $L_g$. $\Xi$ does not depend on the normalisation or on the sign of $\sqrt h$. A
sheared pair keeps $G = \tfrac12 I$, $\mathcal{I} = 1$ and the spectra, yet has $A^* = (1 + 2\sqrt3)/4$
and $\Xi > 1$: the capacity carries what $G$, $\mathcal{I}$ and the spectra do not. On a common face
with opposite tangent signs, $\mathcal{I} = 1$ forces zero leakage on both gates.
`ObeliskV6.Forms.TriangleCapacity.vertex_action`, `ObeliskV6.Forms.TriangleCapacity.barycentric`,
`ObeliskV6.Forms.TriangleCapacity.scale_invariant`, `ObeliskV6.Forms.TriangleCapacity.sheared_same`,
`ObeliskV6.Forms.TriangleCapacity.sheared_capacity`, `ObeliskV6.Forms.TriangleCapacity.orientation_range`,
`ObeliskV6.Forms.SaturationFace.saturation`. **NEW**, partial/conditional: the Lean modules prove
the algebraic pieces (`vertex_action`, `barycentric`, `scale_invariant`, `sheared_same`,
`sheared_capacity`, `orientation_range`) and the conditional saturation step, not yet a complete
native-realisation sufficiency theorem (defining $A^*, B^*, \Xi$ and constructing nonnegative
stochastic gates and preparation containment). Necessity (every native triangle is a scaled copy of
the intrinsic one) rests on BM-016's common-face theorem, and its saturation step is proved only
given BM-008's common face and BM-011's opposite tangent signs; none of the three is formalised.
(Positive realisation in general: Benvenuti–Farina 2004, Monras–Winter 2016; nothing was found for
this triangle.)

**C91. Memory invariant as square class, holonomy trace, and channel Gram root.** For two traceless
involutions $A, B$ with $g \ne 1$, the port-loop product $AB$ has $\mathcal{I}(A, B) = 2 + \mathrm{tr}(AB)$,
$(A + B)^2 = \mathcal{I}(A, B) I$, $[A, B]^2 = \mathcal{I}(\mathcal{I} - 4) I$, and over $\mathbb{Q}$
$A + B$ has a port iff $\mathcal{I}(A, B)$ is a square ($\mathcal{I} = 1$ at the $S_3$ optimum has a
port; $\mathcal{I} = 2$ at the $Q_8$ lift pair $t_X, t_Z$ escapes the diagonal, and every $0 < \mathcal{I} < 4$
keeps no rational line). Under the channel anticommutator $AB + BA = 2(2/d^2 - 1)I$,
$\mathcal{I} = 4/d^2$ and the two- and three-cell Gram determinants vanish iff the loop trace is $2$
or $0$ ($d^2 = 1, 2$, matching collision probability $C = 1$ and the one-bit point $C = 1/2$).
`ObeliskV6.Bridges.MemoryHolonomy.memory_is_holonomy`,
`ObeliskV6.Bridges.ConeQuaternionMemory.q8_holonomy`,
`ObeliskV6.Bridges.MemorySquareClass.sum_sq_is_inv`,
`ObeliskV6.Bridges.MemorySquareClass.sum_port_iff_inv_square`,
`ObeliskV6.Bridges.MemorySquareClass.q8_mirror_escapes`,
`ObeliskV6.Bridges.MemorySquareClass.elliptic_loop_keeps_no_line`,
`ObeliskV6.Bridges.ChannelMemory.channel_memory`,
`ObeliskV6.Bridges.GramHolonomy.channel_holonomy_trace`,
`ObeliskV6.Bridges.GramHolonomy.gram_zeros_iff_null_squares`,
`ObeliskV6.Bridges.CharacterWordMap.char_decides_ports`,
`ObeliskV6.Bridges.InformationJoins.memory_quarter_collision`. **JOIN**.

**C92. Toric spin, Hadamard minimal models, and magic-square boundaries.** On two cells, the magic
square's quadratic spin form is the orthogonal sum of two toric-code forms $q_A$, with exactly two
bosonic automorphism graphs (identity and swap) and four fermionic Lagrangian graphs. Mapping
$e, m, f \mapsto t_X, t_Z, t_{XZ}$ sends topological spin $q_A \in \{0, 1\}$ to square class
$1 - 2q_A \in \{+1, -1\}$, links $\mathcal{I}(t_X, t_Z) = 1 - \mathrm{braid}(e, m) = 2$ to the
orthogonality of distinct anyon columns in every four-state full-contrast model, embeds the $e$ and
$m$ trivial-response supports as product Lagrangians of the magic square, and equates self-dual
transport monodromy $H^2$ to toric braiding $\mathrm{braid}(a, b) I$.
`ObeliskV6.Bridges.ToricSquare.spin_is_sum`, `ObeliskV6.Bridges.ToricSquare.bosonic_vacua`,
`ObeliskV6.Bridges.ToricGenerators.toric_form_from_sq`, `ObeliskV6.Bridges.ToricGenerators.two_cell_generators`,
`ObeliskV6.Analysis.Memory.ToricAnyonMemory.em_braid_and_memory`,
`ObeliskV6.Analysis.Memory.ToricAnyonMemory.holds_columns_match_memory`,
`ObeliskV6.Analysis.Memory.ToricSquareHadamard.hadamard_supports_in_magic_square`,
`ObeliskV6.Analysis.Memory.ToricSquareHadamard.crossing_hopf_matches_toric_spin`,
`ObeliskV6.Analysis.Memory.ToricSquareHadamard.holonomy_monodromy_is_toric_braid`. **JOIN**.

**C93. Exact classical state thresholds across residue classes and $k(9) = 11$.** Whenever Hadamard
matrices of the corresponding orders exist, the least classical state count $k(n)$ holding $n \ge 1$
anticommuting dualities at full contrast is $n + 1$ when an order-$(n + 1)$ Hadamard matrix exists
($n = 1$ or $n \equiv 3 \pmod 4$) and $n + 2$ for $n \equiv 0, 1, 2 \pmod 4$ (given Hadamard order
$4t$ for $n = 4t, 4t + 1$ and $4t + 4$ for $n = 4t + 2$). At $n = 9$, no Hadamard matrix of order
$10$ exists, $10$ classical states cannot hold $9$ dualities, and an explicit rational $11$-state
model holds all $9$, pinning $k(9) = 11$.
`ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.zero_mod_four`,
`ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.one_mod_four`,
`ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_hadamard`,
`ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_zero_mod_four`,
`ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_one_mod_four`,
`ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_two_mod_four`,
`ObeliskV6.Analysis.Memory.HadamardStatesNine.no_hadamard_ten`,
`ObeliskV6.Analysis.Memory.HadamardStatesNine.ten_states_fail`,
`ObeliskV6.Analysis.Memory.HadamardStatesNine.holdsFull_nine_eleven`,
`ObeliskV6.Analysis.Memory.HadamardStatesNine.eleven_least`. **NEW** (Hadamard parity obstructions
are classical; the exact residue-class formula for full-contrast duality memory and the rational
$11$-state realisation proving $k(9) = 11$ were not found in the literature).

**C101. Complex tunnelling holonomy, $3+1$ Hermitian $\mathbb{H}^3$ isometry, and $U(4)$ Halmos dilation.**
Self-dual complex transport keeps $Z_c$ lossless (`TunnellingComplex`), the pull-barrier $D_{\max}$
matches the Hilbert rapidity formula (`TunnellingHilbert`), and $3+1$ Hermitian forms realize
$\mathbb{H}^3$ isometries, loxodromic screw motions, and a $2$-channel $U(4)$ Halmos dilation with
flux balance (`HermitianHilbert`).
`ObeliskV6.Analysis.TunnellingComplex.selfDual_keeps_Zc_lossless`,
`ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_hilbert`,
`ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_unitary`,
`ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_flux_balance`.
**JOIN**.

**C102. Memory ladder bisector/extremal bounds and Krylov PBH through $n = 6$.** On the memory
ladder, bisector placement, shift equivalence, and extremal stochasticity are formalized
(`MemoryBisector`, `MemoryShift`, `MemoryExtremal`), and on `Cone3D(n)` both $n = 5$ and $n = 6$
satisfy disjoint sheet spectra and zero blind space over time (`KrylovPBHFive`, `KrylovPBHSix`).
`ObeliskV6.Analysis.Information.MemoryBisector.bisector_index`,
`ObeliskV6.Analysis.Information.MemoryShift.thresholds_eq_iff`,
`ObeliskV6.Analysis.Information.MemoryExtremal.carries_iff`,
`ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_five`,
`ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_six`.
**NEW**.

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
$\max(1 - h, r)$, **among exterior sites** the replicator rests exactly on the boundary (the payoff
difference also vanishes throughout the interior).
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
of the identity below one half (the population's own collision passes $\tfrac12$) within $n + 1$ steps
once $(n + 1)(b - a) \ge a z_0$.
`ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique`, `ObeliskV6.Bridges.Games.ResponseGame.crossing_time`.
**JOIN** (a reading of C38).

**C59. CHSH.** $C^2 = 4 - [A_0, A_1] \otimes [B_0, B_1]$. Tsirelson's bound holds in the real slice
(`ObeliskV6.Bridges.Games.CHSH.chsh_square`, `tsirelson_bell`), and over $\mathbb{R}$ on a
faithful state (`ObeliskV6.Analysis.Games.Rigidity.square_rigid`, `chsh_rigid` for the fixed
maximally entangled state) — or over $\mathbb{Q}$ with Bob's vectors of square $2$ at expression
$\pm 8$ (`ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight`) — the optimum forces each party's
settings to anticommute, so they are the two dualities of a cell. (Note: the rational unit-vector
statement `ObeliskV6.Bridges.Games.CHSH.optimum_anticommute` has a vacuous hypothesis $S^2 = 8$
over $\mathbb{Q}$, proved empty in `CHSHDefect.optimum_hyp_empty`.) **CLASSICAL** (Tsirelson;
Landau; Summers–Werner).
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
At saturation the tested pairs of the square sit at $\pm\cos(\pi/4)$, and going round the saturated
triangle or square returns $-1$: saturation is a discrete rotation by $\pi/3$ or $\pi/4$. The two
dualities' ports make the flat square of cells (C67). Three rank-one qubit directions with pairwise
overlaps $\tfrac12$ have Bargmann product of phase exactly $\pm\pi/4$ (vectors in $\mathbb{Q}(i)^2$).
One threshold certifies both opposite pairs: with $D = 2\sqrt2 - S$ the square's score deficit on a
real state $\rho = B^\top B$ and $|r| \le 1$, $r_{02}^2 \le 2\sqrt2\,D$ and $r_{13}^2 \le 2\sqrt2\,D$, so
each unread opposite readout is within $2\sqrt2\,D$ of one bit of von Neumann entropy. This is $n = 4$
only; general even $n$ is open. These keep C59's **CLASSICAL** (the Bargmann invariant of mutually
unbiased qubit states; SOS robustness for CHSH: McKague–Yang–Scarani 2012, Bamps–Pironio 2015;
$h(p) \ge 4p(1-p)$: Topsøe 2001).
`ObeliskV6.Bridges.SignedCycleHolonomy.square_tested`, `ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_square`,
`ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_triangle`,
`ObeliskV6.Bridges.SignedCycleHolonomy.dualities_flat_square`, `ObeliskV6.Bridges.SignedCycleHolonomy.fair_triangle`,
`ObeliskV6.Analysis.Information.CycleBit.pair_certified`, `ObeliskV6.Analysis.Information.CycleBit.bit_certified`.

**C73. Sparse data and the untested pair.** Certify two port relations, $c_{12} = a$ and
$c_{23} = b$. The unit-diagonal Gram matrix has $\det G = (1-a^2)(1-b^2) - (c - ab)^2$, so the
untested $c_{13}$ ranges over an interval about $ab$. It is fixed exactly when a certified pair is
at the edge, $(1-a^2)(1-b^2) = 0$. Specifically, in any ring with no nonzero square-zero element:
if $a^2 = 1$ (and $a$ is central), then $U_1 = aU_2$ and $U_1U_3 + U_3U_1 = 2ab$ (`forced_scalar`);
symmetrically, if $b^2 = 1$ (and $b$ is central), then $U_3 = bU_2$ and $U_1U_3 + U_3U_1 = 2ab$
(e.g. $U_1 = X, U_2 = Z, U_3 = Z$ has $a = 0, b = 1$, which sits in the $b^2 = 1$ branch, not
$U_1 = aU_2$). Fair relations alone fix nothing:
$Z \otimes I$, $X \otimes I$, $Z \otimes Z$ have $c_{12} = c_{23} = 0$, yet
$U_1U_3 + U_3U_1 = 2\, I \otimes Z$ is not a scalar.
`ObeliskV6.Forms.GramCompletion.det_completion`, `ObeliskV6.Forms.GramCompletion.unique_iff`,
`ObeliskV6.Forms.GramCompletion.forced_scalar`, `ObeliskV6.Forms.GramCompletion.fair_not_enough`.
**CLASSICAL** (positive semidefinite completion; Grone–Johnson–Sá–Wolkowicz 1984).

**C60. Mermin.** The real words $XXX$, $XZZ$, $ZXZ$, $ZZX$ win Mermin's game with certainty, while
the classical value is $3/4$. They span a real Lagrangian of three cells.
`ObeliskV6.Bridges.Games.GHZ.no_classical`, `ObeliskV6.Bridges.Games.GHZ.quantum_certain`,
`ObeliskV6.Bridges.Games.GHZ.ghz_isotropic`. **CLASSICAL** (Mermin 1990).
Of the 30 bosonic Lagrangians of three cells, the stabiliser-testing game has a perfect classical
strategy exactly on the 20 that are not entangled across all three cells (they condense a
single-cell boson); on the other 10, Mermin's among them, the classical value is $6/7$. Lean checks
that the 30 are bosonic Lagrangians and distinct, not that the list is complete; completeness is the
classical count $2 \cdot 3 \cdot 5 = 30$ of generators of the quadric $Q^+(5,2)$. This addition is a
**JOIN** (the game is DiVincenzo–Peres stabiliser testing, recast by Zhao et al. 2025; the 20/10 split
by gapped boundary and the value $6/7$ are the addition).
`ObeliskV6.Bridges.Games.ThreeCellBoundaries.valid`, `ObeliskV6.Bridges.Games.ThreeCellBoundaries.defect_iff_entangled`,
`ObeliskV6.Bridges.Games.ThreeCellBoundaries.counts`, `ObeliskV6.Bridges.Games.ThreeCellBoundaries.mermin_boundary`.

**C61. The magic square and its corner.** The Mermin–Peres square lives in the real slice with
$J \otimes J$ at its corner. Given the fixed words $XZ$ and $ZX$ in the third row, only
$J \otimes J$ among the finite two-cell word alphabet closes it (`corner_forced`, not a claim over
arbitrary real strategies), and $J \otimes J$ is no multiple of a product of real
symmetric one-cell readings (`corner_not_local`). So in this square each party reads, on its own two
rebits, the one two-rebit observable that real local tomography of those two rebits misses.
`ObeliskV6.Bridges.Games.MagicSquare.corner_forced`, `ObeliskV6.Bridges.Games.MagicSquare.corner_not_local`.
**JOIN** (the link to local tomography, prior-art no. 2; the square itself is classical).
The square's six lines are exactly the six bosonic Lagrangian subgroups (gapped boundaries) of two
cells, of the 15; six is exhaustive in Lean. Every boson lies on exactly two of them, no fermion on
any, and the six boundary signs multiply to $-1$, the classical defect. This keeps C61's **JOIN**
(the six lines are the six generators of the hyperbolic quadric $Q^+(3,2)$: Saniga–Lévay, Holweck;
that $D(\mathbb{Z}_2 \times \mathbb{Z}_2)$ has six bosonic gapped boundaries is classical; the reading
of the classical defect as the product of the boundary signs is the join).
`ObeliskV6.Bridges.Games.LagrangianSquare.bosonic_are_lines`, `ObeliskV6.Bridges.Games.LagrangianSquare.bosons_twice`,
`ObeliskV6.Bridges.Games.LagrangianSquare.sign_product`.

**C67. Transport between cells and its holonomy.** Two cells $\{x,s\}$, $\{y,s\}$ sharing the port
$s$ are joined by the unique map that keeps the vector $s$, sends $x$ to a multiple of $y$ and keeps
the bracket (the vector-preserving choice $\mu = 1$; arbitrary independent link scales $\mu_i$ are
not a gauge and can break star and even-cycle flatness, whereas odd-cycle $H^2 = -1$ survives any
nonzero link scales, `Bridges.TransportScale`). With $\mu = 1$, a star of three cells is flat.
Around any triangle of cells the holonomy has $H^2 = -1$ and $H \ne \pm 1$, whatever the ports: a
quarter turn. Around a square, $\mathrm{tr}\,H = -(x + 1/x)$ with $x$ the cross-ratio
$[a,b][c,d]/([a,d][b,c])$ (degenerate discriminant at $x = \pm 1$, with $x = -1$ excluded when the
four real ports are distinct), and $H = -1$ exactly at the harmonic quadruple
(`ObeliskV6.Bridges.PortTransport.square_flat_iff`). For three cells the flat case is the star,
where the games triple number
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
Around any cycle of cells the holonomy is decided by parity, provided consecutive brackets are
nonzero. An odd cycle swaps the first cell's two ports with scalars of product $-1$: a quarter turn,
whatever the ports. An even cycle scales them by $c$ and $1/c$, with $c$ the alternating product of
consecutive bracket ratios, so it is flat exactly when $c = \pm1$ (a consequence, frieze closure). The
triangle and the square are the three- and four-corner cases. On a triangle the transport is a square
root of minus the product of two agents' reflections, $T^2 = -R_{bc}R_{ab}$, and
$2H = 2R_{ab} + R_{bc} + R_{ca}$, with $\omega \cdot [a, Ha] = -8([a,b][c,a])^2$: the game's triple
number and the quarter turn have one source and turn the same way. These keep C67's **JOIN**
(monodromy of twisted polygons in $\mathbb{P}^1$ and frieze closure: Conway–Coxeter 1973;
Morier-Genoud–Ovsienko–Tabachnikov 2012; Arnold–Fuchs–Izmestiev–Tabachnikov 2020; the alternating
product is the Goncharov–Kenyon face weight).
`ObeliskV6.Bridges.CycleHolonomy.odd_cycle`, `ObeliskV6.Bridges.CycleHolonomy.even_cycle`,
`ObeliskV6.Bridges.CycleHolonomy.triangle_is_cycle`, `ObeliskV6.Bridges.CycleHolonomy.square_is_cycle`,
`ObeliskV6.Bridges.TriangleSense.transport_sq`, `ObeliskV6.Bridges.TriangleSense.triangle_span`,
`ObeliskV6.Bridges.TriangleSense.triangle_sense`.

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
Liu–Xu–Chen 2010 extends the definition to $N$ variables; checked directly in the primary sources
Liu–Xu–Chen 2010, arXiv:1010.3613 §III, and Xu–Liu–Chen 2013, arXiv:1301.2237 §IV, whose discrete
$N$-variable examples are pairwise shared independent components and the star-BSC circularly symmetric
binary source $X_i = W \oplus Z_i$ with correlated pairs and $C \to 1$ bit, plus equicorrelated
Gaussians — neither treats the $(n-1)$-wise uniform noisy $n$-parity law).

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
| CLASSICAL | 45 | C1–C13, C15, C18, C20, C21, C23, C24, C25, C32, C34, C36, C39, C40, C41, C42, C43, C45, C46, C51, C56, C57, C59, C60, C62, C69, C70, C71, C73, C79, C82, C85, C87, C89 |
| NEW | 14 | C22, C47, C49, C52, C53, C63, C65, C66, C68, C77, C84, C90, C93, C95 |
| JOIN | 31 | C14, C16, C19, C27, C28, C30, C31, C35, C38, C44, C48, C50, C54, C55, C58, C61, C64, C67, C72, C74, C75, C76, C78, C80, C81, C83, C86, C91, C92, C94, C96 |
| CITED | 6 | C17, C26, C29, C33, C37, C88 |

96 corollaries in all. C62–C96 were added after the first version and sit in their sections, not in
number order. C66 is NEW only given its two remaining certificates. C90 is NEW only in its sufficient direction; its necessity rests on certificates not formalised. The main theorem itself is a JOIN.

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
nondegeneracy, and the signed Pauli stabilizer reduction (`ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits`).
Remaining target: bridge `lagrangian_cut_entropy_bits` to the von Neumann entropy $S(\operatorname{tr}_B\rho) = (|A| - \dim L_A)\log 2$ for normalized PSD $\rho$ with actual partial trace.
- *Word facts.* For every $n$, nontrivial words are traceless, and the partial trace of a word is
  $2^{|B|}$ times its restriction if it lives on $A$, else $0$ (proved in `PauliAreaLawN`; legacy `StabiliserReduction` checked at 2 and 3 cells).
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
- (iii) Stationarity. The Lagrangian vacuum is stationary **on its support** across every cut
  (under support-preserving perturbations; moving weight off a pure product cut such as $|00\rangle$
  gives $dS/d\varepsilon \to +\infty$), with entropy half the crossing words
  (`ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary`). For a reduced law
  that is normalised Gibbs at $2\pi$ against the boost generator (Bisognano–Wichmann, cited), the
  generalised entropy $\eta N + S$ is stationary exactly when $\tfrac12 \log 2\, \delta N =
  -2\pi\, \delta\langle H\rangle$; with $A = uN/2$ this is Jacobson's
  $\eta_A\, \delta A = -2\pi\, \delta\langle H\rangle$ term for term (`equilibrium_iff`,
  `equilibrium_bits`, `equilibrium_area`). At $\beta = 0$ the cut is rigid (`flat_rigid`). Here
  $N : \mathbb{R} \to \mathbb{R}$ is a declared real-valued differentiable crossing measure
  (an actual integer-valued finite crossing count $N(\varepsilon) \in \mathbb{Z}$ differentiable at
  $0$ is locally constant with $\delta N = 0$; bridging the discrete count of `AreaLawN` to a
  smooth/averaged $N$ is open), and the stationarity hypothesis and the $2\pi$ state are cited
  (`EquilibriumCited`); the step is the finite first law of a Gibbs state, rearranged. **CITED**
  (Jacobson 2016). Still open: the step from the balance on every cut to
  $G_{ab} = 8\pi G\, T_{ab}$ (Jacobson's, cited), the discrete-to-smooth crossing-count join, and
  the source of the $2\pi$ state in the cells ((a)–(b) above).
  Beyond the linear step: given the declared area law $A \propto f^{-2}$ for the conformally flat
  metric $\eta/f^2$ and Jacobson's pointwise Clausius relation (cited), equilibrium on a stationary cut
  gives $f'' = 4\pi G\,T_{kk} f$, the null–null equation for $\eta/f^2$, with nothing linearised. The
  Ricci formula $R_{kk} = 2(k\cdot\partial)^2 f/f$ is used, not proved. The generalised entropy is
  exact at second order, $S_{\rm gen}(\sigma) - S_{\rm gen}(p) = \eta\,\Delta N + \Delta\langle K\rangle
  - D(\sigma\|p)$ (`ObeliskV6.Analysis.NonlinearEquilibrium.area_second_variation`,
  `ObeliskV6.Analysis.NonlinearEquilibrium.nonlinear_null_equation`,
  `ObeliskV6.Analysis.NonlinearEquilibrium.einstein_null`,
  `ObeliskV6.Analysis.NonlinearEquilibrium.sgen_second_order`,
  `ObeliskV6.Analysis.NonlinearEquilibrium.sgen_max_iff`). **CITED** (Jacobson 1995, 2016).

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
class of C63 are anomalies that only a non-commuting configuration detects. Under Faddeev and Witt the field
$\mathbb{F}_{11}(t)$ has a $Q_8$-extension containing $\mathbb{F}_{11}(\sqrt2, \sqrt t)$
(`ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8`, **CITED**, C76).

### T5. System O in Lean (affine reconstruction on main; operator equivalence & multiplicity open)

**On main:** the affine operational reconstruction is proved in
`ObeliskV6.Analysis.Substrate.OperationalAffineModel.exists_quadraticLaw_geometry` (from an
`AffineReciprocalModel`, recovering the common neutral state, formally real `QuadraticLaw`, state
ball, and pure boundary), witnessed by both the 1D segment and the 2D rebit disk with nontrivial
abelian $\mathrm{Aut}_1$ (`ObeliskV6.Analysis.Substrate.OperationalWitness`).

**Remaining operator-level statement.** For self-adjoint $U, V$ with $U^2 = V^2 = I$, prove the
general finite-dimensional normal form $\forall U, V,\ UV = -VU \implies (U, V) \simeq (Z \otimes I_m, X \otimes I_m)$
and characterize the full commutant of an arbitrary such pair (`SystemOMultiplicity` currently establishes
equal eigenspace traces, higher-dimensional counterexamples, scalar commutant on block-Pauli pairs, and
$2$-dimensional orthogonal conjugacy; the general decomposition remains open). Also complete the equivalence:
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

**Statement (target; topology not yet defined on `Primitives.Pt`).** Once the meridian parameter
$\theta$ is given the circle topology $S^1$ and the axis / point $A$ quotient is imposed (raw
`Pt r θ h` in `Primitives.lean` carries no topology on $\theta$ and no quotient collapsing the
axis and point $A$), the interior of the closed region $C$ is contractible, and the exterior field inside
the cylinder deformation-retracts onto a Möbius band whose edge is $\Gamma_0$ (unordered pairs of
directions, C8 and `ObeliskV6.Forms.PortCrossRatio.share_iff_member`). So no homeomorphism
exchanges the two fields. With the swap's relation (C53), this is the topological form of
"invertible above, a relation below".

### T7. The chart is forced: done (C86)

**Statement, as first posed.** Take any map from points of the invariants to remainders that does three things:
- it sends the six predicates of the locked file to the six signature conditions;
- it commutes with rescaling toward A;
- it intertwines the swap of the two fields.

Then it is the stated reading $(x, z)$ up to $O(2)$ and a positive scale. This removes P4's chart
from the list of choices and leaves only the comparison with $\omega$. The 3+1 analogue is C16.

Done in corrected form as C86 (`ObeliskV6.Bridges.ChartForced.chart_forced`): a reading that is
compatible with mixtures, respects the predicates, commutes with the swap and reads the axis as
$\omega$ is the stated chart up to a positive scale. Without $\omega$ the boosts qualify, and without
mixtures the curved reading $(d^2, r^2)/(r + d)$ does, so the three conditions above do not force it
alone. The $O(2)$ freedom of direction on each meridian is not part of C86.

### T8. The causal-fermion join (two-duality algebraic identity on main; full join open)

**On main:** `ObeliskV6.Analysis.Information.CausalAction` (`hyperbolic_action`, `elliptic_action`)
proves the spectral-variance identity $L(A, B) = \tfrac12\max(0, q([A, B]))$ on the eigenvalue
moduli of $AB$ for real $2\times 2$ traceless involutions $A, B$ (up to Finster's conventional
$1/(4n)$ normalisation factor).

**Remaining statement.** Connect this directly to the linked/shared port trichotomy of C7 with
$A = JX, B = JY$, explicitly recording the terminology clash: the Obelisk boundary here is not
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
smaller (6 against 5 for the approval workflow). Status: Theorems 1, 2, 3 and 3′ are in Lean (C82).
For a deterministic contract with $n$ classes, a classical stochastic memory needs $n$ states and a
quantum memory dimension $n$, since certain separation forces disjoint or orthogonal supports; only a
signed linear memory can go lower, and the approval workflow, with index 6 and Hankel rank 5, is one
example.
`ObeliskV6.Analysis.Memory.MemoryKinds.classical_ge`, `ObeliskV6.Analysis.Memory.MemoryKinds.quantum_ge`,
`ObeliskV6.Analysis.Memory.MemoryKinds.approval_index`,
`ObeliskV6.Analysis.Memory.MemoryKinds.hankel_rank_five`,
`Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound`,
`Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five`. **CLASSICAL** (Holevo 1973; Schützenberger
1961; Carlyle–Paz 1971; Fliess 1974).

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
