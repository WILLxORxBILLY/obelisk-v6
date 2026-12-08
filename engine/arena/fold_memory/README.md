# Smooth fold memory under the sealed heat law

**In the smooth limit, under the sealed heat law, the patterns that fold onto mirror partners with zero initial hidden motion are exactly those that depend only on distance from the apex A and are constant over the distances reached by the outer wall.** In the unit geometry this means constant for squared apex distances from 1 through 2. Every other admissible smooth symmetric pattern leaks on the two cone conventions and the matched cylinder. For the two fixed test patterns, the hidden-to-visible energy ratio converges to 27/1445 for the sum drive and 133/7481 for the product drive on all three hosts. Both ratios are zero on the flat slice. This memory comes from the mirror through A together with revolution about the axis. The cone and cylinder share it. [Domain, proof and mesh data](continuum.md)

**Proved on paper at later times.** A nonconstant smooth A-centred drive can have zero initial hidden motion, yet its partners differ at every positive time on the sealed cone and matched cylinder. For a smooth annular bump all initial hidden time derivatives vanish: there is no finite first nonzero Taylor order. A finite-noise local detection time is a separate measurement. [Boundary argument and explicit bump](positive-time.md)

## What the finite grid retains

The observed “only constants are safe” result and the 527-against-496 rank gap are properties of the grid. At 4, 8, 16 and 32 bins every nonconstant pattern on either cone creates an immediate partner difference. At 32 bins the cone ranks are 527 and the cylinder rank is 496. **Proved in Lean for rational pair patterns at every finite size.** On the equal-half cone only constants are safe for every n≥2. The integrated-area result is certified at the stated sizes. [Square-face proof](finite-kernel.md) Two flat sheets with different rates reproduce the tested cone ranks. [Forecast](forecast.md) · [Exact certificate](ranks.json) · [Replay](ranks.py)

**Exact at a stated size.** Entries are rational ranks of the map from an initial pair pattern to its hidden derivative. The columns are depths per side. The certificate also includes 2 and 3 bins, the nullities and both endpoint measurements.

| Host or count | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|
| Visible unordered pairs | 10 | 36 | 136 | 528 |
| Cone3D | 9 | 35 | 135 | 527 |
| Cone3DExactArea | 9 | 35 | 135 | 527 |
| FlatMeridian | 0 | 0 | 0 | 0 |
| MatchedCylinder | 6 | 28 | 120 | 496 |
| OrderedTable, OrderedTableHalfDiagonal, WeightedTable | 0 | 0 | 0 | 0 |
| MonotoneNull | 0 | 0 | 0 | 0 |
| Two flat sheets, rates 2 and 1 | 9 | 35 | 135 | 527 |

A table has one site in each fiber, so zero leakage is built in. The null has two sites and no heat flow. The cylinder has a single diagonal site per depth. Its exact rank is n(n−1)/2 for every n, by a separate algebraic argument. Its off-diagonal paired rates give the same AF=FAᵀ as the equal-half cone. Each diagonal cylinder site is a singleton and imposes no further equation. In the cyclic basis below all such symmetric arrays have the form Fᵢⱼ=ℓ(pᵢpⱼ) for a unique linear functional on a quotient of dimension n. Its kernel therefore has dimension n, leaving n(n−1)/2 independent hidden directions. The all-size argument was checked independently; the four columns above also have direct finite certificates.

**Evidence grades.** The rank, ratio, modular determinant and cofactor tables are exact at their stated sizes. The four Lean statements cover the projection and finite kernel reduction. The all-size rank bounds and corner formulas have separate algebraic derivations below and in the polynomial note. No float measurements enter these results. [Bounded replay and input hashes](receipt/manifest.json)

## From a local difference to a memory bound

For the sealed law on observables, Lf(s) is the sum over neighbors t of c(s,t)(f(t)−f(s))/v(s). P replaces both partners’ values with their common volume-weighted mean. For a lifted pair pattern f, the first hidden derivative is Bf=(I−P)Lf. It vanishes exactly when the heat rows at the two partners agree on f. To certify the rank, the replay subtracts those rows on each non-singleton fiber, using the actual links and rational volumes from the host. It eliminates modulo the prime 65537, which divides no denominator used. The resulting independent rows give a lower bound over the rationals. Constants lie in the kernel and each fiber contributes at most its size minus one to the rank. On every host the lower bound attains this upper bound, or all row differences vanish exactly. The certificate records the pivot product for replay. No numerical tolerance is used.

For visible initial conditions the first two derivatives of the compressed propagator are PLP and PL²P. Reversibility makes L self-adjoint in the volume norm, so PL²P−(PLP)²=B*B on the visible space. In a first-order time-independent linear realization with all visible coordinates exposed, and hidden coordinates initially zero (or initialized linearly from the visible state and shifted to zero), that difference factors through the hidden space as the product of the two off-diagonal blocks. Its rank is therefore a lower bound on extra state dimension. A fresh memoryless heat law on one number per pair suffices on flat. It misses the second derivative on either tested cone. The argument grants drives and reads at **all** pair addresses. It gives no experimental lower bound on detectable signals at a single port. Auxiliary variables or a history-dependent one-field law can store the missing information.

This counts the failure of `equal_density_is_preserved` in the transport certificates. The existing `ring_partner_weights_differ` theorem identifies unequal off-diagonal weights. The rank also depends on the conductances and the boundary rule. The folded table reproduces the instantaneous generator PLP under the enforced equal-density constraint. Free sealed evolution tests a different question. [Transport certificate](../certs/transport_n4.json) · [Weight theorem](../../Obelisk/Obstructions.lean)

## Single-cell drives under refinement

**Exact at the stated sizes, equal-half cone.** Each column uses a unit drive at one unordered bin pair. The entries are hidden-to-visible squared norm ratios.

| Pair (zero-based) | 8 bins | 16 bins | 32 bins |
|---|---:|---:|---:|
| Tip (0,0) | 13/135 | 13/135 | 13/135 |
| Next to tip (0,1) | 127/3825 | 127/3825 | 127/3825 |
| Tip to rim (0,N−1) | 691/49205 | 19161/2751839 | 54643/15726837 |
| Mid-surface (N/2,N/2) | 31363/9985437 | 19639/22595465 | 5910019/25712035965 |
| Rim (N−1,N−1) | 589/470119 | 2701/9819719 | 11533/178234375 |

The two near-apex readings stay fixed, the second at about 0.0332. With one setpoint at the tip and the other at the rim, the reading falls from 0.0140 through 0.0070 to 0.0035, approximately halving per doubling. The mid-surface and rim readings fall to about a quarter of their preceding values. These decimals are rounded from the fractions above. The aperture of a one-cell drive shrinks with the grid. This comparison establishes scaling for those drives on these three grids. Fixed macroscopic smooth drives have now been checked separately. Two nonradial drives retain positive leakage on both cone conventions, while a nonconstant radial control has zero continuum hidden energy. [Continuum kernel and mesh results](continuum.md)

An independent check verified the even/odd degree-cancellation bound, cylinder rank and both convexity examples, and that Claude independently passed all 37 standard checks and checked these three meshes. The local gate recomputes the fractions above from the host conductances and volumes. [Certificate](ranks.json)

## Equal-half finite-grid kernel

**Proved in Lean.** For a finite symmetric array F of pair values, zero residual in each two-site volume average is equivalent to equality of its heat rows. For the equal-half cone, those equalities reduce to AF=FAᵀ and one clamped second difference per diagonal address. Here (Ag)ᵢ=(gᵢ₊₁−gᵢ₋₁)/(2i+1), with missing neighbors replaced by the current value. Lean also proves that each safe array is reconstructed from its first row by pᵢ(A), including equality of the last two generated rows at the clamped end. It follows in Lean that the all-size kernel statement is equivalent to forcing only the first row to be constant under the two reduced equations. The gate checks the clamped row coefficients against every pair-address basis drive on the certified equal-half hosts. The additional equation is Fₖ₊₁,ₖ + Fₖ,ₖ₋₁ = 2Fₖₖ. The integrated-area diagonal has different coefficients. **Proved in Lean.** The [all-size theorem](../../Obelisk/Bridges/EqualHalfGrid.lean) forces the first row to be constant by a signed sum of squared mixed differences. The independent square-face proof also applies to real patterns. [Proof](finite-kernel.md) [Lean bridge](../../Obelisk/Bridges/FoldKernel.lean) · [Bessel reduction and its limits](polynomial.md)

## Which rival do the endpoint drives exclude?

Use the same two unit indicators of the tip pair 00 and rim pair kk, k=n−1. Read R=‖Bf‖²/‖PLf‖² with the same volume-weighted norm on both parts. For two copies of the same connected flat sheet and equal corresponding masses, PLf=(a+b)L₀f/2 on both sheets and Bf=±(a−b)L₀f/2. Thus every nonconstant drive has R=((a−b)/(a+b))², and different scalar rates produce the full nonconstant rank. Rates 2 and 1 give 1/9. This comparison grants observation of hidden contrast; it does not supply a single-cell instrument.

**Exact derivation for every integer n ≥ 2, independently reviewed in algebra; the Lean bridge covers the kernel reduction.** Multiply every volume and conductance by 2n. For masses u,v and two derivatives s,t, a fiber contributes (us+vt)²/(u+v) to visible energy and uv(s−t)²/(u+v) to hidden energy. Each corner indicator has support in its derivative only on the corner and the adjacent fiber. At the tip the outgoing conductances are 2 and 1. The adjacent fiber masses are 3 and 1. Its hidden energy is 1/12; the two visible energies sum to 9+9/4. The tip’s own hidden energy is 1 on the equal-half cone, zero on the integrated-area cone and zero on the cylinder. Their tip ratios are respectively 13/135, 1/135 and 1/135.

At the rim put t=2n−1. The conductances are t and t−1, the adjacent fiber masses t and t−2. For all three hosts the visible energy is (2t−1)²(1/t+1/(2t−2)), and the adjacent fiber contributes t/[2(t−1)(t−2)] to hidden energy. The corner adds 1/t on the equal-half cone. The integrated-area cone has corner masses (3t+1)/6 and (3t−1)/6, giving (t+1)²/[t(9t²−1)] in hidden energy. The cylinder’s corner is a singleton and adds zero.

The equal-half rim ratio simplifies to (1+2t/((3t−2)(t−2)))/(2t−1)². Both positive factors decrease for t≥3, since (3t−2)(t−2)/t=3t−8+4/t increases there. Its sharp maximum is **13/175**, at n=2, below the forecast bound 13/150 and below its tip reading. The other two rim ratios lie below the equal-half one. For n=2,3 even the cylinder rim (9/175 and 25/3159) exceeds its tip reading 1/135. From n=4 onward even the equal-half rim is at most 109/16055, below 1/135. Thus all three ratios vary with location at every size. The integrated-area rim exceeds the cylinder rim at each size, so the ordered pair of readings distinguishes these three declared hosts as well as the two-rate rival. Material allowed to copy the full operator remains indistinguishable.

The survey brief and pilot rank code are at commit `81877cb` in `reviews/research-frontiers/three-lanes.md` and `mirror_leakage.py` in the same directory. The polynomial derivation began in the chat “The memory cost of folding a cone” (`01a242c2-3b2c-7fd1-9d44-dda0e3a605f5`). The linked derivation and replay include the corrected weight example.

The volume normalization used by this sealed heat law supplies no rule for whole-band emission. Equal brightness per unit area and equal total energy per activated cell remain Will’s open alternatives.

## Reading through a finite aperture

At aperture B, a pooled transient distinguishes the unfitted unit-capacity, unit-rate flat sheets at t=1/16 under the frozen noise floor. The open cylinder stays within the change threshold and the cylinder with the same diagonal seal is the cone host itself (cone plus cell domain fill the unit cylinder, sealed on Γ), so its exact agreement is a consistency check, not a rival. The earlier late-read gap measures the equilibrium share. [Aperture, read times and results](aperture/README.md)

## A pulse through the two diagonal setpoints

One reciprocal channel at depths 3/8 and 1/2, contacting both traces, reaches exactly 19, 71 and 271 heat modes on both sealed cone conventions at 4, 8 and 16 bins. With m pair addresses, a model with one linear state per address cannot reproduce the complete scalar return. This obstruction holds in ideal arithmetic. On the equal-half cone, a fitted passive model with exactly m states matches every tick of length 1/32 to within 10⁻¹⁵ at N=4 and below 10⁻¹⁰⁰ at N=8 (high-precision float). On that 1/32 tick grid, at the ±0.001 floor, four states suffice at four bins and three suffice at eight and sixteen bins. These counts include equilibrium and apply to both cone conventions. A fitted ten-vertex heat graph still matches the eight scheduled pooled reads at four bins within 10⁻¹⁰. Switching the contacts independently rejects its disconnected wiring at the first tick. All linked native controls transmit between the contacts. Reconstructing the cone by cutting the matched cylinder is an identity check. [Port assumptions, exact state counts, finite observations and fitted graph](setpoint_order/README.md)

A connected ten-address table with calibrated pads and fitted internal masses and conductances reproduces even the independently switched reads at every time within the four-bin noise budget. Measuring total accessible heat capacity independently would expose it at equilibrium. With the scalar gain and equilibrium fixed, four pooled reads resolve at least three positive decay rates, and three suffice for every time. [All-time proofs and certificates](setpoint_order/identifiability.md)
