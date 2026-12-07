<!-- Copied into obelisk-v6 from obelisk-v5 `decisions.md` at cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5 (v5 main, PR #68), 7 December 2026. Relative links now point to that commit. Three quotations of the owner in decisions.md are replaced by short paraphrases; the words stay in obelisk-v5. Nothing else is changed. This page is a record, not an authoritative page of v6: see OPEN.md. -->

# Open choices

These are the choices the four primitives leave open. Each one changes what the program can observe. The list merges:
- the December 5 research team ([synthesis §8–9](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/research-team.md));
- the parallel thirteen-seat programme ([seats](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/seats/SYNTHESIS.md));
- the [carry-over audit of 4 December](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-04/carryover/CARRYOVER-MAP.md);
- the [December 5 deep review](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/deep-review.md), which added options to items 1, 4, 5 and 12, corrected items 6, 7 and 19, and added items 20–23.

Every entry gives the options and what each enables and costs. Nothing here is picked. Each choice is Will's. Item 15 is a proposed comparison rule, so it is a choice too. Some options would alter the declared body rather than choose within it (items 6 and 8); those also need a change to the primitives.

## The law

**1. How the two fields touch at Γ.**
- **Sealed (no exchange):**
  - The field near A has non-integer exponents that no change of coordinates removes. Interior m = 1 equals 2 only at 45°; exterior m = 1 is 0.72179 with a no-flow top (item 5).
  - In the smooth limit, for axisymmetric mirror-symmetric patterns with the diagonal seal and a no-flow outer wall, a nonconstant fold-safe class exists only at 45°. It is the functions of distance from A that are constant on the outer annulus. The mirror is the setpoint partner fixed by primitive 4 and the law is isotropic: it changes squared distance from A by (m² − 1)(x² − y²), with x the depth and y = r/m, so it preserves distance from A only at 45°, so the seal and the outer wall force constants ([proof](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/fold_memory/delta-contact.md#solving-the-zero-motion-condition)).
  - The sector-one polynomial xz constrains a candidate sealed law without choosing it. Under an isotropic law its wall flux vanishes exactly at 45°; with conductivity diag(k², k², 1) on the cone r = k·depth it vanishes at every slope k. On the lattice the cancellation is exact only on the equal-half interior away from the base. With integrated triangle volumes each diagonal row away from the base keeps −1/(12n) in arena stiffness units. [Sealed-apex certificates](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/Obelisk/Bridges/SealedApex.lean)
  - Cost: the mirror is not a symmetry of the sealed Neumann pair.
  - A simulated one-anchor point-pad instrument sees a mixed pairing contrast under weak passive links. Its dominant exterior contribution and limits on angle inference are recorded in the [sealed pairing experiment](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/apex_pairing/README.md). In the declared isotropic sealed family a registered follow-up interpolated the exterior at two held-out angles to within 0.070°; a coordinate-pullback material ties it ([held-out results](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/apex_pairing/heldout/README.md)).
- **Plain transmission with equal coefficients (welded):** every setpoint reading equals the welded cylinder's, where A is an ordinary point of one field. The δ family is mirror-compatible.
- **Transmission with a conductivity contrast** κ = κ_E/κ_I ≠ 1 (continuous value, κ_I ∂ₙu_I = κ_E ∂ₙu_E across Γ). Primitive 3 makes the two fields distinct; equal coefficients is a further choice.
  - The contrast is scale-free, so it survives apex rescaling: A carries a non-integer exponent that moves continuously with κ and the half-angle.
  - At 45° the first sector-one exponent is 0.892739 at κ = 2, 0.764148 at κ = 10 and 0.726275 at κ = 100, approaching the sealed exterior value 0.72179; at κ = 1/2 it is 1.132820.
  - It is not special at 45°: at κ = 2 it is 0.903585 at 40° and 0.884916 at 50°.
  - **Near the weld.** With a Neumann top, the three-sector invariant d₁d₃/d₂² tends to 5/6 near equal conductivity, at every half-angle. That lies between the limits for the two jump laws, 10/9 for the δ contact and 5/8 for series resistance, so three sector exponents distinguish all three laws without a prescribed half-angle or strength. [Forecast, derivation and replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/near_weld/README.md)
  - [Replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/sealed_apex/couplings.py)
- **A finite contact conductance:** the value jumps by a fixed resistance R times the normal flux.
  - Its strength in the angular problem is R/ρ, which grows without bound at A. So near A it has the sealed exponents at leading order, and the weld is only its R = 0 limit.
  - The scale-free series law below interpolates. At 45° its first sector-one exponent falls from 1 at c = 0 through 0.888281 at c = 1 and 0.725626 at c = 100 to 0.721826 at c = 10⁴. [Replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/sealed_apex/couplings.py)
  - Sealed against welded then becomes a crossover at distances ρ of order R from A, not a choice of law.
  - The December 5 team's coupling derivations already contained the leading-order statement (archive `20261205-claude-research-team/team/s5-coupling/DERIVATIONS.md`, §2.4).
- **A bounded zeroth-order strength in a continuous-trace flux law** (δ interface, bounded surface storage): at leading order under apex rescaling it has the welded tangent law, whose first sector-one exponent is 1 with a no-flow top. A continuous trace alone does not fix the readings, because the interface operator can change them.
- **A scale-free continuous-trace contact c/ρ:** it survives apex rescaling and moves the sector-one exponent continuously with c. At 45° the exponent is 1.1438 for c = −1. The exponent then depends on both the half-angle and c.
  - **Sign convention.** In the sign of [near_weld](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/near_weld/README.md) ([Y′] = cY), that value is c = +1, and c = −1 gives 0.771877.
  - **Sector 0 moves first.** Its leading effect is in sector 0, which a series resistance leaves at exactly 0. At 45° and near_weld's c = +1 the sector-0 exponent is 0.431080. Sector 0 can be read with uniform rings, so it may separate the δ contact from series resistance without the sector-selective access that sectors m ≥ 1 need.
  - **The other sign.** For near_weld's c below −0.337125 the sector-0 exponent turns complex (the angular eigenvalue passes −1/4), so the law is no longer bounded below at A.
  - [Replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/sealed_apex/couplings.py)
- **A scale-free series resistance:** the normal derivative is continuous and the value jump is cρ times that derivative. Near the weld with a Neumann top, the first exponents in sectors 1, 2 and 3 distinguish this law from the continuous-trace c/ρ law through distinct angle-independent limits of an exponent ratio. The finite-read bound assumes sector selection and calibrated excitation. [Derivation, forecast and replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/near_weld/README.md)
- **Mass exchange or amplitude exchange:** the parallel programme's version of the same choice. Its Robin parameters split into a mirror-even and a mirror-odd sector.

The choice also determines whether the half-angle at A is measurable at realistic precision. With c fixed, the angle is the only unknown in the scale-free contact family. With c unknown, separating 5° in the simulated two-sector test needed about 0.003 per exponent in the continuum ([synthesis](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/research-team.md), §8 item 1). That is a modelled requirement, not a guarantee for physical pads: the test used sector-selective ring readings.

**2. The clock.**
- **Heat or static:** A contributes nothing a single cell can isolate. A finite apex parameter is not a Markov heat law on the declared volume.
- **Wave:**
  - For one-bounce echo paths that graze A, the amplitude goes as k^{−1/4} at both half-angles tested: window exponents −0.358 at 45°, −0.359 and −0.357 at 50°. The 60° grazing test was inconclusive, and both lit non-grazing controls failed their bands.
  - At 45° every cell whose pads share a generator grazes A through one bounce. That is readable only as a law across cells.
- **First-order unitary:** among the unshifted clocks on the shelved apex operator, the one it does not exclude. Its negative mode for finite α rules out the unshifted heat and displacement-wave clocks, while the same operator generates norm-preserving unitary evolution. This obstruction concerns those specified clocks and Markov heat on the original volume. A contact at A does not require first-order unitary evolution (item 4). This clock with a finite α is v3's adopted engine (R-038, a ruling in v3 only; see item 4; [apex realization](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/apex-reference-extension.md)).

**3. Whether the field law is isotropic.**
- **Isotropic:** the four-bin energy experiment already distinguishes cone angles, given its declared preparation, realized accurately. Its gradient-energy ratio depends on the slope k and the azimuthal hat half-width w only through w²(1 + k²), so a 45° cone with a different hat width matches the 30° and 60° energies; at 45° a 1% error in the realized width moves the inferred half-angle by 0.57°. Its directional-material rival is then another geometry.
- **Directional materials allowed:** a material can carry the cone in other coordinates, and no finite reading at fixed pads certifies the half-angle.

**4. Whether the fields may be joined at A alone.**
- **No:** the sealed operator decouples them at A, with total reflection.
- **No, with a finite apex parameter α on the interior side:** v3's adopted realization of A (R-038, [apex realization](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/apex-reference-extension.md)). R-038 is a v3 ruling only, and v3's own canon calls the realization it adopts "not a stipulation". It records a pasted block the owner authorized; the same day the owner asked what the value α = −2 means (ballot in draft PR #48; the words are in obelisk-v5). It has no standing in v5. It is decoupled, like the sealed operator, but A carries a length. The contraction about A sends α to α/c, with fixed points only at α = 0 and α = ∞ ([v3 scale covariance](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/scale-covariance-of-the-apex-response.md)). Every interior point admits such a parameter, so it is not a cone effect ([What did not survive](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/OPEN.md#what-the-december-5-research-team-established)). What the cone adds is that A is the fixed point of its contraction. This is the option the [carry-over audit](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-04/carryover/CARRYOVER-MAP.md) listed as decision 5 (A as the apex parameter); it pairs with the first-order unitary clock of item 2.
- **Yes:** a chosen self-adjoint contact from a U(2) family.
  - The scale-free contacts are the two decoupled ones and a circle whose s-wave reflection amplitude is cos 2t ([seat 5 §3.2](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/seats/seat-05-report.md)). Only the selected isotropic and conductive pair, and their sign-reversed partners, reflect with amplitude ±0.414214 = ±tan(π/8) and transmit a flux fraction 0.828427 = 2√2 − 2. Arithmetic checked in [FortyFive](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/Obelisk/Bridges/FortyFive.lean). The isotropic contact's reflection is 1 − 2cos α at half-angle α, which vanishes at 60°, so ±tan(π/8) is the 45° value of a smooth family, not a 45° signature.
  - Such contacts exist under wave or Hamiltonian laws. They do not exist under Markov heat on the original volume.
  - Cost: any transmitting contact puts a 1/ρ term at A, so the field law gains a point source there.
  - Freedom exists only in the constant modes, so the exponents in item 1 need no such choice.

**5. The boundary condition on the top face h = 1.**
- **No flow (Neumann):** the exterior m = 1 exponent is 0.72179.
- **Fixed value (Dirichlet):** that exponent becomes 2, and A carries no extension datum on the exterior side.
  - Cost: at 45° the welded field with this top also has first sector-one exponent 2, as does the sealed interior. So with a fixed-value top, sector one no longer separates sealed from welded at 45°; sectors 0 and 2 still do.
  - Away from 45° the sealed exterior value moves: 1.760, 1.877, 2.181 and 2.808 at 30°, 40°, 50° and 60°. [Replay](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/sealed_apex/couplings.py)

## The objects

**6. The body: three-dimensional as declared, or Hermitian with free trace.**
- **As declared,** the volume already reads two ways:
  - as the real-matrix (rebit, β = 1) law in the solid cone's chart;
  - as the qubit (β = 2) law in the cells' chart (distance from A as |L|, depth as L_z).
- **Hermitian with free trace (ring weight r²):** a four-dimensional body. This alters the declared body.
  - It makes the amplitude fold Markov in the bulk. This is the Rogers–Pitman sense, in which each sheet's amplitude is compared after removing the weight w^{p/2} (seats 6 and 12).
  - It does not remove the memory that the fold-memory results measure. Those results (the 527 ranks, 27/1445 and the A-centred class) use the volume-weighted fold P. Under P, weight r² gives the hidden generator 2(F_y/y − F_x/x), twice the weight-r generator in sector 0. The kernel is the same, so the same patterns leak, though by different amounts.
  - Cost: it changes primitive 2's volume.
  - The fold residual (x² − y²)/(4x²y²) comes from the ring weight sitting on different coordinates in the two sheets, not from the two charts. For a weight y^p the amplitude-split potential is p(p − 2)/(4y²), which vanishes only for p = 0 and p = 2.

**7. Whether fields on Γ carry a direction around the axis, and whether it is headed or unoriented.**
- **Yes:**
  - Transport once round the axis turns the direction by the deficit (2 − √2)π ≈ 1.8403 rad at every depth. A cylinder or flat sheet gives no turn.
  - The half-integer sector m = ½ becomes natural only for an unoriented direction, which flips sign once round the axis. That sign flip does not depend on the slope, and the flat slice has it too. The deficit alone shifts the angular index by 1 − 1/√2, which is irrational, so it never produces m = ½.
  - In the amplitude (Rogers–Pitman) fold the bulk row sums of the fold residual cancel at m = ½, though boundary rows keep memory in every sector, and the flat slice shares the bulk cancellation ([synthesis §9b](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/research-team.md#b-fold-records-the-law-and-only-at-45-are-one-statement)).
  - In the volume-weighted fold P that the fold-memory results use, every sector m ≠ 0 adds m²(y² − x²)g/(x²y²) to the hidden motion of an A-centred pattern g(x² + y²). So under P the 45° class leaks in sector ½ as in any nonzero sector; m = ½ is not special there.
  - Rivals: other slopes (for a headed direction, p = 1, an alias at 17.03°, separated by the generator axle; for p = 2 also 11.95° and 52.46°; [FortyFive](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/Obelisk/Bridges/FortyFive.lean)), a flat ring with a flux, a spherical cap of equal total curvature.
- **No:** nothing on the unmarked cone picks a headed direction (proved), and these readings do not exist.
- The candidate connects to the owner's statement of 12 November that polarity alone is needed primitively, and that radiality is determinable only after the is/isn't symmetry is defined (v1 `CURRENT-POSITION.md`; the words are in obelisk-v5). v1 and v3 formalized it as an is/isn't sign structure, the half-turn flip that changes the sign of a reading (v3 canon 1.5, `Polarity.lean`), and v3 also as a pole-free winding number. A direction field with holonomy round the axis is a third reading. v3's canon made primitive angular orientation polarity only. v5's primitives as written carry no direction field.

**8. Whether the cone continues above A.**
- **No (the present body):** the mirror is single-valued.
- **Yes:** every cell has two interior partners, and the mirror becomes a two-branch, non-invertible line. This alters the declared body.

**9. The weight of zero-departure cells.**
- **Zero:** persistence. The owner on L3, 13 November: zero departure gives no state, a motionless geometry (the words are in obelisk-v5). v3 later replaced that sentence as L3's definition (R-042), while R-034 keeps the clause ([carry-over audit](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-04/carryover/1-v3-canon-core.md)). A bin on the diagonal is not exactly zero departure, so the weight here is still Will's choice.
- **Half:** v1's flat fold law holds only with half-weight surface cells.
- **Full:** the bare table.
- The pooled verdicts flip with this weight.
- "Zero" needs a declared convention. The arena's law divides by volume, so a zero weight cannot enter it directly. Deleting or freezing the diagonal ties, as half weight does; letting the weight tend to zero separates, with the sign opposite to full weight. On the ordered table the first coefficient is (2w − 1)/(4w) times a fixed pattern, so w = ½ is the only positive weight that ties.

**10. The measure on interval space.**
- **The flat matrix measure y dx dy:** the declared volume.
- **The scale-invariant measure du dv/(v − u)²:** kinematic space.
- They cannot both be fundamental.

## The instruments

**11. What a cell may do with its two setpoints.**
- **Read each setpoint separately:** pooled or labelled endpoint totals, blind to the pairing kernel.
- **Form a joint reading:**
  - Complete containment bands recover the pairing even on a bare table. They are a minimal complete set, proved for every n.
  - A sum read alone does not recover it in general. The equal mixtures on {(1,6), (2,4), (3,5)} and on {(1,5), (2,6), (3,4)} have the same two endpoint laws and the same sum distribution {6, 7, 8}. The sum read already fails at five bins ({(1,5), (2,3), (3,4)} against {(1,4), (2,5), (3,3)}), and the departure (arm-length) read, the one the 45° geometry makes natural, fails at four: {(1,3), (2,2), (3,4)} against {(1,2), (2,4), (3,3)}.
- **Endpoint gains before pooling, then a pooled readout:** v3's gain theorem recovers the full pair matrix from a pooled readout when each cell applies endpoint-local gains to an intact pair, and a companion result gives finite-sample mask recovery ([gain theorem](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/acquisition/boundary-response-and-missing-observation.md)). [EndpointGains](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/Obelisk/EndpointGains.lean) ports only the invariance half.

**12. Whether an instrument may compare across cells** (arrival order, or θ-resolved joint statistics).
- **No:** a single cell can still drive one setpoint and read the other. That lies outside the single-port ceiling, and whether it certifies the geometry is open. The ceiling covers only a port where the drive and the read coincide.
  - With single-site pads at four bins, some cells' transfers have non-real zeros on every connected arena host. A chain or tree with positive masses and conductances, driven and read at single nodes, has only real zeros, so no such rival reproduces those transfers ([exact count](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/two_site/README.md)).
  - This beats only a restricted rival class. Which cells have non-real zeros depends on the host and the diagonal convention, the flat sheets and the cylinder have them too, and the cone's exterior sheet matches the plain ordered table cell for cell. A block chain with signed couplings reproduces every fixed-port history of a finite self-adjoint host ([pairing theorem](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/research-frontiers/pairing-theorem.md)).
  - The next comparison is another declared restricted class, such as positive planar networks.
- **Yes:** the apex exponents, the 45° echo law and the turn around the axis all become readable as laws across a family of cells. The exponents in sectors m ≥ 1 also need a sector-selective ring drive and readout; whether a cell's point pads give that access is open ([sector hosts](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/sectors/README.md)).

**13. What the vertical setpoint reports.**
- **A second intensity:** two intensities leave the state undetermined. Under both setpoint dictionaries in the record the two readings do not depend on the azimuth, so the state's azimuth stays free in the rebit and the qubit readings alike.
- **A causality (minimum-phase) datum:** a different reconstruction problem.

**14. What activation emits.**
- **Equal brightness per unit band area:** hides the in-phase swap at emission.
- **Equal total energy per activated cell:** generally puts the pairing in the emitted field already.

## The program

**15. What "depends on the conical geometry" means.** This is a rule, so it enters only with Will's approval. The proposal on the table:
- A rival counts only if it differs from the cone in an invariant. A gauge-equivalent model is the cone in other coordinates.
- The rival class is declared before the data, with its dimension.
- The natural family for testing 45° is cones of other slopes, with the same law, coupling and instrument.
- Without some such rule, a rival with one more fitted knob per reading can match any finite protocol: globally at a single reciprocal port, and locally wherever the rival's reading map has full rank.
- The rule depends on item 3 (which materials count as the same law) and item 19 (which metric defines an invariant).
- On a finite host with a fixed port interface, an unrestricted block chain carrying the same port elements reproduces every joint response, nonlinear elements included. A rule here therefore needs a physically different rival, specific wiring or material, or a state budget ([pairing theorem](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/research-frontiers/pairing-theorem.md#corollary-reattaching-local-elements-at-their-ports), hand proof).

**16. Cone-free mathematics.**
- **In v5:** the acquisition-price programme, pairs versus triples and interaction order are the most finished mathematics in the program, and none of it uses the cone.
- **In a repository beside v5:** v5 stays the primitives and what bears load on them.

**17. Mathlib.**
- **Add a second Lean package:** the results that need analysis can be formalized, among them the operator-level mirror obstruction, measure-preserving charts, and uniqueness of the 45° exponent.
- **Stay Lean core:** those stay as hand proofs, arena replays and prose.

**18. Will's earlier statements.** Which of them enter v5 as stated, and in what standing. Examples:
- the statement that moments are not a fourth axis;
- the two density peaks at the setpoints;
- the statement that polarity alone is primitive;
- the L1, L2, L3, D readings;
- the purpose sentence.

The [carry-over audit](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-04/carryover/CARRYOVER-MAP.md) lists each, with any basis v5's mathematics now gives it.

**19. Which reading of 45° the program adopts.** The readings are exact, but they are different objects, and they can answer the same question differently, so each entry below names its reading. Three of them share one algebraic object: Euclidean self-duality of the signed slice, the determinant light cone and the interior as states all use the cone of positive semidefinite real symmetric 2 × 2 matrices, a Lorentz cone that is self-dual under the trace pairing. On the meridian they still carry different metrics and different deficits.
- **Euclidean:** the mirror is an isometry. This is what the arena's heat law uses. On this face, if fields on Γ carry a direction (item 7), the cell's two axles turn by the same fraction of a circuit only at slope 1, and the hemisphere at A splits in the ratio `1 + √2` (seats 13 and 5; arithmetic in [FortyFive](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/Obelisk/Bridges/FortyFive.lean)). Γ's induced metric carries the deficit (2 − √2)π at A. For a headed direction a single normal-axle cosine also matches a slope near 17°; the generator axle, read through the projected connection, separates it (seat 13). On the determinant face Γ is null and its induced metric is degenerate. On the null-arm face λ·dx·dy + r²dθ², Γ has x = y = r, so the metric restricts to λ dr² + r²dθ²: the proper radius is √λ·r and the circumference 2πr, which gives the deficit 2π(1 − 1/√λ). It is zero at λ = 1 and the Euclidean value (2 − √2)π at λ = 2, the unit-determinant scaling. This is for the "+" sign of r²dθ²; with the "−" sign Γ's induced metric is Lorentzian and no Euclidean deficit is defined. λ is a declared normalization, so the light-cone reading alone fixes no deficit at A.
- **Determinant (light-cone) metric:** Γ is null, the radial arm is spacelike and the vertical arm timelike, the mirror reverses the sign of the interval, and depth (or its reverse, height) reads as time. That bears on "moments are not a fourth axis".
- **Null-arm metric:** the arms are null and Γ is not, a cell is a causal diamond whose setpoints are radar emission and reception, and the mirror is an isometry. Height is not time here. In the meridian these two Lorentzian metrics are each other turned by 45° (the 3D metrics are not, since r²dθ² does not turn with the meridian); no meridian metric makes both Γ and the arms null.
  - Cost: in the meridian the boost (r, D) ↦ (ar, D/a) preserves λ dr dD and carries the slope-1 setpoint partner to the slope-a² partner. Under this reading every meridian slope is therefore equivalent to 45°, and the other-slope rivals of item 15 lapse in the meridian.
  - The term r²dθ² is not boost-invariant, so the equivalence holds in the meridian only.
- **Quantum, cells as states:** under the Archimedes chart a cell is a qubit state in the Bloch half-ball, Γ holds the coherence-free states, and the interior has no states. What this reading gives, and what it does not: [Bloch half-ball](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/research-frontiers/bloch-half-ball.md).
- **Quantum, interior as states:** the solid cone is the cone of positive matrices, Γ holds the pure states, and a cell is not a state. Under the trace pairing this cone is self-dual. These two quantum readings disagree on what a cell is; Will has chosen neither.
- **Combinatorial:** the 45-45-90 element.

## Choices the earlier lists left implicit

These came from the December 5 deep review ([record](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/2026-12-05/deep-review.md)). Results already depend on each of them.

**20. The conditions on the base disk and the outer wall r = 1.** Item 5 covers the top face only. The base disk h = 0 belongs to the interior alone and borders no cell; the outer wall r = 1 is derived (primitive 4). The mirror sends the base disk onto the outer wall and the axis onto the top face, so a mirror-compatible law chooses the base and outer-wall conditions together. (Wording shared with draft PR #48, which proposed the same item.)
- **No flow on both:** what every arena host and the sealed fold theorem use.
  - The sealed fold class is constant on the outer annulus because of the outer wall.
  - The positive-time argument for A-centred patterns also uses that wall ([positive-time argument](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/arena/fold_memory/positive-time.md)).
- **Fixed value on both, or a mirror-paired pair chosen with the law:** each of these results has to be redone. So does a different outer shape.

**21. Whether the field law is linear, passive and reciprocal.**
- **Linear, passive and reciprocal:** the hypotheses of the single-port ceiling, met by the arena's heat, wave and static laws. A cell's own reciprocal port then certifies no geometry against free materials.
- **Non-reciprocal, active or nonlinear:** outside the ceiling's hypotheses, so a single port may carry information that a positive chain does not reproduce. Cost: the mechanism is a further choice. Whether the rival class then gets the same freedom is a comparison rule, item 15.

**22. The noise model.**
- **A bounded read error:** for example ±0.001 of injected heat, as in the aperture and identifiability results.
- **A relative or shot-noise model:** this changes which finite reads resolve a parameter.
- **What one result needs:** the exterior blind pass assumes an absolute error of 10⁻⁶ on raw powers of about 62,694, about 1.6 × 10⁻¹¹ relative ([exterior closeout](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/reviews/research-frontiers/exterior-closeout/README.md)).

**23. What counts as an interaction of the two fields.**
- **Exchange required:** the sealed results (apex exponents, the 45° fold class) are then invariants of the geometry seen by each field separately. They do not answer the interaction that [OPEN.md's question](https://github.com/WILLxORxBILLY/obelisk-v5/blob/cfbdb4f35d75b9655751015c1f8d19ead8c0c8f5/OPEN.md#what-v5-can-distinguish) asks about.
- **Touching without exchange counts:** a sealed Γ is itself an interaction, and those results answer it.
