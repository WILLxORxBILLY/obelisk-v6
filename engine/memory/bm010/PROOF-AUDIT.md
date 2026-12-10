# BM-010 adversarial mathematical self-audit

## Verdict and exact scope

**Primary verdict: proved as written, relative to the pinned accepted predecessor results.**

The theorem maximizes the unrestricted common-three-state probability-table
distance over 0<a,b<=1, ab<=1/sqrt(3), 0<lambda<=1/2. It identifies the unique
design (a_star,b_star,1/2), proves its exact distance r_star/4, classifies every
minimizing simulator there modulo the declared finite symmetries, and proves
the quantitative full-domain design gap in DESIGN-GAP-COROLLARY.md.

The audited report is `obelisk-global-design-optimum-BM010.md`, SHA-256
`80f2f1a7b1e0fa91afbc82b9f3041b48610ed910343367c963989c233faabc31`.

The review is an adversarial pass by the same research agent. It is
**self-review**, not independent peer review or formal verification. No
subagents were used. All new load-bearing arithmetic has a standard-library
exact replay. Previously accepted foundations were used as pinned inputs,
rather than reopened as new research tasks.

## Claim cards

### A. Unequal-strength contact localization

Quantifiers: every admissible P,Q,U,V at the fixed asymmetric stationary
target whose maximum probability error is <=R/4, where R is the outward upper
endpoint of the accepted r_star interval. The matrices are otherwise arbitrary.

Conclusion: the anisotropic determinant matrix K supplies a Gram lower bound,
common support leakage, opposite Gram tangent signs, a positive minimizing
direction, eight-entry contrast-deficit bounds, identity-skew bounds, separate
trace bounds, and mean/stationarity residual estimates.

The upper cutoff comes from a known admissible model, not a premise that the
model is optimal. This prevents circularity. The new argument explicitly
handles small coordinate directions, unequal Gram diagonals, and separate
gate inverse bounds. Verdict: proved as written.

### B. Exact global optimum at the stationary design

The gate and image reduction identities apply to the bounds from A. They
yield two exhaustive image-coordinate regions after the allowed latent
permutation and simultaneous signed-preparation/readout reversal. The exact
LP relaxation cover contracts both into new asymmetric local secant boxes.
The two strict local certificates then prove error>=epsilon_star and equality
only at the corresponding center. Known constructions attain equality.

Competitors are not required to have exact zero entries, centering, a common
stationary row, reversibility, or the center's contact pattern. Verdict:
proved as written; equality classification follows as stated.

### C. One admissible concave branch on a continuum

For every real a in [.754,.766], a unique root (r,h) exists in the relevant
slab's declared root box. Every root reconstructs an admissible model of error
r/4. All adjacent branches agree at the shared endpoints and therefore glue
analytically. All slabs give r''<-431/500. The accepted stationary root lies
on this branch and has r'=0, so its value is uniquely maximal.

This proves an upper envelope for the model distance. It does not prove
distance equality at every other a. Verdict: proved as written.

### D. Full-domain maximum, uniqueness, and quantitative gap

The BM-006 exterior construction bound is strictly below epsilon_star.
Twice integrating the curvature inequality gives the central quadratic gap.
An exact rational comparison supplies a weaker quadratic gap across the full
product boundary. Applying coordinatewise monotonicity at both dominating
endpoints L=max(a,c), U=min(1,c/b), then response scaling, yields the full
inequality. Its equality case forces the unique maximizing design.

This argument handles strict product interior points and boundary endpoints;
it does not infer strictness merely from non-strict monotonicity. Verdict:
proved as written.

## Dependency graph

Accepted stochastic Gram bound and common-face theorem
  -> new unequal-strength determinant/contact bounds
  -> gate and averaged-preparation confinement
  -> exact affine image equations and barycentric confinement
  -> two exhaustive coarse image boxes
  -> 228 exact LP contraction certificates.

Accepted BM-007 isolated root and exact reconstruction identities
  -> original asymmetric center and its admissible stationary dual
  -> new exact secant certificates at both centers.

Global contraction + both local certificates
  -> exact global model distance at the stationary design
  -> complete equality classification at that design.

Accepted F=G reconstruction + 60 parameter-uniform contractions
  + 59 endpoint joins + exact feasibility and curvature checks
  -> continuous admissible strictly concave upper envelope
  -> unique central design maximum, using the exact peak distance.

Accepted BM-006 exterior continuum bound + monotonicity
  + exact gap comparisons
  -> unique full-domain design optimum and quantitative gap.

## Obligation matrix

| Obligation | Verdict | Decisive argument or check |
| --- | --- | --- |
| Model resources and all 24 probabilities fixed | Passed | Explicit P,Q,U,V domains; no uncounted shared state |
| Probability/contrast factor | Passed | At lambda=1/2, W=P_plus-P_minus and R=4 epsilon |
| Physical multiplication order | Passed | Lg=C0^-1 Cg, while the similar observable quotient has the reverse order |
| C0 invertible for arbitrary competitors | Passed | Identity box gives det C0>=1-2R>0 |
| Both determinant direction regimes covered | Passed | Main quadratic K bound and strict small-coordinate exclusion |
| Small-coordinate bound | Passed | With x<=E<=y, exact minimum is x^2+y^2-2yE; bounded by m^2-2sqrt(2)MR |
| Common-face theorem threshold | Passed | Exact g>2-sqrt(3) and g<1/2; no threshold equality extension |
| Cross Gram sign | Passed | Same-sign tangent Rayleigh upper bound is below g; reverse Lorentz inequality gives C<0 |
| Positive minimum direction | Passed | Negative off-diagonal Gram coefficient gives u,v>0; neither coordinate vanishes |
| Unequal diagonal contribution retained | Passed | Quadratic bound includes abs(K11-K22)*abs(u-v)/sqrt(2) |
| All gated deficits nonnegative | Passed | Each is measured from its allowed entry-box endpoint |
| Determinant remainder sign | Passed | Positive factor minima and nonnegative deficit products |
| Bootstrap dependence is sound | Passed | Initial H bounds traces and Gram difference; exactly one improved H follows |
| Identity off-diagonal signs | Passed | R^2-2Delta>0 forces opposite signs and nonzero lower magnitudes |
| Separate trace and q intervals | Passed | a used for A and b for B; no balanced-value substitution |
| Nonstationary mean identities | Passed | Affine translations and all drift residuals retained |
| Per-gate residual allocation | Passed | Maximize on DA+DB<=H with Kinv>1; each drift <=S/2 |
| Gate labeling normalization | Passed | Latent-state swap reverses both tangent signs; gate labels are never exchanged |
| Two image orientations exhaustive | Passed | Both identity-skew signs retained separately |
| Stationary dual used legitimately | Passed | Applied only to the exact center with its known positive stationary row |
| Readout scale division legitimate | Passed | Absolute error bound first; reversal allows alpha>=0; preparation contact proves alpha>0 before division |
| Rational image left inverse | Passed | Every nonzero residual is included in the interval inequalities |
| Local contact equalities exact | Passed via accepted identities | F=G reconstruction and duality give contacts; containing zero numerically is not substituted for equality |
| Local multiplier correction | Passed | Exact positive w,q satisfy Nw<w and Nq+b<q; corrected inequality multipliers stay positive |
| Equality at local minimum | Passed | Positive secant multipliers plus full rank force the entire image displacement to vanish |
| Local error coordinate | Passed | Unrestricted; its Hessian rows and columns vanish |
| Signed area orientation | Passed | Negative response-triangle orientation throughout both local and coarse boxes; positive area denominators |
| LP outer relaxation | Passed | Exact product bounds, row-product identities, all valid global budgets and triangle constraints |
| LP coefficient rounding | Passed | Exact worst-case rounding residual added to each RHS |
| LP dual residual and sign | Passed | Nonnegative inequality weights; residual minimized over complete finite box |
| Within-pass contractions | Passed | All certificates use the same source box, then intersect the updates |
| Every global model root covered | Passed | Two roots, four passes, 228 certificates, zero subdivisions and empty queue |
| Final local inclusion direction | Passed | Conservative interval-center comparison, strictly below radius 1/1000 |
| Continuum, not a sampled grid | Passed | One uniform fixed-point contraction for every real parameter in each slab |
| Parameter anchors lie on required segment | Passed | Final replay explicitly checks all 60 are exact slab midpoints |
| Refinement mean-value domains | Passed | Use hull(current enclosure, original anchor) before bounding derivatives |
| Endpoint agreement | Passed | 59 exact endpoint-root inclusions into adjacent uniqueness boxes |
| Implicit derivative correctness | Passed | Hessians include b=c/a; v=(1,r',h') and y''=-J^-1(v^T Hess f v) |
| Reconstruction admissibility | Passed | Nonsaturated entries strictly checked on each slab; saturated entries follow algebraically |
| Exact peak identified with branch | Passed | Certified peak root lies inside slab 31's uniqueness box |
| Strict global concavity | Passed | Uniform r''<-431/500, not a finite-difference estimate |
| Upper envelope used in correct direction | Passed | d<=r/4; peak equality proved separately |
| Exterior interval and irrational endpoint | Accepted dependency | BM-006 exact rectangle bank and endpoint patch, pinned |
| Strict full-domain uniqueness | Passed | Quantitative bound forces lambda=1/2 and L=U=a_star |
| Retention-exchange symmetry | Not used | No proof step asserts d(a,b)=d(b,a) |
| Whole minimax curve characterized | Not claimed | Only upper envelope away from the peak |
| Independent review and novelty | Not claimed | Self-review; priority unassessed |

## Critical arithmetic and analysis

The small-coordinate determinant case cannot be omitted. If x=ap<=E=R(p+q)
and y=bq>=E, maximizing the product of the two diagonal entries gives
E^2-x^2. Minimizing the off-diagonal product gives (y-E)^2. Their difference
is x^2+y^2-2yE. The bound m^2-2sqrt(2)MR is conservative and strictly above
D/2 at the certified target. Both x,y<=E would imply m<=2R and is impossible.

For the positive minimizing direction, write d=abs(u-v). Then
2uv=1-d^2 and abs(u^2-v^2)<=sqrt(2)d. Expanding u^T K u proves exactly the
quadratic inequality used to bound d; the unequal diagonal term is essential.

The Gram-diagonal-difference bootstrap includes the baseline difference
abs((a-b)(a+b-2R)), the full linear deficit contribution, the H^2/4 product
bound, and the trace-square contribution. Omitting the first term would
silently reintroduce a balanced assumption. It is present in the executed code.

The parametric fixed-point image is justified by integrating f_a from a0
to a at fixed y0, and f_y from y0 to y at fixed a. Premultiplying derivatives
by C preserves useful signed cancellations. The parameter anchor is in its
slab, and the y derivative domain contains the full segment. Strict inclusion
and norm<1 prove existence and uniqueness for each parameter. Endpoint
agreement and nonzero J give a single analytic branch across the joins.

The design gap's central coefficient is (431/500)/(2*4)=431/4000. The factor
2 comes from integrating the second derivative, and 4 from epsilon=r/4.
On the exterior, the maximum squared distance to a_star occurs at c or 1.
The exact comparison margin for the global coefficient 1/50000 is positive.
Both dominating endpoints are used in the interior; taking their minimum
upper bound yields the maximum of the two squared distances in the gap.

The model-coordinate equality classification and the design uniqueness are
different conclusions. The former permits two inequivalent simulator centers;
the latter identifies one target design. The report keeps them separate.

## Failed approaches, metadata, and revisions

`image-cert-001` and `dual-image-cert-001` failed strict multiplier positivity
when the old balanced proposals were reused. These remain failed provenance
records. New center-specific proposals and new exact certificates repair
the attempted method. There is no theorem inferred from failed searches.

Two copied descriptive strings retained the word balanced while their code
used the asymmetric root and separate a,b strengths. The historical files
remain unchanged. The new dual replay explicitly corrects its claim metadata,
after proving exact equality with the recorded numerical certificate object.
The gate docstring is recorded as stale metadata here.

The first full replay already passed all numerical certificates. The final
v2 wrapper additionally makes the parameter-anchor containment hypothesis
explicitly executable. All 60 anchors are exactly the corresponding slab
midpoints. This is a verification-strengthening revision, not a change of
inputs, intervals, or conclusions.

## Reproducibility and limits of review

The final command is `python -S -B checks/replay_all_v2.py`. It verifies
checkpoint hashes when available and every new load-bearing arithmetic
certificate without importing numerical packages. The source-node check
shows the 13 interval/reconstruction functions equal their pinned accepted
source nodes byte for byte. Independent Fraction cross-checks supplement
the integer LP bound arithmetic.

The 127 semantic checks on one exact nonstationary model validate conventions
in the implementation. Universal algebraic identities are proved in the
analytic notes; a single test model is not substituted for those proofs.

Manifest and predecessor hash validation establishes provenance and byte
identity. It does not independently validate accepted mathematics. The
fresh-extraction replay establishes that the saved package runs without
depending on the original working directory's numerical environment.

No implication remains open inside the stated global-design theorem.
The full sharp minimax branch away from the peak, dimension extensions,
additional gate words, and literature priority are outside this verdict.
