# BM-006 adversarial self-audit

## Primary verdict: proved as written

The audited claims are the complete attainability criterion for the BM-005
balanced lower bound, its full-strength threshold, monotonicity and maximizing
balanced design, the rational endpoint bracket, and the certified reduction of
the global design search to 0.754<a<0.766.

The exact distance on the new branch and the maximizing asymmetric point are
explicitly open. They are not included in the passing verdict.

Provenance: separate adversarial mathematical pass by the same research agent,
with distinct exact-arithmetic verification code for the continuum certificate.
This is self-review, not independent peer review or formal verification. The
exact final report SHA-256 is recorded in checkpoint.json.

## Claim card

Objects: arbitrary stochastic 4x3 preparation matrix P, arbitrary response
expectations Q in [-1,1]^(3x2), arbitrary common stochastic 3x3 U,V; 24 table
entries measured in the entrywise maximum norm. All persistent information
resources count. No symmetry or stationarity is assumed of competitors.

Range: balanced equality criterion for 1/sqrt(2)<s<=1, 0<lambda<=1/2;
s=1/sqrt(2) handled separately. Design constraints 0<a,b<=1,
ab<=1/sqrt(3), 0<lambda<=1/2.

Conclusion: delta(s,lambda)=lambda*r_s/2 iff lambda<=Lambda(s); above the capacity,
strict inequality. Balanced maximum at s=3^(-1/4), lambda=1/2. Global search can
be restricted to lambda=1/2, ab=1/sqrt(3), 0.754<a<0.766.

## Dependency graph

1. BM-005 coefficient triangle and determinant lower bound (immutable predecessor,
   core argument restated in final report).
2. New equality case of the centered-triangle argument (internal planar proof).
3. Equality in the probability perturbation chain forces two contrast signs;
   the new Gram equality lemma removes the positive-cross-invariant sign.
4. Saturated contrasts force exact zero pair means (internal endpoint argument).
5. Affine independence identifies a common stationary row; forced transition
   zeros identify U+V; that row becomes uniform (internal linear algebra).
6. Common symmetric commutant forces a regular response triangle.
7. Rotation and coordinate bounds give exact preparation capacity and threshold.
8. Compact model set turns equality impossibility into strict distance excess.
9. Model-preserving response scaling and reset mixtures prove monotonicity.
10. Exact rational model gives the balanced endpoint upper bound.
11. Exact rectangle corner certificates and a finite interval union exclude
    continuous asymmetric parameter ranges, with a separate endpoint patch.

No dependency uses numerical nonexistence or assumes the desired optimizing
symmetry. The continuum statement depends on finite exact computations; the
equality rigidity and monotonicity statements are analytic.

## Obligation matrix

| Obligation | Status | Evidence |
|---|---|---|
| Original unrestricted model is maintained | Passed | P,Q,U,V domains unchanged; structure deduced only at equality. |
| Triangle equality argument handles degenerate cases | Passed | S invertible from S^T S>=I/2; inverse triangle nondegenerate. |
| Outward-normal boundary case is correct | Passed | The only positive-sum allowed normal is the positive diagonal; zero-sum normals alone cannot bound a nondegenerate triangle. |
| Equality direction is forced, not guessed | Passed | G>=I/2 and the common-edge midpoint imply G(1,1)=(1,1)/2. |
| All determinant cases included | Passed | The small-coordinate case is strictly larger for 0<r<s/4; only the balanced-magnitude case can attain equality. |
| Contrast saturation implies pair centering | Passed | Difference of two bounded errors reaches its extreme only when both are opposite endpoints. |
| Common stationary distribution is not assumed | Passed | It follows from pair means and invertibility of [1,Q]. |
| Quotient equality is lifted legitimately | Passed | Difference of full matrices has identical rows; three zero positions cover all columns and eliminate that freedom. |
| Regularity proof uses correct multiplication order | Passed | Physical maps C0^-1 Cg are symmetric; observable maps Cg C0^-1 are only similar. |
| Commutant is scalar | Passed | Two independent traceless symmetric 2x2 maps span that space; commuting with both forces a scalar. |
| Both response orientations covered | Passed | Product of their maximal coordinates is symmetric in sigma; capacities agree analytically. |
| Other response vertices cannot bind first | Passed | Both vertex angles lie in (-pi/12,0); explicit trigonometric bounds make the first X coordinate maximal. |
| Capacity boundary itself is admissible | Passed | Barycentric zero entries are allowed; stochastic mixtures remain in [0,1]. |
| Strict inequality follows from nonattainment | Passed | Compact parameter set and continuous table map give an attained minimum. |
| Endpoint s=1/sqrt(2) not lost | Passed | r=0 exact three-state construction covers all permitted lambda. |
| Root squaring introduces no spurious threshold | Passed | 1-r and the square-root term are positive; unique positive quadratic root. |
| Monotonicity applies to uncentered competitors | Passed | Reset row is the average of the actual preparations, and its output error is bounded directly. |
| Global search reduction is not overstated | Passed | It guarantees a maximum can be sought on the boundary; it does not claim every optimizer must be there. |
| Retention-exchange symmetry is assumed | Out of scope / not used | Both directions computed and certified separately. |
| Exact upper models are admissible | Passed | Rational row sums, nonnegativity, Q bounds and all table probabilities verified. |
| Continuum cover is genuinely continuous | Passed | Each rectangle is proved by affine corner checks; exact interval images and their union cover the stated ranges. |
| Irrational endpoint omitted by rational enclosure | Passed | A separately verified rectangle covers the physical endpoint sliver using a>=1/sqrt(3). |
| Numerical search becomes a lower-bound claim | Avoided | All exclusions use exact admissible upper models compared with the analytic balanced lower bound. |
| Global asymmetric optimizer identified | Not addressed | The interval 0.754<a<0.766 remains open. |
| Independent review or literature priority claimed | Avoided | Self-review and unestablished priority are explicit. |

## Computation review

capacity-001 is a failed manual-bracket assertion, not a failed radical formula
or a proof of anything. capacity-002 obtains its bracket by exact rational
bisection. The raw adaptive cover records a remaining rational endpoint sliver;
cover-verify-001 closes only the actual physical sliver via an explicit argument,
without modifying that historical record.

The continuum verifier does not reuse the discovery routine's algebraic
rectangle construction. It reconstructs the probability table from each
selected exact model and checks 24 entries at four rectangle corners, then
checks interval containment and a greedy union. Convexity of affine errors
justifies the continuous rectangle extension.

## Strongest safe result and remaining gap

All stated equality and design-reduction theorems pass. The exact upper/lower
distance gap at the balanced endpoint remains approximately 1.34e-6. The
smallest unproved implication for global optimality is a universal lower or
matching upper characterization of the new minimax branch in the surviving
asymmetric interval. Numerical candidates alone cannot supply it.
