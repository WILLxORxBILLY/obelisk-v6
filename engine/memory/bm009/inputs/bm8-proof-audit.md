# BM-008 mathematical self-audit

## Normalized target and primary verdict

**Global target:** for the balanced full-strength 24-entry experiment, prove
that every unrestricted common three-state simulator has error at least the
BM-007 constructed value, or supply an admissible smaller-error simulator.

**Primary verdict: incomplete, with the smallest missing implication.**
The global support/contact/mean bounds do not establish that every competitive
response triangle lies in the two certified image-coordinate boxes, even after
the established latent relabeling and overall sign transformations.

The new supporting claims below pass their stated scopes. They are not recorded
as a proof of the global target. Review provenance is **self-review**, with no
subagents or independent referee session.

## Claim cards

### A. Common-face theorem

- Objects: arbitrary x,y in a centered unit-circumradius regular triangle.
- Hypothesis: S=[x,y], S^t S>=gI, 2-sqrt(3)<g<=1/2.
- Conclusion: min_i(w_i(x)+w_i(y))<=[1-sqrt(4g-1)]/3.
- Stochastic consequence: the same bound times three controls a common total
  of six entries in arbitrary nonnegative row-stochastic 3x3 U,V with G>=gI.
- Arithmetic: analytic real proof; rational-algebraic sharpness check.
- Supporting verdict: **proved as written**. Sharpness is established near
  g=1/2, on the explicit 0<=tau<=1/100 family, not asserted by sampling.

### B. Contact, mean, and stationarity localization

- Objects: all unrestricted common three-state models with probability error
  no larger than the exact BM-007 balanced construction.
- Conclusion: the outward constants in the report's first table; the signed
  localized Gram inequality; both identity-skew orientations retained.
- Inputs: accepted predecessor Gram and determinant bounds, exact pair-mean
  identities, and the new common-face theorem.
- Supporting verdict: **proved as written** in the balanced regime. The
  stronger signed Gram inequality is not promoted to a universal stochastic
  inequality outside its checked hypotheses.

### C. Fixed-s linear stability

- Objects: fixed 1/sqrt(2)<s<=1, 0<lambda<=1/2, and every unrestricted model
  with normalized error R sufficiently close to r_s from above.
- Conclusion: the five O_s(R-r_s) statements in LINEAR-STABILITY-COROLLARY.md.
- Exceptional endpoint: s=1/sqrt(2) excluded; no uniform constants as it is
  approached. Existence of a model at the lower endpoint is not assumed.
- Supporting verdict: **proved as written**, by the stated explicit estimates
  and continuity of their strict hypotheses. This is not full-response-triangle
  uniqueness or rigidity.

### D. Two exact local image boxes

- Objects: arbitrary admissible models with all 30 P,Q,UQ,VQ coordinates within
  1/1000 of one of the two specified exact centers.
- Conclusion: epsilon>=epsilon_star, with equality only at that center.
- Coefficient domain: rational constant Hessians; outward integer intervals
  at scale 10^85 for the algebraic centers and inverse/multiplier checks.
- Supporting verdict: **proved as written**, conditional only on the accepted
  exact BM-007 reconstruction identities and root certificate. That prior input
  is pinned and is not re-audited here.
- The competitor need not be stationary, centered, reversible, or on a support
  face. The duality assumptions apply only to construction of the second center.

## Dependency graph

BM-004 coefficient-triangle representation (accepted internal proof)
  -> BM-008 common-face theorem (analytic proof)
  -> signed Gram phase selection (analytic proof plus checked strict bounds).

BM-005 universal Gram/determinant bounds (accepted internal proof)
  + signed phase selection
  -> total contrast deficit bound and finite bootstrap (analytic proof)
  + BM-007 exact mean/contrast and zero-sum reconstruction identities
  -> preparation-mean and stationarity bounds (analytic proof)
  -> fixed-s linear-stability corollary (analytic proof).

BM-007 exact admissible point and exact stationary duality (accepted inputs)
  -> two exact centers in the response-image chart
  -> rational quadratic Hessians and exact secant identity (analytic proof)
  -> interval-checked positive multipliers and matrix invertibility
  -> two strict local exclusion boxes.

Global response-triangle coverage remains an unchecked leaf. No proof edge
feeds the global optimality assertion back into any new necessary bound.
The known admissible construction supplies an upper error cutoff, not an
assumption that this cutoff is optimal.

## Obligation matrix

| Obligation | Status | Decisive check |
| --- | --- | --- |
| Coefficient-triangle quantifiers and matrix order | Passed | G=S^t S-zz^t; physical and observable quotients kept distinct |
| Face theorem's two-branch argument | Passed | Normal projections, Rayleigh bound, and g>2-sqrt(3) contradiction reconstructed |
| Endpoint g=2-sqrt(3) | Passed as an exclusion | Exact counterexample; extension is refuted |
| Sharpness family admissibility | Passed | Convex weights on [0,1/100], exact singular values and positive gap |
| Cross-term sign | Passed | Same-sign Rayleigh bound below g; opposite-sign Lorentz inequality |
| Eigenvector signs and determinant factors | Passed | C<0 gives u,v>0; small-coordinate case has strict exclusion margin |
| Eight-deficit sum rather than eight separate bounds | Passed | Each determinant factor carries a nonnegative weighted deficit; total increase >=nmH |
| Identity off-diagonal signs | Passed | Product forced negative; neither orientation discarded |
| Trace and Gram-diagonal bootstrap | Passed | Direct determinant expansions, square-product bounds, exact 2x2 eigenvector formula |
| Mean/contrast normalization | Passed | lambda=1/2 in numerical application; means are expectations, not plus probabilities |
| Approximate stationarity without assuming it | Passed | pi is defined from preparations; zero-sum reconstruction gives its drift |
| Generic fixed-s limiting argument | Passed | r_s>0, r_s<s/4, Delta exact expansion; excluded endpoint retained |
| Full-model equivalence of image chart | Passed | Nondegenerate Q gives unique barycentric row-stochastic reconstruction |
| Area orientation and active indices | Passed | Cyclic missing-vertex numerators; negative triangle orientation verified throughout both boxes |
| Quadratic secant coefficient | Passed | Exact Taylor identity uses H_i h/2; no omitted cubic term in this chart |
| Positive corrected multipliers | Passed | Exact q>=b+Nq and Nw<w with w>0; all inequality multipliers remain positive |
| Strictness at equality | Passed | Positive multipliers force all active slacks zero; full secant rank forces h=0 |
| Contact values exactly zero | Passed via pinned identities | Interval containment alone is not used as a proof of equality |
| Dual center construction | Passed | Positive common pi used only at known center; direct transpose formula, not a/b exchange |
| Global exhaustiveness of two boxes | Not addressed | Response-triangle localization remains missing |
| Global numerical lower bound matching epsilon_star | Incomplete | Local boxes and global necessary bounds have not been joined |
| Publication novelty | Out of scope | No priority claim or comprehensive literature assessment made |

## Arithmetic and implementation audit

The contact calculator uses rational interval endpoints with outward rounding
to 70 decimal places. Reciprocal intervals are used only away from zero;
squares and square roots preserve enclosure with integer comparisons. The
bootstrap is finite. Displayed numerical bounds use upper or lower endpoints
in the required direction and are widened in the report.

The two image-box certificates use the pinned predecessor integer-interval
class. Floating-point linear algebra proposes multipliers, inverse
preconditioners, and positive comparison vectors. Those proposals are converted
to rational points and checked by interval inequalities. Their numerical origin
does not supply any decisive sign.

The Hessian representation of each signed area is the direct expansion
cross(q_j,q_k)+cross(q_k,w)+cross(w,q_j). Its orientation sign matches the
negative augmented-triangle determinant. Probability Hessians are exactly
the mixed P/image coefficients +/-1/2. Four P row sums are the only equality
constraints in the image chart. The error coordinate has zero Hessian row
and column, which justifies omitting a radius restriction on epsilon.

The perturbation argument uses a selected square submatrix of the transposed
constraint matrix. With Nw<w, its preconditioned error has weighted infinity
norm below one. The nonnegative comparison q>=b+Nq bounds the exact correction
for every displacement in the box. This proves the universal local assertion;
it is not a finite sampling assertion.

## Evidence interpretation

Nine bounded runs are retained. Five are exact algebra/interval checks and
four supply floating-point proposals or discriminate between sufficient
certificate designs. All manifests have declared ranges and non-claims.
The two negative wide-box tests are retained without converting them into
nonexistence claims. All output hashes and pinned inputs are validated.

The report does not conceal the unchanged global bracket. The strongest safe
statement is the conjunction of A-D above. The cheapest next global proof
obligation is an exhaustive response-triangle cover using the shared deficit
and mean budgets, retaining both identity-skew orientations. A gate-only
counterexample cannot resolve that obligation.

## Revision provenance

Exact audited artifact hashes are appended below. Predecessor directories were
read only. This audit does not supersede BM-007 or revise its settled results.

| Artifact | SHA-256 |
| --- | --- |
| TARGET.md | `b574d62250419efecac2a6c3e86f34ba313d89c6c97351c8fdef1883be585874` |
| FACE-LOCALIZATION-DRAFT.md | `2663d160fba60609073e8e6970444576e56f0ef4460cd17af3708048b2fce40b` |
| CONTACT-LOCALIZATION-DRAFT.md | `b34a274c98f184eca6c719ac718a62f6c8eb885240d7596599ea65d4428056a0` |
| LINEAR-STABILITY-COROLLARY.md | `3f62e875871ca3daabffc2aa78944d07edddf3de163cc6d18142b167553c2202` |
| QUADRATIC-CHART-DRAFT.md | `40580ca610da3ef5c1cae654dc60890fae660d567fe93c2ab7b8394bdb01c638` |
| obelisk-global-localization-BM008.md | `096b1458f983483bc02ad1c1149ee7d23270162a69995533b6503c99a3c3a67d` |
| checks/face_bound.py | `01b1f589cbac3fc0e0bb66cdc43d6987cffe5963837a10068e7df6d642bfcab5` |
| checks/contact_bounds.py | `748615891e6bd9c967536651e0076d4899eb7ebf207e282c4cac1bb4309f970a` |
| checks/geometry_audit.py | `ef8be3a4a6fe70d083f8858b521aeaea9879064b0ed6557122e4c6b55df529eb` |
| checks/certify_image_box.py | `e31c66dca260860c237c4391acebfc54dcfa3561b68788b08fc18425153c2a87` |
| checks/certify_dual_image_box.py | `2dde01c0ccbcbe56d54c6e6117e0b27ae49ff0f6c1464c96a7123c5512bbdff0` |
| inputs/bm7_interval.py | `4086419b04527fb9bffe3e1504a52841b82f4f516aca3bcc32d2248d371aec10` |
| inputs/bm7-local-certificate.json | `257010b9f2fce117a794c55ff424adae6477c7c560785f301fffd0831ab9e3e7` |
