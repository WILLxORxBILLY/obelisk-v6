# BM-009 mathematical self-audit

## Normalized claim and primary verdict

Fix s=3^(-1/4) and lambda=1/2. Quantify over every nonnegative row-stochastic
P in R^(4x3), U,V in R^(3x3), and every Q in [-1,1]^(3x2), with the 24-entry
target and the maximum absolute plus-probability error f defined in the report.

**Primary verdict: proved as written.** The balanced global minimum equals
the exact BM-007 epsilon_star. Every minimizing model, after a latent
permutation and simultaneous reversal of both signed preparation pairs and Q,
is the original exact center or its stationary preparation/readout dual.

The new proof is computer-assisted and relies on the accepted internal
BM-007 construction and BM-008 global/local theorems. These are pinned inputs,
not newly re-audited foundations. All new load-bearing arithmetic has an exact
solver-free replay. The analytic reductions and the new linear-stability
corollary were audited in this session. Provenance is **self-review**, not an
independent review. No subagents were used.

## Claim cards

### A. Global gate confinement

- Objects: every admissible balanced model with f<=epsilon_star.
- Hypotheses: only the declared model and the accepted BM-008 necessary bounds.
- Conclusion: a latent permutation places the gates in the exact intervals
  in gate-confinement-001 and the averaged preparation in the recorded
  neighborhood of the uniform row.
- Exceptional cases: none within the competitive sublevel set. Invertibility,
  gate separation, opposite tangent signs, and positive residual denominators
  are proved consequences.
- Evidence: analytic identities, eight finite integer-interval steps,
  and solver-free equality replay of all output fields.
- Verdict: proved as written.

### B. Two exhaustive coarse image regions

- Objects: the normalized models of A, with both identity-skew signs retained.
- Conclusion: a simultaneous preparation/readout reversal puts each model in
  one of the two explicit boxes for all 30 coordinates P,Q,UQ,VQ.
- Hypotheses not imposed: exact centering, exact stationarity, support zeros,
  stationary duality for competitors, or an exchange of the gate labels.
- Evidence: exact affine response equations, ten rational weight rows with
  explicit residual control, twelve finite enclosure steps per case, and
  exact barycentric preparation/readout inequalities.
- Verdict: proved as written.

### C. Complete contraction and global minimax

- Objects: all competitive models in either coarse region.
- Conclusion: their image coordinates lie in the corresponding BM-008 box
  of radius 1/1000. Therefore f>=epsilon_star, with equality only at that center.
- Arithmetic: exact rational LP outer relaxations; 230 stored rational dual
  lower bounds, evaluated with integers and replayed without a solver.
- Coverage: exactly two root nodes, two passes per node, no subdivisions,
  no omitted children, and an empty queue.
- Equality: the strict local theorem fixes the image point; the nondegenerate
  triangle fixes the stochastic gates uniquely.
- Verdict: proved as written.

### D. Global linear stability

- Objects: all attainable image points x=(P,Q,UQ,VQ) for this fixed target.
- Conclusion: dist_infinity(x,Z)<=C[f(x)-epsilon_star] for some finite C>0,
  where Z is the finite set of exact minimizing symmetry copies.
- Dependencies: C and the uniform positivity/invertibility in the BM-008
  local certificates, plus compactness of the declared model domain.
- Limitation: C is not numerically evaluated and is not claimed uniform over
  target designs or latent dimensions.
- Verdict: proved as written. The proof is in GLOBAL-STABILITY-COROLLARY.md.

## Dependency graph

Accepted BM-004/BM-005 stochastic Gram and determinant results
  -> accepted BM-008 support/contact/mean/trace bounds.

Accepted BM-007 exact algebraic construction and contacts
  -> original exact center
  -> accepted exact stationary preparation/readout dual
  -> accepted BM-008 strict local image boxes.

BM-008 global necessary bounds
  -> BM-009 gate and averaged-preparation confinement
  -> unrestricted affine response equation
  -> rational intertwining residual bounds
  -> preparation/readout scale and barycentric bounds
  -> two exhaustive coarse image boxes
  -> exact rational LP contraction into both strict local boxes
  -> global minimum and complete equality classification.

Global equality classification + compactness
  + uniform positive local multipliers and secant inverses
  -> global linear stability in image coordinates.

The known construction supplies an upper cutoff throughout. Its global
optimality is not an input to any confinement inequality. The compactness
argument for the stability corollary is used only after the global equality
classification has been established, so it introduces no circularity.

## Obligation matrix

| Obligation | Status | Decisive evidence |
| --- | --- | --- |
| Complete model quantifiers and objective | Passed | Four preparation rows, common three-state gates and readout, all 24 plus probabilities |
| Probability/expectation normalization | Passed | lambda=1/2, W=P_plus-P_minus, R=4 epsilon; expectation error R/2 |
| Physical matrix multiplication order | Passed | W(TQ-QL)=Cg-C0 L=0 requires L=C0^(-1) Cg |
| Common support normalization | Passed via accepted input | BM-008 common leakage pattern; conjugate latent permutations cover its three choices |
| Opposite gate signs | Passed | B12 B21=q-x^2>0, so B12 has the tangent sign; latent swap reverses both signs |
| Gate off-diagonal and skew formulas | Passed | Direct compression in the displayed orthonormal basis; tau=1-a-b-e-f+d |
| Per-gate S/2 drift bound | Passed | Maximize Dg/2+Kinv min(DA,DB)/2 on DA+DB<=H; exact Kinv lower exceeds 1 |
| Residual coordinate factors | Passed | A zero-sum row has each coordinate <= half its L1 norm; six-entry leakage kept as one budget |
| Cramer inverse and pair-difference coefficients | Passed | Both gate imbalances have opposite signs; determinant positive in every interval pass |
| c-a bounds from both columns | Passed | Direct first/second column stationarity residual equations, with drift retained |
| Improved q interval | Passed | Direct negative-determinant expansion in eight nonnegative contrast deficits, det C0 in [2(s-2R)^2,D] |
| Finite iteration soundness | Passed | Each intersection is implied by previous valid intervals; no limiting convergence is used |
| Two identity orientations | Passed | Both nonzero skew signs carried separately; no stationary-duality transform of arbitrary competitors |
| Readout triangle nondegeneracy | Passed | C0=WQ invertible and W1=0 imply [1,Q] invertible |
| Affine translations for nonstationary competitors | Passed | Kernel W=span(1); t=mbar_g-m0 Lg, bounded with the accepted mean budgets |
| Exact center kernel and contacts | Passed via pinned identities | Center pi Q=0 and pi T=pi; Qstar_0X=1 and Pstar_minusX,0=0 exactly |
| Intertwining left inverse | Passed | Rational weights plus nonzero residual bounded explicitly; numerical rank is not a proof leaf |
| Initial scale sign | Passed | E bound uses |alpha|<=1 first; exact global reversal then allows alpha>=0 |
| Positive scale lower bound | Passed | Nonnegative minus-X preparation and exact center zero contact; no division by alpha before positivity |
| Preparation and image reconstruction | Passed | Exact barycentric identities and convexity of each preparation row |
| Coarse-region exhaustiveness | Passed | All previous steps apply to every competitive model, including former support entries becoming positive |
| Quadratic lift and row-product constraints | Passed | True products satisfy all four endpoint inequalities and multiplied stochastic row sums |
| Signed area numerators | Passed | N_ij=positive_area*T_ij; cyclic convention checked algebraically and in exact nonstationary example |
| Gate interval division direction | Passed | Positive area is bounded away from zero throughout both initial boxes |
| Grid coefficient rounding | Passed | RHS includes exact maximum rounding error over finite variable bounds; replay verifies each row |
| Rational dual bound sign | Passed | w>=0 gives c z >= residual z - w b - nu d; residual minimized over its complete box |
| Within-pass coordinate updates | Passed | All certificates in a pass use the same source box and are intersected only after certification |
| Final inclusion direction | Passed | Compare lower endpoint to center upper minus rho and upper endpoint to center lower plus rho |
| Global coverage and finite certificate count | Passed | Two roots, four passes, 230 accepted bounds, zero subdivisions, empty queue |
| Equality forces underlying gates | Passed | Image-point uniqueness plus nondegenerate barycentric reconstruction |
| Global linear stability | Passed | Uniform positive multipliers and secant inverses give local linear bound; exterior compact set has positive gap |
| Explicit numerical global stability constant | Not addressed | A positive exterior gap is established by compactness, not numerically quantified |
| Global optimum over asymmetric designs | Out of scope | Existing asymmetric stationary peak remains a local design result |
| Publication priority or broad universality | Out of scope | No such claim is made |

## Critical algebra checked in the audit

The quotient entries are

    B11=1-(a+b)/2-e-f,       B22=-(a+b)/2+d,
    B12=sqrt(3)(b-a)/2,
    B21=(b-a-2e+2f-4c-2d+2)/(2sqrt(3)).

Thus x=(B11-B22)/2=(1-e-f-d)/2, and
z=(B12-B21)/2=(c-a-tau/2-f+d)/sqrt(3). The global q bounds retain the
positive trace-square term in q=-det L+(tr L)^2/4 and use the determinant
denominator in the correct direction.

For the residual system A_g eta1+B_g eta2=F_g, the positive denominator used
in the code is A_V B_U-A_U B_V. The absolute adjugate coefficients for eta3
use a_V-b_V and b_U-a_U. The pair differences eta1-eta3 and eta2-eta3 use
(2B_V-A_V,A_U-2B_U) and (B_V-2A_V,2A_U-B_U), respectively. Their signs are
not inferred from approximate stationary vectors.

For the affine response equation, invertibility of C0 ensures rowspace(W)
is the entire zero-sum row plane. Hence the kernel argument has exactly one
constant direction and no omitted hidden response direction.

For the preparation scale, v_minus ell=alpha(P_minus,0-pistar_0)+(P_minus E)ell.
Since alpha>=0 and P_minus,0>=0, it follows that
alpha pistar_0>=-v_minus ell+(P_minus E)ell>=-v_minus ell-max_j|E_j ell|.
This is the direction required for a lower bound on alpha.

For compiled LP rows, if A' is a rounded coefficient row, then
max_box (A'-A)z is added to the unrounded RHS before rounding upward. The
result is an outer relaxation even if coefficients have mixed signs. The
dual replay neither assumes exact solver feasibility nor exact dual
stationarity; it retains and bounds every coordinate of the dual residual.

## Computation audit and verification commands

Seven bounded runs are retained. The core-capacity probe is floating-point
discovery, and the restricted core identity is exact algebra; neither is
needed for the global theorem. The load-bearing computations are the gate
and image confinement and the exact LP contractions, with separate exact
replay records.

The final replay command is:

    python -S -B checks/replay_all.py

It disables Python site packages, verifies all checkpoint artifact hashes
when present, runs both new proof replays, and checks all 230 certificates.
It does not independently re-prove analytic lemmas or the pinned accepted
predecessor theorems. All exact functions used for localization are copied
source nodes of the pinned interval/reconstruction code; their equality is
checked by the replay. New LP compilation and dual arithmetic use only
integers and Fraction.

The 127 exact semantic checks are checks of implementation conventions on a
specific nonstationary model. They are not offered as a proof of universal
identities; those identities are derived above and in the proof notes.

All run manifests validate their input/output hashes and declared bounds.
The predecessor-integrity record checks 70 BM-008 and 60 BM-007 artifact
hashes against their saved checkpoints. These checks establish byte identity,
not independent validation of the earlier mathematics.

## Remaining gap and strongest safe statement

There is no remaining implication in the stated balanced global minimax
target. The theorem is closed relative to the pinned accepted predecessors.
The strongest safe new statement is the exact balanced optimum, the complete
equality classification, and existence of the global linear stability
constant in the stated image metric.

The asymmetric global design optimum and an explicit global stability
constant remain open. The proof does not establish usefulness on an empirical
forecasting task, a dimension-uniform extension, or an axiomatic universality
of Obelisk geometry. Those are different quantified claims.

## External source check

McCormick, *Computability of global solutions to factorable nonconvex programs:
Part I — Convex underestimating problems*, Mathematical Programming 10,
147–175 (1976), DOI 10.1007/BF01580665, is cited only for methodological
attribution. Its publisher page was checked. Every product-relaxation
inequality and rational dual bound used here is proved directly, so no
unverified external theorem is a load-bearing dependency.

## Revision provenance

The exact audited hashes are appended below after the final proof text is
fixed. CHECKPOINT.json also records every deliverable and computational input.

| Audited artifact | SHA-256 |
| --- | --- |
| TARGET.md | `e6d46a507b74fdb359a1990d52c42b786642629050196e60c95ad25b68e005c4` |
| GATE-CONFINEMENT-DRAFT.md | `c425f9543e4da568f85b76205d67042433b0542bf6db0743ef5a2ebdf6053d15` |
| IMAGE-CONFINEMENT-DRAFT.md | `264cd485d15afb0690f516672e81f1158add6d472a348352516b2a7ca72ef75b` |
| QUADRATIC-COVER-DRAFT.md | `90ebc73403ed5de2546bc4e71a08b27cb04f7026f504fc2ca862480e672c2b3f` |
| GLOBAL-STABILITY-COROLLARY.md | `8ec2f854b0eda4351d8513e755ef53f410b1353784a56fda4265ed77c104dad7` |
| obelisk-balanced-global-optimum-BM009.md | `6ddd399dccc3285cd27d69c1257de434a7b2b0c73b0989631e8ee893dc65f10b` |
| checks/gate_confinement.py | `888fd6c9b31ad991a1565bf048245c1894117890cad30c37f29252bda8b2411c` |
| checks/image_confinement.py | `872285b2b081e1c09e300943f7d2ea3ec6c110cc7a798ac21f7487a1e21f4319` |
| checks/quadratic_cover.py | `30b317bd50f166a68f3398075416382933dfaec67cf76226ed7bb1fe0616b564` |
| checks/cover_model_exact.py | `f143ced804005a6304d7410b9e090f4cfa24a5cc81e7194a70f25948f9683fb6` |
| checks/verify_cover.py | `e144d3a6575ececb9cf561e2306afb3969078cf8aa063243e974dea3bfa3cd01` |
| checks/exact_intervals.py | `3e2bd8f6956db7a86ea1b6ea998b9ca76f787a514ef92f18886a7a2233978b3e` |
| checks/replay_gate_confinement.py | `4bed2ea4aad8c7c6ec20ec4eb6c65bbc3dfa8941522cb65e4d90ec11875e27d2` |
| checks/replay_image_confinement.py | `f11632b962d408124064b2b37e4172266986afe787dde413bfaa117c9a203d20` |
| checks/replay_localization.py | `0f11d468c7faa72d9a58e6fd2817a3e8b600cfba5d936ecce1b16e0a3bcb21f8` |
| checks/replay_all.py | `b9101105198702c769ee8ef0952b49bc2469526294e5db1e01a6e74c84cd9373` |
| computations/gate-confinement-001/results.json | `e0e0444399f77b2f722d66fdda82dd5f7244dd7efaa8f18f6c4d90fff487b98e` |
| computations/image-confinement-001/results.json | `d4d2bc323fe1809ed4a0e6a7361c56293afc870c85d366c1e8c980c213c1e153` |
| computations/quadratic-cover-001/results.json | `36485f037f25c697ac20cbc2dbc059e96dbcc488eb0c2aa809013d3b4af3f26d` |
| computations/localization-replay-001/results.json | `355ba5692ff091d214e9841914c1fcfb27250664640d56eb03308fab99b084cb` |
| computations/cover-replay-001/results.json | `114b6d5c92ea6b357b367e2945670590d1c4102fbff08ea76966b7520dcde05c` |
