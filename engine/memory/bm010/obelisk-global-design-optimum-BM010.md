# BM-010 — The unique global design optimum is asymmetric

**Date:** December 10, 2026. **Review provenance:** adversarial self-review.

## Result

The global design problem for the declared finite common-three-state experiment is closed, relative to the accepted, pinned predecessor theorems. The unique maximizing design is

\[
\boxed{
a_*=0.7603085813364849986094160176674760893\ldots,\qquad
b_*=0.7593630840977072679027015900306061956\ldots,\qquad
\lambda_*=\tfrac12.
}
\]

It lies on \(a_*b_*=1/\sqrt3\). Its exact distance from the unrestricted common-three-state model is

\[
\boxed{\epsilon_*=0.0048587630212420558143456038608474777494\ldots.}
\]

The decimals describe uniquely certified algebraic quantities; they are not their exact definitions. The root equations and isolating intervals are specified below and in the archived JSON certificate.

The proof also classifies every best three-state simulator at the maximizing design. Up to latent-state permutation and simultaneous reversal of the signed preparations and readout, there are exactly two: the known exact construction and its stationary preparation/readout dual. No common stationary distribution, centering, reversibility, or transition zero pattern is assumed for competing models.

A quantitative result strengthens uniqueness. Put \(c=1/\sqrt3\),
\(L=\max(a,c)\), and \(U=\min(1,c/b)\). Throughout the full allowed design domain,

\[
\boxed{
\epsilon_*-d(a,b,\lambda)
\ge (1-2\lambda)\epsilon_*
+\frac{\lambda}{25000}
\max\{(L-a_*)^2,(U-a_*)^2\}.
}
\tag{1}
\]

The right side vanishes only at \((a_*,b_*,1/2)\). The constants are certified conservative bounds, not claimed sharp.

This is a computer-assisted mathematical result. Every new load-bearing numerical certificate replays using only the Python standard library, with outward integer intervals or exact rational arithmetic. It is self-reviewed; it has not received independent peer review or formal verification. Literature priority is not assessed here.

## 1. The precise experiment and optimization

There are four preparation labels \(+X,-X,+Z,-Z\), three gate words \(I,A,B\), and two binary probes. Thus the data consist of 24 plus-outcome probabilities. Let

\[
S_0=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
S_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\]

and let \(u_i\) run over \(e_X,-e_X,e_Z,-e_Z\). The target table is

\[
p^*_{igj}=\frac{1+\lambda u_i L_g^{\mathrm{target}}e_j}{2},
\qquad
(L_I^{\mathrm{target}},L_A^{\mathrm{target}},L_B^{\mathrm{target}})
=(I,aS_0,bS_1).
\]

A common-three-state explanation has arbitrary nonnegative row-stochastic

\[
P\in\mathbb R^{4\times3},\qquad U,V\in\mathbb R^{3\times3},
\qquad Q\in[-1,1]^{3\times2},
\]

and predicts the three tables

\[
\frac{1+PQ}{2},\qquad\frac{1+PUQ}{2},\qquad\frac{1+PVQ}{2}.
\]

Define \(d(a,b,\lambda)\) as the minimum maximum absolute error over these 24 probabilities. The stochastic parameter set is compact, so the minimum is attained. Degenerate preparations, readouts, and transitions remain allowed. All persistent information resources count toward the three-state model; there is no uncounted shared state selecting different models.

The design problem is

\[
\max\{d(a,b,\lambda):0<a,b\le1,\ ab\le1/\sqrt3,\ 0<\lambda\le1/2\}.
\tag{2}
\]

The new theorem solves (2). It does not identify the entire function \(d\) at every other design, increase the number of gate words, or change the allowed memory resources.

## 2. The exact maximizing point

On the product boundary write \(b=c/a\). Define

\[
C_0=\begin{pmatrix}1+r&h\\-r&1+r\end{pmatrix},\quad
C_A=(a-r)S_0-rS_1,\quad
C_B=-rS_0+(b-r)S_1.
\]

The physical response maps are \(L_A=C_0^{-1}C_A\) and \(L_B=C_0^{-1}C_B\). Multiplication order matters. Let

\[
R(t)=I-L_A-t(L_B-L_A),
\]

and choose its determinant roots \(t_0<0<1<t_1\). Set \(R_i=R(t_i)\),
\(\beta=\operatorname{tr}R_0\), and \(\alpha=\operatorname{tr}R_1\). The branch equations are

\[
F=\operatorname{tr}(R_0R_1)-1=0,
\]

\[
G=\beta(C_0)_{11}-(C_0R_0)_{11}
-\frac{2(\beta-1)}{\alpha-1}=0.
\]

The stationary equation is

\[
H=F_aG_h-G_aF_h=0.
\]

The accepted BM-007 certificate isolates one root of \(F=G=H=0\), with

\[
r_*=0.0194350520849682232573824154433899109976\ldots,
\quad
h_*=0.0172512846099947227285672343270636124048\ldots.
\]

The exact value in the theorem is \(\epsilon_*=r_*/4\). Readable outward enclosures are

| Quantity | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| \(a_*\) | 0.760308581336484998 | 0.760308581336484999 |
| \(b_*\) | 0.759363084097707267 | 0.759363084097707268 |
| \(\epsilon_*\) | 0.004858763021242055 | 0.004858763021242056 |

The full rational intervals, whose common denominator is \(10^{85}\), are in `inputs/bm7-local-certificate.json`, case `stationary_design`. Their widths are much smaller than the display intervals.

BM-007 reconstructs exact admissible \(P,Q,U,V\) whenever \(F=G=0\) and the stated strict regime conditions hold. Its saturated entries follow from algebraic identities, including \(P_{-X,0}=0\), \(Q_{0X}=1\), and the six transition zeros. They are not obtained by clipping numerical values. With \(0<h<r\), the construction's error is exactly \(r/4\).

The stationary dual of this construction uses its known positive stationary row \(\pi\):

\[
P^*_{\pm k,j}=\pi_j(1\pm Q_{jk}),\quad
Q^*_{jk}=\frac{P_{+k,j}-P_{-k,j}}{2\pi_j},\quad
T_g^*=\Pi^{-1}T_g^T\Pi.
\]

It transposes \(C_0\) and preserves the symmetric \(C_A,C_B\). The construction supplies the second center. We never apply this formula to an arbitrary nonstationary competitor.

## 3. How the global proof is organized

Two distinct obligations suffice:

1. Prove the unrestricted model distance at the exact stationary design is \(\epsilon_*\).
2. Construct an admissible model with strictly smaller error at every other allowed design.

For the second obligation, an upper envelope is sufficient. We do not need to prove a sharp simulator lower bound at every parameter value. This distinction makes the global design proof much smaller than a complete solution of the minimax curve.

BM-006 already supplies coordinatewise monotonicity, response scaling, and an exact construction bank excluding the distant portions of the product boundary. The remaining interval is \([0.754,0.766]\). The new work proves the first obligation at the peak and a single strictly concave admissible branch over that entire remaining interval.

## 4. Global localization at unequal gate strengths

Fix the peak target, let \(R\) be the rational upper endpoint of its certified \(r_*\), and consider an arbitrary model with error at most \(R/4\). At \(\lambda=1/2\), put \(W=P_+-P_-\), \(C_g=WT_gQ\). Each contrast error is at most \(R\).

The unequal-strength determinant bound replaces the balanced scalar expression by

\[
K=\begin{pmatrix}
a^2-2aR+2R^2&-R(a+b)+2R^2\\
-R(a+b)+2R^2&b^2-2bR+2R^2
\end{pmatrix}.
\]

Write

\[
D=(1+R)^2+R^2,\quad \mu=\lambda_{\min}(K),\quad
\Delta=D/2-\mu,\quad g=\mu/D.
\]

For a unit direction \((u,v)\), set \(p=|u|\), \(q=|v|\), and \(\ell=p+q\). If \(ap,bq\ge R\ell\), the entry box gives

\[
-\det(uC_A+vC_B)
\ge(ap-R\ell)^2+(bq-R\ell)^2
=(p,q)K(p,q)^T\ge\mu.
\]

If either coordinate is smaller, both cannot be smaller because \(\min(a,b)>2R\). The complementary box formula gives

\[
-\det(uC_A+vC_B)
\ge\min(a,b)^2-2\sqrt2\max(a,b)R>D/2.
\]

The last comparison is checked with exact intervals. The identity contrast box gives \(\det C_0>0\) and \(\det C_0\le D\). Thus the quotient Gram matrix satisfies \(G_{\mathrm{Gram}}\succeq gI\).

The accepted stochastic Gram theorem gives \(\lambda_{\min}(G_{\mathrm{Gram}})\le1/2\). The accepted common-face theorem then bounds the sum of six transition entries by

\[
\kappa=1-\sqrt{4g-1}.
\]

The theorem's strict hypothesis \(g>2-\sqrt3\) is verified. Individual gate bounds and the same-sign tangent test force the cross Gram coefficient to be negative. Therefore the minimizing Gram direction has \(u,v>0\). No gate-exchange symmetry enters this step.

For that direction, let \(d_0=|u-v|\), \(k=-K_{12}>0\), and
\(B_0=D/2-(K_{11}+K_{22})/2-K_{12}\). Then

\[
kd_0^2-\frac{|K_{11}-K_{22}|}{\sqrt2}d_0\le B_0.
\]

Its positive quadratic root supplies a uniform lower bound \(m_0\) on both coordinates. The minimum determinant factors are at least
\(n_0=\min(a,b)m_0-\sqrt2R>0\). If \(H_{\mathrm{def}}\) is the sum of the eight nonnegative gated contrast deficits, expansion of the determinant gives

\[
H_{\mathrm{def}}\le\frac{\Delta}{n_0m_0}.
\]

All remaining product terms in that expansion are nonnegative. A second finite eigenvector estimate improves this bound. The same argument yields \(\det C_0\ge2\mu\), small identity diagonal deficits, opposite identity off-diagonal signs, and separate trace bounds for the two strengths. The mean and stationarity estimates retain their exact residual terms.

Representative outward readable bounds are

| Quantity | Certified bound |
| --- | ---: |
| Gram lower bound \(g\) | \(>0.499971642672099\) |
| Total six-entry transition leakage | \(<0.000056716264168\) |
| Total eight-entry gated contrast deficit | \(<0.000084097007106\) |
| Total averaged-preparation stationarity drift | \(<0.000222796373405\) |

The complete formulas and exact constants are in `ASYMMETRIC-CONTACT-LEMMA.md` and `computations/asymmetric-contact-001/results.json`. Unequal strengths are retained throughout; replacing both by a single balanced value would not establish these bounds.

## 5. Exhaustive model regions and exact lower bound

The global contact bounds feed the accepted gate-confinement identities. After a latent permutation, write either gate as

\[
T=\begin{pmatrix}1-x-e&e&x\\f&1-y-f&y\\z&1-z-d&d\end{pmatrix}.
\]

The small entries across both gates have total at most \(\kappa\). Opposite quotient tangent signs separate the two gate imbalances. The averaged preparation's exact stationarity residual equations then bound its distance from the uniform row and refine all gate entries. Eight finite interval steps suffice; no limiting convergence assumption is used.

Next, use the exact affine response equations

\[
T_gQ=QL_g+\mathbf1 t_g.
\]

Translations \(t_g\) are bounded rather than set to zero. For each of the two identity-skew orientations, choose its corresponding exact center and write
\(Q=\alpha Q_*+E\), with \(E_{0X}=0\). Rational linear combinations of the intertwining equations bound the five remaining coordinates of \(E\), including every residual of the proposed left inverse. An exact preparation/readout reversal makes \(\alpha\ge0\); nonnegativity of the minus-X preparation supplies a strictly positive lower bound on \(\alpha\). Barycentric identities then bound all coordinates of \(P,Q,UQ,VQ\).

This produces two globally exhaustive coarse boxes in the 30 image coordinates. Approximate common stationarity is a conclusion of the inequalities, not a restriction on competitors. The two exact stationary models serve only as centers.

In this response-image chart, preparation probabilities and triangle-membership constraints are quadratic. A lifted linear relaxation contains every genuine model in each coarse box. All product bounds, multiplied row sums, shared deficit budgets, signed area bounds, gate-entry bounds, and coefficient-rounding errors are included.

For a linear relaxation \(Az\le b\), \(Ez=d\), \(L\le z\le U\), every rational \(w\ge0\) and rational \(\nu\) give

\[
c^Tz\ge\min_{L\le z\le U}(c+A^Tw+E^T\nu)^Tz-w^Tb-\nu^Td.
\]

Numerical LP results propose the weights. Exact integers evaluate the bound, including the full dual residual. The complete cover needs 228 accepted rational certificates, two passes for each of two roots, and no subdivisions.

| Region | Rational certificates | Final maximum coordinate distance from center |
| --- | ---: | ---: |
| Original center | 114 | \(<0.000915949326665\) |
| Preparation/readout dual center | 114 | \(<0.000925531786279\) |

Both are strictly inside radius \(1/1000\). At the asymmetric centers, new quadratic secant certificates prove that every admissible model in those boxes has error at least \(\epsilon_*\), with equality only at its center. Corrected inequality multipliers are uniformly positive, greater than \(0.000049724734499\) and \(0.000081046391134\), respectively. Their selected secant matrices remain invertible throughout the boxes. The epigraph error coordinate needs no radius bound because it has zero Hessian.

Hence every competitive model has error at least \(\epsilon_*\). The known construction attains it, proving

\[
d(a_*,b_*,1/2)=\epsilon_*.
\]

Equality fixes the image point. Its response triangle is nondegenerate, so barycentric reconstruction fixes \(U,V\) uniquely. This gives the two-center equality classification.

## 6. A continuum upper envelope across every remaining design

The interval \([0.754,0.766]\) is partitioned into 60 closed slabs of width \(1/5000\). Each slab is a continuum certificate, not a sampled root calculation.

For \(f=(F,G)\), \(y=(r,h)\), a slab \(A\), rational midpoint \(a_0\), rational anchor \(y_0\), root box \(Y\), and rational matrix \(C\), use the fixed-point map

\[
T_a(y)=y-Cf(a,y).
\]

For every \(a\in A\), its image on \(Y\) is enclosed by

\[
y_0-Cf(a_0,y_0)-Cf_a(A,y_0)(A-a_0)
+(I-Cf_y(A,Y))(Y-y_0).
\]

Strict inclusion inside \(Y\), together with a derivative norm below one, proves a unique root for every parameter in the slab. The method is the standard interval Newton/Krawczyk fixed-point approach; the parameter-uniform bound and gluing obligations are proved here. See *Interval Krawczyk and Newton method*, February 20, 2007, Section 2, for methodological background: https://ww2.ii.uj.edu.pl/~zgliczyn/cap07/krawczyk.pdf.

All 60 anchors are checked to be exact slab midpoints. When root enclosures are refined, derivative bounds use the hull with \(y_0\), so the mean-value segment remains in the derivative domain. At every shared endpoint, one root enclosure lies inside the adjacent slab's uniqueness box. All 59 joins pass, producing one analytic branch.

Implicit derivatives include the dependence \(b=c/a\). With \(J=f_y\) and \(v=(1,r',h')\),

\[
y'=-J^{-1}f_a,\qquad
y''=-J^{-1}\begin{pmatrix}v^T\nabla^2Fv\\v^T\nabla^2Gv\end{pmatrix}.
\]

Every slab verifies \(0<h<r\), all nonsaturated model entries and readout bounds, and the reconstruction's strict regime conditions. Its saturated entries follow from the exact \(F=G=0\) identities. Thus

\[
d(a,c/a,1/2)\le r(a)/4
\quad\text{for every }a\in[0.754,0.766].
\]

The common second-derivative enclosure lies inside the readable interval
\([-1.035502,-0.862168]\). In particular,

\[
r''(a)<-\frac{431}{500}<0
\]

throughout the entire central interval. The pinned \(F=G=H=0\) root belongs to the slab with index 31, so uniqueness identifies it with this branch and \(r'(a_*)=0\). Strict concavity makes \(r(a_*)\) its unique maximum.

Combining the upper envelope with the already-proved exact distance at the peak excludes every other central design. This step does not assert that \(d(a,c/a,1/2)=r(a)/4\) away from \(a_*\).

## 7. Closing the full domain and obtaining the gap

The accepted BM-006 exact construction bank gives

\[
d(a,c/a,1/2)\le B
\quad\text{on }[c,0.754]\cup[0.766,1],
\]

where

\[
B=\frac{1165775747724296819970738526948388924237}
{240000000000000000000000000000000000000000}.
\]

This is a continuous rectangle-cover argument with a separate irrational-endpoint patch. It is an accepted pinned predecessor result, not a claim inferred from the new 60 central slabs. Exact comparison gives \(B<\epsilon_{\mathrm{balanced}}<\epsilon_*\).

Twice integrating the central curvature bound gives

\[
\epsilon_*-d(a,c/a,1/2)
\ge\frac{431}{4000}(a-a_*)^2
\qquad(0.754\le a\le0.766).
\tag{3}
\]

For the exterior, exact arithmetic verifies

\[
\epsilon_*-B>
\frac1{50000}\max\{(a_*-c)^2,(1-a_*)^2\},
\]

with a positive comparison margin greater than \(2.15032867200495\times10^{-7}\). Therefore

\[
\epsilon_*-d(a,c/a,1/2)\ge\frac{(a-a_*)^2}{50000}
\qquad(c\le a\le1).
\tag{4}
\]

For general \((a,b,\lambda)\), both boundary points \((L,c/L)\) and \((U,c/U)\) dominate \((a,b)\) coordinatewise. The accepted monotonicity and response scaling give

\[
d(a,b,\lambda)
\le2\lambda\min\{d(L,c/L,1/2),d(U,c/U,1/2)\}.
\]

Applying (4) yields (1). These monotonicity operations work for uncentered models: the gate contraction mixes the original transition with a reset to the average actual preparation, whose output error is bounded from the identity data. Response scaling multiplies \(Q\) by \(2\lambda\).

If \(d(a,b,\lambda)=\epsilon_*\), (1) first forces \(\lambda=1/2\), then \(L=U=a_*\). Since \(c<a_*<1\), this means \(a=a_*\) and \(b=c/a_*\). This proves full-domain uniqueness, including the cases \(a=1\) or \(b=1\).

## 8. What was falsified or repaired

The balanced design is globally suboptimal in the full design family. Its exact distance is

\[
\epsilon_{\mathrm{balanced}}
=0.0048587366156723324009970307704548062567\ldots,
\]

so the improvement is

\[
\epsilon_*-\epsilon_{\mathrm{balanced}}
=2.6405569723413348573090392671492660022\ldots\times10^{-8}.
\]

That is about \(0.000543466\%\) relative improvement. The proof establishes a small but strict asymmetry. It does not support a large practical-performance claim.

Simply transporting the balanced local multipliers to the asymmetric center failed the exact positivity test in both orientations. Those failed runs remain in the archive. Recomputing the proposals at the correct centers produced strict exact certificates. A failed multiplier proposal was a failed proof attempt, not a counterexample to the theorem.

The audit found two stale descriptive labels in copied scripts: the gate script's opening docstring says balanced, and the historical dual local result's claim string says balanced. Their executed root indices, target strengths, and matrices use the asymmetric stationary design. The original records are preserved; the new exact replay corrects the dual claim metadata and records the distinction explicitly.

The final replay adds an explicit check of all parameter-anchor midpoints. This makes a necessary mean-value segment hypothesis directly executable. All 60 checks pass; no numerical or theorem value changed.

## 9. Verification and remaining scope

Run from the extracted `obelisk-global-design` directory:

```bash
python -S -B checks/replay_all_v2.py
```

The replay checks checkpoint hashes when present, verifies byte identity of the 13 reused interval/reconstruction source nodes, and replays eight proof tasks. It verifies both local secant certificates, the unequal-strength contact constants, eight gate-confinement steps, both image regions, all 228 rational LP bounds, all 60 uniform branch slabs, all 59 joins, and the exact global-gap comparisons. Python site packages are disabled. Floating-point displays do not decide any sign or proof inequality.

The analytic proof leaves are audited separately in `PROOF-AUDIT.md`. A successful replay checks the computation; it does not independently re-prove those lemmas or the accepted predecessor theorems. The archived checkpoints pin the prior results. Failed discovery attempts are retained as failed attempts.

The resulting mathematical statement is an exact finite memory separation, a complete classification of its closest three-state simulators at the optimal target, and a unique globally best design within the declared family, with a quantitative loss away from that design.

The full minimax curve away from the peak, larger memory dimensions, additional gate words, independent review, and publication priority remain separate questions. The present result does not by itself establish empirical forecasting utility or universality of the Obelisk geometry.
