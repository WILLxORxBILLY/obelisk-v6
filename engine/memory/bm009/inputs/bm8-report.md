# BM-008 — Quantitative rigidity before global minimax

**Date:** December 10, 2026.  
**Review provenance:** mathematical derivation and self-review, with exact arithmetic certificates. This is not an independent referee report.  
**Status:** new global necessary bounds and two enlarged exact local exclusion regions; global optimality remains open.

## 1. What was established

The main advance is a quantitative connection between an observable approximation error and the hidden structure of every competitive three-state simulator.

Previously, the exact equality case forced a common transition pattern, centered preparation pairs, and a common stationary distribution. Those were equality statements. An unrestricted competitor away from equality could not be assumed to possess any of them.

This pass establishes an explicit stability version. At the balanced full-strength design, every model matching or improving the BM-007 construction must have:

| Quantity | Rigorous upper bound, rounded outward |
| --- | ---: |
| Total mass in six transitions outside one common support pattern | (4.037945\times10^{-5}) |
| Total normalized deficit of the eight gated contrast entries | (5.827424\times10^{-5}) |
| Sum of the absolute gated pair means | (2.913712\times10^{-5}) |
| Norm of the average initial response mean | (3.190237\times10^{-5}) |
| Combined latent drift of the averaged preparation under both gates | (1.566391\times10^{-4}) |
| Latent distance between the two preparation-pair midpoints | (4.195931\times10^{-5}) |

The quantities have different normalizations. The contrasts are divided by the preparation strength; the pair means are response expectations in ([-1,1]); the last two rows are latent (\ell^1) norms. They are not all probability errors in the same units.

The geometric support estimate is sharp near its extremal endpoint. The complete argument also proves a general linear-stability corollary for each fixed (1/\sqrt2<s\le1): the support mass, contrast deficits, and latent stationarity defects are (O_s(R-r_s)), where (R=2\epsilon/\lambda). Exact centering and stationarity are conclusions at equality, and approximate conclusions near equality.

The second advance is an exactly equivalent quadratic formulation of the full simulator problem. It yields rigorous strict exclusion boxes of coordinate radius (10^{-3}) around both the BM-007 balanced construction and its preparation/readout dual. All competitors inside these boxes are unrestricted: their gates may be nonstationary, their preparations may have nonzero pair means, and their previously zero transitions may become positive.

**What remains unproved:** the global bounds do not yet place every competitive response triangle inside these certified boxes. In particular, response-triangle orientation, shape, and scale have not been globally covered. The global minimax bracket therefore remains

\[
\frac{r_s}{4}<d(s,s,1/2)\le\epsilon_*,\qquad s=3^{-1/4},
\]

where

\[
\frac{r_s}{4}\approx0.0048573989488512367,
\qquad
\epsilon_*\approx0.004858736615672332401.
\]

The left strict inequality is the earlier BM-006 capacity result. The right endpoint is the BM-007 certified construction. This pass strengthens structural control and local exclusion; it does not claim a smaller numerical global bracket.

## 2. The unrestricted model and conventions

There are four preparations (+X,-X,+Z,-Z), three operations (I,A,B), and two readouts (X,Z). The 24 plus-outcome probabilities of a common three-state model are

\[
\frac{1+PQ}{2},\qquad
\frac{1+PUQ}{2},\qquad
\frac{1+PVQ}{2}.
\]

Here (P\in\mathbb R^{4\times3}), (U,V\in\mathbb R^{3\times3}) are nonnegative and row stochastic, and (Q\in[-1,1]^{3\times2}). No hidden resource outside these three states is free.

The balanced target response maps are

\[
I,
\qquad sS_0,
\qquad sS_1,
\qquad
S_0=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\quad
S_1=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]

For preparation strength (\lambda), the target response expectation is (\lambda u_iL_g e_c). Set

\[
W_k=\frac{P_{+k}-P_{-k}}{2\lambda},
\qquad C_g=WT_gQ.
\]

If every probability error is at most (\epsilon), every normalized contrast entry differs from its target by at most (R=2\epsilon/\lambda). At (\lambda=1/2), (R=4\epsilon).

The physical response maps and observable quotient matrices use different multiplication orders:

\[
L_g=C_0^{-1}C_g,
\qquad M_g=C_gC_0^{-1}.
\]

They are simultaneously similar. Neither order can be substituted for the other when reconstructing a model.

Define

\[
q(M)=\tfrac12\operatorname{tr}(M^2)-\tfrac14(\operatorname{tr}M)^2,
\qquad
G=\begin{pmatrix}A&C\\C&B\end{pmatrix},
\]

where (A=q(M_A)), (B=q(M_B)), and

\[
C=\tfrac12\operatorname{tr}(M_AM_B)
-\tfrac14\operatorname{tr}(M_A)\operatorname{tr}(M_B).
\]

The predecessor results give, for the declared small-error regime,

\[
\frac{(s-2R)^2}{(1+R)^2+R^2}I\preceq G,
\qquad \lambda_{\min}(G)\le\frac12.
\]

These are unrestricted stochastic statements. Their application here does not assume the conclusion being investigated.

## 3. Sharp localization to one common transition pattern

### Theorem

Let (D_\triangle) be a centered regular triangle of unit circumradius, with vertices (n_1,n_2,n_3). For (x,y\in D_\triangle), put (S=[x,y]) and

\[
w_i(v)=\frac{1+2n_i\cdot v}{3}.
\]

If

\[
S^TS\succeq gI,
\qquad 2-\sqrt3<g\le\frac12,
\]

then

\[
\boxed{\min_i\bigl(w_i(x)+w_i(y)\bigr)
\le\frac{1-\sqrt{4g-1}}3.}
\]

For arbitrary nonnegative row-stochastic (3\times3) gates, the fixed quotient-coefficient triangle gives

\[
G\succeq gI
\quad\Longrightarrow\quad
\boxed{\min_i\operatorname{tr}\bigl(P_i(U+V)\bigr)
\le1-\sqrt{4g-1},}
\]

where (P_i) are the three transposition matrices. Relabeling latent states turns the minimizing trace into

\[
U_{12}+U_{21}+U_{33}+V_{12}+V_{21}+V_{33}.
\]

Thus both gates must share the same nearly excluded transitions. The conclusion is about the sum of all six entries, not a separate allowance of that size for each entry.

### Proof

Put (m=(x+y)/2), (d=(x-y)/2), (z_i=n_i\cdot m), and (q_i=n_i\cdot d). Triangle membership gives

\[
|q_i|\le\frac12+z_i.
\]

Since the singular values of the square matrix (S) are at least (\sqrt g),

\[
\frac g2\le z_i^2+q_i^2
\le z_i^2+\left(\frac12+z_i\right)^2.
\]

Each (z_i) must consequently lie on one of two branches:

\[
z_i\le-\frac{1+\sqrt{4g-1}}4
\quad\text{or}\quad
z_i\ge-\frac{1-\sqrt{4g-1}}4.
\]

Suppose all three lie on the second branch and write (\eta=(1-\sqrt{4g-1})/4). Then (m\in2\eta D_\triangle), hence (\|m\|\le2\eta). But the Rayleigh quotient in the direction ((1,1)/\sqrt2) gives (g\le2\|m\|^2\le8\eta^2). This contradicts (g>2-\sqrt3). Therefore one index is on the first branch, which gives the claimed barycentric bound.

For stochastic gates, write the traceless quotient blocks as

\[
\begin{pmatrix}x_T&y_T+z_T\\y_T-z_T&-x_T\end{pmatrix}.
\]

Their symmetric coefficient vectors lie in the fixed triangle, their barycentric weights satisfy (w_i(s_T)=\operatorname{tr}(P_iT)/3), and (G=S^TS-zz^T\preceq S^TS). This proves the stochastic consequence.

### Sharpness and the excluded threshold

Take (n_3=(1,0)), (n_1=(-1/2,\sqrt3/2)), (n_2=(-1/2,-\sqrt3/2)). For (0\le\tau\le1/100), set

\[
x=(1-\tau)n_1+\tau n_3,
\qquad
y=pn_1+(1-p)n_2,
\qquad p=2\tau-\frac32\tau^2.
\]

The rows of (S) are orthogonal and

\[
\lambda_{\min}(S^TS)=g(\tau)
=\frac12-\frac32\tau+\frac94\tau^2.
\]

The other squared singular value exceeds this by

\[
\frac{(3\tau^2-6\tau+2)(9\tau^2-6\tau+2)}4>0.
\]

The smallest combined barycentric weight is (\tau), and (1-\sqrt{4g(\tau)-1}=3\tau). Convex combinations of the corresponding transpositions give symmetric, doubly stochastic gates attaining equality. This proves sharpness near (g=1/2).

The strict threshold matters. At (g=2-\sqrt3), choose (c=(\sqrt3-1)/2), (x=(c,c)), (y=(c,-c)) in the triangle with a vertex at ((1,0)). Then (S^TS=gI), but the minimum combined weight is ((3-\sqrt3)/3), exceeding the proposed right side ((\sqrt3-1)/3). The theorem is not asserted at that endpoint.

## 4. The full table fixes the cross sign

Let

\[
D=(1+R)^2+R^2,
\quad \Delta=D/2-(s-2R)^2,
\quad A_0=(s^2-2sR)/D.
\]

For the balanced competitive error box, (A,B\ge A_0>1/2). After the common support pattern is identified, the normal coefficients of the two gates lie in

\[
[-1/2,-1/2+\kappa/2],
\qquad\kappa=1-\sqrt{4g-1}.
\]

Their tangential coefficients have absolute value at least (\sqrt{A_0-1/4}) and at most (\sqrt3/2). If the tangential signs agreed, the ((1,-1)/\sqrt2) Rayleigh quotient would be at most

\[
\frac12\left[(\kappa/2)^2+
\left(\sqrt3/2-\sqrt{A_0-1/4}\right)^2\right].
\]

The exact bound is below (0.057725), whereas (G\succeq gI) with (g>0.4999798). Thus the signs are opposite. The elementary reverse Lorentz inequality then gives

\[
\boxed{C\le\frac14-\sqrt{(A-1/4)(B-1/4)}<0.}
\]

This is a necessary inequality in the localized regime. It is stronger there than the older general trace bound. It is not asserted for every stochastic pair outside that regime.

The negative cross term permits the minimizing Gram eigenvector to be chosen with both components positive. That sign is what fixes the favorable contrast corners in the next step.

## 5. One shared budget controls all eight gated deficits

Write the contrasts as

\[
C_A=\begin{pmatrix}s-R+a_1&-R+a_2\\-R+a_3&-s+R-a_4\end{pmatrix},
\quad
C_B=\begin{pmatrix}-R+b_1&s-R+b_2\\s-R+b_3&R-b_4\end{pmatrix},
\]

with all eight deficits nonnegative. Let (H=\sum a_i+\sum b_i).

For the unit minimum eigenvector ((u,v)>0), the one-small-coordinate case of the determinant estimate is excluded by (s^2-3sR>D/2). In the remaining case,

\[
(u-v)^2\le\frac{\Delta}{2R(s-R)}=:\delta_0.
\]

If (m=(\sqrt{2-\delta_0}-\sqrt{\delta_0})/2), both components are at least (m). Every factor in the determinant expansion has minimum at least (n=sm-\sqrt2R>0). The linear increase in the negative determinant is at least (nmH), and all additional product terms are nonnegative. Hence

\[
H\le\frac{\Delta}{nm}.
\]

This is a total budget, not eight unrelated bounds.

There is a useful bootstrap. Write

\[
C_0=\begin{pmatrix}1+R-d_1&o\\p&1+R-d_2\end{pmatrix}.
\]

The same determinant argument gives

\[
d_1+d_2\le J:=\frac{2\Delta}{1-R},
\qquad op<0,
\qquad |o+p|\le K:=\frac{2\Delta}{R},
\]

and

\[
R-K\le|o|,|p|\le R.
\]

The two trace bounds are

\[
T_A=\frac{(s-R)J+RK+(1+R)H}{2(s-2R)^2},
\quad
T_B=\frac{RJ+(s-R)K+(1+R)H}{2(s-2R)^2}.
\]

Also

\[
|A-B|\le E:=
\frac{(s-R)H+H^2/4}{2(s-2R)^2}
+\frac{\max(T_A,T_B)^2}{4}.
\]

Since (-C\ge A_0-1/2), the exact eigenvector formula gives the improved estimate

\[
(u-v)^2\le\frac{E^2}{8(A_0-1/2)^2}.
\]

One finite bootstrap reduces the total deficit bound from (6.060143\times10^{-5}) to (5.827424\times10^{-5}). No iterative convergence or optimizer result is used in that conclusion.

The identity off-diagonals must have opposite signs, with magnitudes between (0.01727498935) and (0.01943494647). Both orientations remain part of the global problem.

## 6. Centering and common stationarity become quantitative conclusions

Define the pair midpoint (\pi_k=(P_{+k}+P_{-k})/2) and its response mean (m_{kg}=\pi_kT_gQ). The exact shared probability-error budget is

\[
|m_{kgc}|+\lambda|(C_g)_{kc}-(L_g^{\rm target})_{kc}|
\le2\epsilon.
\]

Thus the eight gated means have total absolute value at most (\lambda H).

Let (m_0=(m_{XI}+m_{ZI})/2), (n_0=(m_{XI}-m_{ZI})/2), and

\[
K_0=\frac{1+2R}{2(s-2R)^2},
\qquad
K_{\rm inv}=\frac{(s+H)(1+2R)}{s^2-2sR}.
\]

These bound the relevant inverse matrix norms. The exact identity

\[
2n_0=(m_{Xg}-m_{Zg})L_g^{-1}
\]

holds for each gate. Using whichever gate has the smaller deficit budget gives

\[
\|n_0\|_1\le\lambda K_{\rm inv}H/4,
\qquad
\|m_0\|_1\le\lambda J+\lambda K_{\rm inv}H/4.
\]

Now let (\pi=(P_{+X}+P_{-X}+P_{+Z}+P_{-Z})/4). The exact zero-sum reconstruction identity is

\[
\pi T_g-\pi=(\bar m_g-m_0)C_0^{-1}W.
\]

Consequently,

\[
\boxed{
\|\pi U-\pi\|_1+\|\pi V-\pi\|_1
\le K_0\left[\frac{(1+K_{\rm inv})H}{2}+2J\right].}
\]

Likewise,

\[
\|\pi_X-\pi_Z\|_1\le K_0K_{\rm inv}H/2.
\]

These inequalities account for nonstationary and noncentered competitors. They do not remove those competitors by assumption, and their small positive bounds cannot be replaced by exact zeros.

## 7. A general linear-stability corollary

For any fixed (1/\sqrt2<s\le1), write

\[
r_s=\frac{4s+1-\sqrt{4s^2+8s+7}}6.
\]

All the strict hypotheses above hold for (R\ge r_s) sufficiently close to (r_s). Indeed, at (R=r_s),

\[
g=1/2,
\quad A_0=1/2+\frac{r_s}{s-2r_s}>1/2,
\quad s^2-3sr_s-D/2=r_s(s-4r_s)>0.
\]

Putting (e=R-r_s) gives the exact identity

\[
\Delta(R)=\sqrt{4s^2+8s+7}\,e-3e^2.
\]

The geometric leakage is (2\Delta/D+O_s(\Delta^2)). The first deficit estimate is (O_s(\Delta)); the bootstrap makes ((u-v)^2=O_s(\Delta^2)), yielding

\[
H=\frac{2\Delta}{s-2r_s}+O_s(\Delta^2).
\]

The initial-mean and stationarity estimates then have the same linear order in (e). Constants depend on (s); no uniform bound as (s\downarrow1/\sqrt2) is claimed. The proof of this corollary is in `LINEAR-STABILITY-COROLLARY.md`.

This is the generalization obtained in this pass: the equality geometry controls approximate representations through explicit error bounds. The support estimate has a sharp leading behavior; the other constants are sufficient bounds and are not claimed optimal.

## 8. The exact quadratic formulation

Define (Q_A=UQ) and (Q_B=VQ). Replace gate matrices by these response images and use coordinates

\[
x=(P,Q,Q_A,Q_B,\epsilon).
\]

There are 31 scalar coordinates and four preparation row-sum equalities. The probabilities are bilinear in (P,Q_g). If (Q) is a nondegenerate triangle, a gate is a nonnegative row-stochastic matrix exactly when each row of its image lies in that triangle. The gate matrix is uniquely reconstructed by barycentric coordinates.

Triangle membership is expressed by three signed area inequalities for each image row. These are quadratic. Thus all probability and gate constraints in this chart are quadratic, and the chart retains the full model rather than adding a centering or stationarity restriction.

At the BM-007 construction, 30 inequalities are active: 22 probability-error contacts, one zero preparation coordinate, one readout bound, and six zero-transition area numerators. Their Hessians are constant rational matrices.

For active slacks (g_i), a displacement (h=x-x_*) obeys the exact identity

\[
g_i(x)=\left(\nabla g_i(x_*)+\tfrac12H_i h\right)h.
\]

This enables a direct secant-multiplier certificate. For every allowed displacement, the certificate constructs positive inequality multipliers and unrestricted equality multipliers representing the error-coordinate gradient. Therefore

\[
\epsilon-\epsilon_*=\sum_i\mu_i g_i(x)\ge0.
\]

The relevant secant matrix has full rank, so equality forces (x=x_*).

## 9. Two exact strict exclusion boxes

The computation certifies this statement for the original construction and its exact preparation/readout dual:

> If every coordinate of (P,Q,UQ,VQ) differs from the corresponding center coordinate by at most (1/1000), every admissible unrestricted model has error at least (\epsilon_*). Equality forces that center model.

No radius restriction is needed on the epigraph error coordinate. The response triangles remain nondegenerate throughout both boxes.

| Certificate | Original center | Dual center |
| --- | ---: | ---: |
| Model-coordinate radius | (1/1000) | (1/1000) |
| Certified positive multiplier lower bound | (>4.85718925\times10^{-5}) | (>7.83125683\times10^{-5}) |
| Triangle area throughout box | ([-2.652174,-2.633226]) | ([-2.664807,-2.645859]) |

The displayed area intervals are widened outward. The machine-readable files retain exact rational endpoints.

The dual center is constructed using its positive common stationary row (\pi):

\[
P^*_{\pm k,j}=\pi_j(1\pm Q_{jk}),
\quad
Q^*_{jk}=\frac{P_{+k,j}-P_{-k,j}}{2\pi_j},
\quad
T_g^*=\Pi^{-1}T_g^T\Pi.
\]

This uses stationarity of the known center. It imposes no stationarity requirement on competitors inside the dual box. It does not exchange (a,b).

The LP calculations supply proposed rational multipliers and preconditioners. The decisive positivity, inverse comparison, contact enclosure, and orientation checks use outward-rounded integer arithmetic at scale (10^{85}). The proof still depends on the exact BM-007 reconstruction identities; an interval merely containing zero is not treated as an identity proof.

## 10. Routes rejected or restricted

The original 37-variable secant bound lost too much information when it took absolute values before combining signed constraints. It had positive numerical margins at coordinate radius (0.0003), and negative sufficient margins at (0.001) and above. Contracting the Hessians with multipliers first improved those margins but still did not certify (0.001).

The response-image chart then produced a positive margin at (0.001), subsequently certified exactly. At (0.003) and (0.01), that sufficient box test also returned negative margins.

These negative margins reject those particular sufficient certificates. They are neither counterexamples to the branch nor evidence that a better simulator exists. No bounded numerical search is reported as global nonexistence.

The common-face statement at (g=2-\sqrt3) is actually refuted by an exact counterexample. Its strict threshold is retained.

The BM-007 counterexamples to a universal endpoint-pencil inequality remain valid. This pass does not revive that failed inequality or assume it becomes valid merely because gate traces are small.

## 11. The remaining global implication

The unresolved statement is now precise:

\[
\begin{gathered}
\text{admissible three-state model},\quad\epsilon\le\epsilon_*\\
\Downarrow\quad\text{not yet proved}\\
\text{membership in one of a globally exhaustive set of certified image boxes.}
\end{gathered}
\]

Latent permutations and the direct simultaneous sign reversal of both preparation pairs/readouts preserve the model error and can generate additional certified copies of a box. Exhaustiveness of the original and dual centers, even after those transformations, is not established.

The next focused target is response-triangle localization in the quadratic chart. It should use the already proved small off-support mass and mean budgets, retain both signs of the identity off-diagonal pair, and enforce the preparation/readout bounds. A complete cover would connect the new global necessary bounds to the exact strict exclusion boxes. A counterexample must instead supply an admissible full model with smaller error; a gate-only example or a relaxed table is insufficient.

## 12. Evidence and scope

The archive contains all nine bounded computation records, their contracts, source files, results, stdout/stderr logs, mathematical drafts, self-review, reproduction commands, and a hashed checkpoint. The five exact runs are `face-001`, `contact-001`, `geometry-audit-001`, `image-cert-001`, and `dual-image-cert-001`. Four floating-point runs are retained as proposal/discriminator records.

No subagents, physical experiments, new lab benchmarks, dataset fits, predecessor edits, canon edits, Lean edits, or engine changes were used. No publication-priority claim is made.

The base is BM-007 `CHECKPOINT.json`, SHA-256:

`104087d39ce621712b42360d6b00f4914071b01bdb42bb283ea90388da63ba36`.

The BM-007 report revision used for the accepted reconstruction and duality results has SHA-256:

`94af2a1d81cc450e8deb09d2e2a2e900488f30c7aa85d6367a89b18a04714ef8`.
