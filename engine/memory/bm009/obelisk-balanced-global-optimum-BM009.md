# BM-009: the balanced global optimum and rigidity of the minimizers

Date: 10 December 2026.

**Status: balanced global minimax target closed by a computer-assisted proof.**
The new analytic reductions have been self-audited. Every load-bearing new
interval calculation and all 230 accepted rational LP bounds have been replayed
without a numerical solver. The exact construction and local exclusion
certificates from BM-007 and BM-008 remain pinned accepted dependencies.
This is a mathematical self-review, not an independent referee report or a
Lean formalization. Publication novelty is not asserted.

## 1. Result

For the balanced design

\[
a=b=s=3^{-1/4},\qquad \lambda=\frac12,
\]

the unrestricted common three-state minimax distance is

\[
\boxed{d(s,s,1/2)=\epsilon_*
 =0.004858736615672332400997\ldots .}
\]

Here \(\epsilon_*\) is the exact algebraic value constructed in BM-007, not
a decimal value substituted into the proof. Its defining equations and exact
isolating intervals are specified below and in the pinned root certificate.

Every minimizer, after a latent permutation and the simultaneous reversal
of both signed preparation pairs and the response matrix, is one of the two
known exact constructions: the original construction or its stationary
preparation/readout dual. Both signs of the identity off-diagonal are needed.

The optimization is over every admissible preparation matrix, bounded response
matrix, and pair of row-stochastic gates. Competing models are not required
to be centered, stationary, reversible, or on the known transition support.
Those properties, where possessed by the two centers, become consequences
at equality.

A further consequence is a global linear stability statement. Let
\(x=(P,Q,UQ,VQ)\), let \(f(x)\) be its maximum probability error, and let
\(\mathcal Z\) be the finite set of symmetry copies of the two centers. There
is a constant \(C>0\), depending on this fixed experiment, such that

\[
\boxed{\operatorname{dist}_\infty(x,\mathcal Z)
 \le C\bigl(f(x)-\epsilon_*\bigr)
 \quad\text{for every admissible }x.}
\]

The existence of \(C\) is proved. A usable numerical value is not supplied.
The proof of that corollary is in `GLOBAL-STABILITY-COROLLARY.md` and is also
outlined in Section 10.

This closes the balanced simulator optimization. Maximizing the distance over
the asymmetric design parameters remains a separate problem.

## 2. Exact model and objective

The four preparation labels are \(+X,-X,+Z,-Z\). Write their signed coordinate
rows as

\[
u_1=(1,0),\quad u_2=(-1,0),\quad
u_3=(0,1),\quad u_4=(0,-1).
\]

Let \(P\in\mathbb R^{4\times3}\) and \(U,V\in\mathbb R^{3\times3}\) be
nonnegative row-stochastic matrices. Let \(Q\in[-1,1]^{3\times2}\). The three
observed plus-probability matrices are

\[
\frac{1+PQ}{2},\qquad
\frac{1+PUQ}{2},\qquad
\frac{1+PVQ}{2}.
\]

There are 24 scalar probabilities. With \(T_I=I_3,T_A=U,T_B=V\), the target
probabilities are

\[
p^*_{igc}=\frac{1+\lambda u_i L_g^{\rm target}e_c}{2},
\qquad
L_I^{\rm target}=I_2,
\quad L_A^{\rm target}=sS_0,
\quad L_B^{\rm target}=sS_1,
\]

where

\[
S_0=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
S_1=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]

The objective is

\[
f(P,Q,U,V)=\max_{i,g,c}
\left|\frac{1+(PT_gQ)_{ic}}2-p^*_{igc}\right|.
\]

All randomness available to the simulator is represented by these stochastic
matrices and response probabilities. The declared class does not include an
additional shared hidden register outside the three states.

At \(\lambda=1/2\), define

\[
W_k=P_{+k}-P_{-k},\qquad C_g=WT_gQ,\qquad R=4\epsilon.
\]

For competitive models the identity contrast is invertible. The two relevant
matrix orders are kept distinct:

\[
L_g=C_0^{-1}C_g,\qquad M_g=C_gC_0^{-1}.
\]

The first acts on response coordinates. The second is the observable quotient.
They are simultaneously similar, but the order cannot be exchanged in the
reconstruction equations.

## 3. The exact value and the two constructions

Put \(r=4\epsilon\) and introduce \(h\). At the balanced construction,

\[
C_0=\begin{pmatrix}1+r&h\\-r&1+r\end{pmatrix},\quad
C_A=(s-r)S_0-rS_1,\quad C_B=-rS_0+(s-r)S_1.
\]

Set \(L_A=C_0^{-1}C_A,L_B=C_0^{-1}C_B\) and

\[
R(t)=I_2-L_A-t(L_B-L_A).
\]

Let \(t_0<t_1\) be the two roots of \(\det R(t)=0\), ordered so that
\(t_0<0<1<t_1\). Write
\(R_0=R(t_0),R_1=R(t_1)\),
\(\beta=\operatorname{tr}R_0\), and
\(\alpha=\operatorname{tr}R_1\). The defining equations are

\[
F(r,h)=\operatorname{tr}(R_0R_1)-1=0,
\]

\[
G(r,h)=\beta(C_0)_{11}-(C_0R_0)_{11}
 -\frac{2(\beta-1)}{\alpha-1}=0.
\]

BM-007 isolates a unique root in its recorded exact rational box, with

\[
r_*=0.019434946462689329603988\ldots,
\qquad h_*=0.0173318826530942322142435\ldots,
\qquad \epsilon_*=r_*/4.
\]

`inputs/bm7-local-certificate.json`, balanced case, contains the exact initial
box, strict root inclusion, and tightened enclosures. `inputs/bm7-proof.md`
contains the reconstruction proof. Thus the ellipses above are displays of an
exactly specified number.

The original center has positive common stationary row

\[
\pi_*=(p,q,\rho),\quad
\rho=\left(1+\frac1{\alpha-1}+\frac1{\beta-1}\right)^{-1},
\quad p=\frac\rho{\alpha-1},\quad q=\frac\rho{\beta-1}.
\]

Its gates are members of the family

\[
T(c)=\begin{pmatrix}
1-\rho c/p&0&\rho c/p\\
0&1-\rho(1-c)/q&\rho(1-c)/q\\
c&1-c&0
\end{pmatrix},
\]

at the two certified pencil parameters. Its exact contacts include
\(Q_{0X}=1\) and \(P_{-X,0}=0\).

The second center is constructed by

\[
P^*_{\pm k,j}=\pi_{*,j}(1\pm Q_{jk}),\qquad
Q^*_{jk}=\frac{P_{+k,j}-P_{-k,j}}{2\pi_{*,j}},\qquad
T_g^*=\Pi_*^{-1}T_g^T\Pi_*.
\]

Stationarity is used only to construct this second exact center. It is not
imposed on arbitrary competitors. The identity contrast transposes, while
the two gated contrasts stay unchanged because they are symmetric. No
exchange of the gate-retention parameters is used.

## 4. What was missing and what closes it

BM-008 established a local theorem at each center: if every coordinate of
\(P,Q,UQ,VQ\) lies within \(10^{-3}\) of that center, then
\(f\ge\epsilon_*\), with equality only at the center. The theorem permits
arbitrary admissible competitors in those boxes.

The missing implication was global coverage. A model elsewhere in the
admissible parameter space might still have beaten the construction.
BM-009 proves the following chain:

1. Every model with \(f\le\epsilon_*\) has a tightly confined pair of gates
   and averaged preparation, after a justified latent permutation.
2. The exact affine response equations and preparation/readout bounds place
   it in one of two explicit coarse boxes in the 30 image coordinates.
3. Exact rational outer relaxations contract each coarse box into the
   corresponding \(10^{-3}\) local exclusion box.
4. The existing strict local theorem gives \(f\ge\epsilon_*\) and classifies
   equality. The existing admissible construction attains the bound.

Each step applies to the complete competitive class. A restricted centered
family and a numerical optimizer are not used to establish exhaustiveness.

## 5. Global gate confinement

The accepted BM-008 bounds at the exact construction cutoff control a common
six-entry transition leakage budget \(\kappa\), the total eight gated contrast
deficits \(H\), identity diagonal deficits \(J\), both gate traces, and the
total latent drift of the averaged preparation. All arithmetic uses outward
enclosures of those constants. Useful rounded upper displays are

| Quantity | Upper bound |
| --- | ---: |
| Six-entry transition leakage \(\kappa\) | \(4.037945\times10^{-5}\) |
| Total gated contrast deficit \(H\) | \(5.827424\times10^{-5}\) |
| Identity diagonal deficit \(J\) | \(4.281068\times10^{-5}\) |
| Total averaged-preparation drift \(S\) | \(1.566391\times10^{-4}\) |

After a latent permutation, write either gate as

\[
T=\begin{pmatrix}1-a-e&e&a\\f&1-b-f&b\\c&1-c-d&d\end{pmatrix},
\qquad \sum_{g=A,B}(e_g+f_g+d_g)\le\kappa.
\]

In the fixed orthonormal quotient basis
\((1,-1,0)/\sqrt2,(1,1,-2)/\sqrt6\),

\[
B_{12}=\frac{\sqrt3}{2}(b-a),\qquad
B_{21}=\frac{b-a-2e+2f-4c-2d+2}{2\sqrt3}.
\]

The normal coefficient is \(x=(1-e-f-d)/2\), and
\(B_{12}B_{21}=q(T)-x^2\). The individual Gram lower bound
\(q(T)\ge A_0>1/2\) gives

\[
|b-a|\ge\zeta:=\frac{4(A_0-1/4)}{3+2\kappa}>0.
\]

BM-008 proves opposite tangent signs for the gates. Since
\(B_{12}B_{21}>0\), those are also opposite signs of \(b-a\).
A swap of latent states 1 and 2 therefore normalizes

\[
b_U-a_U\ge\zeta,\qquad a_V-b_V\ge\zeta.
\]

Let \(\pi\) be the average of the four preparation rows and
\(\eta=\pi-(1,1,1)/3\). It need not be stationary. With
\(\tau_g=\operatorname{tr}T_g-1\), the third-column equations give

\[
(a_g+1-d_g)\eta_1+(b_g+1-d_g)\eta_2=F_g,
\]

\[
F_g=(\pi T_g-\pi)_3+\tau_g/3+(e_g+f_g-2d_g)/3.
\]

The two coefficient rows are separated because the gate imbalances have
opposite signs. Their determinant is bounded away from zero.

A useful improvement is that each individual drift is bounded by \(S/2\).
Writing \(D_A+D_B\le H\), the earlier per-gate argument gives

\[
\|\pi T_g-\pi\|_1
\le K_0\left(D_g/2+J+K_{\rm inv}\min(D_A,D_B)/2\right).
\]

Here \(K_{\rm inv}>1\), with a certified lower bound above 1.44105.
The maximum of the right side over the two deficit budgets is
\(K_0[J+(1+K_{\rm inv})H/4]\), half the earlier total expression.
Each coordinate of a zero-sum drift is at most half its L1 norm. Thus

\[
|F_U|\le S/4+T_A/3+2\kappa/3,
\quad |F_V|\le S/4+T_B/3+2\kappa/3,
\]

\[
|F_U|+|F_V|\le S/2+(T_A+T_B)/3+2\kappa/3.
\]

The joint residual budget is retained when bounding the adjugate formulas.
The first and second column equations then bound \(c-a\). Finally the skew
coefficient

\[
z=(c-a-\tau_g/2-f+d)/\sqrt3
\]

and \(y^2=q-x^2+z^2\) improve the intervals for \(a,b,c\).
Eight finite interval passes suffice; no convergence claim is needed.

The resulting outward displays are

| Coordinate | Gate U | Gate V |
| --- | --- | --- |
| \(a\) | \([0.1953944007,0.1961062975]\) | \([0.8024517458,0.8060489573]\) |
| \(b\) | \([0.8038937025,0.8046055993]\) | \([0.1939510427,0.1975482542]\) |
| \(c\) | \([0.1947533066,0.1967473916]\) | \([0.8004213238,0.8080793794]\) |

The averaged preparation obeys

\[
|\pi_1-1/3|<0.000647355,\quad
|\pi_2-1/3|<0.000483642,\quad
|\pi_3-1/3|<0.000227931.
\]

`GATE-CONFINEMENT-DRAFT.md` and `checks/gate_confinement.py` contain the full
implications. Exact endpoints, including the lower coefficient determinant
at each pass, are retained in the machine-readable record.

## 6. Two globally exhaustive coarse image boxes

The identity off-diagonals have opposite nonzero signs. The positive sign
of \((C_0)_{12}\) selects the original center for the comparison; the negative
sign selects the dual. This choice does not transform a general competitor
by stationary duality.

For either fixed center define

\[
\mathcal A_*(Q)=
(U_*Q-QL_{A*},\ V_*Q-QL_{B*}).
\]

It annihilates \(Q_*\). Both centers have \((Q_*)_{0X}=1\) exactly. Write

\[
\alpha=Q_{0X},\qquad E=Q-\alpha Q_*.
\]

Then \(E_{0X}=0\), \(|\alpha|\le1\), and initially every other
\(|E_j|\le2\).

The unrestricted affine response identity is

\[
T_gQ=QL_g+\mathbf1t_g,
\qquad t_g=\bar m_g-m_0L_g.
\]

Indeed, \(W(T_gQ-QL_g)=0\), and the invertibility of \(WQ=C_0\) makes the
kernel of \(W\) exactly the constants. The response means determine the
remaining affine translation. This argument keeps nonstationary competitors.

Let \(\delta T_g=T_g-T_{g*}\) and \(\delta L_g=L_g-L_{g*}\). Then

\[
\mathcal A_{g*}(E)=
\alpha(-\delta T_gQ_*+Q_*\delta L_g)
-\delta T_gE+E\delta L_g+\mathbf1t_g.
\]

The gate, contrast, and mean bounds control every coefficient. For each of
the five free coordinates of \(E\), use a stored rational row \(w\) of weights
on the twelve equations. If \(B\) is the restricted operator, the identity

\[
E_j=wBE+(e_j-wB)E
\]

retains the residual \(e_j-wB\) explicitly. There is no assumption of an exact
numerical left inverse. These identities give componentwise inequalities
\(|E|\le b+N|E|\). Twelve finite passes from the proved starting bound 2,
intersecting each new bound with the preceding one, produce rigorous bounds.

Now simultaneously swap the two rows in each signed preparation pair and
replace \(Q\) by \(-Q\), if needed, to make \(\alpha\ge0\). This preserves
the target error and every contrast. The means reverse sign, preserving their
absolute bounds.

Let \(\pi_{*,0}+v\ell\) be the first barycentric coordinate in the center
triangle. Nonnegativity of the actual minus-X preparation gives

\[
\alpha\pi_{*,0}\ge-v_{-X}\ell-\max_j|E_j\ell|.
\]

The center's corresponding preparation coordinate is exactly zero, so this
bounds \(\alpha\) close to one and proves its positivity without assuming
positivity in the preceding residual calculation.

For all preparation coordinates the exact reconstruction identity is

\[
P_{ij}=\pi_{*,j}+
\frac{P_{*,ij}-\pi_{*,j}+\delta v_i\ell_j-(P_iE)\ell_j}{\alpha}.
\]

Stochastic convexity bounds \(P_iE\). The affine equations similarly bound
the two response-image matrices. The resulting boxes cover every normalized
competitive model:

| Orientation | Proved scale interval, widened for display | Maximum coordinate distance from center |
| --- | --- | ---: |
| Original | \([0.9875594521,1]\) | \(<0.015838109\) |
| Dual | \([0.9868404951,1]\) | \(<0.016806149\) |

These bounds establish an exhaustive two-region reduction. They are still
larger than the local exclusion boxes; the next step is essential.

## 7. Exact contraction of both regions

Use the 30 coordinates \(x=(P,Q,Q_A,Q_B)\), where \(Q_A=UQ,Q_B=VQ\).
For a nondegenerate response triangle, a row of \(Q_g\) is attainable exactly
when it lies in that triangle. Its barycentric coordinates uniquely recover
the corresponding stochastic gate row. The parameterization therefore
retains the unrestricted model.

Lift each required quadratic monomial to a separate variable. For
\(l\le x\le u\), \(m\le y\le v\), a true product \(z=xy\) satisfies

\[
\begin{aligned}
z&\ge mx+ly-lm, & z&\ge vx+uy-uv,\\
z&\le mx+uy-um, & z&\le vx+ly-lv.
\end{aligned}
\]

These four inequalities follow by expanding products of nonnegative endpoint
distances. They define an outer relaxation. No feasible lifted LP point is
asserted to be a valid simulator. Convex underestimating programs of this kind
are part of the established global optimization approach developed by
[McCormick (1976)](https://doi.org/10.1007/BF01580665); the elementary validity
needed here is given directly by these inequalities.

The relaxation additionally includes the four preparation row sums and their
products with every response coordinate, all 24 two-sided probability bounds,
the shared contrast and mean budgets, initial identity constraints, averaged
preparation bounds, pair-midpoint bounds, and all global gate-entry and trace
bounds. The six-entry leakage remains one shared sum.

Both coarse response triangles have negative orientation throughout their
boxes. Define their positive area

\[
\mathcal A=-\det(q_1-q_0,q_2-q_0)>0.
\]

For the cyclic signed area numerator \(N_{gij}\),
\(N_{gij}=\mathcal A(T_g)_{ij}\). Thus a gate interval
\(l_{ij}\le(T_g)_{ij}\le u_{ij}\) yields the quadratic inequalities
\(l_{ij}\mathcal A\le N_{gij}\le u_{ij}\mathcal A\).
This enforces the gate bounds without introducing inverse variables.

Every compiled coefficient and right side is rational on a \(10^{-15}\)
grid. Coefficient rounding is compensated by an exact worst-case box error
on the right side. Algebraic endpoints and product bounds are rounded outward.

For rows \(Az\le b\), equalities \(Ez=d\), and finite bounds \(L\le z\le U\),
any rational \(w\ge0\) and arbitrary rational \(\nu\) give

\[
c^Tz\ge
\min_{L\le z\le U}(c+A^Tw+E^T\nu)^Tz-w^Tb-\nu^Td.
\]

The right side is evaluated exactly with integers. Solver output only proposes
the weights. It does not establish a bound. The residual vector is minimized
over its full finite box, so exact dual stationarity is not presumed.

The results are:

| Region | Contraction passes | Accepted rational certificates | Final maximum distance from exact center |
| --- | ---: | ---: | ---: |
| Original | 2 | 115 | \(0.000078713499726\) |
| Dual | 2 | 115 | \(<0.000077247170783\) |

There were two initial nodes, no subdivisions, and no remaining nodes. Both
regions contract strictly inside their corresponding radius-\(0.001\) local
exclusion boxes. The stored bounds are exact rationals; the final dual display
above is widened to include its algebraic center enclosure.

## 8. Completion of the global proof and equality classification

Take any admissible model with error at most \(\epsilon_*\). The global
normalization and confinement place its image-coordinate point in one of
the two coarse regions. Each LP is an outer relaxation of all such points.
Every coordinate contraction is justified by an exact rational inequality,
so the point remains in the contracted box after both passes.

The final box lies inside the corresponding BM-008 exclusion box. Hence
the model has error at least \(\epsilon_*\). Since the exact BM-007 model
attains \(\epsilon_*\), the global minimum equals that value.

If equality holds, the strict local certificate forces the image-coordinate
point to equal its center. A nondegenerate response triangle determines the
barycentric gates uniquely, so the underlying \(U,V\) also equal the center
gates after normalization. Undoing the finite exact symmetries proves the
claimed classification of every minimizer.

The original domain is compact and the error is continuous, so the minimum
exists. Degenerate readout triangles are not silently omitted: the invertible
identity contrast forced by the competitive error bound already excludes
them from the relevant sublevel set.

## 9. Arithmetic verification and audit

The solver-free verification has two parts.

**Global localization replay.** The interval/reconstruction functions are a
byte-identical source-node subset of the pinned BM-007 implementation, with
only standard-library dependencies. The replay uses the ten stored rational
weight rows, explicitly bounds every left-inverse residual, repeats all eight
gate passes and both twelve-step image confinements, and matches the original
exact result fields. It also verifies \(K_{\rm inv}>1\) and that both center
enclosures come from the same exact reconstruction and dual formulas.

**Cover replay.** A separate script reconstructs all four exact LPs without
importing a solver. It checks coefficient-rounding compensation, every lifted
variable range, all 230 rational dual calculations, every interval update,
the two root regions, the empty queue, and strict final containment relative
to the algebraic center enclosures. Four dual values are also recomputed using
`Fraction` arithmetic in addition to the integer-scaled calculation.

There are 127 exact semantic checks on a rational nonstationary model with
positive off-support entries. They compare area numerators, probabilities,
contrasts, and row-product identities with direct matrix operations. These
checks protect implementation conventions; the analytic identities supply
their universal validity.

The audit specifically checked the physical matrix order, latent normalization,
both identity orientations, the per-gate drift bound, Cramer-rule signs,
the unrestricted affine translation, positivity of the scale, preparation
capacity, triangle orientation, LP relaxation direction, and the use of
conservative center intervals in the final inclusion test.

All seven bounded run manifests pass their structural and artifact-hash
validation. The 70 pinned BM-008 files and 60 pinned BM-007 files match their
predecessor checkpoints. No predecessor proof file was revised.

## 10. Linear stability at the true optimum

The strict local certificate supplies more than equality uniqueness. At each
center write \(h=(x-x_*,f(x)-\epsilon_*)\). For the active quadratic slacks,

\[
g_i(x,f(x))=
\left(\nabla g_i(x_*,\epsilon_*)+\frac12H_i h\right)h.
\]

The certified multiplier representation gives

\[
f(x)-\epsilon_*\ge m\sum_i g_i(x,f(x)),\qquad m>0.
\]

Uniform invertibility of the selected secant matrix on the closed box gives
\(\|h\|_\infty\le K\sum_i g_i\). Hence locally,

\[
\|x-x_*\|_\infty\le(K/m)(f(x)-\epsilon_*).
\]

There are only finitely many symmetry copies. Outside small neighborhoods of
them, compactness and the now-proved equality classification give a strictly
positive error gap. Combining this exterior gap with the local estimates
proves the global linear bound in Section 1. No new experiment or numerical
sampling is used in this corollary.

This upgrades the earlier stability around the spectral lower endpoint.
The representation error now vanishes as the actual minimax value is
approached. The constants are experiment-specific; an explicit global
constant is a remaining quantitative task.

## 11. Avenues narrowed and the next target

The centered two-free-offdiagonal support family has an exact reduced pencil
relation. A bounded capacity probe favored the known saturated corner.
Those computations remain in the archive as discovery evidence. They are not
used in the global proof, because that family excludes admissible competitors.

The previously refuted universal endpoint-pencil inequality remains refuted.
The new proof does not restore it by imposing small traces or stationarity.
Instead, the preparation and response bounds, combined with global contact
localization, remove the competitors that gate-only tests could not control.

For the balanced experiment, a smaller-error model and an additional
inequivalent minimizer are now excluded by the proved theorem. General
three-state dynamics do not supply another escape route at this cutoff.

The next highest-conviction target is to extend the global result over the
design family near the asymmetric BM-007 stationary peak. That peak has
approximately

\[
a=0.760308581336485,\qquad
b=0.759363084097707,\qquad
\epsilon=0.00485876302124206.
\]

BM-007 certifies a strict local design maximum on its exact branch. BM-009
does not prove that it is the global best experiment. A valid continuation
must establish uniform confinement and strict certificates on parameter
intervals, handle both center orientations, and then exclude the remaining
design interval. Merely repeating the local branch search cannot close that
problem. `HANDOFF.md` records this distinction and a falsifiable first target.

## 12. Reproduction and evidence locations

From the root of the extracted archive:

```bash
python -S -B checks/replay_all.py
```

This uses the Python standard library, disables site packages, verifies the
checkpoint hashes when present, and repeats all new localization and cover
computations in a temporary directory. It does not require SciPy or an LP
solver. The analytic implications and accepted predecessor results remain
mathematical proof dependencies, as documented in `PROOF-AUDIT.md`.

Key records:

- `computations/gate-confinement-001/results.json`: all eight exact gate bounds.
- `computations/image-confinement-001/results.json`: both coarse boxes and rational weights.
- `computations/quadratic-cover-001/results.json`: complete two-node state and 230 dual certificates.
- `computations/localization-replay-001/results.json`: deterministic exact localization replay.
- `computations/cover-replay-001/results.json`: complete exact cover replay.
- `PROOF-AUDIT.md`: claim cards, dependencies, obligations, limitations, and audited hashes.
- `GLOBAL-STABILITY-COROLLARY.md`: the global linear error-bound proof.
- `CHECKPOINT.json`: final artifact hashes and exact status of the closed and open targets.

The proof uses accepted internal predecessor theorems; their relevant reports,
proofs, exact root/contact inputs, and local certificates are copied under
`inputs/`. Full earlier work remains identified by the pinned checkpoint
hashes. The external McCormick reference provides methodological attribution,
not an unchecked load-bearing theorem.
