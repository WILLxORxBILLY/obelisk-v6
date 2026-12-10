# BM-007: exact local branch and the missing global information

Date: 2026-12-10. Review provenance: self-review.
The predecessor BM-006 checkpoint is immutable. This document proves new claims
within the finite common-three-state experiment; it does not assert a global
minimax formula or a literature novelty result.

## 1. Objects and scope

Let S0=diag(1,-1), S1=[[0,1],[1,0]]. There are four preparation labels
+X,-X,+Z,-Z and two binary probes. The ideal normalized contrasts for the three
gate words I,A,B are I,a S0,b S1. The ideal plus-probability table is

    p(i,g,c) = [1 + lambda u_i L_g^target e_c]/2,

with u_i=e_X,-e_X,e_Z,-e_Z. A common three-state explanation is specified by
row-stochastic P in R^(4x3), U,V in R^(3x3), and Q in [-1,1]^(3x2). Its table is

    [(1+P Q)/2, (1+P U Q)/2, (1+P V Q)/2].

All persistent information resources count. No free shared state is supplied.
The unrestricted distance d(a,b,lambda) is the least maximum entrywise error.
The model parameter set is compact.

BM-007 uses lambda=1/2 and b=1/(sqrt(3)a). The full epigraph formulation has 37
variables: the 36 entries of P,Q,U,V and epsilon, with ten row-sum equations.
Our local certificate allows every admissible perturbation of these variables.
It imposes no centering, common stationary distribution, reversibility, or
zero-pattern restriction on the competing perturbation.

The exact constructions below are upper bounds for d. Their strict local
optimality does not make them global lower bounds.

## 2. Preparation/readout duality

### Proposition 1 (arbitrary state count and gate words)

Let pi be a strictly positive probability row on m states, Pi=diag(pi). Let
W be k by m, Q be m by ell, and lambda>0. Suppose

    W 1=0, pi Q=0, pi +/- lambda W_i >=0, |Q_jc|<=1,
    T_g 1=1, T_g>=0, pi T_g=pi

for every gate g. Define

    W* = Q^T Pi/lambda,
    Q* = lambda Pi^-1 W^T,
    T_g* = Pi^-1 T_g^T Pi.

These are admissible centered paired preparations, binary responses and gates
on the same m states, now with ell preparation pairs and k probes. Applying the
construction twice gives the original model. For a word w=(g1,...,gn),

    W* T_g1* ... T_gn* Q* = (W T_gn ... T_g1 Q)^T.

Proof. Stationarity gives T_g*1=1; positivity is entrywise. The row pi is
stationary for T_g* by T_g1=1. The dual preparation coordinates are
pi_j(1 +/- Q_ji), hence nonnegative and normalized because pi Q=0.
The original preparation bounds give |lambda W_ij/pi_j|<=1, which is exactly
the dual response bound. W*1=0 and pi Q*=0 follow immediately. Cancellation of
Pi and Pi^-1 proves the word identity; a second application cancels both
lambda factors. No reversibility or commutation assumption was used. QED.

For a target with symmetric elementary gate matrices, reversing a word and
transposing its ideal contrast restores the original ordered product. Hence on
a word-reversal-closed experiment with paired input and output settings, the
duality preserves the maximum probability error. For our I,A,B experiment it
turns C0 into C0^T while leaving symmetric CA,CB unchanged. This explains the
two contact orientations seen numerically. It does not exchange a and b.

The weighted transpose of a stationary Markov chain is standard time reversal
(Levin--Peres, *Markov Chains and Mixing Times*, second edition, Section 1.6,
equation (1.32)). Operational exchange of preparations and measurements is also
established background in Leifer--Pusey (2017). The proposition is an explicit
resource-preserving specialization used here, not a claim to have discovered
time reversal.

## 3. A two-equation branch construction

Let r>0 and 0<h<r. Set

    C0 = [[1+r,h],[-r,1+r]],
    CA = (a-r) S0-r S1,
    CB = -r S0+(b-r) S1.

Physical response maps act on row response coordinates on the right:

    LA=C0^-1 CA, LB=C0^-1 CB.

They are not CA C0^-1 and CB C0^-1. Put D=LB-LA and

    R(t)=I-LA-tD,  det R(t)=d t^2+e t+f,
    d=det D, e=tr((I-LA)D)-tr(I-LA)tr D, f=det(I-LA).

Assume two real roots t0<0<1<t1, and write R0=R(t0), R1=R(t1),
beta=tr R0>1, alpha=tr R1>1. Define

    F(a,r,h) = tr(R0 R1)-1,
    G(a,r,h) = beta (C0)11-(C0 R0)11-2(beta-1)/(alpha-1),

where b=1/(sqrt(3)a). The two branch equations are F=G=0.

### Proposition 2 (exact reconstruction)

Suppose F=G=0 and the stated root and trace conditions hold. Set

    rho = [1+1/(alpha-1)+1/(beta-1)]^-1,
    p=rho/(alpha-1), q=rho/(beta-1), pi=(p,q,rho),
    K0=I-R0/beta, K1=I-R1/alpha.

Choose q1 in the left kernel of R0 with first coordinate 1. Choose q2 in the
left kernel of R1, scaled so that

    q2 K0 = -p/(1-p) q1.

Let q3=-(p q1+q q2)/rho, and Q have rows q1,q2,q3. These choices are well
defined on the certified branch. The construction is restricted to the chart
(R0)21 != 0 and (R1)21 != 0, so both initial left-kernel vectors can have first
coordinate 1; the nonzero cross-projection needed for the q2 rescaling follows
from tr(K0 K1)>0. Define

    T(c) = [[1-rho*c/p, 0, rho*c/p],
            [0, 1-rho*(1-c)/q, rho*(1-c)/q],
            [c, 1-c, 0]],
    U=T(-t0/(t1-t0)), V=T((1-t0)/(t1-t0)).

Let P_i be the barycentric coordinates of (lambda u_i C0) in the triangle
whose response vertices are the rows of Q, with lambda=1/2.

Whenever the remaining entrywise bounds P>=0, |Q|<=1, U,V>=0 hold, this is an
admissible common-three-state model with exact error epsilon=r/4. Its only
inactive probability constraints are the two I/Z entries for the +/-X pair.

Proof. The determinant roots and nonzero traces make R0,R1 rank-one matrices.
Each Ki is the rank-one projection complementary to Ri/tr(Ri); K0 and K1 are
not asserted to be complementary to each other. F=0 gives

    tr(K0 K1)=1/(alpha beta).

Since alpha beta>1, their one-dimensional images differ. The definitions give
alpha=(1-q)/p and beta=(1-p)/q. The chosen scaling of q2 and the rank-one trace
identity therefore imply

    q1 K1=-q/(1-q) q2.

Together with pi Q=0, these identities yield directly

    T(0)Q=Q(I-R0), T(1)Q=Q(I-R1).

For example, q2 R0=(beta-1)(q2-q3), q3 R0=q3-q2, and q1 R0=0; the other
endpoint is analogous. Linear interpolation then gives UQ=QLA and VQ=QLB.
The response rows are affinely independent because q1,q2 are independent and
their positive weighted average with q3 is zero. Thus barycentric P exists
uniquely and P Q=lambda axes C0. Its row sums are one.

For a row vector v with first barycentric coordinate z1,

    v K0 = [(z1-p)/(1-p)] q1.

At v=-e_X C0/2, the condition z1=0 is

    (e_X C0 K0)e_X = 2p/(1-p),

which is exactly G=0 because p/(1-p)=(beta-1)/[beta(alpha-1)]. Thus
P[-X,1]=0 exactly; this is an algebraic identity, not numerical clipping.

The definitions ensure pi U=pi V=pi. Therefore paired probability errors are
exactly +/- one quarter of the contrast-entry errors. Every contrast error is
+/-r except the C0(1,2) error h. Since 0<h<r, epsilon=r/4 and the declared 22
active probability errors follow. QED.

For completeness, F=0 is necessary within this common-stationary path-support
class. With a common positive pi=(p,q,rho) and zeros (1,2),(2,1),(3,3), the
stationarity equations force every gate to have the displayed T(c) form.
Its quotient relaxation has determinant rho*c*(1-c)/(p*q), with endpoint
traces beta=1+rho/q and alpha=1+rho/p. For rank-one endpoint relaxations, the
coefficient of c*(1-c) is alpha*beta-tr(R0 R1). Since
alpha*beta-1=rho/(p*q), tr(R0 R1)=1 follows. The auxiliary matrices at c=0,1
need not themselves be nonnegative; only the reconstructed U,V require that
bound. This necessity statement is not a universal inequality for all
stochastic pairs.

## 4. Exact root and local-minimum certificates

The inputs and full integer interval results are in
`computations/certify-001/`. All interval endpoints are integers divided by
10^85. Basic arithmetic rounds outward with integer division; square roots use
integer square roots. NumPy/SciPy/mpmath propose centers, inverses and
multipliers; no floating point sign or residual test is the decisive proof.

For balance, a=b=3^(-1/4), the two equations F=G=0 have a unique root in the
declared box of radius 10^-35 about the recorded center. For the second case,
solve the three equations F=G=H=0 in (a,r,h), where

    H=F_a G_h-G_a F_h.

Krawczyk inclusions are strictly inside both boxes. Infinity-norm contraction
bounds are below 3.15e-32 and 6.70e-32. Analyticity holds throughout the boxes:
all inverted quantities are separated from zero, the discriminant is positive,
and the chosen determinant roots remain distinct. The standard inclusion
argument is the contraction map x -> x-C f(x), whose interval image is
contained in the certified box; the norm bound also proves C is invertible.

Readable, outward decimal enclosures are:

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Balanced branch epsilon | 0.004858736615672332 | 0.004858736615672333 |
| Asymmetric branch a | 0.760308581336484998 | 0.760308581336484999 |
| Asymmetric branch b | 0.759363084097707267 | 0.759363084097707268 |
| Asymmetric branch epsilon | 0.004858763021242055 | 0.004858763021242056 |

The exact rational intervals in the JSON are much narrower. They certify
existence, rather than asserting that the displayed decimals are exact values.

For the reconstructed model, all nonsaturated P entries exceed 0.0207; all
nonsaturated response coordinates have slack exceeding 0.0713 from +/-1; all
positive U,V entries exceed 0.195. The remaining zero and unit entries follow
from the exact formulas. Thus the entire model is admissible.

### Lemma 3 (strict local optimality without constraint qualification)

Let a smooth epigraph problem have linear objective f, linear equalities
E x=e, and active differentiable inequalities g_i(x)>=0 at x*. Suppose

    grad f = sum_i mu_i grad g_i(x*) + E^T nu,
    every mu_i>0,

and the stacked active-constraint/equality Jacobian has full column rank.
Then x* is a strict local minimum.

Proof. Otherwise take distinct feasible x_n -> x* with f(x_n)<=f(x*), and
normalize d_n=(x_n-x*)/||x_n-x*||. A subsequential limit d has norm one,
E d=0 and grad g_i(x*) d>=0 for every active i. The objective inequality and
the positive multiplier identity imply every active directional derivative is
zero. Full column rank then gives d=0, a contradiction. No LICQ, centering or
support restriction was introduced. QED.

There are 30 active inequalities: 22 probability errors, one preparation zero,
one saturated response coordinate and six zero gate entries. Along with ten
row equalities they give a 40 by 37 active Jacobian. The certificates choose a
37 by 37 nonsingular submatrix. An outward interval bound

    ||I-CB||_infinity < 1

proves invertibility. It also controls a correction of approximate multipliers
to an exact solution of the stationarity equation. Three unused multipliers
are held fixed while the other 37 are corrected using B^-1. The correction
norm is below 6.28e-15 at balance and 4.59e-15 at the asymmetric point. Every
corrected inequality multiplier is greater than 0.0006390 and 0.0006405,
respectively. Lemma 3 therefore applies to the unrestricted 37-variable model.

### Proposition 4 (certified local peak of the branch)

At the asymmetric root, det partial(F,G)/partial(r,h) is nonzero, so the
implicit-function theorem gives a local analytic branch r(a),h(a). H=0 implies
r'(a)=0. Interval second-order automatic differentiation gives

    -0.944045353558675 < r''(a) < -0.944045353558674.

Consequently epsilon(a)=r(a)/4 has a strict local maximum at the certified
asymmetric point. Strict positivity of all slacks and local multipliers, and
nonsingularity of the active Jacobian, persist in a sufficiently small design
neighborhood. Thus this is a local design-versus-local-simulator optimum.
It is not yet an optimum of the universal distance d(a,b,1/2).

## 5. Explicit neighborhoods with no better model

The exact certificates in `computations/neighborhood-001/` make Lemma 3
quantitative. Let x include all 37 epigraph coordinates and t=||x-x*||_1.

Every second derivative entry of a probability prediction with respect to
P,Q,U,V is at most 1/2 in absolute value throughout the coordinate box. For
the gated terms this follows by differentiating (1/2) sum_jk P_ij T_jk Q_kc;
each nonzero mixed derivative is one coordinate times 1/2. The ungated term is
bilinear. Hence each active nonlinear constraint has Taylor remainder bounded
by t^2/4. The eight active coordinate-bound constraints have zero remainder.

Let mu_min,mu_max bound the exact positive multipliers, and let K bound the
one-norm of the inverse of the selected active row Jacobian. For feasible x,
writing v=A(x-x*) gives

    sum v_negative <= (22/4)t^2,
    sum |v_i| >= t/K,
    epsilon-epsilon* >= mu_min*t/K-(mu_min+mu_max)*(22/4)*t^2.

Thus the saved radius mu_min/[11 K(mu_min+mu_max)] guarantees at least
mu_min*t/(2K) objective growth. Downward rounded explicit radii are:

| Design | L1 epigraph radius | Valid growth coefficient greater than |
|---|---:|---:|
| Balanced | 0.000019503747466 | 0.00000988082741033 |
| Asymmetric local peak | 0.000019525737171 | 0.00000990405190380 |

Every different admissible model epigraph point within the corresponding ball
has strictly larger epsilon. These are local exclusion balls, not a cover of
all three-state models.

## 6. Two exact falsifications

### 6.1 The unconditional endpoint-pencil inequality fails

For a stochastic quotient pair A,B, let R(t)=I-A-t(B-A), and let its determinant
roots be t0,t1. A proposed global shortcut was

    T := tr(R(t0) R(t1)) <= 1.

Take transposition matrices P1 fixing state 1, P2 fixing state 2, P3 fixing
state 3, and U=(9P1+P2)/10, V=(9P1+P3)/10. Both are symmetric, doubly
stochastic, share the uniform stationary distribution and have trace-zero
quotients. Their determinant roots are (1 +/- sqrt(37))/2, bracketing [0,1],
but T=289/100. This refutes the unconditional claim.

All 729 deterministic pairs were also enumerated exactly. Of the 274 with
nondegenerate real determinant roots, none violated T<=1. The convex-combination
counterexample demonstrates why checking deterministic vertices cannot certify
this nonlinear pencil inequality.

### 6.2 Negative cross term and near-zero traces do not repair it

For 0<t<=1/100 set

    U0=[[0,1,0],[1-t,t,0],[0,0,1]],
    V0=[[0,0,1],[t,1-t,0],[1,0,0]],
    U=(4U0+V0)/5, V=(U0+4V0)/5.

These matrices are stochastic. Their quotient traces are +/-3t/5. With
q(M)=tr(M^2)/2-(tr M)^2/4, the invariant Gram matrix has

    G11=G22=13/25-9t/25+9t^2/100,
    G12=-1/50+9t/25-9t^2/100 <0,
    lambda_min(G)=1/2.

The determinant roots are -1/3 and (4-2t)/(3-4t)>1, but

    T=1+t^2/(3-4t)>1.

All identities are verified over Q(t) in `computations/family-001/`. The sign
claims follow directly on the specified interval: G12<=-0.02+0.0036<0;
the other eigenvalue is 27/50-18t/25+9t^2/50>1/2; 3-4t>0. At t=1/1000,
T=2996001/2996000 and the quotient traces are +/-0.0006. The violation can be
made arbitrarily close to the trace-zero Gram equality face.

This family has no common stationary probability. Indeed

    U+V=[[0,1,1],[1,1,0],[1,0,1]],

so a common stationary row would have all three entries equal. But the uniform
row changes under U by (-t/5,t/5,0). This is an exact failure of the common
stationarity hypothesis, not numerical noise.

The family is a gate-only counterexample. It does not construct a better
24-entry simulator, and it does not refute a theorem that explicitly assumes
a common stationary distribution. What it rules out is extending the branch
pencil condition to unrestricted competitors while discarding their means.

## 7. A global identity that retains the missing means

The next proof target must use the full table. The following identities hold
for every unrestricted three-state model with invertible C0; they do not
assume the eventual contact pattern.

Let pi_X=(P_+X+P_-X)/2 and pi_Z=(P_+Z+P_-Z)/2, and let W have rows
(P_+k-P_-k)/(2 lambda). Put

    C_g=W T_g Q,
    m_(k,g)=pi_k T_g Q,
    pi=(pi_X+pi_Z)/2,
    mbar_g=(m_(X,g)+m_(Z,g))/2.

### Proposition 5 (exact mean--contrast budget)

For every k,g,c, the two opposite-preparation probability constraints are
equivalent to

    |m_(k,g,c)| + lambda |(C_g)_(k,c)-(L_g^target)_(k,c)| <= 2 epsilon.

Proof. The two errors are [m +/- lambda(C_g-L_g^target)]/2. The identity
max(|x+y|,|x-y|)=|x|+|y| gives the equivalence. QED.

Thus spending the entire error budget on a contrast forces that pair's mean
to vanish. Treating mean and contrast errors as separate boxes discards this
constraint.

### Proposition 6 (observable stationarity and midpoint identities)

Since C0=WQ is invertible, W has rank two and spans all zero-sum rows on three
states. Every zero-sum row z therefore satisfies z=(zQ) C0^-1 W. Consequently

    pi T_g-pi = (mbar_g-mbar_I) C0^-1 W,
    ||pi T_g-pi||_1 <= (1/lambda) ||(mbar_g-mbar_I) C0^-1||_1.

The norm bound uses ||W_i||_1<=1/lambda, a consequence of the two preparation
rows being probability distributions. If L_g=C0^-1 C_g then

    m_(X,g)-m_(Z,g) = [m_(X,I)-m_(Z,I)] L_g.

These equations give exact state-level stationary defects from the observed
means and contrasts. In particular, if LA is invertible then

    mbar_I = m_(Z,I) + (m_(X,A)-m_(Z,A)) LA^-1/2.

Substituting this into the stationary-defect formula bounds it entirely using
means whose contrast constraints are active on the candidate branch. The
right sides of Proposition 5 quantify the permitted nonzero means.

Corollary: any unrestricted competitor with the same 22 signed saturated
probability errors as our branch is centered and has a common stationary
preparation average. All A and B means vanish. Invertibility of LA forces
m_(X,I)=m_(Z,I); both I means for the Z pair already vanish, so all I means
vanish as well. Proposition 6 then gives pi_X=pi_Z=pi and pi U=pi V=pi. This
derives centering from that contact pattern. It does not prove that every
global optimizer has the pattern.

### Proposition 7 (the unrestricted affine triangle formulation)

With C0 invertible, the full gate action has the exact form

    T_g Q = Q L_g + 1 t_g,
    L_g=C0^-1 C_g,
    t_g=mbar_g-mbar_I L_g.

Indeed W(T_gQ-QL_g)=0, and the kernel of the rank-two matrix W is span{1}.
Multiplying by pi identifies t_g. Put m0=mbar_I and
n0=(m_(X,I)-m_(Z,I))/2. The preparation response vectors are

    m0+n0 +/- lambda e_X C0,
    m0-n0 +/- lambda e_Z C0.

Conversely, fix such C0,CA,CB,m0,n0,tA,tB. There is a common three-state
realization if and only if there is a nondegenerate triangle K inside
[-1,1]^2 that contains those four preparation vectors and satisfies

    K L_A+t_A subset K, K L_B+t_B subset K.

For necessity, take K to be the convex hull of the three response rows Q.
It is nondegenerate because C0 is invertible. Stochasticity of P and the gates
gives containment and affine invariance. For sufficiency, use the three
triangle vertices as Q, the preparation barycentric coordinates as P, and the
barycentric coordinates of each transformed vertex as the corresponding row
of U or V. All rows are stochastic and every required response is reproduced.
This equivalence retains preparation biases and gate translations; it does
not replace an unrestricted competitor by a centered one.

## 8. What is closed and what remains open

Closed in BM-007:

1. An exact, same-state-count preparation/readout duality, including reversed
   sequential words.
2. A two-scalar reconstruction of the observed branch.
3. Exact existence and strict local optimality in the unrestricted model at
   balance and at an asymmetric branch peak.
4. Exact finite exclusion neighborhoods and a negative branch second derivative.
5. Two false global pencil shortcuts, including a counterexample family on the
   Gram equality boundary with arbitrarily small quotient traces.
6. Exact mean-sensitive identities and a conditional derivation of centering
   from the observed contact pattern, together with the unrestricted affine
   triangle feasibility formulation.

Still open: prove that no disconnected class of admissible three-state models
has smaller error, then certify the global design maximum over the BM-006
interval 0.754<a<0.766. The larger error of the asymmetric local branch does
not yet show that the universal design optimum is asymmetric.

The next concrete implication to establish is a global localization statement:
every competitor with error at most the constructed epsilon must lie in a
certified neighborhood of one of the constructed models or its established
equivalents. Relevant transformations include latent-state permutations,
simultaneous reversal of paired preparation labels with Q -> -Q, and the
proved duality where its hypotheses hold. No assertion that this finite set
already exhausts global minimizers has been proved.

The strongest surviving route is quantitative use of Propositions 5--6 together
with the earlier stochastic Gram geometry, retaining the pair means until
stationarity is actually forced or bounded. More repetitions of the same
unrestricted numerical fit cannot supply that implication.

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition,
  Section 1.6, equation (1.32), Proposition 1.23:
  https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf
- *Interval Krawczyk and Newton method*, 20 February 2007, Section 2,
  Theorem 2 and its contraction proof:
  https://ww2.ii.uj.edu.pl/~zgliczyn/cap07/krawczyk.pdf
- M. S. Leifer and M. F. Pusey, *Is a time symmetric interpretation of quantum
  theory possible without retrocausality?*, 2017. Relevant here only as prior
  operational/ontological time-reversal background:
  https://arxiv.org/pdf/1607.07871

These sources do not prove the BM-007 branch optimum. The branch and exclusion
claims rest on the displayed derivations and the pinned exact certificates.
