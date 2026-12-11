# Obelisk v6 — physical composition and Clifford retention
**11 December 2026 | Paper proof packet | JOIN / candidate derived results**

## Status and scope

This note starts from the balanced, explicit cube Clifford family in the five
`Clifford*` modules and the proposed `OperationalMatrixRepresentation` capstone.
The capstone's finite sharp-protocol intertwining is a different assertion from
complete positivity of the canonical re-encoding of a reduced state. This note
adds the requirement of ordinary quantum composition with arbitrary reference
systems. It does not derive that requirement from sovereignty, Markovianity,
or affine reciprocal preparations. It does not assume that the physical
carrier of an LLM session is a quantum system.

The proofs below are mathematical derivations, not Lean-checked declarations.
No source repository modification or new branch is made in this pass. The
exact finite polynomial formula was checked with rational arithmetic for
all degrees and dimensions 2 through 10; that check is not the general proof.
The underlying spin-factor projection, Choi criterion, Boolean Fourier theory,
and information inequalities are classical; no historical priority is asserted.
The particular exact retention hierarchy, composition tradeoff, and sharp
information law are proposed joins to the operational reconstruction.

## 1. Carrier and normalization

Let d >= 1 be the number of independent contrast directions, D=2^d the
dimension of the explicit cube carrier, and Γ_i its Hermitian Clifford
generators, i=1,...,d. In a bit-string indexing they are
Γ_i = Z^(tensor(i-1)) tensor X tensor I^(tensor(d-i)).
They square to I and anticommute pairwise. Every ordered product over a
nonempty subset S flips exactly the bits in S and therefore has trace zero.
Write

    W_S = i^(|S|(|S|-1)/2) product_{i in S,in increasing order} Γ_i,
    W_empty = I.

Every W_S is a Hermitian unitary, and
Tr(W_S W_T) = D δ_ST: for S≠T the product is a phase times a nonempty bit flip.
In particular the W_S are linearly independent. They span the generated
complex algebra, not the full matrix algebra on the D-dimensional carrier.

The normalized state carrier has contrast x_i = Tr(Γ_i ρ) with |x|<=1.
The earlier positive cone theorem is the corresponding statement for
unnormalized states, |x|<=t=Tr(ρ). The canonical forgetting/re-encoding map is

    E_1(A) = [Tr(A) I + sum_i Tr(Γ_i A) Γ_i]/D.

For Hermitian inputs this is exactly Phi(q(A)). The formula also defines
its complex-linear extension, needed to discuss quantum channels.
It is positive, unital, trace-preserving, and idempotent. Its positivity
does not imply complete positivity. In particular, the original real-linear
definitions on arbitrary complex matrices should not themselves be called
complex-linear quantum channels.

## 2. One reference qubit witnesses failure of physical forgetting

Let X,Z be Pauli matrices on a reference qubit. Put
K_1=X tensor Γ_1, K_2=Z tensor Γ_2 for d>=2. The two K_i commute because
the two anticommutation signs cancel. The matrix

    ρ = (I+K_1)(I+K_2)/(2D)

is positive with trace one: both factors are commuting positive operators
and every nonidentity term has trace zero. E_1 fixes I and Γ_i and kills
Γ_1 Γ_2, since the latter has degree two and is trace-orthogonal to the
scalar and degree-one words. Hence

    (id_2 tensor E_1)(ρ) = (I+K_1+K_2)/(2D).

On the joint minus-minus sector the numerator has eigenvalue -1.
That sector has dimension D/2, by expanding the trace of
(I-K_1)(I-K_2)/4. The total magnitude of the negative eigenvalues is 1/4.
The identical argument on two copies of the cube, replacing X,Z by
Γ_1,Γ_2 on the first copy and using D² in the denominator, proves that
E_1 tensor E_1 is itself not positive. This does not contradict the
single-boundary sharp Lüders branch identities, whose operations are CP.

## 3. Joint sign statistics of arbitrary physical channels

For a complex-linear map Λ on M_D define its normalized Choi operator

    J_Λ = (id tensor Λ)(|Ω><Ω|),
    |Ω> = D^(-1/2) sum_j |j,j>.

For CPTP Λ it is a state with input marginal I/D. For every pair of matrices
A,B the Choi identity is
Tr[(A^T tensor B) J_Λ] = Tr[B Λ(A)]/D.

The commuting involutions K_i=Γ_i^T tensor Γ_i define projections

    P_s = 2^(-d) product_i (I+s_i K_i),  s in {±1}^d.

They are mutually orthogonal and sum to I. The Hermitian phase in W_S gives
product_{i in S} K_i = W_S^T tensor W_S: reversal of order under transpose
contributes the same sign as the squared phase. Expanding P_s shows that
both partial traces equal I (since D=2^d), and its rank is D. The same
calculation works with separate orthonormal contrast frames on the input
and output. To justify this frame change without an assumed unitary
implementation, the product of mutually orthogonal contrasts is its
antisymmetrized product. Expanding gives the corresponding exterior-power
determinants times the original products of exactly that degree. Thus
nonempty rotated products remain trace zero, and the trace orthogonality
and Hermitian Clifford identities still hold.

For ANY CPTP channel define the diagonal word transfer coefficients

    c_S = Tr[W_S Λ(W_S)]/D.

If different orthonormal frames are used, the first W_S in the trace is
the output word, and the argument of Λ is the input word.
The probabilities μ(s)=Tr(P_s J_Λ) satisfy

    c_S = E_μ χ_S(s),  χ_S(s)=product_{i in S} s_i,
    μ(s) = (1/D) sum_S c_S χ_S(s).                       (1)

The first follows by multiplying the commuting involutions and the
second by Walsh character orthogonality. c_empty=1. In particular all
c_S lie in [-1,1]. No diagonal-channel assumption was needed for necessity.

Conversely, every probability distribution μ on this sign cube defines
the channel

    Λ_μ(A)= (1/D) sum_S (E_μ χ_S) Tr(W_S A) W_S.         (2)

With separate frames the input word occurs under the trace and the output
word after it. In either case this is a complex-linear trace-preserving
map. Its Choi operator is exactly

    J_{Λ_μ} = (1/D) sum_s μ(s) P_s.                     (3)

Indeed the Choi operator obtained directly from (2) is
D^(-2) sum_S c_S W_S^T tensor W_S, which equals (3) by expansion of P_s.
It is positive, hence the map is CP by Choi's theorem. It is also unital.

For the same input/output frame, composition of two maps (2) multiplies
their c_S. It corresponds exactly to convolution of independent sign masks
on (Z_2)^d (coordinatewise product). Thus this family of quantum channels
is identified faithfully with a classical stochastic convolution monoid.
The full matrix state can contain additional information; the statement is
about this specified multiplier family and the necessary diagonal data of
arbitrary channels. It is not a claim that every channel is a multiplier.

## 4. Exact forgetting vs. contrast

Let Λ be CPTP and suppose the entire output depends only on q of the
Hermitian input, i.e. Λ=Λ E_1 there (equivalently on density matrices).
For a Hermitian trace-zero kernel direction this equivalence follows by
perturbing I/D by a sufficiently small positive or negative multiple of
the direction. Extend by complex linearity. Suppose also that the retained
boundary obeys the unbiased transformation

    q(Λ(A)) = (Tr A, M x(A)),    x_i(A)=Tr(Γ_i A),

for a real d-by-d matrix M, on Hermitian A. Let σ_i be its singular values.
Using left and right singular directions as the two Clifford frames,
the degree-one diagonal transfers are σ_i. All higher transfers vanish:
the rotated higher words are annihilated by E_1 and thus by Λ.
Equation (1) now forces

    μ(s)= (1/D)(1 + sum_i σ_i s_i).

Evaluating it at s_i=-1 proves the necessary bound sum_i σ_i<=1.

The converse is constructive. For each singular pair v_i,w_i with
Γ(v)=sum_j v_j Γ_j, define

    Λ_i(A)=sum_{a=±1} Tr[(I+aΓ(v_i))A/2] (I+aΓ(w_i))/D.

This is a trace-preserving measure-and-prepare channel; the prepared
matrices are positive of trace one. It depends only on q and sends
x to w_i (v_i dot x). Mix these channels with weights σ_i and the
completely depolarizing channel with weight 1-sum_i σ_i. This produces
exactly the desired M. Therefore

    ∃ CPTP full-output forgetting channel implementing M
      iff ||M||_* = sum_i σ_i <= 1.                    (4)

This is stronger than a test of the particular output representative.
Unbiasedness is used for the sufficiency statement. Even if one permits
a fixed output translation, the same argument gives the necessary bound
on the linear contrast transfer, since input Γ_i are traceless.

Moreover, for ANY measure-and-prepare channel
Λ(A)=sum_j Tr(F_j A) ρ_j, define f_{j,i}=Tr(F_j Γ_i)/D and
t_j=Tr(F_j)/D. The cone result gives |f_j|<=t_j; positivity and normalization
give |x(ρ_j)|<=1. The transfer matrix is sum_j x(ρ_j) f_j^T and
its nuclear norm is at most sum_j |x(ρ_j)| |f_j|<=sum_j t_j=1.
Thus no purely classical measurement record, however large, can mediate
an unbiased transfer with nuclear norm greater than one on an arbitrary
unknown quantum input. Sufficiency already follows from the construction.
For isotropic M=p I this is the exact threshold p<=1/d. This says nothing
against storing classical, already-known preparation descriptions.

## 5. Graded retention: exact finite optimization

Fix k in {0,...,d}. Require a physical channel to erase each input word
W_S with |S|>k, and retain the same first-order contrast p in every direction:
Λ*(Γ_i)=p Γ_i. One may also require erasure of the orthogonal complement
of the generated algebra: the attaining maps (2) already have that property.
For necessity even the weaker condition c_S=0 for |S|>k suffices.
For k=0 the conditions allow p=0 only.

The exact achievable interval for p>=0 is [0,p_{d,k}], where p_{d,k}
is the following finite LP in a polynomial F on the grid
G_d={-d,-d+2,...,d}. Let T=sum_i s_i under uniform independent fair signs.

    p_{d,k} =
      max { E[T F(T)]/d : deg F<=k, F(t)>=0 for all t in G_d,
                                      E F(T)=1 }.    (5)

Proof: the distribution in (1) has density f=2^d μ relative to uniform,
with Fourier degree at most k. Averaging it over coordinate permutations
preserves positivity, the first moments p, and the degree bound. Every
symmetric multilinear polynomial of degree <=k is a polynomial in T of
degree <=k: symmetric characters of fixed degree are Krawtchouk
polynomials (or use the recurrence for elementary symmetric polynomials).
Conversely substituting T into an ordinary polynomial of degree <=k and
reducing s_i²=1 produces Fourier degree <=k. For the symmetric density,
the common first moment is E[T F(T)]/d. Thus (5) is necessary. Every
feasible F defines μ=F(T)/2^d and realizes its p by (2), including erasure
of all the specified words. Intermediate p values are attained by mixing
with uniform μ.

### Exact root formula for all d,k

The feasible set in (5) is a compact polytope. Its degree-k polynomial
space has dimension k+1, and normalization fixes one independent
affine equation. At every vertex, at least k grid evaluations must
vanish: with fewer, the homogeneous equations consisting of those
evaluations and normalization have a nonzero polynomial direction,
allowing both sufficiently small perturbations. A nonzero polynomial
of degree <=k cannot have more than k distinct roots. Each vertex is
therefore a normalized polynomial with exactly k distinct grid roots.

For R⊂G_d with |R|=k let P_R(t)=ε product_{r in R}(t-r), choosing
ε=±1 if possible so that P_R is nonnegative on all grid points. Discard
root sets for which no such sign exists. For k=0 take P_R=1.
The exact answer, with rational arithmetic only, is

    p_{d,k}= max_R
      [sum_{j=0}^d binom(d,j) (d-2j) P_R(d-2j)] /
      [d sum_{j=0}^d binom(d,j) P_R(d-2j)].            (6)

This is a finite certificate, not an efficient asymptotic algorithm.
The denominator is strictly positive for every admissible R. A linear
objective reaches its optimum at a vertex. Conversely each listed
polynomial normalized by its expectation is feasible, proving both
inequalities. The vertices can also be identified by the sign pattern
of adjacent roots, but that further reduction is not needed for (6).

### Explicit sharp cases

* k=1: F(t)=1+p t, so p_{d,1}=1/d.
* k=2 (d>=2): let a<=sqrt(d)<=b be the bracketing nonnegative grid
  values (possibly a=b). Then

      p_{d,2}=(a+b)/(d+ab).

  Every normalized degree-two polynomial with first coefficient p has
  F(t)=1+p t+q(t²-d), since E T²=d and E T³=0. For a<b, combine the
  inequalities F(-a)>=0 and F(-b)>=0 with respective weights
  b²-d and d-a². The quadratic coefficient cancels, leaving
  (b-a)[a+b-p(d+ab)]>=0. For a=b, F(-a)>=0 directly gives
  p<=1/sqrt(d). Attainment in both cases uses
  F(t)=(t+a)(t+b)/(d+ab): it is nonnegative on the grid because no
  grid point lies strictly between the two roots. It has expectation 1,
  and E[T F(T)]/d=(a+b)/(d+ab).
  As d→∞ this is asymptotic to 1/sqrt(d).
* k=d-1 (d>=2): c_[d]=0 forces sign parity to be fair. A negative-parity
  mask contains at least one negative sign. Therefore E[number of
  negatives]>=1/2, equivalently p<=1-1/d. Attainment: half the mass at the
  all-positive mask, half uniformly on masks having exactly one negative
  sign. This has equal first moments and zero top coefficient.
* k=d: use the all-positive deterministic mask, so p_{d,d}=1.

For any erased word of order j and common p, the union bound on the
number of negative signs also gives c_S>=1-j(1-p). Thus p>1-1/j
forces every order-j diagonal transfer to be strictly positive.

### Exponential diagonal-retention bound

For arbitrary CPTP Λ, let c_i be its first-order diagonal transfers.
Write f(p)=1-h_2((1+p)/2) (even in p). Shannon subadditivity gives

    D_KL(μ||unif)=d-H(μ)>=sum_i f(c_i).

Walsh Parseval gives E_unif[(D μ)^2]=sum_S c_S².
Jensen's inequality for log, applied under μ, implies
D_KL(μ||unif)<=log_2(sum_S c_S²). Consequently

    sum_S c_S² >= 2^(sum_i f(c_i)).                   (7)

Every |c_S|<=1, hence at least this many diagonal word transfers are
nonzero. Under the order cutoff and uniform p,

    sum_{j=0}^k binom(d,j) >= 2^(d f(p)).             (8)

For fixed p>0 this forces k=Ω(d), since for k/d<=1/2 the left side is
at most 2^(d h_2(k/d)). This is not a count of independent quantum
memory coordinates for arbitrary channels. It is a count of nonzero
diagonal coefficients, and equals the rank count only for the diagonal
multiplier family. The quantum bottleneck bound below has a separate proof.

## 6. Exact entropy law and quantum-memory lower bound

For any channel (2), its Choi spectrum follows from the rank-D P_s:

    J_{Λ_μ} ≃ diag(μ) tensor I_D/D,
    S_α(J_{Λ_μ}) = d+H_α(μ) for every 0<=α<=∞.         (9)

Both marginal states are I/D, so its Choi mutual information is

    I(R:B)_{J_{Λ_μ}} = d-H(μ).

This is a statement about the normalized Choi state, not the entropy
of a single boundary record or a particular input state's output.

For an arbitrary CPTP channel, set J=J_Λ, σ=J_B, and measure the joint
commuting P_s. On the product of marginals I/D tensor σ the distribution
is uniform: the partial trace over the input of P_s is I. Quantum
relative-entropy data processing under this measurement therefore gives

    I(R:B)_J >= D_KL(μ||unif)
              = sum_i f(c_i) + TC(μ),                 (10)

where TC(μ)=sum_i H(μ_i)-H(μ) is the classical total correlation of the
sign distribution. This does not assume a unital channel. Equality in
the first inequality holds for the constructed multiplier with that μ.

For a specified unbiased contrast matrix M with singular values σ_i<=1,
use its singular frames. The c_i are exactly σ_i. Choosing independent
signs with means σ_i in (2), in those input/output frames, attains
TC=0 and realizes the exact prescribed M. Therefore

    min_{CPTP Λ implementing M} I(R:B)_{J_Λ}
        = sum_i [1-h_2((1+σ_i)/2)].                   (11)

The corresponding multiplier has higher word coefficients
product_{i in S} σ_i. This exact optimum is over channels on the cube
carrier, not over smaller bottlenecks. In particular the optimum
depends only on the singular values of the reconstructed contrast
transfer, not on a spatial orientation.

If the physical operation factors as a CPTP encoder to an m-dimensional
quantum memory followed by a CPTP decoder, with no input-correlated
bypass or shared side resource, data processing and the Araki-Lieb
bound give I(R:B)<=I(R:memory)<=2 log_2 m. Thus

    log_2 m >= (1/2) sum_i f(σ_i).                    (12)

Even if the transfer is not exactly of the specified unbiased form,
if ||Λ*(Γ_i)-Γ_i||_op<=ε<=1 for every i, then the corresponding c_i
are at least 1-ε. Indeed the normalized trace pairing with Γ_i changes
by at most ε. Equation (12) then gives
log_2 m >= (d/2)[1-h_2(ε/2)].
At exact retention the known multiplicative-domain result can yield
stronger integer constraints, especially on the two chiral sectors for
odd d. Equation (12) is a quantitative lower bound, not an assertion
that a bottleneck of that dimension always exists for approximate p.

There is an additional cost when a prescribed transfer is maintained but
higher words are erased. For example take 0<p<1 uniform, and let ν be
the independent sign distribution with that mean. If c_S=0 for |S|=j,
data processing by the parity χ_S gives

    TC(μ)=D_KL(μ||ν) >= - (1/2) log_2(1-p^(2j)).

For disjoint erased subsets, these lower bounds add because their parities
are independent under ν and the joint divergence from a product is at
least the sum of marginal divergences. Thus a grade-k cutoff (k<d)
imposes the extra term
floor(d/(k+1))[-(1/2) log_2(1-p^(2(k+1)))] in (10).
No sharpness of this additional term is claimed. If no such cutoff is
imposed, the independent mask construction makes (11) exact.

## 7. Exact diamond-norm defect

Consider any real word multipliers a_S with a_empty=1, without assuming
their Walsh inverse is nonnegative. Define the complex-linear map
L_a by the same expansion as (2) but with coefficients a_S. Put

    w(s)=D^(-1) sum_S a_S χ_S(s),
    N(w)=sum_{s:w(s)<0} -w(s).

Let L_s be the CPTP map (2) with point mass at s. Then
L_a=sum_s w(s) L_s, and J_{L_s}=P_s/D have orthogonal supports. The
triangle inequality and a maximally entangled input show
||L_a||_diamond = sum_s |w(s)|. More importantly,

    inf_{Λ CPTP} (1/2)||L_a-Λ||_diamond = N(w).        (13)

Lower bound: J_{L_a} has negative mass N(w), while J_Λ is a state.
On the negative spectral projector the expectation difference has
magnitude at least N(w). The difference has trace zero, so its half
trace norm is at least N(w); the diamond norm dominates this test.
Upper bound: choose μ=w_+/(1+N(w)) and take Λ_μ from (2).
The signed weights w-μ have absolute sum 2N(w), giving the matching
diamond bound by the channel decomposition. This is an optimization
over all CPTP maps, not only diagonal competitors.

For the canonical degree-one retraction E_1, a_empty=a_{i}=1 and all
higher coefficients vanish. Then w(s)=(1+T(s))/D, hence

    inf_{Λ CPTP} (1/2)||E_1-Λ||_diamond
      = E_unif[(-1-T)_+]
      = [E|1+T|-1]/2
      = [(2m+1) binom(2m,m)/4^m - 1]/2,
        m=floor(d/2).                                 (14)

For the last equality, symmetry allows adding a further fair sign when
d is even; when d is odd, T has no zero and averaging |T±1| gives |T|.
The standard binomial sum
E|T_{2m+1}|=(2m+1) binom(2m,m)/4^m
follows by grouping positive and negative values and using
(n-2j) binom(n,j)=n[binom(n-1,j)-binom(n-1,j-1)].
The defect is 1/4 for d=2,3 and grows as sqrt(d/(2π)) by Stirling.
Unlike distances between two states or two channels, this distance from
a non-CP linear map need not be at most one. The witness is a reference
test, not an actual physical output of the forbidden operation.

## 8. Consequences for Obelisk

The operational arc is internally consistent: a sufficient predictive
quotient exists for the declared measurement operations. The additional
requirement that an unknown quantum input may be physically compressed
and still compose with arbitrary untouched references is strictly stronger.
The exact threshold (4), grade hierarchy (5)-(8), channel-entropy identity
(9)-(11), and resource bound (12) show what must change if that stronger
requirement is adopted. The full state can remain Markovian with additional
present-state relational variables; no retrieval of past records is
required by this result.

The term degree means number of independent Clifford generators in a
word. It does not mean number of agents, token count, number of physical
particles, topological fusion order, or that a word can be measured by
sequential sharp measurements alone. A faithful bridge to native
many-cell operations / allowed SymTFT boundary compositions would be a
separate theorem. The word algebra, its CP maps and its Choi reference
test must be connected to those operations explicitly.

Suggested formalization order:
1. Prove every nonempty signed-cube word is traceless and obtain the
   Hermitian word orthogonality lemma.
2. Construct the commuting doubled-word projections P_s and check
   their ranks, partial traces and character expansion.
3. Prove the finite sign-moment inversion and the necessary positivity
   inequalities; prove attainment via the Choi theorem or explicit
   Kraus/conditional-expectation construction.
4. Formalize the linear nuclear-norm threshold, then the elementary
   degree-two and parity endpoints.
5. Formalize the finite root certificate and entropy/diamond corollaries
   once the corresponding analytic machinery is available.
Do not repeat the already-landed affine reconstruction or generic
adaptive-history induction. A useful independent scope distinction is
between positive reductions and completely positive physical channels.

## Prior art and external leaves

- M.-D. Choi, *Completely positive linear maps on complex matrices*,
  Linear Algebra and its Applications 10 (1975), 285–290.
  https://doi.org/10.1016/0024-3795(75)90075-0
  (Choi positivity criterion.)
- E. Størmer, *A decomposition theorem for positive maps, and the
  projection onto a spin factor*, Math. Scand. 118 (2016), 106–118.
  https://arxiv.org/abs/1308.3332
  (Established trace-invariant positive projection onto spin factors.)
- D. Farenick et al., *Complete Order Equivalence of Spin Unitaries*,
  Linear Algebra and its Applications 610 (2021), 1–28.
  https://arxiv.org/abs/2006.06810
  (Matrix-level order and spin operator systems; no appeal to its
  general classification is needed in the present explicit regular-cube proof.)
- E. Kopel, *A sharp norm inequality for entanglement-breaking channels*,
  https://arxiv.org/abs/2609.27906
  (Adjacent nuclear-norm/entanglement-breaking bounds. The result here
  concerns the prescribed Clifford contrast subspace and exact
  input-forgetting condition, not the full generalized Bloch matrix.)
- Standard finite Walsh inversion, Choi trace identity, Shannon
  subadditivity, relative entropy data processing, Araki-Lieb,
  trace-norm duality, and channel diamond norm one are the other named
  mathematical inputs. The polynomial extremum is proved above.
  Hamming-symmetric low-degree kernels and Krawtchouk optimization
  are established subjects; exact historical priority of (6) and
  its use in this channel-retention setting has not been determined.
