# Continuous exclusion of distant asymmetric designs

Let c=1/sqrt(3), and let B be the exact rational lower endpoint of the balanced
Gram-bound enclosure recorded in upper-001. The balanced optimum has distance
strictly greater than B by the equality-capacity theorem.

For one fixed exact rational three-state model, every predicted probability is
fixed. Every target probability is affine in (a,b). Therefore checking a
maximum error <=B at all four corners of a retention rectangle proves that
same bound throughout the rectangle. This check does not need an optimizer
lower bound, stationarity, symmetry, or a claimed optimal candidate.

Let c_lo<c<c_hi be exact rational enclosures. If a certified model rectangle
is [a_L,a_U] x [b_L,b_U] with b_L>0, then it covers the product-boundary
parameter interval

    [max(a_L,c_hi/b_U), min(a_U,c_lo/b_L)]

whenever this interval is nonempty. At any a in it, c/a lies in [b_L,b_U].

The finite exact model bank produced by cover-001 covers

    [c_hi, 0.754] and [0.766, 1]

by a union of such intervals. The original adaptive loop records partial
coverage because it conservatively started at c_lo, leaving the tiny enclosure
sliver [c_lo,c_hi] uncovered. That is a boundary-enclosure issue, not evidence
of a missing model in the physical domain.

The algebraic endpoint is handled separately. An endpoint model rectangle
contains

    [c_lo,c_hi] x [c_lo/c_hi,1].

For every physical boundary parameter a in [c,c_hi], one has
a in [c_lo,c_hi] and c/a in [c_lo/c_hi,1]. This certifies the actual endpoint
sliver using the exact physical restriction a>=c, rather than pretending the
irrational endpoint equals either rational enclosure.

The independent verifier selects a finite subcover, recomputes all model
probabilities from the exact stochastic matrices, checks every rectangle at its
four corners, verifies the interval images and their union, and checks the
endpoint patch. It does not trust the numerical objective values or the
adaptive run's coverage flag.

Consequently, on ab=1/sqrt(3), lambda=1/2, every design with

    a in [1/sqrt(3),0.754] union [0.766,1]

has distance <=B, strictly below the balanced point's distance. Combined with
coordinatewise monotonicity, the global protocol search may be restricted to

    lambda=1/2, b=1/(sqrt(3)*a), 0.754<a<0.766.

This is a continuum exclusion certificate. It does not determine the maximizing
point within the remaining interval or prove a symmetry under exchanging a,b.
