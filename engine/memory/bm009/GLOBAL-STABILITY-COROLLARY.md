# Global linear stability at the balanced optimum

## Statement

Fix the balanced target and preparation strength in BM-009. Let X be the set
of all attainable image-coordinate points x=(P,Q,UQ,VQ), where the underlying
P,U,V are nonnegative row-stochastic and Q belongs to [-1,1]^(3x2). Let f(x)
be the maximum absolute error over the 24 target probabilities. Let Z be the
finite set of image-coordinate points obtained from the two exact BM-007/BM-008
centers by latent permutations and simultaneous reversal of both signed
preparation pairs and of the readout matrix.

There is a constant C>0, depending only on this fixed experiment, such that

    dist_infinity(x,Z) <= C [f(x)-epsilon_star]  for every x in X.

The constant is not numerically evaluated in this pass. This is an existence
theorem about the complete admissible three-state class. It is not a uniform
claim over different target designs, state counts, or data-generating classes.

## Dependencies

1. BM-009 global minimax and equality classification: min_X f=epsilon_star
   and argmin_X f=Z.
2. BM-008 exact local secant certificates at the two centers: uniformly positive
   active-inequality multipliers and a uniformly invertible selected secant
   matrix on the closed image-coordinate boxes of radius 1/1000. These properties
   extend to the finitely many copies by the stated exact symmetries.

## Proof

At a center z put h=(x-z,f(x)-epsilon_star), including the epigraph coordinate.
Each of the 30 active inequality slacks has the exact quadratic identity

    g_i(x,f(x)) = [grad g_i(z,epsilon_star)+(H_i h)/2] h.

Four preparation row-sum equalities give E h=0. The epsilon row and column
of every Hessian vanish. Hence all matrix bounds depend only on x-z, and the
certificate needs no separate bound on the epigraph coordinate.

Write A(h) for the 30 secant rows. The local certificate supplies mu_i(h)>=m>0
and unrestricted equality multipliers nu(h) such that

    e_epsilon = A(h)^t mu(h) + E^t nu(h).

Consequently, for an admissible x in the local box,

    f(x)-epsilon_star = sum_i mu_i(h) g_i(x,f(x))
                     >= m sum_i g_i(x,f(x)).

The selected 31-by-31 submatrix B(h) of [A(h)^t,E^t] is invertible throughout
the closed model-coordinate box. Its inverse is continuous there and is
uniformly bounded by a finite number K. Equivalently, h is obtained by applying
(B(h)^t)^(-1) to a selected vector of the active inequality slacks and the four
zero equality slacks. Since the inequality slacks are nonnegative,

    ||h||_infinity <= K sum_i g_i(x,f(x))
                   <= (K/m)[f(x)-epsilon_star].

Taking the maximum of K/m over the finitely many symmetry copies gives one
local constant C0. Thus distance to Z has this linear bound whenever x is in
one of the local boxes.

The original parameter domain is compact: it is a product of row simplices
and a closed response cube. The polynomial image map to X is continuous, so
X is compact. The function f is continuous. Remove the union of open boxes
of radius 1/2000 about Z and call the remaining compact set K_out. If K_out
is empty, C0 suffices. Otherwise K_out contains no minimizer, so the established
global equality classification and compactness give

    gamma = min_{x in K_out} [f(x)-epsilon_star] > 0.

Every image coordinate lies in [-1,1], and preparation coordinates lie in
[0,1], so dist_infinity(x,Z)<=2. On K_out the claimed estimate holds with
C=2/gamma. Inside the removed open boxes the local bound C0 applies. Taking
max(C0,2/gamma) proves the statement.

This proves a linear rate, rather than only qualitative convergence of
near-minimizers. Computing a usable explicit global C would additionally
require a positive numerical gap on K_out; that task remains open.

## Interpretation

Within the declared common three-state model class, an excess error tending
to zero forces the entire preparation/readout/image representation toward
the finite set of exact minimizers at a linear rate. At exact optimality,
centered preparation pairs, a positive common stationary row, and the six
zero transitions are forced by the equality classification. They were not
assumed for competing models in the global proof.
