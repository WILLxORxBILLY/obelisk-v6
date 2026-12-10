# From global gate bounds to two coarse response-image boxes

This is a global confinement argument, not yet a local optimality certificate.
Normalize latent labels as in the gate-confinement lemma. BM-008 forces the
identity off-diagonals to have opposite signs, leaving two orientations. Use
the original exact center for C012>0 and the exact stationary-dual center for
C012<0. The latter is a center construction, not a transformation imposed on
an arbitrary competitor.

For either center form the fixed linear map

    Astar(Q)=(Ustar Q-Q LAstar, Vstar Q-Q LBstar).

Its kernel contains Qstar. Let alpha=Q[0,0], which is in [-1,1], and
E=Q-alpha*Qstar. Then E[0,0]=0 and every other coordinate initially obeys
|E_j|<=2. The exact intertwining equations imply

    Astar(E)=alpha*(-deltaT Qstar+Qstar deltaL)
                -deltaT E+E deltaL+1*t_g,

where t_g=mbar_g-m0 Lg. The BM-008 means and the gate/contrast bounds control
every coefficient. The absolute bound uses |alpha|<=1, so no sign restriction
is needed in this first step.

For each of the five free E coordinates, choose a rational row w of weights
on the twelve intertwining equations. If B is Astar restricted to those five
coordinates, then exactly

    E_j = w B E + (e_j-wB)E.

The second term is bounded explicitly, not rounded to zero. This supplies
sound inequalities |E|<=b+N|E|. Starting with the proved bound 2 and applying
this map a fixed number of times, intersecting with previous bounds, gives
global enclosures. Floating point is used only to propose the rational rows w;
all error coefficients and finite bound steps are checked with integer intervals.

Now use the valid global transformation P_+k<->P_-k, Q->-Q, keeping U,V, to
choose alpha>=0. All contrasts are unchanged and the means change sign.
The same absolute bounds still hold. Let pi_star and ell be the constant and
linear parts of the first barycentric coordinate for Qstar. Then

    Qstar_j dot ell = 1[j=0]-pi_star_0.

For the minus-X preparation, nonnegativity gives

    alpha*pi_star_0 >= -v_minusX dot ell-max_j |E_j dot ell|.

Since the center's minus-X barycentric coordinate is exactly zero, this yields
an explicit lower bound on alpha close to one, including strict positivity.
The readout bound already gives alpha<=1. Hence Q is close to Qstar.

For every preparation and barycentric index j, the exact formula

    P_ij=pi_star_j + [Pstar_ij-pi_star_j
                     +delta_v_i dot ell_j-(P_i E) dot ell_j]/alpha

then bounds P using stochastic convexity and the E bounds. Finally

    Qg-Qgstar=(alpha-1)*Qgstar+alpha*Qstar*deltaL_g+E*Lg+1*t_g

bounds both response-image matrices. Each operation preserves enclosure.
The resulting two boxes are globally exhaustive after the proved latent
permutation and simultaneous preparation/readout sign reversal. Their size
must still be small enough for an exclusion or further contraction argument.
