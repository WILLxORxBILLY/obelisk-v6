# Exact response-image chart and strict exclusion box

For a nondegenerate response triangle Q, replace U,V by their response images
QA=UQ,QB=VQ. Coordinates are

    x=(P[12],Q[6],QA[6],QB[6],epsilon),

with four row-sum equalities on P. The probabilities are
(1+P Qg)/2, g=I,A,B. Every row of QA and QB must lie in the triangle with
vertices Q. Conversely these triangle inclusions reconstruct unique
nonnegative row-stochastic U,V by barycentric coordinates. Thus this is an
equivalent chart of the unrestricted model, with no stationarity assumption.

Fix the negative orientation of the certified BM-007 Q. Each barycentric
numerator, multiplied by -1, is a quadratic nonnegative area constraint.
The active set consists of the same 22 signed probability slacks, P[1,0],
1-Q[0,0], and the six zero-transition area numerators. All 30 are degree at
most two; their Hessians H_i are constant rational symmetric matrices.

Let x* be the exact certified point and A0 have rows grad g_i(x*). For any
displacement h, the exact identity is

    g(x*+h)=Abar h,  Abar_i=grad g_i(x*)+(H_i h)/2.

Take a rational multiplier vector y0=(mu0,nu0), proposed numerically, and a
rational preconditioner C for an invertible selection B0 of 31 columns of
M0=[A0^T,E^T]. The three remaining multiplier coordinates stay fixed.
For a declared box |h_j|<=rho, j<30, define

    D_ki=(1/2) sum_j |(H_i)_kj| rho,
    v_k=(1/2) sum_j |sum_i mu0_i (H_i)_kj| rho,
    N=|I-C B0|+|C| D_selected,
    b=|C(e_epsilon-M0 y0)|+|C| v.

If a positive rational q satisfies q>=b+Nq, and a positive rational w
satisfies Nw<w, every permitted Bbar is invertible and the exact selected
multiplier correction has absolute value <=q. If all corrected inequality
multipliers stay strictly positive, then every admissible model in the box
obeys epsilon>=epsilon*. Equality forces x=x*, because [Abar;E] has full
column rank. No epsilon-coordinate radius is needed: all Hessian rows and
columns in that coordinate vanish.

The rigorous computation checks these inequalities using outward integer
interval arithmetic, verifies the 30 exact contact enclosures, and verifies
that the response triangle retains negative orientation throughout the box.
The numerical LP is only the source of a proposed rational y0.

This is a local exclusion theorem in the full model. The earlier global
support, contact, and mean bounds do not yet prove that every global
competitor belongs to this box or to another certified representative.
