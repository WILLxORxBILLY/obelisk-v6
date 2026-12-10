# Global confinement of the gates and averaged preparation

Start with the BM-008 global constants R,H,J,kappa,TA,TB and total averaged
preparation drift S. All apply to every competitive balanced model.

After a latent permutation the six small entries are U12,U21,U33 and their
V counterparts. Write either gate as

    T=[[1-a-e,e,a],[f,1-b-f,b],[c,1-c-d,d]],

where the six e,f,d entries across the two gates have total <=kappa.
The quotient off-diagonal entries in a fixed orthonormal basis are

    B12=sqrt(3)*(b-a)/2,
    B21=(b-a-2e+2f-4c-2d+2)/(2sqrt(3)).

Their product is A-x^2, x=(1-e-f-d)/2. Since |B21|<=(3+2kappa)/(2sqrt(3)),
the BM-008 individual q lower bound A0 implies

    |b-a|>=zeta:=4*(A0-1/4)/(3+2kappa).

The opposite tangent signs proved in BM-008 imply opposite B12 signs. Swap
latent states 1 and 2 if necessary so b_U-a_U>=zeta and a_V-b_V>=zeta.
This is a latent permutation, not an exchange of gates.

Put tau_g=tr(T_g)-1 and h_g=a_g+b_g-1. Then
h_g=-tau_g-e_g-f_g+d_g, so |h_g|<=T_g_bound+kappa. This gives initial
disjoint intervals for a_U and a_V and similarly b_U,b_V.

Let pi be the averaged preparation and eta=pi-(1,1,1)/3. The third-column
stationarity equations are exactly

    (a_g+1-d_g)*eta1+(b_g+1-d_g)*eta2=f_g,
    f_g=(pi*T_g-pi)_3+tau_g/3+(e_g+f_g_small-2d_g)/3.

The f on the right is a residual, distinct from the gate entry named f_small.
The two-by-two coefficient matrix is uniformly invertible because the two
gate imbalances have opposite signs. Bounds for eta1,eta2,eta3 and their
pair differences follow from its adjugate, retaining the joint residual
budget rather than independently allocating it twice.

Each drift is bounded by S/2: the BM-008 per-gate expression is
K0*(Dg/2+J+Kinv*min(DA,DB)/2), whose maximum at DA+DB<=H and Kinv>1 is
K0*(J+(1+Kinv)*H/4)=S/2. Each coordinate of a zero-sum drift is bounded by
half its L1 norm. Hence

    |f_U|<=S/4+TA/3+2kappa/3,
    |f_V|<=S/4+TB/3+2kappa/3,
    |f_U|+|f_V|<=S/2+(TA+TB)/3+2kappa/3.

The first-column stationarity identity gives

    |c-a| <= [|pi1-pi3|*a+pi_max*kappa+S/4]/pi3_min.

The second column gives the alternative bound with |pi2-pi3|*b, plus
|h_g|+kappa. Use the smaller of these bounds.

The skew quotient coefficient satisfies

    z=(c-a-tau_g/2-f_small+d)/sqrt(3).

With x in [(1-kappa)/2,1/2] and globally bounded q(T), the symmetric tangent
y has a known sign and y^2=q-x^2+z^2. Since b-a=2(y+z)/sqrt(3), this improves
the a,b intervals. Finite repetitions of these sound interval implications
remain global bounds; no numerical convergence assertion is used.

The tighter common q interval used here is

    qlo=[(s-R)^2+R^2-R*H]/D,
    qhi=[(s-R)^2+R^2+(s-R)*H+H^2/4]/[2(s-2R)^2]+max(TA,TB)^2/4.

It follows directly by expanding the eight nonnegative contrast deficits.
