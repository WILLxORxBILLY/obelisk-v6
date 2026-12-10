# BM-008: contact and mean localization

Status: analytic derivation; constants are evaluated separately. This concerns
the balanced design only. It does not presume common stationarity, centering,
or a symmetry exchanging the two gate retentions.

Fix s=3^(-1/4), lambda=1/2, and let R be an upper enclosure of the certified
BM-007 r. Consider any unrestricted model whose probability error is at most
R/4. All normalized contrast errors are at most R. Put

    t=1+R, D=t^2+R^2, L=s-2R, Delta=D/2-L^2,
    g=L^2/D, A0=(s^2-2sR)/D, kappa=1-sqrt(4g-1).

The predecessor Gram bound and the common-face theorem give G>=gI and a
common latent support pattern with total omitted mass at most kappa.
Also A,B>=A0: apply the determinant box argument to each individual gate.

## 1. Cross sign and a stronger necessary Gram inequality

Take the normal to the common face. The two normal coefficients n_A,n_B
belong to [-1/2,-1/2+kappa/2]. Write tangential coefficients t_A,t_B and
skew coefficients z_A,z_B, so A=n_A^2+t_A^2-z_A^2 and likewise B.
Then |t_A|,|t_B|>=sqrt(A0-1/4), and |t_A|,|t_B|<=sqrt(3)/2.
If the tangents have the same sign, the Rayleigh quotient in (1,-1)/sqrt(2)
is at most

    [(kappa/2)^2+(sqrt(3)/2-sqrt(A0-1/4))^2]/2.

The exact constants make this smaller than g, a contradiction. The tangents
have opposite signs. Since t_A^2-z_A^2 and t_B^2-z_B^2 are positive,
the reverse Lorentz Cauchy inequality now gives

    C <= n_A*n_B-sqrt((A-n_A^2)*(B-n_B^2))
      <= 1/4-sqrt((A-1/4)*(B-1/4)) < 0.

This is a regime-specific refinement of BM-004, not the same general trace
inequality. In particular, it fixes the sign of the minimizing Gram direction.

## 2. Total gate-contrast deficit

Choose the unit minimizing eigenvector (u,v) of G with u,v>0. Write
ell=u+v. The case min(su,sv)<R*ell is excluded by
s^2-3sR>D/2. Otherwise the determinant box minimum is

    s^2-2R(s-R)*ell^2.

As lambda_min(G)<=1/2, this implies

    (u-v)^2 <= Delta/[2R(s-R)] =: delta0.

Thus u,v>=m=(sqrt(2-delta0)-sqrt(delta0))/2. Define eight nonnegative
deficits by

    CA = [[s-R+a1,-R+a2],[-R+a3,-s+R-a4]],
    CB = [[-R+b1,s-R+b2],[s-R+b3,R-b4]].

Let H=sum(a_i)+sum(b_i). The four absolute factors in -det(uCA+vCB)
are their box minima plus nonnegative combinations of these deficits. Each
factor minimum is at least n=s*m-sqrt(2)*R. The linear increase in -det
is at least n*m*H; the remaining product terms are nonnegative. Therefore

    H <= Delta/(n*m).

The two normalized gate matrices are localized in total entrywise L1 norm,
not merely entry by entry.

## 3. Identity contrasts, traces, and an optional bootstrap

The same eigenvector inequality yields det(C0)>=2L^2. Write

    C0=[[t-d1,o],[p,t-d2]], d1,d2>=0.

Since D-det(C0)<=2Delta, and both summands below are nonnegative,

    (t^2-(t-d1)*(t-d2)) + (R^2+o*p) <= 2Delta.

Hence d1+d2<=J:=2Delta/(1-R). Also op<0 and
R-2Delta/R<=|o|,|p|<=R, so |o+p|<=K:=2Delta/R.

Using det(C0)>=2L^2 and the eight deficit signs gives

    |tr(MA)| <= [(s-R)*J+R*K+t*H]/(2L^2) =: TA,
    |tr(MB)| <= [R*J+(s-R)*K+t*H]/(2L^2) =: TB.

Moreover

    |A-B| <= [(s-R)*H+H^2/4]/(2L^2)+max(TA,TB)^2/4 =: E.

For the determinant term, split each four-deficit sum into its two products;
their total product is at most its squared sum divided by four. The positive
linear coefficient is s-R and the negative one is -R. These facts give the
displayed bound even when the two gates use different deficit budgets.

Because -C>=A0-1/2, the 2x2 eigenvector formula implies

    (u-v)^2 <= E^2/[8*(A0-1/2)^2].

This improves delta0 and hence H. One finite bootstrap step is sufficient;
there is no limiting or numerical-convergence claim.

## 4. Pair means and approximate common stationarity

For each gate and each preparation axis the exact probability diamond gives
|m_kgc|+lambda*|Cg_kc-Lg_target_kc|<=2epsilon<=lambda*R.
Consequently the total absolute gated pair mean is at most lambda*H.

Let DA=sum(a_i), DB=sum(b_i). Put K0=(1+2R)/(2L^2) and
Kinv=(s+H)*(1+2R)/(s^2-2sR). These bound the infinity norms of C0^-1 and
each physical gate inverse. Define m0=(m_XI+m_ZI)/2 and
n0=(m_XI-m_ZI)/2. The exact identity

    2*n0=(m_Xg-m_Zg)*Lg^-1

implies ||n0||_1<=lambda*Kinv*min(DA,DB)/2<=lambda*Kinv*H/4.
The two controlled diagonal identity means give

    ||m0||_1 <= lambda*J+lambda*Kinv*H/4.

For pi=(P_+X+P_-X+P_+Z+P_-Z)/4, the exact reconstruction identity
pi*Tg-pi=(mbar_g-m0)*C0^-1*W and ||row_i(W)||_1<=1/lambda imply

    ||pi*U-pi||_1+||pi*V-pi||_1
      <= K0*((1+Kinv)*H/2+2J).

The pair-midpoint difference satisfies

    ||pi_X-pi_Z||_1 <= K0*Kinv*H/2.

These are global bounds for every competitive model. They do not assert exact
centering, exact stationarity, or membership in the BM-007 local certificate.
