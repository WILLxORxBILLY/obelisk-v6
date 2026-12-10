# Anisotropic determinant and contact localization

Fix the exact BM-007 asymmetric stationary design and the outward cutoff R
from its root certificate. All competitors with error<=R/4 are unrestricted.
Let a,b be its two strengths, D=(1+R)^2+R^2, m=min(a,b), M=max(a,b), and

    K=[[a^2-2aR+2R^2, -R(a+b)+2R^2],
       [-R(a+b)+2R^2, b^2-2bR+2R^2]],
    mu=lambda_min(K), Delta=D/2-mu, g=mu/D.

For a unit direction (u,v), write p=|u|,q=|v|,ell=p+q. The entrywise contrast
error in u CA+v CB is at most R ell. If ap,bq>=R ell, maximizing its determinant
over that enclosing entry box gives

    -det(u CA+v CB) >= (ap-R ell)^2+(bq-R ell)^2 = (p,q) K (p,q)^t >= mu.

If one of ap,bq is at most R ell, the other must be larger because m>2R.
The corresponding box maximum gives a lower bound

    -det(u CA+v CB) >= m^2-2 sqrt(2) M R > D/2.

The final strict comparison and mu>0 are checked exactly. Also det(C0)>0
from the identity entry box, and det(C0)<=D. Since q(L)=-det L+(tr L)^2/4,
every direction has quotient q>=g, so the stochastic Gram matrix obeys G>=gI.
The accepted stochastic upper bound lambda_min(G)<=1/2 still applies.

The accepted common-face theorem now bounds the same six-entry leakage by
kappa=1-sqrt(4g-1). The individual Gram diagonals are at least

    A0a=(a^2-2aR)/D, A0b=(b^2-2bR)/D.

Their certified minimum exceeds 1/2. The same-sign tangent Rayleigh test from
BM-008 remains strictly below g, so the gate tangents have opposite signs.
The reverse Lorentz inequality gives

    C <= 1/4-sqrt((A-1/4)(B-1/4)) < 0.

Thus the minimum Gram eigenvector has u,v>0. Its small-coordinate case is
excluded by the strict determinant bound above, and it satisfies
u^t K u<=D/2. Put d=|u-v|, c=-K12>0, and
B0=D/2-(K11+K22)/2-K12. Then

    c d^2 - |K11-K22| d/sqrt(2) <= B0.

The exact positive root bounds d. Setting delta0 to its squared bound gives
u,v>=(sqrt(2-delta0)-sqrt(delta0))/2=:m0. Each minimum determinant factor is
at least min(a,b)m0-sqrt(2)R=:n0>0. For the same eight nonnegative gated
contrast deficits as BM-008, their total H obeys

    H <= Delta/(n0 m0).

Indeed their linear contribution to the negative determinant is at least
n0 m0 H and their remaining product contributions are nonnegative. The base
quadratic contributes at least mu. The eigenvalue bound gives an upper
negative determinant of D/2.

The same calculation gives det(C0)>=2 mu. With C0 diagonals 1+R-d1,1+R-d2,
and off-diagonals o,p, the identity arguments therefore give

    d1+d2<=J=2Delta/(1-R), op<0,
    |o+p|<=Kskew=2Delta/R,
    R-Kskew<=|o|,|p|<=R.

The trace bounds become

    TA=[(a-R)J+R Kskew+(1+R)H]/(2mu),
    TB=[R J+(b-R)Kskew+(1+R)H]/(2mu).

For the Gram-diagonal difference, retain the anisotropic baseline:

    |A-B| <= [|(a-b)(a+b-2R)|+(M-R)H+H^2/4]/(2mu)
              +max(TA,TB)^2/4 = E.

The positive cross-term magnitude is bounded below by
cstar=sqrt((A0a-1/4)(A0b-1/4))-1/4. The two-by-two eigenvector formula yields
(u-v)^2<=E^2/(8 cstar^2). One finite bootstrap improves H.

All subsequent mean and stationarity arguments use the identical exact
mean-contrast and zero-sum reconstruction identities, with

    K0=(1+2R)/(2mu),
    Kinv=max_{t in {a,b}} (t+H)(1+2R)/(t^2-2tR).

The individual q intervals retain the corresponding strength t:

    qlo_t=[(t-R)^2+R^2-RH]/D,
    qhi_t=[(t-R)^2+R^2+(t-R)H+H^2/4]/(2mu)+T_t^2/4.

No interchange of a and b or centering/stationarity assumption for competitors
is made. The interval calculation checks all strict regime hypotheses.
