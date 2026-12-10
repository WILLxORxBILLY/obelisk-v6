# A quantitative design gap on the full permitted domain

Write c=1/sqrt(3), epsilon_star=r(a_star)/4, and assume the peak global
model certificate and uniform admissible branch certificate proved in BM-010.
The branch satisfies r'(a_star)=0 and r''<-431/500 throughout [.754,.766].
Twice integrating this inequality from a_star gives

    epsilon_star-d(a,c/a,1/2) >= (431/4000)*(a-a_star)^2.

This uses d<=r/4; it does not assume that the branch is the global minimax
curve away from the peak. The factor is (431/500)/(2*4).

Outside the central interval, the accepted exact BM-006 construction bank
gives d<=B. The exact comparison in checks/design_comparisons.py proves

    epsilon_star-B > (1/50000)*max((a_star-c)^2,(1-a_star)^2).

The interval computation bounds both squared endpoint distances outward;
its positive comparison margin exceeds 2.15032867200495e-7. Since the maximum
squared distance on [c,1] is at an endpoint, and 431/4000>1/50000, we obtain
the uniform full-boundary inequality

    epsilon_star-d(a,c/a,1/2) >= (a-a_star)^2/50000.

For a general admissible design, define

    L=max(a,c), U=min(1,c/b).

The product condition ab<=c and a,b<=1 imply L<=U. Both boundary points
(L,c/L) and (U,c/U) dominate (a,b) coordinatewise. The accepted reset-mixture
monotonicity and response scaling therefore give

    d(a,b,lambda)
      <= 2lambda*min(d(L,c/L,1/2),d(U,c/U,1/2))
      <= 2lambda*[epsilon_star-max((L-a_star)^2,(U-a_star)^2)/50000].

Equivalently,

    epsilon_star-d(a,b,lambda)
      >= (1-2lambda)*epsilon_star
         +(lambda/25000)*max((L-a_star)^2,(U-a_star)^2).

All terms on the right are nonnegative. Equality at the maximum forces
lambda=1/2 and L=U=a_star. As c<a_star<1, L=a_star implies a=a_star, and
U=a_star implies b=c/a_star=b_star. This proves uniqueness on the full
domain, including points with a=1 or b=1, without a separate interior
compactness argument and without assuming an a/b exchange symmetry.

The uniform coefficient 1/50000 is a proved conservative constant. No claim
is made that it is sharp. The stronger central coefficient is also a
certified lower bound, rather than the exact local Taylor coefficient.
