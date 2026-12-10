# Quantitative common-face theorem

Let D be the centered regular triangle with unit-circumradius vertices n1,n2,n3.
For x,y in D, set S=[x,y] and let w_i(v)=(1+2 n_i dot v)/3 be barycentric
weights. Suppose S^T S >= g I, where 2-sqrt(3)<g<=1/2.

Candidate conclusion:

    min_i [w_i(x)+w_i(y)] <= [1-sqrt(4g-1)]/3.

For stochastic 3x3 gates U,V, the coefficient vectors x,y lie in this triangle,
and w_i(x)=tr(P_i U)/3, w_i(y)=tr(P_i V)/3 for the three transpositions P_i.
Since S^T S >= Gram(U,V), the theorem would imply

    min_i tr(P_i(U+V)) <= 1-sqrt(4g-1)

whenever Gram(U,V)>=gI. After latent permutation, this bounds the total mass of
U12,U21,U33,V12,V21,V33. No common stationarity or trace hypothesis is used.

## Derivation

Put m=(x+y)/2, d=(x-y)/2. For z_i=n_i dot m and q_i=n_i dot d,

    |q_i| <= 1/2+z_i,
    g/2 <= z_i^2+q_i^2 <= z_i^2+(1/2+z_i)^2.

Therefore each z_i lies on one of two branches:

    z_i <= -(1+sqrt(4g-1))/4, or
    z_i >= -(1-sqrt(4g-1))/4.

If all three are on the second branch, write eta=(1-sqrt(4g-1))/4.
Then m belongs to 2 eta D, so ||m||<=2eta. But the Rayleigh quotient in the
input direction (1,1)/sqrt(2) gives g<=2||m||^2<=8eta^2.
This contradicts g>2-sqrt(3). Some index is therefore on the first branch,
and w_i(x)+w_i(y)=(2+4z_i)/3 gives the conclusion.

## Proposed sharpness family

Use coordinates n3=(1,0), n1=(-1/2,sqrt(3)/2), n2=(-1/2,-sqrt(3)/2).
For 0<=tau<=1/100 let

    x=(1-tau)n1+tau*n3,
    p=2tau-3tau^2/2,
    y=p*n1+(1-p)n2.

Then the normal and tangential rows of S are orthogonal. The normal squared
singular value is

    g(tau)=1/2-3tau/2+9tau^2/4,

and the tangential one is (3/4)(1-tau)^2[1+(1-3tau)^2], which exceeds it on the
declared range. The smallest combined barycentric weight is tau, and
1-sqrt(4g(tau)-1)=3tau. Convex combinations of the corresponding transpositions
realize this example with symmetric doubly stochastic gates.

The threshold is material: at g=2-sqrt(3), m=d_length=(sqrt(3)-1)/2 in the
vertex direction and its perpendicular gives an isotropic S^T S=gI without
the asserted common-face bound. No claim is made at or below that threshold.
