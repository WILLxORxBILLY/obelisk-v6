# An unrestricted six-state bound

For any six cube points containing \(c B_1^5\) in their convex hull,
\[
             c < 147/200 = 0.735 .
\]
The lower construction in `six_simplex.md` gives \(c\ge3-4\sqrt3/3\) for the optimum. The bound below uses no symmetry or self-duality. The [sharp proof](six_sharp.md) uses the pair bound below and classifies all equality cases.

## Positive weights and sign deficits

It suffices to treat \(C=147/200\le c\le1\). Full dimension forces an affinely independent simplex, with strictly positive origin weights \(p_j\). As in the companion proof its affine coordinate functions \(p_j(1+q_j\cdot x/c)\) give
\[
 |q_{ji}|\le1,\quad
 \sum p_j v_j=\sum p_j q_j=0,\quad
 \sum p_j v_j q_j^\top=c I,\quad
 q_j\cdot v_k=c(\delta_{jk}/p_j-1).
\]
Set \(x_j=(v_j+q_j)/2\), \(z_j=(v_j-q_j)/2\), and choose signs \(s_{ji}\) so that \(x_{ji}=s_{ji}|x_{ji}|\), breaking ties arbitrarily. Put
\[
 r_j=5-v_j\cdot q_j=5+c-c/p_j=\sum_i (1-x_{ji}^2+z_{ji}^2)\ge0.
\]
**Pair bound.** If distinct rows \(j,k\) have Hamming distance \(d\), let \(L=|5-2d+c|\), and let \(\{L\}\) denote fractional part. Then
\[
 r_j+r_k\ \ge\ L+\{L\}(1-\{L\}).
\]

To prove it, in a single coordinate write \(X=|x_{ji}|,Y=|x_{ki}|, Z=s_{ji}z_{ji}, W=s_{ki}z_{ki}\). The cube bounds give \(|Z|\le1-X, |W|\le1-Y\). The loss \(b=1-XY+ZW\) is nonnegative, since \(XY+(1-X)(1-Y)\le1\). Its cost is \(D=2-X^2-Y^2+Z^2+W^2\). For \(0\le b\le1\),
\[
 D-(2b-b^2)=(1-X^2)(1-Y^2)+Z^2+W^2-2XYZW+Z^2W^2\ge0.
\]
For \(b>1\), we have \(XY<ZW\le(1-X)(1-Y)\), so \(X+Y\le1\) and \(D\ge1+2ZW\ge2b-1\). Thus \(D\ge F(b)\) where \(F(t)=t+\{t\}(1-\{t\})\). The function is nondecreasing and subadditive. For fractional parts \(u,v\), the subadditivity slack is \(2uv\) if \(u+v\le1\), and \(2(1-u)(1-v)\) otherwise. Finally, \(\sum_i s_{ji}s_{ki}b_i=5-2d+c\) by averaging both cross-product equations. Sum the costs and apply subadditivity to finish the pair bound.

We will also use the function \(f(t)=\{t\}(1-\{t\})\) for signed real arguments. It has the same subadditivity slack as \(F\), and \(f(-t)=f(t)\).

## Weight bounds and sign columns

Every weight satisfies \(p_j\ge c/(5+c)>.1281\). Applying the pair bound and \(1/p_j+1/p_k\ge4/(p_j+p_k)\) gives
\[
 p_j+p_k\ge
 \frac{4c}{10-|5-2d|+c^2+2c\mathbf 1_{d\ge3}}.
\]
These six functions increase on \([C,1]\). Evaluating at \(C\) and rounding down in units of \(10^{-4}\) gives the following lower bounds for distinct rows.

| Distance | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Pair weight in units of \(10^{-4}\) | 5306 | 3899 | 3081 | 2670 | 3262 | 4193 |

In particular if rows have the same sign parity (even or odd number of minus signs), their weight sum is at least \(h=.3081\) and their reciprocal weight sum is at most \(4/h\). The latter follows directly from \(1/p_j+1/p_k\le(10+2c-F(L))/c\).

In any column, both sign classes have weight at least \(c/2\). Indeed \(\sum p_j x_{ji}=0\) and \(\sum p_j |x_{ji}|\ge\sum p_j(x_{ji}^2-z_{ji}^2)=c\). Singleton and empty classes are impossible since the five other rows alone weigh more than \(5\cdot.1281>1-C/2\). No two sign columns coincide up to negation. If they did, after flipping columns to make them agree, each row would satisfy
\[
 x_{ji}x_{jk}-z_{ji}z_{jk}
 \ge |x_{ji}|+|x_{jk}|-1.
\]
The left side has weighted sum zero by averaging both cross-covariance equations, while the right side has weighted sum at least \(2c-1>0\).

## Excluding unbalanced signs

Suppose one column has two minority and four majority rows. Write \(t\) for the minority weight and \(q=1-t\) for the majority weight. The next argument rules out any such column for which the four majority reciprocal weights have sum at most \(8/h\). Two patterns ensure this.

1. **Paired majority.** The four majority rows can be partitioned into two same-parity pairs. Add the two reciprocal sum bounds.
2. **Overlapping minorities.** Suppose two minority pairs are \(\{a,b'\},\{a,d\}\), where \(b',d\) have equal parity and the remaining triple \(T\) all have the same parity. Relabel to take \(p_{b'}\le p_d\) and use the first column. Then \(p_d\ge h/2\), and adding the three same-parity pair bounds in \(T\) gives \(\sum_{i\in T}1/p_i\le6/h\). Thus the four reciprocal weights again have sum at most \(8/h\).

By Cauchy, \(16/q\le 8/h\), hence \(.3675\le t\le1-2h=.3838\). For any pair of majority rows of total weight \(u\), and for any single majority row of weight \(w\), Cauchy also gives
\[
 \frac4u+\frac4{q-u}\le\frac8h,\qquad
 \frac1w+\frac9{q-w}\le\frac8h.
\]
Solving these quadratics bounds every majority pair from above and every majority triple from below by
\[
 u\le b(q)=\frac{q+\sqrt{q(q-2h)}}2,\qquad
 q-w\ge l(q)=\frac{q+h-\sqrt{(q-h)^2-hq/2}}2.
\]
For \(q\ge2h\) the first bound is increasing and the second decreasing in \(q\). Indeed the radicand in the second is \((q-5h/4)^2-9h^2/16\).

Take bounds \(b\ge b(q), l\le l(q)\) with \(b<t<l\). Drop the nonpositive \(-z^2\) terms in the column moment. The minority contributes at most \(t\). On the majority maximize \(\sum p_j X_j^2\) for \(0\le X_j\le1\), \(\sum p_j X_j\le t\), a valid relaxation by zero mean for \(X_j=|x_{ji}|\). The maximum uses the entire allowance and can be taken at a vertex, hence has at most one entry strictly between zero and one. As \(b<t<l\), exactly two entries are one and one is fractional. If the two full weights sum to \(y\) and adding the fractional row's whole weight gives \(Y\), the majority contributes
\[
 t-\frac{(t-y)(Y-t)}{Y-y}\le t-\frac{(t-b)(l-t)}{l-b}.
\]
The loss increases in each of the two gaps. Therefore
\[
 C\le c\le 2t-\frac{(t-b)(l-t)}{l-b}.
\]
The upper bound increases in \(t\) for fixed \(b,l\). The checker covers \([.3675,.3838]\) by 1,630 closed intervals of width \(10^{-5}\). For each interval it uses \(q\) at the left endpoint, the largest possible \(q\), rounding both square roots upwards by integer arithmetic. It checks \(b<t<l\) throughout, and that the displayed upper bound evaluated at the right endpoint is strictly smaller than \(C\). This contradicts the moment requirement.

## Finite classification of signs

The accompanying standard-library checker `python3 six_signs.py` enumerates all \(\binom{25}{5}=53130\) sign patterns up to column negations and ordering, with row labels retained. The 25 columns are the 15 two-element minority sets and ten three-element sets containing row zero. Sign parity comparisons are unchanged by column negation. After the two exclusions above one more test suffices.

Let \(L_{ij}\) be the integer table entry at the Hamming distance between rows \(i\ne j\), raised to at least 3675 on a minority pair since \(c/2\ge.3675\). Put \(L_{ii}=2562\). For every permutation \(\sigma\) of the six rows, necessity gives
\[
 \sum_i L_{i,\sigma(i)}\le10^4\sum_i(p_i+p_{\sigma(i)})=20000.
\]
The checker gives the following counts in order.

| Test | Patterns |
|---|---:|
| Paired majority | 44808 |
| Overlapping minorities | 1770 |
| Permutation contradiction | 6480 |
| Remaining five-cycle type | 72 |

For each remaining pattern, the checker finds a row, called the special row, such that all columns split three against three and the following property holds. Flip columns to make the special row negative in each one. On removing it the five negative pairs constitute a simple 2-regular graph on five vertices, hence a five-cycle. Order the other rows by this cycle. Every column's signs on them are cyclic shifts of \((-,-,+,+,+)\). Only the signs have been constrained. Entries, primal and dual, and weights may still differ freely subject to the original equations.

## A quadratic bound with a loss for fractional entries

For each column use \(x,z\) for its restrictions to the five ordinary rows, and star for its special entry. Let \(a=-x_*\in[0,1]\), \(b=z_*\), \(S(y)=\sum_i y_i\), and
\[
 E(y)=\tfrac12\sum_{i=0}^4(y_i-y_{i+1})^2
\]
with cyclic indices. We claim
\[
 J=E(x)-E(z)+aS(x)+bS(z)
 \le 5-\sum_i |x_i|(1-|x_i|).
\]

First take \(X_i\) independently equal to its prescribed sign with probability \(|x_i|\), and zero otherwise. The checker tests all 32 possibilities for the prescribed signs \((-,-,+,+,+)\), giving \(E(X)\le5\) and \(E(X)+S(X)\le5\). These bounds also apply after a cyclic shift. Interpolating in \(a\) and taking expectations gives
\[
 E(x)+aS(x)+\sum_i |x_i|(1-|x_i|)\le5,
\]
since each variable has coefficient one on its square in \(E\), and independence preserves cross products.

For the remaining term set \(p=p_*\), \(m=(1-p)/5\), \(\delta_i=p_i-m\) on ordinary rows. Any two nonadjacent ordinary rows have Hamming distance four since their sets of negative columns are disjoint two-element sets. Removing any ordinary row leaves four ordinary rows that can be paired across distance four. Thus every ordinary weight lies between \(.1281\) and \(1-2(.3262)-.1281<.22\). Consequently
\[
 \|\delta\|^2\le\sum_i(p_i-.175)^2\le 5(.05)^2 < 2mp.
\]
Here \(m,p\) are both at least \(.1281\). Also, with \(\bar z=S(z)/5\),
\[
 \sum_i(z_i-\bar z)^2=\tfrac15\sum_{i<j}(z_i-z_j)^2\le2E(z).
\]
Indeed each distance-two difference squared is at most twice the sum of its two consecutive differences squared, and each consecutive difference occurs on two such paths. The zero mean of \(z\) with the special row included gives \(pb=-mS(z)-\delta\cdot z\). Completing the square and applying Cauchy yields
\[
 bS(z)\le\frac{(\delta\cdot z)^2}{4mp}
 \le\frac{\|\delta\|^2}{4mp}\sum_i(z_i-\bar z)^2\le E(z),
\]
which proves the claim.

Let \(G=\sum_{i\ne *,k}|x_{ik}|(1-|x_{ik}|)\) and \(\rho=r_*=5+c-c/p\). Summing \(J\) over all columns, using \(x_j\cdot x_i-z_j\cdot z_i=c(\delta_{ji}/p_j-1)\) for full rows, gives
\[
 25-G\ge c\sum_{j\ne *}1/p_j+5c
 \ge\frac{25c}{1-p}+5c.
\]
Since \(p=c/(5+c-\rho)<1\), we have \(0\le\rho<5\). Rearrangement gives
\[
 5(5-6c-c^2)\ \ge\ G+P(\rho),\qquad
 P(r)=\frac{5c^2 r}{5-r}.
\]

## The special row forces a positive loss

Put \(u_k=1-|x_{*k}|\) and \(U=\sum_k u_k\). Then
\[
 \rho\ge\sum_k(2u_k-u_k^2)\ge 2U-U^2,\qquad \rho\ge U.
\]
For every ordinary row \(j\), the cross equation with the special row gives
\[
 \left|\sum_k x_{jk}-c\right|
 =\left|\sum_k(u_k x_{jk}-z_{*k}z_{jk})\right|\le U,
\]
using \(|z_{*k}|\le u_k\) and \(|x_{jk}|+|z_{jk}|\le1\).

If \(0\le U\le1-c\), each row sum lies in \([c-U,c+U]\subset[0,1]\). The fractional loss \(f\) is smallest on that interval at \(c+U\), since \(c>1/2\). Subadditivity in each row gives
\[
 G\ge 5(c+U)(1-c-U)\ge 5c(1-c-U).
\]
Thus \(G+P(\rho)\ge 5c(1-c-U)+P(2U-U^2)\). This last expression decreases with \(U\) on the interval, since \(P'(r)=25c^2/(5-r)^2\le25c^2/16\) for \(0\le r\le1\) and \(2(25c^2/16)<5c\). Its minimum is \(P(1-c^2)\).

If \(U\ge1-c\), then \(\rho\ge1-c^2\) by monotonicity of \(2U-U^2\) up to one and \(\rho\ge U\) thereafter. This gives the same lower bound. Hence
\[
 5(5-6c-c^2)\ge \frac{5c^2(1-c^2)}{4+c^2}
 \quad\Longrightarrow\quad 3c^3+12c\le10.
\]
But \(3C^3+12C>10\), a contradiction. This excludes \(c\ge .735\) without assuming cyclic symmetry of the actual simplex. The later [sharp proof](six_sharp.md) improves this bound to the attained value.
