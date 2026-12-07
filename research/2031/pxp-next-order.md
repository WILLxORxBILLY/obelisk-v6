# The second nonzero entry of the open constrained label chain

Take the orthonormal length-\(L\) bit configurations with no consecutive ones. The label-exchange Hamiltonian \(H\) toggles one bit when its neighbors are empty, with unit matrix entries and open ends. Put \(a=00\ldots0,\ b=10\ldots0,\ P=1-n_L\), and \(\operatorname{ad}_H O=HO-OH\). The requested entry is
\[
 \boxed{\displaystyle
 \langle a|\operatorname{ad}_H^{\,2L+1}(P)|b\rangle
 =-\frac{(2L+1)!!}{12}
 \left(3L^2+2L+11-3\sum_{r=1}^{L-1}\frac1{2r-1}\right)}
 \qquad(L\ge1).
\]

## Which histories contribute?

Temporarily give the site flips independent weights \(g_j\). Every Taylor coefficient of \(\langle a|e^{zH}Pe^{-zH}|b\rangle\) vanishes if any weight is set to zero. Freezing an interior bit at zero separates the write from the receiver, freezing the first bit prevents the transition, and freezing the last bit fixes the receiver. In any walk from \(a\) to \(b\) the first bit flips an odd number of times and the others flip evenly. Thus, at degree \(2L+1\), every surviving monomial is
\[
 g_1\prod_{i=2}^L g_i^2\ \cdot g_j^2 .
\]
Walks omitting a site can occur in the two exponential expansions; their signed sum vanishes. In a surviving sector exactly one site has an extra pair of flips. At \(j=1\) there are three flips at the written site. At \(j>1\) there are four flips there, giving two disjoint occupied intervals at that site. All other sites have their leading multiplicities. Histories containing temporary returns to a previous configuration are included.

For \(L\ge2\), the contribution to the commutator entry from each \(j\), divided by \(-(2L+1)!!\), is
\[
 w_{L,j}=
 \begin{cases}
 1& j=1,\\
 j(j-1)/(2j-1)&1<j<L,\\
 (2L-1)/3&j=L .
 \end{cases}
\]
For \(L=1\) the single site's weight is \(4/3\). Each listed sector survives individually.

## Signed interval count

Here are the steps that evaluate those weights. All integrals count finite ordered histories at one fixed degree. Put \(F(s)=s\) on \([0,1]\), \(F(s)=2-s\) on \([1,2]\), and insert the receiver at 1. Each flip contributes \(dF\). With \(r\) flips before the insertion and \(k-r\) after, each ordered word gets \((-1)^{k-r}/[r!(k-r)!]\), the exact weight in the two exponentials. Neighboring sites' occupied intervals must be disjoint.

Use \(X=F(s),Y=F(t)\) for a forbidden interval \([s,t]\) on the rightmost site of a prefix. A site with its usual two flips has one occupied interval. Extending a prefix with weight \(p\) by such a site applies the operator
\[
 (Tp)(X,Y)=\int_{0<u<v<s}p(F(u),F(v))\,dF(u)dF(v)
  +\int_{t<u<v<2}p(F(u),F(v))\,dF(u)dF(v).
\]
All polynomial integrals used below depend only on the \(F\)-values of the endpoints by iterated antiderivatives, even if the interval crosses 1. For homogeneous \(p\) of degree \(d\), the two summands are respectively multiples of \(X^{d+2}\) and \(Y^{d+2}\). At \(X=Y=1\) their domains in \(F\)-coordinates form the two triangles of the unit square, so
\[
 (Tp)(1,1)=\int_0^1\int_0^1p(X,Y)\,dX\,dY .
\]
For a prefix with leading multiplicities the weight is \(A X^{2m-1}+B Y^{2m-1}\) at length \(m\). Its midpoint value \(C_m=A+B\) obeys \(C_1=-1,\ C_{m+1}=C_m/(2m)\) because the starting polynomial is \(-Y\). Hence \((2L+1)!C_{L+1}=-(2L+1)!!\). [First-order derivation](pxp-end-response.md)

Let \(D_j\) be the prefix polynomial immediately after appending the site with extra flips. Its degree is \(2j+1\). If the chain ends there, its normalized contribution is \(D_j(1,1)/C_{j+1}\). If there is at least one more site, it is
\[
 \frac{\int_{[0,1]^2} D_j(X,Y)\,dX\,dY}{C_{j+2}}.
\]
This ratio stays constant for every longer chain: after one ordinary extension the polynomial is again separated into pure powers, and all further extensions multiply its midpoint value and the reference value by the same factor. In particular the remaining length drops out of the interior-site answer.

**Extra flips at site 1.** For this site to be empty throughout \([s,t]\), either all three flips occur after \(t\), or two occur before \(s\) and one after \(t\). Thus \(D_1=-Y^3/6-X^2Y/2\). Its midpoint value is \(-2/3\) and its square integral is \(-1/8\). Dividing by \(C_2=-1/2\) or \(C_3=-1/8\) gives \(4/3\) for \(L=1\), or 1 for \(L>1\).

**Extra flips at site \(j\ge2\).** Write \(q=2j-3\). The four flips bound two ordered occupied intervals with endpoint \(F\)-values \(U,V,W,Z\) in contour order. The preceding site must avoid both intervals. Only the part of \(D_j(X,Y)\) symmetric in \(X,Y\) affects its midpoint or square integral. Reversing the contour interchanges \(X,Y\) and reverses the endpoint list. Each ordinary site after site 1 carries an even number of differentials, including the four at site \(j\). Consequently reflection symmetrizes the left prefix for this calculation.

After symmetrization, the weight furnished by the preceding \(j-1\) sites is
\[
 \frac{C_{j-1}}2\,B(U,V,W,Z),\qquad
 B= U^q+Z^q+(W-V)(W^{q-1}-V^{q-1}).
\]
For \(j=2\), site 1's sole flip must occur after the fourth endpoint. Its weight \(-Z\) averages with \(-U\), giving this formula with \(q=1\). For \(j\ge3\), the ordinary occupied interval at site \(j-1\) can lie in any of the three remaining gaps, with endpoint \(F\)-values \((0,U),(V,W),(Z,0)\). The leading polynomial from site \(j-2\) averages to \(\tfrac12 C_{j-2}(x^{q-2}+y^{q-2})\). Integrating it over ordered endpoints in a gap with \(F\)-values \(l,r\) gives
\[
 \frac{C_{j-2}}{2(q-1)}(r-l)(r^{q-1}-l^{q-1}).
\]
Sum the three gaps and use \(C_{j-2}/(q-1)=C_{j-1}\).

There are exactly three placements of the two occupied intervals relative to \([s,t]\): both before, one on each side, or both after. Integrating \(B\) over these placements gives the following symmetric polynomial, with \(D_j^{\rm sym}=C_{j-1}S_q/2\):
\[
 S_q(X,Y)=
 \frac{X^{q+4}+Y^{q+4}}{6(q+3)}
 +\frac{X^{q+2}Y^2+X^2Y^{q+2}}{2(q+1)}
 -\frac{X^{q+1}Y^3+X^3Y^{q+1}}{3(q+1)}.
\]
For example, with all four endpoints before \(s\), the four individual \(q\)-th powers in \(B\) integrate to \(X^{q+4}/[6(q+1)]\) in total. The two subtracted mixed powers integrate to \(X^{q+4}/[3(q+1)(q+3)]\), giving \(X^{q+4}/[6(q+3)]\). In the split placement the triangles \(0<U<V<X\) and \(0<Z<W<Y\) integrate independently. They give the remaining two terms, including the subtraction from the shared middle gap.

Evaluating at the midpoint and integrating the unit square now give
\[
 D_j(1,1)=C_{j-1}\frac{q+2}{3(q+1)(q+3)},\qquad
 \int D_j=C_{j-1}\frac1{4(q+2)(q+5)}.
\]
Divide the first by \(C_{j+1}=C_{j-1}/[(q+1)(q+3)]\), and the second by \(C_{j+2}=C_{j+1}/(q+5)\). The resulting weights are \((2j-1)/3\) at the receiver and \(j(j-1)/(2j-1)\) in the interior. Finally, sum the weights using \(j(j-1)/(2j-1)=((2j-1)-1/(2j-1))/4\). This proves the boxed expression, including the separately checked \(L=1\) endpoint case.

## Regression and independent check

| Extra pair at site | \(L=5\), order 11 | \(L=6\), order 13 |
|---:|---:|---:|
| 1 | −10,395 | −135,135 |
| 2 | −6,930 | −90,090 |
| 3 | −12,474 | −162,162 |
| 4 | −17,820 | −231,660 |
| 5 | −31,185 | −300,300 |
| 6 | — | −495,495 |
| **Total** | **−78,804** | **−1,414,842** |

The independent replay builds the legal graph and computes the matrix entry by weighted integer walk counts. It doubles one flip weight at a time, divides out the mandatory monomial, and extracts each site's contribution from the difference. Every individual site weight and the closed sum pass for \(1\le L\le14\). [Exact replay](pxp_next_order.py)

The following order separates four extra flips at one site from two at each of two sites. [Order 2L+3 and exact walks](pxp-four-extra.md)
