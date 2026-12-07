# Four extra flips in the open label chain

Use the orthonormal configurations of length \(L\ge1\) with no neighboring occupied sites. A legal flip at site \(j\) has amplitude \(g_j\) and the same amplitude in reverse. Let \(H\) be the resulting adjacency matrix, \(a=00\ldots0\), \(b=10\ldots0\), \(P=1-n_L\), and \(\operatorname{ad}_H(B)=HB-BH\). The result below is a finite label-model identity.

## The coefficient

Put \(n=2L+3\), \(M=g_1\prod_{i=2}^L g_i^2\). Define the dimensionless weights by
\[
\langle a|\operatorname{ad}_H^n(P)|b\rangle
= -n!!\,M\left(\sum_i S_L(i)g_i^4+
                 \sum_{i<j}W_L(i,j)g_i^2g_j^2\right).
\]
The site that receives four extra flips has weight
\[
\begin{array}{c|cc}
 & i=L & i<L\\ \hline
 i=1 &16/15&3/5\\
 i\ge2 &(8i^2-5)/45&(6i^4+i^3-10i^2+i-1)/[15(2i-1)(2i+1)] .
\end{array}
\]
For two extra flips at each of \(i<j\), put
\[
u_1=1,\qquad u_i=\frac{i(i-1)}{2i-1}\ (i>1),\qquad
v_L(j)=
\begin{cases}
j(j+1)/(2j+1)&j<L,\\
(2j+1)/3&j=L .
\end{cases}
\]
Then \(W_L(i,j)=u_i v_L(j)+\delta\). Write \(s=2i-1\), \(r=j-i\). For \(r\ge3\), \(\delta=0\). For the other separations the corrections are

| Separation | Right site at receiver, \(j=L\) | Right site before receiver, \(j<L\) |
|---|---|---|
| \(r=1\) | \(-\dfrac{s^4+5s^3-5s^2+3s+80}{60s(s+2)}\) | \(-\dfrac{4s^5+43s^4+80s^3-154s^2+372s+1695}{360s(s+2)(s+4)}\) |
| \(r=2\) | \(\dfrac{(s+8)(3s^3+s^2+5s+15)}{360s(s+2)}\) | \(\dfrac{17s^6+390s^5+2750s^4+6660s^3+6473s^2+21510s+27720}{5040s(s+2)(s+4)(s+6)}\) |

For odd \(s\ge1\) the adjacent corrections are strictly negative and the distance-two corrections strictly positive (substitute \(s=1\), then group the terms of degree at least two for \(s\ge3\)). The signs refer to the normalized weights. The right factor is shifted forward one site relative to the single-extra-pair formula.

For unit amplitudes write \(E_L=-(2L+3)!!\,T_L\). With \(h=\sum_{j=1}^L(2j-1)^{-1}\) and \(h_2=\sum_{j=1}^L(2j-1)^{-2}\), the local sum gives, for \(L\ge3\),
\[
\begin{aligned}
 T_L={}&\frac{h^2-h_2}{32}-\frac{3L^2+8L+22}{48}h
 +\frac{L^4}{32}+\frac{163L^3}{2520}+\frac{82L^2}{315}
 +\frac{83L}{96}-\frac{403}{10080}\\
 &+\frac{127}{192(2L-1)}-\frac{37}{192(2L-3)}+\frac{5}{96(2L-5)} .
\end{aligned}
\]
The two short chains have \(T_1=16/15\) and \(T_2=12/5\).

## Proof of the decomposition and factorization

Work in the Taylor series of \(\langle a|e^{zH}Pe^{-zH}|b\rangle\). Freezing any site by setting \(g_i=0\) kills the cross entry. At the writer it prevents the transition, and at the receiver \(P\) commutes with the frozen dynamics. At an interior site the zero bit remains zero along both walks. The dynamics then split into independent left and right evolutions and \(P\) acts on the right alone. The left matrix entry is \(\langle 0\ldots0|10\ldots0\rangle=0\). Hence every surviving monomial involves every site. The parity of the number of toggles at each site is fixed by \(a,b\), which gives \(M\). There are four more toggles to allocate in sitewise even counts. This proves that the two displayed types exhaust the coefficient.

To count words, order all flips along \([0,2]\), with the receiver inserted at 1. A flip contributes \(dF\), where \(F(t)=t\) up to 1 and \(F(t)=2-t\) after 1. A word of length \(m\) cut after \(k\) flips thus has signed volume \((-1)^{m-k}/[k!(m-k)!]\). Adjacent sites' occupied intervals must be disjoint. For a prefix, record the signed volume under the requirement that its last site be empty throughout a given interval \([s_0,t_0]\). Denote it by \(p(X,Y)\), where \(X=F(s_0),Y=F(t_0)\). These are homogeneous polynomials. Splitting the ordered flips among the gaps gives iterated polynomial antiderivatives in the endpoint values, each flip adding one to the degree.

An ordinary extension (two flips, one occupied interval) integrates \(p(F(u),F(v))\) over \(u<v\) in either of the two gaps outside \([s_0,t_0]\). The result at degree \(d+2\) has the form \(A X^{d+2}+B Y^{d+2}\). At \(X=Y=1\) its value is \(\int_{[0,1]^2}p\), since the two gaps supply opposite triangles. Reflection of the entire remaining contour swaps \(X,Y\) and preserves the midpoint receiver. Every remaining site has even multiplicity, so reflection preserves the signed measure there. It follows that a prefix used through a single forbidden interval can be replaced by its symmetrization. In particular a separated polynomial is then determined by its degree and midpoint value. The ordinary prefix of length \(m\) has degree \(2m-1\) and midpoint
\[
 C_m=-\frac1{2^{m-1}(m-1)!}.
\]
Indeed, site 1 supplies \(-Y\), and an ordinary extension multiplies the midpoint of a separated degree-\(d\) polynomial by \(1/(d+1)\). In our target order, \(n!C_{L+2}=-n!!\).

By the [single-extra-pair calculation](pxp-next-order.md), an altered site \(i\) followed by an ordinary site has midpoint \(u_i C_{i+2}\). The resulting symmetrized single-interval polynomial equals \(u_i\) times that of an ordinary prefix of length \(i+2\), by the degree and separation just proved. Suppose the second altered site is \(j\ge i+3\). Its two occupied intervals require site \(j-1\) to place its one interval in one of three gaps. This calculation uses the prefix through \(j-2\) only under a *single* forbidden interval, namely the occupied interval of \(j-1\). Since \(j-2\ge i+1\), the preceding replacement is valid. We may therefore evaluate the second alteration at effective site \(j+1\) in a chain of effective length \(L+1\), with prefactor \(u_i\). Its single-extra-pair weight is exactly \(v_L(j)\), proving the factorization.

For \(j=i+2\) the intervening ordinary site's interval must avoid the two occupied intervals on **both** sides. For \(j=i+1\) the two altered sites impose exclusion directly on each other. For either separation, and for four extras at a single site, the block calculations below give the exact signed weights. When the block ends before the receiver, include one trailing ordinary site. The separated-polynomial result then makes the normalized answer independent of any remaining ordinary tail.

## Finite evaluation that proves the local formulas for every site

First take \(i\ge3\) and retain site \(i-1\) as the first site of a finite block. The three vectors of flip counts are
\[
 e=(2,6),\quad (2,4,4),\quad (2,4,2,4).
\]
Append a final 2 if the rightmost altered site is before the receiver. Denote the number of events by \(m=\sum e\). The ordinary prefix through \(i-2\) supplies
\(C_{i-2}(F(u)^d+F(v)^d)/2\) at the two flips of the first block site, with \(d=2i-5\). Count legal words of the block starting empty. Let \(N_e(k,r)\) count those with the last site empty after event \(k\), and with event \(r\) at the first block site. Reversal preserves legality, takes the cut to \(m-k\), and preserves the sign since \(m\) is even. Thus, upon summing over cuts, the two prefix marks and the factor \(1/2\) can be accounted for by counting all marks **before** the cut with coefficient 1. For a marked event \(r\le k\) its signed moment equals
\[
 \frac{(-1)^{m-k}(d+r-1)!}{(r-1)!(d+k)!(m-k)!}.
\]
This follows by integrating the \(r\)-th order statistic of \(k\) ordered points in \([0,1]\) against its \(d\)-th power and integrating the other branch independently. Divide by the reference \(C_{\ell+2}\), with \(\ell\) the site index at the end of the block. The ratio \(C_{i-2}/C_{\ell+2}=\prod_{h=1,3,\ldots,m-1}(d+h)\) gives the normalized weight
\[
 K_e(d)=\frac{1}{\prod_{h=2,4,\ldots,m}(d+h)}
 \sum_{1\le r\le k\le m}
 \frac{(-1)^{m-k}N_e(k,r)}{(r-1)!(m-k)!}
 \prod_{\substack{1\le h\le m\\h\notin[r,k]}}(d+h).
\]

The following integer recurrence specifies the finite arithmetic exactly. Start at the zero count vector. From a vector \(q\), increment any coordinate \(j\) with \(q_j<e_j\) whose neighboring counts are even. At step \(r\) permit only the first coordinate to increment. At step \(k\) discard vectors whose last count is odd. Sum the resulting word counts at \(q=e\). This gives \(N_e(k,r)\) by induction on the number of events.

For clarity, the [executable arithmetic certificate](pxp_four_extra.py) verifies the six evaluations of \(K_e\) as polynomial identities. After multiplication by \(\prod_{h=2,4,\ldots,m}(d+h)\), the displayed expression has degree at most \(m-1\). In each of the six proposed table entries, substitute \(i=(d+5)/2\). Its denominator divides the same product up to a constant, and the resulting numerator has degree at most \(m/2+2\le m-1\). The recurrence verifies equality at \(d=1,3,\ldots,2m-1\) in each case. Equality at these \(m\) distinct points proves the identities for every \(i\ge3\).

At \(i=2\) use the actual writer with count 1 in place of the leading 2. At \(i=1\) remove the leading 2 and decrease the first altered site's count by one. In either case use the same word recurrence with no marked step. The normalized weight is the sum of the signed cut volumes divided by \(C_{\ell+2}\). For an independent record of these twelve finite evaluations:

| \(i\) | Four, terminal | Four, interior | Adjacent, terminal | Adjacent, interior | Distance two, terminal | Distance two, interior |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 16/15 | 3/5 | 6/5 | 37/45 | 38/15 | 193/105 |
| 2 | 3/5 | 13/45 | 19/15 | 293/315 | 101/45 | 1531/945 |

To obtain the harmonic expression, put \(U_k=\sum_{i=1}^k u_i\). The sum of all factored terms \(u_i v_L(j)\) is
\[
 \frac{U_L^2-\sum_{i=1}^L u_i^2}{2}
 -\sum_{i=1}^{L-1}u_i u_{i+1}+\frac{2L+1}{3}U_{L-1}.
\]
Indeed the interior right factor is \(u_{j+1}\), so its partner indices run over the nonconsecutive pairs in \(1,\ldots,L\). Add the one-site table and the two correction rows, summing each interior correction over \(1\le i\le L-r-1\) and adding its terminal value at \(i=L-r\). Partial fractions give the displayed expression for \(T_L\), using \(u_i=((2i-1)-(2i-1)^{-1})/4\) for \(i>1\). Equivalently the unsummed tables give an all-length formula directly, including both short chains.

## Independent exact walks

The independent test constructs the full constrained graph. It computes the entry directly as
\[
 \sum_{k=0}^n(-1)^k\binom nk
 \sum_{x:\,x_L=0}(H^{n-k})_{a,x}(H^k)_{x,b}
\]
by integer matrix-vector products. Divide out \(M\) to leave a quadratic in the variables \(g_i^2\). Vary one amplitude over 1, 2, 3 to isolate its quadratic coefficient. Doubling two amplitudes and taking their mixed finite difference isolates the individual two-site coefficient. This checks every site, every pair, and the harmonic total for all \(1\le L\le12\).

| \(L\) | Order | Four at one site | Two at each of two sites | Total |
|---:|---:|---:|---:|---:|
| 3 | 9 | −2,247 | −4,368 | −6,615 |
| 4 | 11 | −46,068 | −123,222 | −169,290 |
| 5 | 13 | −1,021,449 | −3,495,492 | −4,516,941 |
| 6 | 15 | −24,239,280 | −101,729,160 | −125,968,440 |
| 12 | 27 | −16,280,130,749,148,000 | −150,696,108,094,881,150 | −166,976,238,844,029,150 |

Run `python3 pxp_four_extra.py` in this directory to reproduce both checks.
