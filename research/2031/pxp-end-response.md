# First end-to-end response of the open constrained label chain

## 1. From legal assignments to the PXP chain

Let there be \(n=L+1\) sites of increasing depth and \(n\) distinct labels of increasing rank, \(L\ge1\). Each legal permutation is one orthonormal configuration. The Hamiltonian is the zero-diagonal, unit-weight adjacency matrix of all legal single transpositions. Assume the legal ranks at site \(i\) are exactly \([i-1,i+1]\cap[1,n]\).

In a legal permutation, the first unaccounted site \(i\) either has rank \(i\), or has rank \(i+1\). In the latter case rank \(i\) must be at site \(i+1\), since all earlier sites have been accounted for and rank \(i\) cannot reach site \(i+2\). Induction decomposes the permutation uniquely into disjoint adjacent transpositions of the increasing assignment. Conversely every such collection is legal. Mark each transposition by a bit on the corresponding bond. The legal strings of length \(L\) have no consecutive ones.

Exchanging occupants of two sites requires two distinct ranks admissible at both. Only consecutive sites have two common ranks, precisely their own two ranks. An edge therefore toggles one bit, provided its neighbors are empty. With exterior neighbor projectors equal to the identity, this is exactly \(H=\sum_{j=1}^L h_j\), \(h_j=p_{j-1}X_jp_{j+1}\), \(p_j=|0\rangle\langle0|_j\), on the legal subspace. This also proves the boundary cases of the identification. The graph is the Fibonacci cube.

Use the orientation \(a=00\ldots0\), \(b=10\ldots0\), \(P=p_L\), and \(\mathrm{ad}_H(O)=HO-OH\). The contrast between \((a-ib)/\sqrt2\) and \((a+ib)/\sqrt2\), in that order, is \(2\,\operatorname{Im}\langle a|e^{itH}Pe^{-itH}|b\rangle\).

## 2. Vanishing below order \(2L-1\)

Introduce independent commuting formal weights \(g_j\) multiplying \(h_j\). At order \(k\), each coefficient is a homogeneous polynomial of degree \(k\) in these weights. Every contributing walk from \(a\) to \(b\), with a diagonal insertion \(P\), flips bit 1 an odd number of times and each other bit an even number of times.

The full cross term vanishes identically when any \(g_j=0\). For \(j=1\), bit 1 cannot change. For \(1<j<L\), bit \(j\) remains empty on the sector containing \(a,b\). The two sides then evolve independently, and the evolved receiver acts only on the right while the two configurations differ on the left. For \(j=L>1\), the receiver commutes with the Hamiltonian. Thus every nonzero monomial contains every \(g_j\). Combining divisibility with flip parity gives the minimum degree \(1+2(L-1)\). At that degree the only possible monomial is \(g_1g_2^2\cdots g_L^2\). This coefficient-wise argument matters: histories that omit a site can exist but cancel in the sum.

## 3. Induction for the leading entry

Use a formal variable \(z\) and write \(E_L=\langle a|\mathrm{ad}_H^{2L-1}(P)|b\rangle\). The coefficient of \(z^{2L-1}\) in \(\langle a|e^{zH}Pe^{-zH}|b\rangle\) is \(C_L=E_L/(2L-1)!\). By section 2 we can retain exactly one flip at site 1 and exactly two at every other site, with all weights now one.

Read each matrix product from its row \(a\) to its column \(b\). Encode the two exponentials by an ordered parameter on \([0,2]\), inserting \(P\) at 1. Put \(F(s)=s\) for \(0\le s\le1\), \(F(s)=2-s\) for \(1\le s\le2\). Each flip contributes the signed differential \(dF\). An ordered word of \(r\) flips before the insertion and \(k-r\) after has signed integral \((-1)^{k-r}/(r!(k-r)!)\), exactly its exponential weight. Thus this integration is a finite counting identity at the selected order.

Site 1 is occupied from its sole flip to the end. Every other site is occupied on one interval between its two flips. The legal histories are precisely those whose adjacent occupied intervals are disjoint; coincident flip times have measure zero. The receiver requires the final site's occupied interval to avoid the midpoint 1. Combining histories by their site-labelled flip times counts each ordering once.

Let \(W_m(s,t)\), \(0\le s\le t\le2\), be the signed integral for the first \(m\) sites with these multiplicities, requiring site \(m\) to be empty throughout \([s,t]\). For \(m=1\) the flip must occur after \(t\), so \(W_1(s,t)=-F(t)\). At length \(m+1\) the new occupied interval \([u,v]\) lies entirely before \(s\) or entirely after \(t\). The preceding site must be empty on \([u,v]\). Consequently
\[
 W_{m+1}(s,t)=
 \int_{0<u<v<s}W_m(u,v)\,dF(u)dF(v)
 +\int_{t<u<v<2}W_m(u,v)\,dF(u)dF(v).
\]
Here \(C_m=W_m(1,1)\).

Inductively \(W_m(s,t)=A F(s)^d+B F(t)^d\), \(d=2m-1\). Integrating either monomial by its polynomial antiderivative, using \(F(0)=F(2)=0\), gives the coefficients for exponent \(d+2\):
\[
 A'=\frac{A}{(d+1)(d+2)}+\frac{B}{d+2},\qquad
 B'=\frac{A}{d+2}+\frac{B}{(d+1)(d+2)}.
\]
These antiderivatives also apply when an integration interval crosses the turning point of \(F\). At \(s=t=1\), \(F=1\), so only the sum matters. It satisfies \(A'+B'=(A+B)/(d+1)\). Thus
\[
 C_1=-1,\quad C_{m+1}=\frac{C_m}{2m},\qquad
 E_1=-1,\quad E_{m+1}=(2m+1)E_m.
\]
In particular \(E_L=-(2L-1)!!\). Restoring \(z=it\) and taking twice the imaginary part gives
\[
 \Delta_L(t)=\frac{(-1)^L}{2^{L-2}(L-1)!}\,t^{2L-1}
                 +O(t^{2L+1}).
\]
The result uses unit-amplitude exchanges. Keeping the individual weights multiplies the leading term by \(g_1\prod_{j=2}^L g_j^2\).

The independent integer replay constructs the bit graph, counts walks from each endpoint configuration, inserts the receiver and sums with alternating binomial coefficients. It checks the zero orders and leading coefficient for \(L=1,\ldots,14\). It gives \(-78{,}804\) at order 11 for \(L=5\) and \(-1{,}414{,}842\) at order 13 for \(L=6\). The [all-length next-order proof](pxp-next-order.md) derives both values and separates the contribution of each site. [Replay](pxp_end_response.py)

## 4. Which depths, labels and aspect ratios realize the chain?

Let \(0<x_1<\cdots<x_n\) and \(0<y_1<\cdots<y_n\). A label is legal at depth \(x_i\) exactly when \(x_i\le y_j\le\rho x_i\). For given lists the following conditions are necessary and sufficient:

- \(x_i\le y_{\max(1,i-1)}\) for all \(i\), and \(y_{i-2}<x_i\) for \(i\ge3\).
- \(\displaystyle\max_{1\le i\le n}\frac{y_{\min(n,i+1)}}{x_i}\le\rho<
  \min_{1\le i\le n-2}\frac{y_{i+2}}{x_i}\), with an empty minimum equal to \(+\infty\).

The rank bands are contiguous, so testing the extreme included labels and the first excluded labels on each side proves both directions. The strict upper endpoint excludes the next rank even at a breakpoint.

There are examples of every finite length at **every fixed \(\rho>1\)**. Choose a rational \(q\) with \(\rho^{1/3}<q\le\sqrt\rho\), and let \(x_i=cq^{i-1},\ y_i=q x_i\). Then \(y_j/x_i=q^{j-i+1}\) belongs to \([1,\rho]\) exactly for \(-1\le j-i\le1\). For \(\rho=2\) use \(q=4/3\). A common scale \(c\) puts all depths and labels on an integer grid for each finite length, or within a bounded interval if desired. At \(\rho=1\), a site can admit at most one distinct label, so a positive-length chain is impossible.

## 5. Literature comparison

The graph is the classical Fibonacci cube, introduced by Hsu. Olmos, González-Férez, Lesanovsky and Velázquez give precisely the open nearest-neighbor-blockade Hamiltonian, use nested-commutator series, and analyze how boundary and system size enter the short-time expansion. Their section V treats occupation density from the empty configuration. Its series has even powers. Here the observable is an off-diagonal matrix element between the vacuum and a single *edge* excitation; its odd series is equivalently the empty-state response \(i\langle a|[h_1,P(t)]|a\rangle\) to an infinitesimal pulse at the opposite endpoint. [Hsu](https://doi.org/10.1109/71.205649) · [Olmos et al., especially sections III–V and appendix D](https://arxiv.org/pdf/1203.0385)

Published PXP propagation work also treats out-of-time-order correlators and Holevo information following a perturbation. A separate short-time expansion for Rydberg arrays by Lienhard et al. addresses connected density correlations after a ramp. Those observables and preparations give different Taylor coefficients. [Quantum information scrambling in quantum many-body scarred systems](https://doi.org/10.1103/PhysRevResearch.4.023095) · [Lienhard et al., appendix E](https://doi.org/10.1103/PhysRevX.8.021070)

I searched for the edge-to-edge density response, vacuum local-pulse response, short-time boundary commutators, Fibonacci-cube walk formulations, and the double-factorial coefficient. I did not locate the specific all-length coefficient or the induction above in the sources searched. This establishes a literature comparison, not a priority claim. The theorem concerns the stated label model.
