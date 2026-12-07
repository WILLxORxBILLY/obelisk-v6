# Order 2L+5 in the open constrained label chain

The Hamiltonian flips site j with amplitude g_j if its neighbors are empty. The bra is empty, the ket has only site 1 occupied, and P projects onto last site empty. Use ad(H)(B)=HB−BH. Put n=2L+5 and M=g₁∏_{i>1}gᵢ². The entry is

    −n!! M Σ_{i≤j≤k} W(i,j,k) gᵢ²gⱼ²gₖ².

Equal indices give six extra flips. Exactly two equal indices give four plus two, including both orders along the chain. Three distinct indices give two plus two plus two. This exhausts the terms because each site must occur (freezing an interior site disconnects the receiver from the write, and freezing either endpoint kills the cross entry), and the endpoints of the walks fix each multiplicity modulo two.

## Explicit finite-sum formula for W

Partition the ordered multiset at every gap ≥3. Multiply the following factors, one per group. For a group starting at physical site p, put i=p plus the number of multiset entries in earlier groups. Let t be the number of entries in this group, and let h be their multiplicity vector from first site to last, including intermediate zeroes. Start a list of counts with 2+2h at each site. Append one 2 if the group's last physical site is before L.

* If i≥3 prepend 2 to obtain the vector e. Put d=2i−5 and m=sum(e). For a legal word with the prescribed counts starting empty, choose a cut k at which the last bit is empty. Let N(k,r) count these words with a flip of the first block site at position r. The factor is

      ∏_{h=1,3,…,m−1}(d+h) Σ_{1≤r≤k≤m} (−1)^(m−k) N(k,r) (d+r−1)! / [(r−1)! (d+k)! (m−k)!].

* If i=2 prepend 1. If i=1 subtract 1 from the first count. In either case call the resulting vector e, with length ℓ and sum m. Let N(k) count legal words with the last bit empty at the cut, without marking a flip. The factor is

      −2^(ℓ+t−1) (ℓ+t−1)! Σ_{k=0}^m (−1)^(m−k) N(k) / [k! (m−k)!].

These are fixed-size sums for all chain lengths. The longest count vector, including both caps, is (2,4,2,4,2,4,2), with 20 events. For an explicit integer evaluation start at a zero vector, increment a coordinate below its prescribed count if its neighbors' counts are even, and retain only first-coordinate increments at a marked step. At the cut discard odd last counts. The final count is N by induction on the word length.

## Proof of the formula

Use the signed contour F(s)=min(s,2−s) on [0,2], with P at 1. A word cut after k of m flips gets signed simplex volume (−1)^(m−k)/(k!(m−k)!). Two adjacent sites must have disjoint occupied intervals. A prefix ending at an ordinary site, constrained to avoid one interval, has polynomial AX^q+BY^q in the F-values of its two endpoints: the two flips of the ordinary site lie either both in the left gap or both in the right gap. Homogeneity gives the pure powers. Reversing the contour on the remaining sites interchanges X,Y and preserves their signed measures since each has even count. The symmetric polynomial is therefore determined by its degree and its midpoint value. At ordinary length b that value is C_b=−1/[2^(b−1)(b−1)!]. Ordinary extension integrates over the unit square at the midpoint and multiplies a separated degree-q midpoint by 1/(q+1). The writer starts with −Y. [Detailed interval proof](pxp-four-extra.md)

After a group with t extra pairs and one ordinary cap, the degree equals that of an ordinary prefix t sites longer. The next ordinary site's single occupied interval probes precisely this symmetric polynomial even if the site after it has several occupied intervals. Thus two ordinary sites between groups suffice for exact replacement by the shifted ordinary prefix times a scalar. If the chain ends with ordinary sites, one cap determines that scalar and every further extension preserves it.

For i≥3 the prefix before the leading 2 has midpoint C_{i−2} and contributes half the sum of the d-th powers at that site's two flip times. Reversal pairs the marks after the cut with those before it, absorbing the half. Integrating the marked r-th time before the cut gives (d+r−1)!/[(r−1)!(d+k)!]; the remaining branch contributes (−1)^(m−k)/(m−k)!. Dividing the prefix midpoint by the ordinary reference midpoint gives the displayed odd product. For i=1,2 the writer lies inside the counted block and ordinary signed simplex volumes suffice. Finally n! C_{L+3}=−n!!, proving the stated normalization.

## Connected three-site coefficient

For i<j<k let a,b,c be the isolated one-extra-pair weights at effective sites i,j+1,k+2, respectively (terminal flag only on c when k=L). Write B(x,y;end) for the normalized two-site weight from the [preceding order](pxp-four-extra.md). The connected residual is

    D = W − B(i,j;false)c − a B(j+1,k+1;k=L) + abc.

Indeed the product contributes abc; each adjacent pair contributes its deviation from the product, multiplied by the spectator. For the outer pair the middle spectator shifts its right site forward one, giving effective separation k+1−i≥3 and zero pair correction.

A gap ≥3 now makes D zero by factorization. For the four remaining ordered gaps (1,1),(1,2),(2,1),(2,2) its signs are +,−,−,+, for both endpoint conditions and all i. Here are details of the finite sign proof. For i≥3 put G=∏_{h=2,4,…,m}(d+h) for the three-site block. G times its normalized weight is a polynomial of degree ≤m−1: each summand cancels precisely the factors d+r through d+k from ∏_{h=1}^m(d+h). Each shifted one- or two-site denominator in the subtraction divides G up to a constant by the preceding tables (its linear factors are distinct even shifts in this range). The one-site weights grow at most linearly and two-site weights at most quadratically. Consequently G³D is a polynomial in i of degree ≤2m. In each of the eight cases the exact recurrence verifies that its forward differences of orders 0 through 2m at i=3 all have the asserted weak sign, strictly at order zero. The Newton expansion in binomial(i−3,q) proves the strict sign on every integer i≥3. The two writer-boundary evaluations at i=1,2 give the same strict signs. The function certify() contains the entire finite sign certificate.

## Exact walks

[Standard-library replay](pxp_six_extra.py) builds the full weighted graph independently and multiplies walk vectors from the two endpoints, summing over receiver configurations with the signed binomial cut weights. For each L=1,…,9 it checks the proposed cubic at amplitudes gᵢ=1+αᵢ for every nonnegative integer vector α of sum ≤3. In the squared amplitudes this is a unisolvent simplex grid: the Newton basis indexed by β uses at site i the factors zᵢ−(1+h)² for 0≤h<βᵢ. Its evaluation matrix is triangular by total degree with nonzero diagonal. Thus the comparison checks every individual monomial.
