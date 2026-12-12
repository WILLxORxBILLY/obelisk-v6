# Local rigidity of the six-state witness

Let \(a=3-4\sqrt3/3\) and \(V=(v_0,\ldots,v_5)\) be the labeled
[six-state table](six_simplex.json). There is a neighborhood of \(V\)
in the space of all 30 real response entries in which **only \(V\)**
lies in the cube and contains \(aB_1^5\) in its hull. In particular no
small asymmetric change of this table can improve contrast. The [global classification](six_sharp.md)
also excludes improvements by distant simplexes.

## First-order conditions without a symmetry assumption

Fix contrast \(a\) throughout. This suffices since containing a larger
cross-polytope implies containing this one. Affine independence holds
near \(V\). For a nearby table \(Y\) let its affine coordinates be
\(\lambda_j^Y(x)=p_j^Y(1+q_j^Y\cdot x/a)\). These parameters are smooth
there by matrix inversion and strict positivity of the origin weights.
Feasibility requires \(|Y_{ji}|\le1\) and \(|q^Y_{ji}|\le1\).
At \(V\), the exact moment identities give \(q_j^V=v_j\) and
\(p_j^V=w_j/(5+a)\) for \(w=(1,1,1,1,1,a)\).

For a perturbation \(H\) with rows \(h_k\), differentiate
\(\lambda_j^Y(Y_k)=\delta_{jk}\) at \(Y=V\). The derivative as an affine
function of its argument has value \(-p_j^V v_j\cdot h_k/a\) at \(v_k\),
hence is
\[
 \dot\lambda_j(x)=-\frac{p_j^V}{a}\sum_k (v_j\cdot h_k)\lambda_k^V(x).
\]
Comparing constant and linear terms yields
\[
 \dot q_j=-\frac1a\sum_k p_k^V(v_j\cdot h_k)(v_k-v_j).
\]

Suppose a sequence of distinct feasible tables \(Y\) converges to \(V\).
Pass to a subsequence on which \((Y-V)/\|Y-V\|_F\) tends to a unit
matrix \(H\) in Frobenius norm. At the 20 entries with
\(\sigma=v_{ji}=\pm1\), the two cube constraints imply
\[
 \sigma h_{ji}\le0,\qquad
 L_{ji}(H):=\sum_k w_k(v_j\cdot h_k)(\sigma v_{ki}-1)\ge0.
\]
The second inequality says \(\sigma\dot q_{ji}\le0\). The argument uses
only differentiability and also covers sequences outside any prescribed
smooth family.

## Exact positive multipliers

Number rows and columns starting at zero. For a saturated entry in one
of the first five rows let its group be \((j+i)\bmod5\), which is 0, 1
or 2. The last row is group 3. Give the groups respective multipliers
\[
 \alpha=(36-15\sqrt3,\ 24+36\sqrt3,\ 46,\ 23).
\]
Each is positive. In \(\sum_{j,i}\alpha_{g(j,i)}L_{ji}\) over the
saturated entries, the coefficients of the ten free entries cancel.
Each other coefficient has the same strict sign as its corresponding
response. Hence this sum is both nonnegative and nonpositive. Every
saturated perturbation is zero and every \(L_{ji}=0\).

Restrict the rows of \(3L\) to groups 1 and 2 and the columns to the ten
free entries, in lexicographic order. The determinant is
\[
 5899180061491200 - 3405892976640000\sqrt3 \ne 0.
\]
Thus all free perturbations vanish as well, contradicting unit norm.
The [exact checker](six_local.py) verifies all coefficient signs,
cancellations and this determinant in \(\mathbb Q(\sqrt3)\). Run
`python3 six_local.py` from this directory.
