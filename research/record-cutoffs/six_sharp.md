# The sharp six-state threshold and all equality cases

Ten preparations request the mean readouts \(\pm c e_k\), one pair per coordinate in five dimensions.
Each of six classical states has one fixed vector of five means in the cube.
The preparation distributions may be arbitrary and each must sum to one.

**Theorem.** For \(0\le c\le1\), there exist six vectors with
\[
 c B_1^5\subseteq\operatorname{conv}(v_0,\ldots,v_5)\subseteq B_\infty^5
 \quad\Longleftrightarrow\quad
 c\le a:=3-\frac{4\sqrt3}{3}
 \quad\Longleftrightarrow\quad 3c^2-18c+11\ge0.
\]
At equality there is exactly one simplex up to permuting the states, permuting coordinates
and flipping whole coordinate signs. Its ten preparation distributions are unique.
In particular **every optimal simplex is self-dual** in the normalization below, and
every pair of distinct optimal vertices has inner product \(-a\).

For \(0<c\le a\) exactly six states are needed since the requested points affinely
span five dimensions. Above \(a\) at least seven are needed.

The [attaining table](six_simplex.json) is verified in
[Lean](../../ObeliskV6/Analysis/Memory/HadamardSix.lean).
The upper bound and uniqueness are a computer-assisted mathematical proof.
Their finite steps use the [exact checker](six_sharp.py) and [integer data](six_sharp.json).
The checker uses only the Python standard library. To reproduce from the repository root, run

```sh
cd research/record-cutoffs
python3 -BI six_simplex.py | diff - six_simplex.json
python3 -BI six_sharp.py
```

## 1. Attainment

Use the five cyclic shifts of
\[
 (-1,1,1,3-2\sqrt3,2\sqrt3/3-1)
\]
and the row \(-\mathbf1\). Assign origin weights \(p=(1,1,1,1,1,a)/(5+a)\).
The weighted mean is zero and the weighted second moment is \(aI\).
Thus \(p_j(1\pm (c/a)v_{jk})\) are nonnegative normalized weights with means
\(\pm c e_k\) whenever \(0\le c\le a\). The polynomial criterion follows by
factoring at the roots \(3\pm4\sqrt3/3\).

## 2. Constraints on arbitrary competitors

It is enough to treat \(c\ge a\). We will also use the rational number
\(C=69059/100000<a\) in strict exclusions.
The hull is full dimensional, so the six points are affinely independent.
The origin is interior. Its barycentric coordinates \(p_j\) are positive and sum to one.
Write the affine coordinates at a general point \(y\) as
\[
 \lambda_j(y)=p_j(1+q_j\cdot y/c).
\]
The ten endpoints force \(|q_{jk}|\le1\). Reconstructing \(y\), summing the
coordinates and evaluating them at the vertices give
\[
 \sum p_jv_j=\sum p_jq_j=0,\qquad
 \sum p_jv_jq_j^\top=cI,\qquad
 q_i\cdot v_j=c(\delta_{ij}/p_i-1).
\]
In particular we know the cross products even when \(q\) and \(v\) differ.

Put \(x=(v+q)/2\), \(z=(v-q)/2\), with the vectors as rows, and \(P=\operatorname{diag}(p)\).
Then \(|x_{ik}|+|z_{ik}|\le1\), \(p^\top x=p^\top z=0\) and
\[
 xx^\top-zz^\top=c(P^{-1}-\mathbf1\mathbf1^\top),\qquad
 x^\top P x-z^\top P z=cI. \tag{1}
\]
Choose a sign for every entry of \(x\), with either sign allowed independently at zero.

**Weight inequalities.** For two distinct rows at Hamming distance \(d\) in these signs,
\[
 p_i\ge\frac C{5+C},\qquad
 p_i+p_j\ge H_d:=\frac{4C}{10-|5-2d|+C^2+2C\mathbf1_{d\ge3}}. \tag{2}
\]
Here is a derivation including the fractional correction that matters in this range.
The diagonal loss \(r_i=5+c-c/p_i=\sum_k(1-x_{ik}^2+z_{ik}^2)\) is nonnegative,
giving the first bound. In a single coordinate let \(X,Y\) be the two magnitudes of
\(x\) and let \(Z,T\) be the two entries of \(z\) multiplied by their respective signs of \(x\).
Put \(b=1-XY+ZT\) and \(L=2-X^2-Y^2+Z^2+T^2\).
Since \(|Z|\le1-X, |T|\le1-Y\), we have \(0\le b\le2\).
Write \(F(s)=s+\{s\}(1-\{s\})\) for \(s\ge0\), with braces denoting fractional part.
We have \(L\ge F(b)\). For \(b\le1\), expand
\[
 L-(2b-b^2)=(1-X^2)(1-Y^2)+Z^2+T^2-2XYZT+Z^2T^2\ge0.
\]
For \(b>1\), \(XY<ZT\le(1-X)(1-Y)\) gives \(X+Y\le1\), so
\(L\ge1+2ZT\ge2b-1\ge F(b)\).
The function \(F\) is increasing and subadditive. For fractional parts \(u,v\)
the subadditivity slack is \(2uv\) when \(u+v\le1\) and \(2(1-u)(1-v)\) otherwise.
The signed sum of the five \(b\)'s with signs given by the row sign products
is \(5-2d+c\) by (1). Thus
\[
 10+2c-c(1/p_i+1/p_j)=r_i+r_j\ge F(|5-2d+c|).
\]
Expanding the right side yields (2) by \(1/p_i+1/p_j\ge4/(p_i+p_j)\)
and monotonicity of the resulting bound in \(c\) on \([C,1]\).

**Column restrictions.** The weighted absolute sum in any column is at least
\(c\) by (1). The positive and negative parts have equal weighted sum. Therefore
each sign class has weight at least \(C/2\). No class has size zero or one.
Indeed, each weight exceeds \(.121\) and each same-parity pair of rows weighs
more than \(.291\) by (2). Here parity counts minus signs modulo two.
Among any five rows the parity sizes are \(5+0,3+2\) or \(4+1\), up to order.
Summing pair bounds within each nonsingleton class gives a total above
\(5(.291)/2\) in the first two cases and above \(2(.291)+.121\) in the last.
Each exceeds \(1-C/2\).

Two columns cannot have the same signs up to reversal. Aligning such columns would give
\[
 x_{ik}x_{il}-z_{ik}z_{il}\ge |x_{ik}|+|x_{il}|-1
\]
in every row. By (1) the weighted sum on the left vanishes and the right
side has weighted sum at least \(2c-1>0\).

## 3. A common inequality for all sign patterns

Let \(W\) be symmetric with zero diagonal, nonnegative entries and positive total sum.
It may depend on \(x\). Define
\[
 G_b(x;W)=\sum_{i<j} W_{ij}(b+x_i\cdot x_j).
\]
For feasible data, (1) gives the identity
\[
 G_b(x;W)=\tfrac12\sum_k(z^k)^\top W z^k-(c-b)\sum_{i<j} W_{ij}, \tag{3}
\]
where \(z^k\) is column \(k\) of \(z\). Every such column lies in \(p^\perp\).
If \(W\) is strictly negative definite on that hyperplane, then a positive
lower bound for \(G_C\) excludes the case. A nonnegative lower bound for
\(G_a\) forces \(c=a\) and \(z=0\). This is where the common origin weights
control all five differences between primal and dual vectors.

Two elementary facts make finite verification possible.

1. A function affine in each entry separately is a convex combination of its
   corner values. One may round each entry independently to its interval endpoints
   with its mean preserved.
2. For fixed \(W\) it suffices to test the hyperplanes at the vertices of a polytope
   of possible normalized \(p\)'s. Indeed if \(y\ne0\) and \(y^\top Wy\ge0\), then
   \(h=p^\top y\ne0\) at each vertex. Applying nonpositivity to
   \(y-h\mathbf1\in p^\perp\) gives
   \(2h y^\top W\mathbf1\ge y^\top Wy+h^2\mathbf1^\top W\mathbf1>0\).
   Thus all the vertex values of \(h\) have the same sign. No convex combination
   of the vertices is orthogonal to \(y\).

## 4. All patterns except the five-cycle

Modulo column sign flips, there are 15 two-element negative sets and ten
three-element negative sets containing row zero. The five columns are distinct.
The checker enumerates all \(\binom{25}{5}=53130\) choices and all 720 row
permutations, using unordered columns. It checks that the resulting orbits
are disjoint and exhaust the choices.

| Cases | Exact check |
|---|---|
| 128 orbits | The simplex of weights cut by (2) and the two-element column weight bounds is empty. |
| 23 orbits | On 951 boxes in total, constant matrices give \(G_C>0\) and strict negativity on \(p^\perp\). |
| 1 orbit | The signs in Section 5 below. |

For the middle group the integer data are indexed by the five negative sets.
Each node \([j,L,R]\) bisects the interval of magnitude \(j\) in row-major order.
Both closed halves are checked. A leaf gives the 15 positive entries of \(W\)
in lexicographic pair order. To get the exact minimum of \(G_C\), add
\(C\sum_{i<j}W_{ij}\) to the sum of the five independent column minima.
Each column minimum is taken over its \(2^6\) corners by separate affinity.
The checker also verifies negativity at every weight vertex for every leaf.
This covers arbitrary real magnitudes, including all box boundaries.

## 5. The five-cycle inequality

Index ordinary rows and columns modulo five, and call the extra row \(*\).
In column \(k\) the negative entries are at \(k-1,k,*\).
These are signs only. All magnitudes and weights remain free.
Define
\[
 u_k=\tfrac14(x_{k+1,k}+2x_{k+2,k}+x_{k+3,k}),\qquad 0\le u_k\le1.
\]
Use the symmetric zero-diagonal matrix
\[
 W_{i,i+1}=\sqrt3-1+u_{i+1},\qquad W_{i,i+2}=1,\qquad W_{i,*}=u_i+u_{i+1}. \tag{4}
\]
Each coefficient ignores both rows in its own dot product. Consequently
\(G_a(x;W(x))\) is affine separately in each of the 30 entries.

**Corner bound.** We have \(G_a\ge0\) throughout this sign box.
At a signed zero-one corner put \(U_k=4u_k\in\{0,1,2,3,4\}\).
Fixing \(U\) fixes the entire matrix and restricts each column independently.
For each of the \(5^5=3125\) choices, the checker minimizes over the signed
binary masks giving that column's \(U_k\). In detail, write \(4W=A+B\sqrt3\).
The minimum of \(12G_a\) at fixed \(U\) is
\[
 (9-4\sqrt3)\sum_{i<j}(A_{ij}+B_{ij}\sqrt3)
 +3\sum_k\min_{y:\ U_k(y)=U_k}\sum_{i<j}(A_{ij}+B_{ij}\sqrt3)y_i y_j.
\]
All 3,125 values are nonnegative, with 132 zero. Comparisons in
\(\mathbb Z[\sqrt3]\) use signs and integer squares. Separate affinity now proves
the bound, without requiring the rounded corners to satisfy (1).

**Negativity for the actual weights.** Cyclic shifts and reflection of the
indices preserve the sign pattern. We may take \(p_0\) maximal among the ordinary
weights and \(p_1\ge p_4\). Add these inequalities to (2).
To bound \(u_k\) in a region of this weight polytope, write
\(r=(p_{k+1},p_{k+2},p_{k+3})\), let \(y\) be the corresponding three positive
entries of column \(k\), and put \(g=(1,2,1)/4\). Then
\[
 r\cdot y\ge C/2,\qquad r\cdot(\mathbf1-y)\ge 2\sum r_i-1. \tag{5}
\]
The second bound follows because the opposite entries have total available
weight \(1-\sum r_i\), and the signed mean is zero.

To lower bound \(g\cdot y\), minimize it under the first inequality and
\(0\le y\le1\). Fill the required mass using the smallest ratios \(g_i/r_i\)
first. Exchanging mass from a higher ratio to a lower one proves optimality.
Do the same for \(g\cdot(\mathbf1-y)\) under the second inequality.
Each lower bound can be minimized over the region's **vertices**.
Indeed for fixed actual \(y\), the slack in each constraint of (5) is affine
in \(p\), so some vertex has nonnegative slack in that constraint.
The two vertices may differ. This proves the interval bounds on \(u_k\)
over the entire region.

The checker rounds these intervals outward to multiples of \(10^{-5}\)
and encloses \(\sqrt3-1\) between \(.73205\) and \(.73206\).
It tests all \(2^6\) endpoint choices at each weight vertex. Section 3 extends
negativity to the whole weight region for each fixed endpoint matrix.
Linearity of (4) then extends it to the entire box of parameters.
If a region has too wide a box, the checker cuts it into two closed regions
and checks both. The resulting 150 regions have 7,622 vertex occurrences.
All tests pass. By (3) with \(b=a\), this proves the global upper bound
and forces \(z=0\) at equality.

## 6. Equality determines every entry

No entry of \(x\) can vanish. If one vanished, flipping just its assigned sign
would change a balanced column into an unbalanced one, excluded by Section 4.
At equality \(G_a=0\). Independent rounding therefore gives zero at every
corner obtained from the full sign matrix by deleting any selection of
unsaturated entries. Each such corner occurs with positive probability.

Direct substitution in (4) gives the following values, also checked by
`equality_faces`. Deletion means replacing a signed entry by zero.

| Deleted from the full sign matrix | \(G_a\) |
|---|---:|
| Nothing | \(0\) |
| One entry of row \(*\) | \(2\) |
| Entry \((i,i+2)\) or \((i,i+4)\) | \(\sqrt3\) |
| Both ordinary negative entries in any one column | \(\sqrt3\) |

Thus row \(*\) is all negative ones. Starting in column \(i\), row \(i\)
has the form \((-A_i,-B_i,1,D_i,1)\), with positive magnitudes at most one.
Every column has at least one saturated ordinary negative, giving at least
five in total. But
\[
 -a=x_i\cdot x_{i+2}=1-B_i-A_{i+2}-A_iD_{i+2}-D_iB_{i+2}.
\]
Consequently \(B_i=A_{i+2}=1\) is impossible. These five disjoint pairs
give at most five saturations. There is exactly one per column.
If any \(B_i=1\), then \(A_{i+2}<1\), so \(B_{i+1}=1\). Going around the
cycle gives either all \(B_i=1\) or all \(A_i=1\).
Reflecting rows by \(i\mapsto-i\) and columns by \(k\mapsto1-k\)
lets us take all \(A_i=1\).

The dot product with row \(*\) gives row sum \(a\), hence
\(B_i=1-a+D_i\). Now the adjacent dot product is
\[
 -a=-1+B_i-B_{i+1}+D_i+D_{i+1}=-1+2D_i .
\]
This fixes \(D_i=(1-a)/2\) and \(B_i=3(1-a)/2\).
Relabeling ordinary rows and columns by multiplication by three modulo five
recovers exactly the table of Section 1. Since \(v=q=x\), the origin weights
and endpoint mixtures are the unique barycentric coordinates in that table.

## 7. Details of the finite verification

All weights in the polytope computation use homogeneous integer coordinates,
normalized by their sum when needed. The initial polytope is the probability
simplex. Each halfspace cut keeps feasible vertices and adds the intersections
of strictly crossing edges with the new boundary. These are all vertices of
the intersection, since an interior cut of a face of dimension at least two
cannot produce an isolated point on the boundary. The inequalities active
at both ends of a proposed edge describe their smallest common face.
An edge requires at least four such inequalities in the five-dimensional
normalization plane, and the common face must have no third vertex.
The latter test also suffices. The checker stores the active sets as bit masks.

For each weight vertex, normalized or homogeneous, the five vectors
\(p_5e_i-p_i e_5\), \(0\le i<5\), span \(p^\perp\).
Since \(W_{55}=0\), the matrix of \(-W\) in that basis divided by \(p_5>0\) is
\[
 M_{ij}=W_{i5}p_j+W_{j5}p_i-p_5W_{ij}.
\]
Strictly positive pivots prove positive definiteness. Each Schur complement
is multiplied by its positive pivot so the calculation uses integers only.

The branching rule for the cycle weights affects runtime only. It takes
a largest weighted range among the six single weights and the five sums
in (5), giving the latter ranges a factor of \(5/4\). It cuts at the midpoint
rounded to a multiple of \(1/1000\). Both sides must be verified. Exceeding
the depth limit raises an error. The 23 other trees store their cuts and
matrices explicitly. Search predictions and floating-point tolerances enter
none of the certificate tests.
