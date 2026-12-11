# Five coordinates and six states

## Claim

Let \(a=3-4\sqrt 3/3\). Among six-state simplexes invariant under a five-cycle of the response coordinates, the largest attainable contrast is exactly \(a\). The lower construction works without a symmetry assumption. The upper bound below is restricted to cyclic simplexes. Global necessity for arbitrary simplexes is still unresolved here.

## Attainment and verification

The candidate in `obelisk-target/general-theory/nlaw/NLAW.md` gives the contrast and a cyclic alphabet. [HadamardSix.holdsAt](../../ObeliskV6/Analysis/Memory/HadamardSix.lean) verifies the construction in Lean. The following recovered table uses the five cyclic shifts of
\[
 (-1,1,1,3-2\sqrt3,2\sqrt3/3-1)
\]
and one additional row \((-1,-1,-1,-1,-1)\). Denote these six vectors by \(v_j\). Put \(p_j=1/(5+a)\) on the first five, \(p_6=a/(5+a)\), and \(q_j=v_j\). The ten preparations are
\[
 w^{\pm i}_j=p_j(1\pm v_{ji}),\quad 1\le i\le 5.
\]
The row entries lie in the cube. Direct expansion gives \(\sum p_jv_j=0\) and \(\sum p_jv_jv_j^\top=aI\). Thus all weights are nonnegative, sum to one for each preparation, and realize precisely \(\pm ae_i\). Mixing the endpoint weights with \(p\) obtains every lower nonnegative contrast.

Run `python3 six_simplex.py` for the exact response and preparation tables and arithmetic checks over \(\mathbb Q(\sqrt3)\). The checker verifies the cutoff polynomial and root, range, normalization, zero mean, covariance, every endpoint and the case-table polynomials below. A negative control checks that increasing contrast by \(1/100\) violates positivity for this fixed simplex. The script checks finite arithmetic. The analytic reduction follows.

## A necessary condition using both the primal and dual

Take any simplex containing \(c B_1^5\) for \(c>0\), with vertices in the cube. Its barycentric coordinate functions have the form
\[
 \lambda_j(x)=p_j(1+q_j\cdot x/c).
\]
Here \(p_j=\lambda_j(0)>0\), and nonnegativity on the ten endpoints gives \(q_j\in[-1,1]^5\). Evaluating at the vertices gives \(q_j\cdot v_k=-c\) whenever \(j\ne k\). No assumption about equality of primal and dual rows is needed.

Now assume a five-cycle preserves the simplex. Since the vertices must permute, full dimension forces one orbit of five vertices and one fixed vertex. The dual rows have the same permutation by uniqueness of barycentric coordinates. Write \(v,q\) for corresponding orbit representatives and the fixed rows as \(-d\mathbf 1,-e\mathbf 1\). Simultaneously negating all coordinates lets us take \(d>0\), since \(d=0\) would put an interior point at a vertex. The sum \(s=\sum v_i\) is positive by the positive barycentric relation at zero. For \(t=\sum q_i\), the off-diagonal equations give \(dt=es=c\), hence \(s,t\ge c\).

Use the unnormalized five-point Fourier transform \(\widehat u_k=\sum_{j=0}^4 u_j\exp(2\pi ijk/5)\). The cyclic cross correlations of \(q,v\) equal \(-c\) on every nonzero shift, and sum to \(st\), so their value at zero is \(st+4c\). Transforming gives \(\widehat q_k\overline{\widehat v_k}=st+5c\) for \(k=1,2\). In particular, with \(u=(q+v)/2\), \(S=\sum u_j\), and \(F_k(u)=|\widehat u_k|^2\),
\[
 F_k(u)=st+5c+\tfrac14|\widehat q_k-\widehat v_k|^2.
\]
If \(c>a\), then \(S\ge a\) and \((s-a)(t-a)\ge0\), so both powers strictly exceed \(5a+2aS-a^2\).

## The two-frequency obstruction

We show that every \(u\in[-1,1]^5\) with \(S\ge a\) satisfies
\[
 \min(F_1(u),F_2(u))\le 5a+2aS-a^2.
\]
Let \(K\) be this cut cube. Maximize \(\min(F_1,F_2)-2aS\) on \(K\). Each of the two functions \(F_k-2aS\) is convex. Take their tangent affine minorants at a maximizer. The minimum of the two minorants has the same maximum because it is bounded above by the original objective and agrees at that point. Maximize a common lower level of these two affine functions by linear programming. At an optimal vertex, at least four independent active constraints must come from \(K\), since there are six variables counting the level and just two other inequalities. The point therefore lies on a vertex or edge of \(K\) and is still a maximizer of the original objective.

On each edge both powers are strictly convex in the edge parameter. Indeed the edge direction is either a coordinate vector or a difference of two coordinate vectors, and neither has a vanishing Fourier coefficient at frequency 1 or 2. Thus an interior edge maximum needs \(F_1=F_2\). With indices modulo five, write
\[
 D(u)=\sum u_i u_{i+1}-\sum u_i u_{i+2}.
\]
Expansion and Parseval give
\[
 F_1-F_2=\sqrt5 D(u),\qquad
 (F_1+F_2)/2=(5\sum u_i^2-S^2)/4.
\]

* **Cube vertices.** Here \(S=1,3,5\). For \(S=1\) there are two negative signs, so the smaller power is \(6-2\sqrt5<3<5a+a^2\). For \(S=3,5\) the powers are respectively 4 and 0, at most \(5a+2aS-a^2\).
* **Cut vertices.** One entry is \(a\), and the remaining four signs sum to zero. Then \(|D|=4\) or \(4a\), so the smaller power is at most \(5+a^2-2\sqrt5 a<5a+a^2\).
* **One free coordinate.** Write \(u=(x,\pm1,\pm1,\pm1,\pm1)\), \(-1<x<1\). If the four signs sum to zero then \(x\ge a\) and \(|D|=4\) or \(4x\). If they sum to two then \(|D|=2(1-x)\). Neither permits equality of the powers. If they sum to four then the powers equal \((x-1)^2\le4\), below the target for \(S\ge3\). Negative sums are impossible.
* **Two free coordinates.** On these edges \(S=a\). An affine permutation of the indices modulo five sends the two free positions to 0 and 1 and preserves or interchanges the two powers. Reversal can swap those positions and reverse the three signs. Thus \(u=(x,y,\text{three signs})\) has, up to symmetry, the following possibilities.

| Three signs | \(D(u)\) | Consequence for \(-1<x,y<1\) |
|---|---|---|
| \((-,-,+)\) | \(xy+3x-y+1\) | Positive since \(x+y=a+1\) forces \(x,y>a\) |
| \((-,+,-)\) | \(xy-x-y-3\) | Negative |
| \((+,-,+)\) | \(xy+x+y-3\) | Negative |
| \((-,+,+)\) | \(xy+x-3y+1\) | The only admissible zero is the recovered witness |

In the last row substitute \(y=a-1-x\). The polynomial factors as
\[
 -(x-3+2\sqrt3)(x-3-2\sqrt3/3).
\]
The allowed root has \(x=3-2\sqrt3\) and \(y=2\sqrt3/3-1\). Both powers equal \(a(5+a)\), proving the obstruction. This contradicts the strict lower bound for \(c>a\). Since \(3c^2-18c+11\) is decreasing on \([0,1]\), the requested polynomial bound follows for this cyclic class.

## Scope of the six-state results

[The exact table](six_simplex.json) lists the ten preparations. The [unrestricted upper bound](six_universal.md) gives `c < 0.735`, using [a finite sign classification](six_signs.py). Two further arguments give [sharpness at the witness weights](six_weights.md) and [local rigidity against arbitrary perturbations](six_local.md). Run `python3 six_signs.py` and `python3 six_local.py` alongside the table checker. The three scripts use only the standard library.

The unrestricted sharp threshold still requires an argument covering distant, noncyclic competitors with different weights. Averaging a simplex over permutations can increase its number of vertices.
