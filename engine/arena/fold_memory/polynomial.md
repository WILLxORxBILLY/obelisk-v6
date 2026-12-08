# Which folded drives have zero hidden heat derivative?

**Subsequent result.** The [square-face proof](finite-kernel.md) settles the native equal-half all-size question left open by this Bessel analysis. This page records the earlier derivation and its scope.


On the equal-half cone the address space has dimension N=n(n+1)/2. For every n≥3 the hidden derivative has rank at least floor(n²/2)+1. Only constants survive at each of the eight forecast meshes, including 256. Equality of the kernel with the constants for every n was open when this page was written. It is now proved in Lean for every n≥2 ([finite kernel](finite-kernel.md)). A separate generalization to convex reciprocal weights on physical midpoint-face hosts fails at every odd n≥3.

## From heat to a polynomial determinant

Write q_i=1/(2i+1). In the units where the ring weights are w_i=2i+1, an outward radial face contributes (w_i+1)/w_i to the exterior generator and its mirrored vertical edge contributes 1 to the interior generator. Their difference is q_i. At the inward face the difference is −q_i. Interchanging the coordinates reverses the sign. Thus the paired difference at i≥j comes from the four terms

```
+q_i (f_{i+1,j} − f_{ij})       −q_i (f_{i−1,j} − f_{ij})
−q_j (f_{i,j+1} − f_{ij})       +q_j (f_{i,j−1} − f_{ij}).
```

Omit steps leaving the triangle. On the diagonal multiply the surviving terms by two for the half volumes. Call the matrix before that multiplication D. As the volumes are positive, Bf=0 precisely when Df=0.

Extend f symmetrically to an n by n array F. Let A act by (Av)_i=q_i(v_{i+1}−v_{i−1}) with v_{−1}=v_0 and v_n=v_{n−1}. The off-diagonal equations are exactly AF=FAᵀ. The diagonal of that matrix difference vanishes by symmetry, leaving the physical diagonal equations to impose separately.

Use the variable x for the action of A on coordinate rows. The recurrence

```
p_{−1}=p_0=1,     p_{k+1}=(2k+1)x p_k + p_{k−1}
```

gives e_iᵀ=e_0ᵀ p_i(A) for 0≤i<n. The right boundary is h=p_n−p_{n−1}. It annihilates e_0ᵀ and hence every coordinate row. The p_i for 0≤i<n have consecutive degrees and constitute a basis of R=ℝ[x]/(h). Bilinearity now identifies AF=FAᵀ with the condition b(xu,v)=b(u,xv) on R. Sliding each factor of x across gives b(u,v)=ℓ(uv) with ℓ(z)=b(1,z). Conversely every such ℓ gives a symmetric solution F_ij=ℓ(p_i p_j). This uses neither distinct eigenvalues nor a choice of eigenvectors.

Diagonal row k requires ℓ(d_k)=0, where d_k=p_k(p_{k+1}+p_{k−1}−2p_k) in R. At k=n−1 the boundary replaces p_n by p_{n−1}. The constant drive corresponds to evaluation at zero since every p_i(0)=1. Thus constants exhaust the kernel exactly when the d_k linearly span the ideal (x). Multiplication by x identifies ℝ[x]/(h/x) with that ideal as vector spaces.

There is a dependence for every mesh. Put π_ij=(−1)^(i+j)/(q_i q_j). For adjacent addresses a,b, π_a D_ab=π_b D_ba. Since D has zero row sums, πᵀD=0. On an off-diagonal solution the surviving rows have (Df)_kk=q_k ℓ(d_k), so ∑_k d_k/q_k=0 in R. The last coefficient is nonzero. Independence of the first n−1 diagonal residues is therefore equivalent to the full kernel claim.

## Bessel identities and the boundary

Krall and Frink's ordinary Bessel polynomials have the coefficient (k+j)!/[2^j j!(k−j)!] at x^j and obey x²p_k″+(2x+2)p_k′=k(k+1)p_k. Their derivative identity x²p_k′=(kx−1)p_k+p_{k−1} gives a particularly simple representative for each row, r_k=d_k/x=(x p_k²)′. Their orthogonality uses the bilinear contour integral around the unit circle with weight exp(−2/x). The normalized squared integrals alternate in sign. [Krall and Frink, §§1–2, 7–8](https://doi.org/10.1090/S0002-9947-1949-0028473-1)

For nonzero complex z the spherical Hankel function satisfies h_k⁽¹⁾(z)=i^(−k−1) exp(iz) p_k(i/z)/z. This identifies the finite polynomial multiplying the outgoing radial wave. The fold boundary still imposes equality of adjacent polynomial values at a common argument. [NIST DLMF, Eqs. 10.49.1 and 10.49.6](https://dlmf.nist.gov/10.49#E6)

Set m=n−1. Subtraction of the two coefficient formulas gives h=nx g_m, with

```
[x^j]g_m = (m+1+j)! / [(m+1) 2^j j! (m−j)!] .
```

This is the generalized Bessel polynomial y_m(x;3,2). It obeys x²g″+(3x+2)g′=m(m+2)g and g(0)=1. Every root is simple, since a repeated nonzero root would give zero initial data for this regular second-order ODE. The family g_m has contour orthogonality with weight x exp(−2/x), as also follows from xg_m=(p_{m+1}−p_m)/(m+1). For m greater than l, integrating xg_m g_l against the ordinary weight kills both terms by degree. This gives a quadrature interpretation at complex roots. Independence of the particular rows (xp_k²)′ at these roots still needs proof. Even the derivative alone is not an operator on the quotient, since g_m vanishes there and g_m′ has smaller degree and survives. [Krall and Frink, §§12–14](https://doi.org/10.1090/S0002-9947-1949-0028473-1)

Filaseta and Trifonov prove rational irreducibility for ordinary p_k and a class of coefficient multiples with end multipliers of absolute value one. Comparing g_m to p_m gives multipliers (m+1+j)/(m+1). The leading one differs from one for m≥1. The theorem thus supplies no irreducibility premise for this normalized boundary polynomial; h itself has factor x. Even irreducibility of g_m would only give a field. Vectors lying in a field can be linearly dependent over ℚ. [Filaseta and Trifonov, main theorem](https://people.math.sc.edu/filaseta/papers/besselconj0701.pdf)

## A rank bound at every mesh

The rows r_0,…,r_{⌊(m−1)/2⌋} have distinct even degrees less than m. They therefore contribute ⌈m/2⌉ independent constraints. For m≥2 one more independent constraint follows from leading coefficients. Use monic versions R_k of r_k and G of g_m, and write [P]_j for the coefficient j places below the leading term of a monic P.

For even m, R_{m/2}−G has leading term in odd degree m−1. Its coefficient is 2m/(m+1)−2m/(2m+1)>0. For odd m≥3, put k=(m+1)/2 and form

```
a = [R_k]_1 − [G]_1
b = [R_k]_2 − [G]_2 − a[G]_1
S = R_k − (x+a)G − bR_{k−1} .
```

This eliminates degrees m+1, m and m−1. At the odd degree m−2 the coefficient [R_k]_3−[G]_3−a[G]_2−b[R_{k−1}]_1 is

```
−4(m−1)²(m+1)(2m²−2m+3) / [3m(m+2)(2m−1)(2m+1)²] .
```

For the arithmetic, with (v)↓j denoting falling factorial and P_k the monic p_k, substitute

```
[P_k]_j = 2^j (k)↓j / [j! (2k)↓j]
[G]_j   = 2^j (m)↓j / [j! (2m+1)↓j]
[R_k]_j = (2k+1−j)/(2k+1) · ∑_{l=0}^j [P_k]_l [P_k]_{j−l}.
```

Use zero outside a polynomial's degree. In both parity cases the new combination has an odd leading degree which no combination of the preceding even-leading rows can attain. The space of off-diagonal solutions initially had dimension n, so dim ker B ≤ ⌈n/2⌉−1 and rank B ≥ ⌊n²/2⌋+1 for n≥3. At n=2 the single row r_0=1 suffices. The bound alone gives the exact kernel at n=3,4.

## Finite certificates

The replay constructs the p_k over the integers through degree 256, checks their factorial coefficients and ODEs and those of every boundary factor, differentiates xp_k², divides by the monic endpoint polynomial and takes the determinant with rows k=0,…,n−2 and columns in increasing powers. All eight boundary leading coefficients are units modulo the prime 65537. Each nonzero residue therefore certifies a nonzero rational determinant and the same independence over ℝ. A zero modulo this prime would require a different prime or an exact rational check.

| n | Residue dimension | Determinant mod 65537 |
| ---: | ---: | ---: |
| 4 | 3 | 33449 |
| 8 | 7 | 58813 |
| 16 | 15 | 43292 |
| 32 | 31 | 41568 |
| 33 | 32 | 37291 |
| 64 | 63 | 7194 |
| 128 | 127 | 40449 |
| 256 | 255 | 6296 |

## Strict convexity on the independently specified stencil

Keep the four signed terms defining D and allow arbitrary q_0>⋯>q_{n−1}>0 with strictly positive second differences. These hypotheses suffice at every real profile for 2≤n≤6. The proof uses the cofactor deleting row and column 00. By the row-sum form of the directed matrix-tree theorem, this cofactor, up to an overall sign, is a sum of products over trees oriented toward 00. Signs of individual edges are retained. For each k≥1 the path from kk to 00 must first leave kk, then leave the set of addresses containing k. Both steps have weight ±q_k, and they are distinct since both neighbors of kk still contain k. Every monomial thus contains ∏_{k=1}^{n−1}q_k². The normalized cofactor is homogeneous of degree (n−1)(n−2)/2.

Use as variables the final value, the final descending gap and all successive second differences in reverse order. All are positive. Repeated summation gives q as linear forms in these variables. The replay calculates every coefficient of the normalized cofactor by integer forward differences. For an order vector e of total degree equal to the polynomial's degree, the mixed difference equals its monomial coefficient times ∏ e_i!, at any base point. Shifting every base variable by one keeps the divisor nonzero. This procedure exhausts the monomials by homogeneity.

| n | Nonzero coefficients | Minimum | Maximum | Sum |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | −1 | −1 | −1 |
| 3 | 1 | 1 | 1 | 1 |
| 4 | 10 | −4 | −1 | −22 |
| 5 | 137 | 1 | 370 | 6813 |
| 6 | 2372 | −1467996 | −1 | −139393584 |

The common sign proves the cofactor cannot vanish in the strict cone of weights at these sizes. At n=3 it is q_1² q_2²(q_0−2q_1+q_2). Thus the first-pass weights w=(12,15,20), q=(5,4,3)/60, give affine reciprocals and are singular. In address order 00,10,11,20,21,22, the drive (0,0,1,5/4,2,2) vanishes under all six rows. An all-n sign proof would settle the sealed cone as well, since 1/(2k+1) is strictly decreasing and strictly convex.

## A physical midpoint-face counterexample for every odd mesh

When a radial profile w is used for volumes and vertical conductances, the face between bins i and i+1 has weight (w_i+w_{i+1})/2. Subtracting the mirrored vertical rate 1 gives (w_{i+1}−w_i)/(2w_i) outward and (w_{i−1}−w_i)/(2w_i) inward. Those two face increments have equal magnitudes for the sealed linear profile. For w=(12,15,20) the first-pass drive instead has physical paired differences (0,1/12,2/15,1/16,1/20,0).

Take w_i=t^i with t>1. Its reciprocals decrease strictly with strictly positive second differences. The radial rate differences are the same at every bin, +α=(t−1)/2 outward and −β=−(t−1)/(2t) inward. For any odd n≥3 take f_ij=u_{i+j} with u_s=1+t below s=n−1, u_{n−1}=1 and u_s=0 above it. Opposing coordinate contributions cancel in the interior. Along j=0 away from the rim, the missing backward difference is zero because s≤n−2. Along i=n−1 away from the base, the missing forward difference is zero since s≥n. On the diagonal the only active row has 2k=n−1, since the adjacent even sums are two steps away. It reads α(0−1)+β(1+t−1)=0, up to the half-volume factor. At (n−1,0) the same equation appears with reversed sign. The two endpoint diagonal rows see equal neighbor values. Hence this nonconstant drive is safe on every such mesh. At t=2,n=3 it is (3,3,1,1,0,0).

The physical face increments therefore obstruct an extension based only on reciprocal convexity at arbitrarily large odd grids. The sealed cone has linear ring weights w_i=2i+1, so the geometric-profile counterexample left its conjecture open; [finite-kernel.md](finite-kernel.md) has since proved it for the native weights. For the independent signed stencil the coefficient signs beyond six bins remain open. The integrated-area diagonal has unequal partner volumes and requires its own analysis.

Run `python3 arena/fold_memory/residues.py --convex` from the repository root to reproduce both tables and the exact drive checks.
