# Smooth drives under the sealed mirror fold

**The smooth continuum kernel contains nonconstant fields.** A drive that depends only on squared apex distance can vary inside the unit quarter-disk and still give identical initial heat derivatives on both sheets. The outer wall forces that drive to be constant outside the disk. The axis leaves the inner part free. For two fixed nonradial drives, leakage instead has a strictly positive limit. Both cone area conventions and the matched cylinder have the same limits. [Forecast](continuum-forecast.md) · [Exact certificate for every host and size](smooth.json)

## The operator, access and boundary conditions

Consider axisymmetric scalar heat diffusion with unit diffusivity and the same clock on both sheets. Set x=1−h, y=r on the exterior triangle T={0<x<y<1}. Reflection exchanges x and y. A drive is given on the closed square by a symmetric function F, lifted with equal values on partners. Take C³ regularity up to the edges, Neumann conditions on the outer faces, and regularity at the physical axis. A smooth even extension in the radial variable suffices for classical axis regularity. This describes the regular drives considered here. An arbitrary weak domain at a singular axis would require a separate domain specification.

On the exterior sheet the physical measure on T is y dx dy and its heat row is E=ΔF+F_y/y. On the reflected interior the measure is x dx dy and the row is I=ΔF+F_x/x. These follow by expanding the two divergence operators with weights y and x. The physical fold P averages the rows with their respective masses. Hence

    D = E−I = F_y/y − F_x/x
    M = (yE+xI)/(x+y) = ΔF + (F_x+F_y)/(x+y)
    H = ‖BF‖² = ∫_T xy/(x+y) D² dx dy
    V = ‖PLF‖² = ∫_T (x+y) M² dx dy.

Here H is the hidden energy. The reported ratio is H/V whenever V>0. The same initial drive, volume norm, and access to all pair addresses apply to each host.

| Boundary in folded coordinates | Conditions on the two sheets |
|---|---|
| x=0, 0<y<1 | The exterior ceiling has F_x=0. The mirrored interior has a regular radial axis, with F_x=0 and finite F_x/x tending to F_xx. |
| y=1, 0<x<1 | The exterior outer radial wall and the mirrored interior end wall both give F_y=0. |
| x=y, 0<x<1 | Each cone sheet is sealed against normal flux. Symmetry gives F_x=F_y here. The cylinder has an uncut rectangle through this line; the symmetric drive extends smoothly through it. |

At (0,1) both outer face conditions apply. At (0,0) use axis regularity and the diagonal trace. At (1,1) use the outer wall and diagonal trace. Values follow by continuity at the corners. These corner points carry no separate mass in the stated volume norm.

## Which smooth drives have zero hidden derivative?

1. The weight xy/(x+y) is positive on T. Continuity makes H=0 equivalent to D=0 everywhere in its interior. Write u=x², v=y², F(x,y)=G(u,v). The difference becomes 2(G_v−G_u). Each intersection of u+v=s with 0<u<v<1 is a connected interval. Along it the tangential derivative is zero, so G=φ(u+v) for a single function φ on 0<s<2. Conversely every such radial profile gives D=0.
2. On the wall y=1, the derivative is 2φ′(1+x²). Thus φ is constant on [1,2], with its endpoint values given by continuity. At the diagonal a radial function already has equal coordinate derivatives.
3. At the axis x=0 the interior x-part tends to 4φ′(y²) while the exterior x-part tends to 2φ′(y²). The exterior **also** has the y drift F_y/y=2φ′(y²). Both complete heat rows tend to 6φ′(y²)+4y²φ″(y²). There is no condition φ′=0 on (0,1).

For an explicit C∞ counterexample, take φ(s)=exp(−1/(1−s)) for s<1 and zero for s≥1. It joins smoothly at s=1, is regular at the apex as a function of r²+(1−h)², and satisfies every face and corner condition above. Smooth profiles supported on disjoint intervals inside (0,1) give infinitely many independent safe drives. Among real-analytic profiles, including polynomials, constancy on the open outer annulus extends throughout the connected interior.

The matched cylinder has the radial drift on the physical radial coordinate throughout its rectangle. Pulling the two halves onto T gives F_y/y on one and F_x/x on the other. Its diagonal is a set of measure zero and a symmetric smooth drive satisfies its transmission condition. Thus its initial continuum kernel on these drives is exactly the same. At finite mesh size the cylinder diagonal is a singleton, and a cone diagonal is split. Finite ranks and diagonal errors can therefore differ. This argument concerns the first hidden derivative. It does not establish equality at positive time under the sealed semigroups or convergence of the ranks of the finite operators. Positive time is settled separately: partners differ at every positive time unless the data are one constant ([positive-time.md](positive-time.md)).

**Proved in Lean.** For coefficients cᵢⱼ in the divided-power basis uⁱvʲ/(i!j!), the transverse derivative vanishes precisely when coefficients depend only on i+j. Pascal expansion then makes each homogeneous layer a power of `sqDistApex` times a scalar. The algebraic axis identity checks the equality of the two complete limiting expressions. The regularity, boundary analysis and convergence proof are given here in ordinary analysis. [Lean bridge](../../Obelisk/Bridges/SmoothFold.lean)

## Convergence in the volume norm

Let δ=1/N. Sample the same F at square midpoints on all meshes, use generator δ⁻²L and volumes δ²v. Assume the fixed smoothness and compatibility above. On compact subsets of T the centered flux-difference rows converge to E and I by Taylor expansion. For instance the radial part at midpoint r is the second difference plus the centered first difference divided by r. To pass to squared norms, a uniform bound on the scaled rows is also needed.

- At an axis, F_r(0,z)=0 and bounded second derivatives give |F_r(r,z)|≤Cr. The centered first difference divided by r is uniformly bounded down to r=δ/2. At an outer face, the missing flux vanishes. Neumann data make the first interior step from the last midpoint O(δ²). The same estimate applies at a regular planar reflecting face.
- At a split diagonal midpoint (r,r), put A=F(r,r+δ)−F(r,r) and C=F(r−δ,r)−F(r,r), using zero for a missing step. Symmetry gives A+C=O(δ²) in interior diagonal bins. At either corner the appropriate first derivatives vanish, so each surviving step is O(δ²). In the equal-half convention the unscaled exterior row is 2(A+C)+δA/r, and the interior row is 2(A+C)−δC/r. Both are O(δ²), since the relevant first derivatives along the diagonal are O(r) near the apex and r≥δ/2. The exact-area split multiplies these rows by 1/(1±δ/(6r)), bounded even in the first bin. The cylinder has the volume-weighted mean row at each unsplit diagonal site.
- These uniform bounds control H and V even where pointwise consistency can fail. The entire diagonal carries physical mass δ/2, including δ³/2 in the apex pair. Boundary strips have mass tending to zero with their width. On the remaining compact interior, midpoint Riemann sums converge to the stated integrals. Taking the strip width to zero proves convergence of **both** energies for each convention and for the cylinder. If V>0 their ratios converge to H/V. FlatMeridian has identical paired rows exactly at every mesh. The proof holds for the specified fixed drives; varying the drive with N changes its hypotheses.

## Measurements and exact continuum references

Fix a(z)=z²(1−z²)². Its derivative vanishes at both ends, and both frozen polynomial drives are symmetric. On the radial control, φ(s)=(1−s)₊⁶ is C⁵, so it also meets the regularity used for convergence. All energies and ratios in this first table are exact integrals.

| Fixed drive | H | V | H/V |
|---|---:|---:|---:|
| a(x)+a(y) | 9/70 | 289/42 | 27/1445 |
| a(x)a(y) | 304/225225 | 119696/1576575 | 133/7481 |
| (1−x²−y²)₊⁶ | 0 | 52428800/7436429 | 0 |

For the two polynomials both D and F_x+F_y are divisible by x+y. After exact cancellation the integrands are polynomials; integrating xⁱyʲ over T gives 1/[(i+1)(i+j+2)]. For the radial control, H=0 and the angular integral of cos θ+sin θ on [π/4,π/2] equals 1. Its visible energy is ∫₀¹ r²[6φ′(r²)+4r²φ″(r²)]²dr. An independent reviewer integrated both energies separately and checked mesh readings at 8 and 64 bins by direct integer fluxes. Before landing, a second reviewer rederived the axis, corner and diagonal bounds from the host stencils and recovered all three continuum energy pairs by symbolic integration. A separate integer edge-flux sum, computing hidden energy as total energy minus visible energy, matched both certified energies for all three drives on all eight hosts at 8 and 64 bins.

The next entries are rounded displays of **exact fractions at each stated size**. Each is H/V. Flat gives exactly zero for all twelve drive/mesh combinations. The certificate lists H, V and H/V on all eight hosts and records the undefined ratio for the motionless control. [Exact fractions](smooth.json) · [Replay](smooth.py) · [Bounded run and input hashes](smooth-receipt/manifest.json)

| Drive | N | Equal-half cone | Integrated-area cone | Cylinder |
|---|---:|---:|---:|---:|
| Sum | 8 | 0.0210920095 | 0.0199919607 | 0.0199249286 |
| Sum | 16 | 0.0192557595 | 0.0191035576 | 0.0190955311 |
| Sum | 32 | 0.0188288702 | 0.0188072196 | 0.0188062291 |
| Sum | 64 | 0.0187214758 | 0.0187184042 | 0.0187182808 |
| Product | 8 | 0.0192995788 | 0.0188740324 | 0.0188127529 |
| Product | 16 | 0.0181647687 | 0.0181162035 | 0.0181091582 |
| Product | 32 | 0.0178819922 | 0.0178760837 | 0.0178752248 |
| Product | 64 | 0.0178056539 | 0.0178049209 | 0.0178048143 |
| Radial control | 8 | 0.0183661836 | 0.000195021739 | 0.0000625371851 |
| Radial control | 16 | 0.00318864908 | 0.0000224161650 | 0.00000390231353 |
| Radial control | 32 | 0.000507400670 | 0.00000262527896 | 2.43763390e-7 |
| Radial control | 64 | 0.0000769467664 | 3.15095669e-7 | 1.52330349e-8 |

At the same N, all three ring-weighted hosts give **exactly the same V** for each drive. Off the diagonal their heat rows are identical. At a diagonal address they have the same total volume and outgoing flux, so the projected mean agrees even though the individual derivatives differ. The replay checks this identity at each stated size.

For a shrinking unit spike away from the apex, the radial first-difference term has scale δ⁻¹ while the common second-difference term has scale δ⁻². Squaring their ratio gives the observed δ² scale on bulk drives. The factor 1/r changes that estimate near the axis, and for fixed smooth drives both physical derivatives stay bounded. This distinction explains why the spike table alone could not determine the continuum ratio.

For both positive drives the final error is smaller than the eight-bin error on both cones and the cylinder. Their common positive limits show that a shrinking single-cell drive can miss leakage that persists for a fixed spatial pattern. The radial drive gives the opposite outcome: both finite cones leak on every tested grid even though its continuum hidden energy is exactly zero. The [equal-half finite-grid theorem](finite-kernel.md) concerns exact zero at each mesh. The smooth kernel concerns the limit of the physical hidden energy. Neither measurement selects a whole-band emission normalization.
