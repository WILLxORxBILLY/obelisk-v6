# Two finite surface pads with fixed absolute gains

**A homogeneous flat field can reproduce every absolute return at these two pads using the same calibrated sender and receiver as the cone.** Give each of the first cell’s two angular lobes a bend in its taper. The shared lobe has the same taper for both cells. Each lobe is positive on the interior of its support, decreases away from its single maximum and retains the original unit peak at its named endpoint. The field still has two modes. Bulk detectors and adjustments to the electronics play no part. [Original pads and clock](surface-terminals.md) · [Exact certificate](absolute-certificate.json)

The original full-pad experiment used isometric squares of side 1/512 at the private and shared endpoints. In the previous flat construction each calibrated boundary row pointed in the correct direction, and its length was too large. This construction changes each row to the cone’s length while preserving its direction, the normalized mass matrix $G$ and projected stiffness $A$. It allows the angular width and taper to vary between meridional lobes. The earlier flat rival used one angular shape throughout.

## Why the field dynamics stay the same

Write $t=|x|/\ell$, with $x$ the physical angular coordinate in the flat chart and $\ell$ the existing flat tent half-width. The original angular shape drops from height one to zero with slope $-1$ in $t$. Replace it by a two-segment taper with a shoulder at height $h$.

| Portion | Slope in $t$ | Width in $t$ |
|---|---:|---:|
| From 1 to $h$ | $-(1+h+h^2)$ | $(1-h)/(1+h+h^2)$ |
| From $h$ to 0 | $-h^2$ | $1/h$ |

Both sides have the same shape. Outside the two segments the field vanishes. Integrating with field height as variable gives the two moments on one side,

$$
\int f_h^2\,dt=\frac{1-h^3}{3(1+h+h^2)}+\frac h3=\frac13,
\qquad
\int (f_h')^2\,dt=(1-h)(1+h+h^2)+h^3=1.
$$

These are the original tent’s moments for every $0<h<1$. In the homogeneous flat energy the angular squared norm multiplies both bulk mass and meridional gradient terms. The angular derivative norm multiplies the remaining gradient term. Different meridional lobes have disjoint supports. On the shared lobe the two modes use the same $f_h$, so its cross terms use these same two moments. Thus every entry of the original mass and stiffness matrices survives, including absolute normalization. The other cell’s private lobe keeps its original shape. [Flat quadratic form](dynamics.py) · [Two-mode construction](terminal_rival.py)

## Matching the two absolute readings

Let $a=1/1024$ be the pad half-side and $z=a/\ell$. The flat square’s area average separates into an angular mean and a meridional mean. The pad lies within the upper linear segment for every $0.05\le h\le0.10$. The factor multiplying the entire old flat boundary row is exactly

$$
m(h)=\frac{1-(1+h+h^2)z/2}{1-z/2}.
$$

It decreases continuously from within $[0.988726,0.988728]$ at $h=0.05$ to within $[0.976380,0.976381]$ at $h=0.10$. The exact cone-to-flat row-length ratios are enclosed below. Each therefore selects a unique admissible $h$ at that lobe. All angular support fits inside $|x|<1/8$.

| Surface pad | Required row factor, rigorous enclosure | Numerical shoulder height |
|---|---:|---:|
| Private, depth 3/8 | 0.982576–0.984162 | 0.07223125 |
| Shared, depth 1/2 | 0.982777–0.984112 | 0.07192687 |

The certificate uses rational arithmetic, outward square roots and a narrower bracket for the earlier flat fit. For the cone pad, let $l,v$ be its two developed square coordinates, and let $R=\sqrt2\,s_0$ be the slant radius at its center. Directly bounding the square root and arctangent shows that the exact $s,x$ differ from $s_0+l/\sqrt2, qv/s_0$ by at most
$$
\frac{a^2}{2\sqrt2(R-a)},\qquad
q\sqrt2\left(\frac{a^2}{R(R-a)}+\frac{a^3}{3(R-a)^3}\right)
$$
respectively. Multiplying by the two tent slopes bounds the error of the analytically integrated affine approximation. The checker includes this error and the flat-width uncertainty in the displayed intervals. [Checker](absolute_pads.py) · [Input certificate](certificate.json)

With unit source and receiver gains, numerical quadrature gives the same native boundary rows on both fixtures, approximately $(417.099840,0)$ and $(418.197458,293.677861)$. Equal rows and equal $G$ give equal boundary matrices $C$ after orthonormalization. Equal $G,A$ give equal generators $H$. Hence $C\exp(-itH)C^*$ agrees at every time, which also gives equal responses to arbitrary finite pulse envelopes. The independent numerical check integrates both angular moments and both pad averages and compares the complex response at three delays. [Pulse replay](absolute_pads.py)

The proof concerns the two whole pads, these two modes and the declared surface-value contact. The calibrated flat model has deliberately chosen angular profiles, which one could test by resolving the field at additional places or prescribing a preparation independently. Matching arbitrary subpad masks, all boundary functions or full wave dynamics would require additional evidence. The finite lattice arenas have no native continuum pad trace. Assigning the same two-mode matrices to the existing table controls gives the same histories on each host. [Eight-host matrix control](terminal_ports.py)
