# Certified branch envelope and global design maximum

Use the accepted exact F(a,r,h)=G(a,r,h)=0 reconstruction with
b=1/(sqrt(3)a). For each closed rational parameter slab A choose a rational
anchor (a0,y0), y=(r,h), a rectangular root box Y centered at y0, and a
rational 2x2 preconditioner C. Write f=(F,G).

The parameter-dependent fixed-point map is T_a(y)=y-C f(a,y). For a in A,
y in Y, its image is enclosed by

    y0-C f(a0,y0)-C f_a(A,y0)(A-a0)
      +(I-C f_y(A,Y))(Y-y0).

Premultiplication by C is performed before interval absolute values, so
signed cancellations are retained. If this image is strictly inside Y and
||I-C f_y(A,Y)||_infinity<1, every parameter in A has a unique root in Y.
The strict norm bound also makes C and f_y invertible. This is a uniform
contraction proof, not sampling or interpolation of pointwise roots.

Finite interval refinements preserve enclosure of all roots. If a refinement
box does not contain y0, use its hull with y0 when bounding derivatives along
the segment to y0. At each parameter endpoint, the corresponding fixed-point
image encloses the endpoint root. Adjacent slab branches agree when one
endpoint enclosure lies in the neighbor's uniqueness box. These exact checks
glue the slab roots into a single analytic branch throughout the union.

Implicit differentiation uses v=(1,r',h') and J=f_y:

    (r',h')^t=-J^-1 f_a,
    (r'',h'')^t=-J^-1 (v^t Hess(F) v, v^t Hess(G) v)^t.

All derivatives of b=1/(sqrt(3)a) are included in the F,G evaluation. If every
slab has r''<0, the glued branch is strictly concave. Entrywise interval
checks verify positivity of all nonsaturated preparation and transition
entries, the strict nonsaturated readout bounds, and 0<h<r. Saturated entries
follow from the accepted exact reconstruction identities F=G=0. Thus each
branch point is an admissible model with error exactly r(a)/4.

The pinned BM-007 stationary root satisfies
H=F_a G_h-G_a F_h=0. Since J is invertible, its r' is zero. Exact containment
in one slab's uniqueness box identifies it with the glued branch. Strict
concavity makes its error the unique maximum of this upper envelope.

To complete global design optimality it remains to prove that the unrestricted
distance at that single stationary design equals its constructed error. Then

    d(a,b,1/2)<=r(a)/4<=r(a_star)/4=d(a_star,b_star,1/2)

throughout the remaining central interval. The accepted BM-006 continuum
exclusion handles the rest of the product boundary. A smaller branch value
at every other a yields uniqueness on that boundary, without requiring
global model optimality at every nonstationary parameter.

The accepted preparation scaling implies strict exclusion of lambda<1/2,
since the maximum is positive. For a point with ab<1/sqrt(3), the set of
coordinatewise dominating product-boundary points either contains an interval
or is a boundary endpoint with a=1 or b=1. In the interval case choose a
dominating point different from the unique maximizing boundary design;
in the endpoint case the boundary point is already nonmaximizing. The
accepted coordinatewise monotonicity then strictly excludes every interior
product point. This proves uniqueness in the full permitted design domain
once the point lower bound and the continuum upper envelope are certified.
