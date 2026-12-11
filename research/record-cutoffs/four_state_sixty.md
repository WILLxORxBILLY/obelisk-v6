# How much damping lets four states carry two reflections?

Let the four preparations be half the signed coordinate vectors in the plane.
Let the two gates send polar coordinates \((r,\theta)\) to \((ar,-\theta)\)
and \((ar,\pi/3-\theta)\), respectively, with \(0\le a\le1\).
A device has one bounded pair of means per hidden state, a distribution for
each preparation, and a fixed column-stochastic table for each gate. Each
binary setting with mean \(m\) gives a positive outcome with probability
\((1+m)/2\).

**Theorem.** The following three requirements are equivalent.

1. One such device with at most four states matches the two probabilities
   for each preparation and each of the words \(I,A,B,AA,AB,BA,BB\).
2. One such device with at most four states matches every finite word.
3. \(3a^2\le2\).

In fact *each* device passing the short test already passes every word.
Above the cutoff even the 56 probabilities require at least five states.
This gives a lower bound on the number needed above the threshold.

## Why seven words suffice

Adjoin a first row of ones to the readout \(E\), obtaining \(W\), and
extend the two visible gates to matrices \(G_g\) preserving that row.
Stochasticity supplies normalization automatically. Smaller devices can be
embedded into four states with a deterministic map back that is a left
inverse on the embedded states. Taking the two maps as stochastic matrices
\(J,R\), use \(JP,JT_gR,ER\) for preparations, gates and readout. The identity
\(RJ=I\) preserves every word.

For \(h\) hidden states let \(R_j\) be the span of prepared distributions
after at most \(j\) gates and \(r=\dim R_0\). An equality
\(R_j=R_{j+1}\) gives invariance. Otherwise dimension increases by at least
one, so \(R_{h-r}\) is invariant. Agreement through length \(h-r+1\)
compares each spanning vector there to its one-step extensions. It yields
\(WT_gx=G_gWx\) throughout that space. Induction proves all-word agreement.
The four visible preparations in homogeneous coordinates have rank three,
so \(h=4\) requires length at most two. The hidden preparation matrix
may be singular.

The section \(Q=R_1\cap\Delta_3\) is invariant under both tables.
Write \(R_1=\ker\alpha\), using \(\alpha=0\) in dimension four. The
vertices of the section are coordinate vertices with zero coefficient
and intersections of edges whose coefficients have opposite signs.
Indeed any positive mass on the two signs can be split between such
edges by matching total positive and negative contributions to
\(\alpha\cdot x\). For \(z,p,n\) zero, positive and negative coefficients
there are at most \(z+pn\le4\) generators. Thus \(P=E(Q)\) lies in the
readout square, contains the four preparations and is invariant. Conversely
choose convex weights for each preparation and for each generator image
under each gate. These give fixed stochastic tables with global
intertwining and the same records. This vertex count is special to the
section used here.

## Why an arbitrary polygon obeys the bound

It suffices to consider \(a^2\ge2/3\). Use four generators, allowing
repetitions, and write \(v_i=r_i(\cos\theta_i,\sin\theta_i)\). The support
height \(H(u)=\max_i r_i\cos(u-\theta_i)\) is positive in every direction
because of the preparation diamond.

**An angular restriction on every maximizer.** For a maximizing \(i\)
write \(t\) for the unsigned angular separation from \(u\) modulo a turn.
Positivity gives \(r_i>0\) and \(t<\pi/2\). The two products of gates rotate
by \(\pm\pi/3\) and scale by \(a^2\). Testing the rotation towards \(u\)
gives
\[
 a^2\cos(t-\pi/3)\le\cos t,\qquad
 \tfrac{\sqrt3}{2}\sin t\le\cos t,\qquad
 \cos(2t)\ge-1/7 .
\]
Hence \(t\le 50^\circ\), since \(\cos100^\circ=-\sin10^\circ\le-1/6\)
by the triple-angle identity. Angles of zero vectors may be arbitrary.

Sort the four angles and extend them by \(\theta_{i+4}=\theta_i+2\pi\).
At each gap midpoint there must be a maximizing angle within \(50^\circ\).
Thus every gap is at most \(100^\circ\), and each is at least \(60^\circ\)
by summing the other three. This excludes a repeated direction. Between
consecutive directions only those two columns can maximize. Each is the
unique maximizer in its own direction, so continuity gives a tie at
\(\phi_i\) between them. Both are within \(50^\circ\) of the tie.
In particular a triangle padded by repetition cannot survive this argument.
No restriction on the relative radii or center has been imposed.

Extend \(\phi\) by the same turn rule. Successive normals have gaps at
most \(100^\circ\) by comparison with their shared column. Put
\(p_i=1/H(\phi_i)\), \(x_i=\phi_i-\theta_i\), \(y_i=\theta_{i+1}-\phi_i\).
Then
\[
 r_i p_i\cos x_i=r_{i+1}p_i\cos y_i=1,\qquad \sum_i(x_i+y_i)=2\pi .
\]
The eight cosines have product at most \(\cos(\pi/4)^8=1/16\).
This follows by repeated application of
\(\cos x\cos y\le\cos^2((x+y)/2)\). Multiplying the eight incidences
therefore gives \(\prod_i r_i p_i\ge4\).

**Matching vertices to normals.** Pair \(i\) with \(k-i\) modulo four.
Put \(e_i=\theta_i+\phi_{k-i}-\pi/6\) using the lifted angles and
\(0\le i<4\). Increasing \(k\) by one increases the sum of the four
errors by one turn, so choose \(k\) with \(|\sum e_i|\le\pi\).
Also \(e_i-e_j\le 40^\circ=2\pi/9\) for every pair. For \(j\le i\),
add the forward vertex arc from \(j\) to \(i\) to the forward normal
arc from \(k-j\) to \(k-i+4\). Together they use four gaps and sum to
\(e_i-e_j+360^\circ\). For \(i<j\) put the extra turn on the vertex arc.

Both reflection tests give
\[
 a r_i p_{k-i}F(e_i)\le1,\qquad
 F(e)=\max\{\cos(e-\pi/6),\cos(e+\pi/6)\}.
\]
We claim \(\prod_i F(e_i)\ge9/16\), with nonnegative factors.
If every \(|e_i|\le\pi/3\), each factor is at least \(\sqrt3/2\).
Otherwise negate the four errors together if needed, so some \(e_i>\pi/3\).
The spread bound puts the mean \(m\) between \(\pi/6\) and \(\pi/4\).
Taking \(b=\min e_i+\pi/9\) gives
\[
 \tfrac12\sum_i(e_i-\pi/6)^2
 =\tfrac12\sum_i(e_i-b)^2+2(m-\pi/6)^2-2(m-b)^2
 \le 2(\pi/9)^2+2(\pi/12)^2<7/16.
\]
Use \(\cos z\ge1-z^2/2\) and multiply the positive lower bounds,
whose product is at least one minus the sum of their deficits.
This proves the claim in the remaining case.

The matching permutes the four normal indices. Multiplying the gate tests
now cancels the dependence on the matching in the radii product and gives
\[
 1\ge a^4\left(\prod_i r_i p_i\right)\prod_i F(e_i)
   \ge \tfrac94 a^4 .
\]
Thus \(3a^2\le2\).

## Explicit device at and below the cutoff

Write \(p=\cos15^\circ,\ q=\sin15^\circ,\ d=q/(1+p)\).
Use the four cyclic columns
\[
 (1,-d),\quad (d,1),\quad (-1,d),\quad (-d,-1).
\]
These rescale the unit circumradius square at \(-7.5^\circ\) by
\(\sec(7.5^\circ)\). For a preparation \((X,Y)/2\), set
\(x=(X-dY)/(1+d^2)\), \(y=(dX+Y)/(1+d^2)\). Use probabilities
\((1+x,1+y,1-x,1-y)/4\). For each gate column \(j\) add masses
\(ap,aq\) on rows \(-j,1-j\) modulo four for \(A\), and \(aq,ap\)
for \(B\). Spread \(1-a(p+q)\) uniformly over all four rows.
The remainder is nonnegative exactly because \((p+q)^2=3/2\).
The uniform part has mean zero. Multiplying the columns verifies
the two gate equations.

## Lean entry points

All modules are under [Analysis/Memory](../../ObeliskV6/Analysis/Memory/).

| Module | Main results |
|---|---|
| [FourStateSixty](../../ObeliskV6/Analysis/Memory/FourStateSixty.lean) | `short_records_iff`, `all_records_iff`, `five_le_of_short_records`, `polygon_iff` |
| [FourStateRecords](../../ObeliskV6/Analysis/Memory/FourStateRecords.lean) | `Device.all_of_short`, `shortRecords_iff_polygon` |
| [FourStateOperationalBridge](../../ObeliskV6/Analysis/Memory/FourStateOperationalBridge.lean) | `all_words_of_short_words`, `simplexSection_eq_hull_four`, `bounded_operational_replacement` |
| [FourStateSupport](../../ObeliskV6/Analysis/Memory/FourStateSupport.lean) | `polar_data` |
| [FourStateAngles](../../ObeliskV6/Analysis/Memory/FourStateAngles.lean) | `of_polar_data` |
| [FourStateAngular](../../ObeliskV6/Analysis/Memory/FourStateAngular.lean) | `matching`, `incidence_bound`, `angular_product`, `angular_bound` |
| [FourStateSquareSixty](../../ObeliskV6/Analysis/Memory/FourStateSquareSixty.lean) | `sixty_suffices` |
