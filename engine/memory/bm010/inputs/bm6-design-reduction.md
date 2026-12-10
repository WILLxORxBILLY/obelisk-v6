# Exact reduction of the broader protocol-design problem

The response-scaling proof in MONOTONICITY-DRAFT.md applies to unequal retentions
a,b as well: delta(a,b,lambda2)<=(lambda2/lambda1)delta(a,b,lambda1).

The reset-mixture proof also applies separately to the two gates. For
a2<=a1,b2<=b1, use U'=(a2/a1)U+(1-a2/a1)1*pi_bar and
V'=(b2/b1)V+(1-b2/b1)1*pi_bar. Thus

    delta(a2,b2,lambda)<=delta(a1,b1,lambda).

Subject to 0<a,b<=1, ab<=1/sqrt(3), and 0<lambda<=1/2, a maximizing design
therefore exists with

    lambda=1/2, ab=1/sqrt(3).

Any admissible interior product point can be increased coordinatewise until
the product constraint is tight, without reducing its distance. Compactness
of the relevant boundary and continuity of distance ensure a maximum.

Hence the remaining global optimization is one-dimensional:

    max over a in [1/sqrt(3),1] of
    delta(a,1/(sqrt(3)*a),1/2).

Do NOT assume delta(a,b,lambda)=delta(b,a,lambda). Exchanging S0 and S1 uses a
45-degree coordinate rotation, which does not simply permute the four axis
preparations and two axis probes. A symmetry proof or both orientations must
be checked. The current numerical explorations cover both orientations at
seven declared points; they do not cover the continuum.
