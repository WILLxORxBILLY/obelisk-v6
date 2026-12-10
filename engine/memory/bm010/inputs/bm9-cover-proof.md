# Certified linear relaxations of the two coarse global image boxes

The variables are the thirty coordinates of P,Q,QA,QB; epsilon is fixed at
the certified upper cutoff. Every competitive model is feasible at that cutoff.
Each distinct quadratic monomial is lifted to a separate variable. Its four
McCormick inequalities are valid on the current coordinate box. This is a
relaxation: a feasible lifted point is not asserted to be an actual model.

The relaxation also includes preparation row sums and their products with
all response coordinates, all 24 two-sided probability bounds, the globally
proved contrast and mean budgets, bounds on the averaged preparation and pair
midpoint differences, and triangle-inclusion numerators bounded using all the
globally confined transition entries and traces. The common six-entry leakage
budget is imposed as one sum, not six independent allowances.

The response triangle has negative orientation on the initial coarse boxes;
its positive area is bounded away from zero. Thus a gate entry between l,u
is exactly equivalent to l*area<=its signed area numerator<=u*area.

All relaxation coefficients and right sides are exact rationals on a fixed
10^-15 grid. Irrational input endpoints and products in right sides are rounded
outward. Rows have the form A z<=b, E z=d, with finite coordinate bounds L,U.
For any rational w>=0 and arbitrary rational nu,

    c^t z >= min_{L<=z<=U} (c+A^t w+E^t nu)^t z-w^t b-nu^t d.

The right side is evaluated with integers. Numerical LP duals merely propose
w,nu. A coordinate-bound update is accepted only from this exact lower bound.
For an upper coordinate bound, use c=-e_j. To certify an infeasible box, add
a common nonnegative violation variable to all constraints and obtain a
strictly positive exact lower bound on that variable.

A node is closed either by an exact infeasibility certificate or by containment
in the corresponding BM-008 exact exclusion box. Otherwise it remains open
or is split into two closed boxes whose union is its parent. A whole-region
claim requires verifying every tree edge and certificate and an empty queue;
partial progress and resource exits do not prove coverage.
