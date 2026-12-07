# Lattice points in a rational cone: the T^(3/2) deficit

Status: COMPUTED and argued. Not proved, not in Lean, not peer-reviewed.

Source: a claude.ai chat of 5 December 2026 (an agent's computation on the owner's computer). It
was never put in a repository. The chat is in the owner's Claude data export, archived privately on
obelisk-v5 branch `archive/mac-sessions-exports-20261207`. `original-cells/` holds the code of that
chat, unchanged. `recheck.py` is an independent re-check, run on 7 December 2026.

## The statement

For a rational slope `a = p/q > 0` in lowest terms, let

    N_a(T) = #{(x, y, z) in Z^3 : x^2 + y^2 <= a z^2, 0 <= z <= T}.

Then

    N_a(T) = pi a (T^3/3 + T^2/2) - kappa(a) T^(3/2) + o(T^(3/2)),

    kappa(a) = kappa45 * a^(1/4) * M^(-3/4) * prod over primes p = 1 mod 4 dividing M of
               [(e + 1) - (e - 1) p^(-3/2)] / (1 + p^(-3/2)),

where `M = q * (squarefree part of p)` and `e` is the exponent of `p` in `M`. If a prime `p = 3 mod 4`
divides `M` to an odd power, `kappa(a) = 0`. The constant is

    kappa45 = (8 / (3 pi sqrt 2)) zeta(3/2)^2 beta(3/2) / ((1 + 2^(-3/2)) zeta(3)) = 2.17641,

with `beta` the Dirichlet beta function. For an irrational slope the counts show no T^(3/2) term.

## Why (the argument of the source)

Hardy's series for the circle problem writes the error at radius squared `x` as a sum of waves
`(x^(1/4)/pi) sum r(n) n^(-3/4) cos(2 pi sqrt(n x) - 3 pi/4)`. At `x = a z^2`, the waves with
`sqrt(n a)` an integer (`n = M j^2`) have the same phase at every height, so they do not cancel.
Each height loses about a constant times `sqrt z` points, and the sum over heights gives
`kappa(a) T^(3/2)`. The other waves oscillate and cancel. The source gives a proof sketch with error
`O(T^(7/5 + eps))`, which assumes the truncated Voronoi formula; its range was not checked, and no
second person has checked the sketch.

## What was checked

- In the source: exact counts to T = 20,000 for 13 rational slopes; largest difference between fit
  and formula 0.0036. A first version of the formula failed at denominators 4, 9 and 16; the
  resonance condition was corrected and all 13 then matched.
- Re-check here (`recheck.py`, 7 December): the constant, and exact counts to T = 20,000 for
  `a = 1, 2, 3, 5, 4/9`. Fitted T^(3/2) coefficients: -2.1761, -1.5371, -0.0003, -1.7867, -0.3425.
  Predicted: -2.1764, -1.5390, 0, -1.7868, -0.3420.

## The lattice decides the peak

Scaled by `a^(1/4)`, the deficit is largest exactly when `tan(half-angle) = sqrt(a)` is a positive
integer (45 degrees, then 63.4, 71.6, ...). The source checked every other case up to `M = 100,000`;
the next largest value is 0.5946 of the maximum. The 30-degree and 60-degree cones have no deficit.

This peak belongs to the cubic lattice Z^3, not to the cone. With hexagonal layers (points
`a(1, 0) + b(1/2, sqrt 3/2)`, layers at integer `z`) the same argument puts the peaks where
`tan(half-angle) = (sqrt 3 / 2) k`: 40.9, 60, 69.0 degrees. The source's counts to T = 20,000 agree:
40.9 and 60 degrees reach the maximum (1.0002, 1.0001); 45 degrees gives 0.4385 of it (predicted
0.4387); 30 degrees gives 0.1926 (predicted 0.1925); an irrational slope gives about 0. The
hexagonal case was checked at 4 rational slopes and 1 irrational slope only, and not re-checked
here.

General rule from the source (both lattices): the deficit is largest when the shortest vectors of
the dual lattice resonate, that is, when `|w_min|^2 a` is a perfect square.

## What it needs that the primitives do not have

- A round cross-section: the count uses `x^2 + y^2`, a Euclidean norm on each slice. The Lean
  primitives have meridians labelled by an arbitrary type and no distance.
- A lattice. A lattice fixes the ratio of radial and vertical units. `Obelisk/ScaleGauge.lean`
  proves that this ratio (the slope) is a choice of unit: every slope is the locked cone in its own
  unit. So "45 degrees is singled out" means "slope 1 in the units where the lattice is Z^3". With
  hexagonal layers the singled-out slopes move. The deficit is a fact about the lattice and the
  unit choice together, not about the cone.
- The owner has said Obelisk requires symmetry, not cells or lattice coordinates (6 December;
  said, not ruled). So this result sits outside the stated core.

## Tags

- The statement: derived from ESTABLISHED LITERATURE (Hardy and Voronoi on the circle problem) and
  COMPUTED. Closely related established results exist and were not read: lattice points in
  three-dimensional convex bodies whose boundary has lines of Gaussian curvature zero (E. Krätzel,
  Comment. Math. Univ. Carolin. 43 (2002) 755–771, bodies of revolution among them; Krätzel and
  Nowak; Nowak and Popov on bodies of rotation), and the planar fact that a boundary point of zero
  curvature with rational slope adds an explicit term (Randol 1969, Colin de Verdière 1977, Nowak
  1984; survey: Ivić, Krätzel, Kühleitner, Nowak, arXiv math/0410522). The lateral surface of a
  cone has zero Gaussian curvature everywhere, so this formula may be known. Not checked.
  In two dimensions, the dependence of the error on the slopes of a polygon's sides is in
  M. Skriganov, "On integer points in polygons", Ann. Inst. Fourier 43 (1993) 313–323.
- Its use in Obelisk: FORMAL CANDIDATE BRIDGE at most, and only after a round cross-section and a
  lattice are added (section above). It does not choose a governing law.

## Open

- The lower-order terms (T log T and T) are not resolved.
- For irrational slopes, `o(T^(3/2))` needs a Diophantine condition on the slope; not proved.
- The proof sketch has no second reader. The literature above was found on 7 December and not
  read; the formula may already be in it.
- In Lean: the exact parts could be stated (the closed form of `kappa(a)` and its maximum over `M`);
  none is.
