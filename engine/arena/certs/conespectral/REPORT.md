# Spectral route: exact scope

The sealed Cone3D generator is reversible with respect to the volume weights. At `g=0`, its two sheets decouple, and the pooled sensor sees the pair through the common triangle sensor.

## Exact finite certificates

`verify.py` constructs the two canonical sheet operators directly from the arena, checks their symmetric volume-similar forms, and verifies that their stationary volume vectors are sensor-visible.

For `n=2,...,7`, it proves exactly:

- each sheet's nonzero characteristic polynomial is squarefree;
- the two sheets' nonzero characteristic polynomials are coprime.

For `n=2,3,4`, the additional PBH/adjugate entry-gcd checks also pass. These are exact finite computations, not a general-n proof.

## General-n condition

The necessary and sufficient condition is the PBH condition: for every eigenvalue `lambda`, the stacked matrix `[R; L-lambda I]` must have full column rank. Equivalently, no nonzero eigenvector lies in `ker R`, with the stationary kernel handled separately.

A more tractable sufficient route is to prove, for every n:

1. simple nonzero spectrum on each sheet;
2. no common nonzero eigenvalue between the sheets;
3. no nonconstant single-sheet eigenvector has zero pooled sensor.

If the first two hold, a blind vector must be a common eigenvector on both sheets, and the third excludes it. The third condition itself requires proof; simplicity alone is not sufficient.

## Open obstruction

The block-tridiagonal/Jacobi structure does not immediately imply simplicity: every radial layer adds a diagonal-cell degree of freedom. The general-n spectral theorem remains open. No counterexample has been found in the exact finite checks.

The report deliberately does not promote numerical spectra or finite characteristic-polynomial computations to a general-n theorem.
