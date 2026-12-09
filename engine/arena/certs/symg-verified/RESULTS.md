# Cone3D(4): exact all-rational-g observability certificate

Date: 2026-12-08. Canonical arena read-only: `/Users/will/Developer/obelisk-v5/arena/hosts.py` and `evaluate.py`.

## Statement

For `Cone3D(4)`, let `L(g)` be the affine exact-rational transport-plus-partner-exchange generator and `R` the four-bin fine pooled reading. The stacked Krylov matrix

```
K(g) = [R; R L(g); ...; R L(g)^6]
```

has rank 20 for every `g : Rational`.

This is a fixed-size theorem about full pooled dynamic observability at `n=4`, not a general-n theorem and not a statement for every real g.

## Explicit minor

The 20x20 minor uses all 20 site columns, in their canonical order, and the following zero-based rows of the 28-row stacked matrix:

```
[0, 1, 2, 4, 3, 8, 5, 9, 10, 6, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24].
```

Its determinant is a nonzero integer-coefficient polynomial of degree 31. The exact determinant and factor/roots metadata are stored in `certificate.json`.

The determinant is nonzero at g=0:

```
-186836735825858931576785565384704 / 128926030376308072592100620269775390625.
```

Its primitive integer polynomial is irreducible modulo 113 with its degree 31 preserved (`irreducibility.txt`). Hence it is irreducible over Q and, having degree greater than one, has no rational roots. Consequently the selected minor is nonzero for every rational g, so the full stacked matrix has rank 20 for every rational g.

## Independent verification

The same minor was recomputed independently using SymPy's Bareiss determinant algorithm from the canonical arena generator and sensor. The expanded determinant agrees exactly with the original polynomial computation. `independent-check.log` contains the verification output, including `independent Bareiss equal True` and the empty rational-root set.

## Boundary

This supersedes the unfinished earlier symbolic-g attempt at n=4. It does not prove observability for all n, and it does not prove the general all-g theorem. It also does not prove P4 or continuum uniqueness.
