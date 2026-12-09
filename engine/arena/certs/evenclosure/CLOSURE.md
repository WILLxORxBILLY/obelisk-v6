# Even order-2 closure on Cone3D

Date: 2026-12-08. The statements concern the canonical arena generator at partner strength `g=0` and the fine pooled reading. They are not statements about locked Lean primitives.

## Theorem

For every integer `n >= 4`, the order-2 image of the even part of `ker R` on `Cone3D(n)` has rank exactly `n-1`.

The previous general-n argument supplied `n-2` independent directions: the even apex and the interior even seal plaquettes. The following explicit boundary elimination supplies the missing outer-plaquette direction.

## Witnesses and bond coordinates

Let the even apex be

```
(E,0,0) + (I,0,0) + (E,1,1) + (I,1,1)
  - 2(E,1,0) - 2(I,0,1),
```

and for `0 <= k <= n-3`, let `p_k` be the even seal plaquette

```
(E,k+1,k) - (E,k+1,k+1) - (E,k+2,k) + (E,k+2,k+1)
```

plus the same signs on the mirror partners. All these states lie in the even part of `ker R`.

After one generator step, let `D` be the column defect and let the bond coordinates be `c_j = -sum_{l<=j} D_l`. The apex has bonds

```
(-7/9, 1/9, 0, ..., 0).
```

For an interior plaquette `0 <= k <= n-4`, its bond vector has the four-band form

```
c_(k-1) =  1 / (2(2k+1)(2k+3)),
c_k     = -(6k+17) / (2(2k+3)^2(2k+5)),
c_(k+1) =  (6k+1) / (2(2k+1)(2k+3)^2),
c_(k+2) = -1 / (2(2k+3)(2k+5)),
```

with all other coordinates zero. Here the first line is omitted when `k=0`. These are local identities, not fitted rank patterns: away from the outer wall, the plaquette has a fixed eight-site support on each sheet, and the generator's local rates depend only on `k`. For example, its exterior loads include

```
L_(E,k+1,k)   = -(14k+34)/(2k+3)  at k=0;
                -(14k+20)/(2k+3)  at k>=1;
L_(E,k+2,k)   = (12k+19)/(2k+3),
L_(E,k+2,k+1) = -(14k+23)/(2k+3),
L_(E,k+2,k+2) = 1,
L_(E,k+3,k+1) = 2(k+1)/(2k+3),
```

with the stated lower-corner and diagonal corrections applied in the displayed formula. The corresponding interior loads follow by transposition. Applying the defect weights and summing prefixes gives the four displayed bond coefficients; the highest one is exactly the existing EVEN2 boundary calculation. The scripts check the resulting identities entry-for-entry, including the wall cases, at `n=4,...,12` (and the outer formulas were independently checked through `n=20`).

For the outer plaquette `k=n-3`, the bond vector has only three nonzero coordinates:

```
c_(n-4) =  1 / (2(2n-7)(2n-5)),
c_(n-3) = -(6n-1) / (2(2n-3)^2(2n-1)),
c_(n-2) =  (6n-17) / (2(2n-3)^2(2n-5)).
```

The outer top coefficient is nonzero for every `n>=4`.

## The missing direction

For `n>=5`, consider the last interior plaquette `p_(n-4)` and the outer plaquette `p_(n-3)`. On the ordered pair of bonds `(n-3,n-2)`, their coordinates are respectively

```
(B,A) = ( (6n-23)/(2(2n-7)(2n-5)^2),
          -1/(2(2n-5)(2n-3)) )
```

and

```
(D,T) = ( -(6n-1)/(2(2n-3)^2(2n-1)),
          (6n-17)/(2(2n-3)^2(2n-5)) ).
```

Let

```
lambda = (6n-17)/(2n-3) = -T/A.
```

Then the outer residual after clearing the top bond is

```
D + lambda B
 = (48n^4 - 416n^3 + 1192n^2 - 1304n + 499)
   / ((2n-7)(2n-5)^2(2n-3)^2(2n-1)).
```

The denominator is positive for `n>=5`. Substituting `n=m+5` into the numerator gives

```
48m^4 + 544m^3 + 2152m^2 + 3416m + 1779,
```

which is strictly positive for every `m>=0`. Hence the residual is nonzero for every `n>=5`.

The earlier witnesses already eliminate all lower bond entries by forward substitution. Thus the outer image adds one independent direction to the `n-2` directions supplied by the apex and interior plaquettes. This proves the rank is at least `n-1`; the reverse inequality is immediate because the even part of `ker R` has dimension `n-1`.

For `n=4`, the last-interior and outer descriptions coincide, so the uniform elimination is not used. The apex pivots on bond 0, the first plaquette on bond 2, and the outer plaquette has a nonzero lower coordinate after that pivot. Direct exact computation gives rank 3. `verify.py` checks this case separately.

## Verification

From this directory:

```
python3 verify.py
python3 symbolic.py
```

Both exit 0. The first uses exact `Fraction` arithmetic on the canonical Cone3D model and checks all image formulas and the boundary residual for `n=4,...,12`. The second checks the general-n residual identity and the positive shifted-polynomial certificate.

## Scope

This proves only the even order-2 statement at `g=0`. It does not prove later Krylov rungs, the full odd/even joint-cancellation statement, full observability for all `n`, all-g observability, continuum uniqueness, or P4. It is a new general-n lemma for the arena, not a Lean-integrated theorem.
