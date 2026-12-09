# Two-sheet condition (S2): exact check at sizes, and a killed route

Date: 2026-12-09. Evidence class: `exact over Q at sizes`, `n = 3..25`, `g = 0`. Nothing here is
proved for every `n`.

`f_E = χ(L_E)/x` and `f_I = χ(L_I^T)/x` are the nonzero characteristic polynomials of the two
sheet operators `sheetLE n`, `sheetLIT n` of `Obelisk/Readings/ConeReductions.lean`, each of
degree `n(n + 1)/2 − 1`. (S2) says they have no common root.

Run: `python3 engine/arena/certs/s2/newton_probe.py` (about 75 seconds; output in
`newton_probe.log`). `engine/arena/check_certs.py` reruns `n = 3, 4, 5` by a second method
(Faddeev–LeVerrier over `ℚ`, standard library only) and compares the root valuations.

## What was checked

1. **(S2) holds at every `n = 3..25`.** `gcd(f_E, f_I)` has degree 0 modulo the prime
   `2^31 − 1`, which divides neither leading coefficient, so the gcd over `ℚ` is 1.
2. **Rule N, killed at every size, first witness `n = 3`.** The proposal was to separate the two
   root sets by `p`-adic valuation at a prime `p` in `(n, 2n − 1]`. At all 83 pairs `(n, p)` both
   polynomials have roots of valuation `−1` and roots of valuation `0`. At `n = 3`, `p = 5`:

   | | valuation −1 | valuation 0 | valuation 1 |
   |---|---|---|---|
   | roots of `f_E` | 2 | 2 | 1 |
   | roots of `f_I` | 1 | 4 | 0 |

   The unequal powers of `p` in the two denominators (`5²` against `5¹`) are the first column.
   They do not separate anything.
3. **Rule R, killed at 13 of the 23 sizes, first witness `n = 3`.** At a shared valuation the
   two residual polynomials over `F_p` can still be coprime, which would exclude a common root.
   At 73 of the 83 pairs they are not coprime at valuation `0`. The 10 pairs that pass all have
   `p = 2n − 1`: `n = 6, 7, 9, 10, 12, 15, 16, 19, 22, 24`. `2n − 1` is prime and fails at
   `n = 3, 4, 21`. Where `2n − 1` is composite (`n = 5, 8, 11, 13, 14, 17, 18, 20, 23, 25`) no
   prime in the interval passes.

Both rules are stated at the top of `newton_probe.py` and were fixed before the first run.

## How the numbers are exact

A sheet operator is `A = C V⁻¹` with `V` the diagonal of cell volumes and `C` symmetric. Scaled
by `4n` both are integer matrices and `χ(A) = det(xV − C)/det V`. `det(xV − C)` is computed
modulo primes just below `2^31` and lifted by the Chinese remainder theorem; the number of primes
comes from the bound `∏_a (V_a + ‖C_a‖₂)` on every coefficient. Each result is checked: constant
term 0, leading coefficient `det V`, next coefficient `−tr(A) det V`, and for `n ≤ 6` equality
with SymPy's characteristic polynomial. The operators are transcribed from the Lean definitions
and compared entrywise with `certs/pbh/verify_schur.py` for `n ≤ 10`.

## What this does not say

It does not say (S2) is false or hard in general. It says that one prime in `(n, 2n − 1]`, read
to first order, is not the reason (S2) holds. A finer invariant at such a prime, or another
family of primes, is not tested here.
