# Sensor-PBH attack: exact outer-ring Schur reduction

Date: 2026-12-08 (synced into `engine/arena/certs/pbh/`).
Evidence class:
- Reduction identities (`P_O^{-1}`, `S_C` implication): **proved for all `n`** (`Obelisk.Readings.ConeReductions` in Lean 4 core).
- Spectral disjointness `gcd(det(xI - C)/x, det(xI - S_C)) = 1`: **exact over Q at sizes** `n = 2..18` on both decoupled sheets (`L_E`, `L_I^T`).

Sheet operators `L_E_closed` and `L_IT_closed` are defined in exact `Fraction` arithmetic in `verify_schur.py` and verified entrywise against `evaluate.generator(hosts.Cone3D(n), F(0))` (`engine/arena/hosts.py` and `engine/arena/evaluate.py`) for `n <= 10`.

## Main reduction (exact, general `n`)

For either sheet `C` on `T_n = {(p, q) : 0 <= q <= p < n}`, let

```
I = {(p, q) : p < n - 1},   O = {(p, q) : p = n - 1},
P_k(p, q) = ([p = k] + [q = k]) / 2.
```

Partition `P = (P_I, P_O)` and `C` conformably. The outer sensor block is the `n x n` matrix

```
(P_O)_{k, (n-1, j)} = ([k = n - 1] + [k = j]) / 2   (0 <= k, j < n).
```

Column `j < n - 1` has `1/2` in row `k = j` and `1/2` in row `k = n - 1`; column `j = n - 1` has `1` in row `k = n - 1`. Hence `P_O` is **lower triangular** with diagonal `(1/2, ..., 1/2, 1)` and

```
det(P_O) = 2^{-(n - 1)}.
```

Its exact inverse `P_O^{-1}` has entries `2` at `(j, k)` for `j = k < n - 1`, `-1` at `(n - 1, k)` for `k < n - 1`, `1` at `(n - 1, n - 1)`, and `0` elsewhere.

Given `C v = lambda v` and `P v = 0`, write `v = (v_I, v_O)`. Then

```
v_O = -P_O^{-1} P_I v_I,
S_C v_I = lambda v_I,
S_C := C_II - C_IO P_O^{-1} P_I.
```

Therefore a sufficient condition for excluding every blind nonzero-eigenvalue sheet eigenvector is

```
gcd(det(xI - C) / x, det(xI - S_C)) = 1 in Q[x].       (PBH-S)
```

### Key sufficiency caveat

`gcd(det(xI - C) / x, det(xI - S_C)) = 1` is a **sufficient spectral disjointness condition, not an exact equivalence**. An arbitrary eigenvector `v_I` of `S_C` cannot automatically be lifted via `v_O = -P_O^{-1} P_I v_I` to a blind eigenvector of `C`: that lift still has to satisfy the outer-row equation

```
(C_OI - C_OO Q) v_I = -lambda Q v_I,   where Q = P_O^{-1} P_I.
```

The division by `x` leaves the zero/stationary eigenvalue `lambda = 0` to be handled separately (for `lambda = 0`, single-sheet and two-sheet closure hold for all `n >= 2`). Spectral disjointness at every nonzero eigenvalue suffices for the nonstationary single-sheet PBH statement; no converse lift is needed.

This sufficient reduction does not assume irreducibility, simplicity, a product eigenbasis, or any rejected ring formula.

## Exact certificates obtained (`exact over Q at sizes`)

`verify_schur.py` computes `S_C` exactly with SymPy rational arithmetic and checks `gcd(f_C, char(S_C)) = 1` for both sheets (`A = L_E`, `B = L_I^T`) for every `n = 2, ..., 18`, while verifying `P_O^{-1}` against the closed form and verifying `L_E_closed` / `L_IT_closed` entrywise against `engine/arena/` (`hosts.Cone3D(n)` and `evaluate.generator`) for `n <= 10`.

All checks pass. Thus, for each `n in {2, ..., 18}`, no nonzero single-sheet eigenvector lies in `ker P`.

Run command:

```bash
python3 engine/arena/certs/pbh/verify_schur.py --min-n 2 --max-n 18
```

Exits `0` with `ALL EXACT SCHUR/PBH CHECKS PASSED`.

## What remains open

No general-`n` proof of `(PBH-S)` (or direct joint PBH on the sheets) has been obtained here. The exact Schur matrices `S_C` differ from `C_II` by a rank-`<= (n - 1)` non-local perturbation supported on row `p = n - 2`, and their roots are not separated from the sheet spectrum by a global interval argument.
