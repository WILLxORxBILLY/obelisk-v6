# Exact-over-Q cumulative Krylov ranks — Cone3D / Cone3DExactArea (corrected accumulation)

- Date: 2026-12-08. Script: `exactC.py` (this directory; copy in
  `~/Developer/obelisk-target/exactC/`). Raw JSON: `results_exactC.json`. Log: `run_full.log`.
- Arena used **read-only**: `/Users/will/Developer/obelisk-v5/arena/hosts.py` and
  `evaluate.py` imported, never modified (md5 hosts.py `46bf3b19121cfc264bdaa6d8ff2822ac`,
  evaluate.py `1444e0f6f48c92f065460cb365bc069a`, unchanged; `git status arena/` clean).
- All arithmetic is exact rational (`fractions.Fraction`) over **Q**. No floats, no modulus in
  the reported ranks. (A mod-p cross-check at p = 1000003, 999983 is run per case purely as a
  consistency check; it agrees with the Q ranks on the whole computed range in every case.)

## Method (corrected cumulative Krylov, as in `obelisk-target/observe.py` `krylov()`)

- `h = hosts.Cone3D(n)` (or `Cone3DExactArea(n)`), N = n(n+1) sites.
- `L = evaluate.generator(h, g)` (du/dt = L u; `g` = partner-exchange strength),
  `R = evaluate.fine_pooled(h)` (n x N; each site contributes 1/2 to its x-bin row and 1/2 to
  its y-bin row).
- **One** row-echelon basis `W` over Q is maintained in reduced row echelon form. At step k,
  **all** rows of the block `R L^k` are added to the *same* basis; `rank_k = |W|` after
  absorbing block k. This is the corrected cumulative accumulation (all rows `R L^j`, j<=k, in
  one echelon basis).
- Loop stops when rank = N ("full"), when a whole block adds no new pivot ("stalled"), or at
  k = N; per-case wall-clock cap 300 s (never hit; slowest case 3.6 s).
- Guard against the earlier `exactA/exact_krylov.py` bug: at every step the echelon basis size
  is **asserted equal** to `evaluate.rank()` of the plainly stacked matrix `[R; RL; ...; RL^k]`
  (arena's own exact Fraction elimination). The assert held at every step of every case.

## Results: ranks by step k (rank of [R; RL; ...; RL^k]), final blind = N − final rank

### Cone3D(n), g = F(0)

| n | N=n(n+1) | ranks by k = 0,1,2,... | final rank | blind | time (s) |
|---|----------|------------------------|-----------|-------|----------|
| 4 | 20 | 4, 7, 10, 13, 16, 19, 20 | 20 | 0 | 0.05 |
| 5 | 30 | 5, 9, 13, 17, 21, 25, 29, 30 | 30 | 0 | 0.16 |
| 6 | 42 | 6, 11, 16, 21, 26, 31, 36, 41, 42 | 42 | 0 | 0.48 |
| 7 | 56 | 7, 13, 19, 25, 31, 37, 43, 49, 55, 56 | 56 | 0 | 1.43 |
| 8 | 72 | 8, 15, 22, 29, 36, 43, 50, 57, 64, 71, 72 | 72 | 0 | 3.59 |

### Cone3D(n), g = F(1)

| n | N | ranks by k | final rank | blind | time (s) |
|---|---|-----------|-----------|-------|----------|
| 4 | 20 | 4, 7, 10, 13, 16, 19, 20 | 20 | 0 | 0.06 |
| 5 | 30 | 5, 9, 13, 17, 21, 25, 29, 30 | 30 | 0 | 0.22 |
| 6 | 42 | 6, 11, 16, 21, 26, 31, 36, 41, 42 | 42 | 0 | 0.69 |

### Cone3DExactArea(n), g = F(0)

| n | N | ranks by k | final rank | blind | time (s) |
|---|---|-----------|-----------|-------|----------|
| 4 | 20 | 4, 7, 10, 13, 16, 19, 20 | 20 | 0 | 0.06 |
| 5 | 30 | 5, 9, 13, 17, 21, 25, 29, 30 | 30 | 0 | 0.20 |
| 6 | 42 | 6, 11, 16, 21, 26, 31, 36, 41, 42 | 42 | 0 | 0.61 |
| 7 | 56 | 7, 13, 19, 25, 31, 37, 43, 49, 55, 56 | 56 | 0 | 1.61 |
| 8 | 72 | 8, 15, 22, 29, 36, 43, 50, 57, 64, 71, 72 | 72 | 0 | 3.64 |

## Verdict: does rank_k equal min(n + k(n−1), n(n+1)) EXACTLY over Q?

**YES — in all 13 cases, at every step k, over Q (exact Fractions):**

```
rank [R; RL; ...; RL^k] = min(n + k(n−1), n(n+1))   for k = 0, 1, 2, ...
```

- rank starts at n; it increases by exactly **n−1 per step** for n+1 steps (k = 0..n+1:
  n + k(n−1)); the final single direction appears at k = n+2, reaching N = n(n+1); the
  staircase **saturates at k = n+2**. E.g. n=8: 8, 15, 22, 29, 36, 43, 50, 57, 64, 71, 72.
- **Final blind dimension = 0 in every case** (W_n = {0}: the fine pooled reading plus time
  fully determines the state). Holds for Cone3D at g = 0 and g = F(1) (n = 4,5,6) and for
  Cone3DExactArea n = 4..8; the rank lists are identical across hosts and strengths at equal n.
- **No deviation from the formula over Q in any tested case.** The alternative staircase
  `min((k+1)n, N)` reported in `obelisk-target/exactA/RESULTS.md` is **wrong**: it comes from a
  bug in `exactA/exact_krylov.py`'s `echelon_add`, which appends a new pivot row sharing the
  same pivot column as existing rows (duplicate pivots), inflating the basis. Demonstrated at
  n=4, k=1: that routine reports basis size 8 with pivots [0,1,2,3,3,3,3,4] while the true rank
  of the stacked rows is 7 (echelon property violated; rank of its own basis rows is 7). The
  corrected one-basis accumulation (this script, asserted against plain stacked
  `evaluate.rank`) and the mod-p `observe.py`/`probe.py` runs both give +(n−1) per step.
- Consistency: mod-p cross-checks at p = 1000003 and 999983 reproduce the same rank lists
  over the whole computed range in all 13 cases (as expected; ranks over Q and mod p agree
  here), consistent with the n = 2..32 modular evidence in `obelisk-target/THEORY.md` / `probe/`.

## Notes / assumptions

- `R = evaluate.fine_pooled(h)` (all n bins; x-bin and y-bin each half weight), per the task.
- `L = evaluate.generator(h, g)` with default `transport=True`; g = F(0) unless stated.
- Termination happened via rank = N ("full") in every case; the staircase to N took k = n+2
  steps, i.e. n+3 rank entries.
- Python 3.9.6, standard library only (numpy used solely for the optional mod-p cross-check).
- n = 1 excluded (degenerate: no links, blind dim 1), per TARGET.md.
