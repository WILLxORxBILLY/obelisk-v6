# Cone3D(n) is fully observable for EVERY finite rational partner strength g (n = 4, 5, 6)

**Date:** 2026-12-08 (synced into `engine/arena/certs/allg/`).
**Evidence class:** `exact over Q at sizes` (`n = 4, 5, 6`, every rational `g ∈ ℚ`; plus symbolic rank over `ℚ(g)` at `n = 2, 3` in `sympy_rank_n{2,3}.json`).
**Relationship to `certs/symg-verified/`:** Extends/supersedes the earlier `n = 4` certificate in `engine/arena/certs/symg-verified/` (`20 × 20` minor, degree-31 integer polynomial irreducible mod `113`) uniformly across `n = 4, 5, 6` over `ℚ[g]`.

## Setup (verbatim from the repo)

- Host: `Cone3D(n)` from `engine/arena/hosts.py` — `N = n² + n` sites, mirror partners
  (`partner[s] = (flip side, j, i)`), ring weights `r_k = (2k+1)/(2n)`.
- Generator: `engine/arena/evaluate.py::generator(h, g)` — with `du/dt = L u`, the
  partner exchange adds conductance `g·(vol[s]+vol[p])/2` symmetrically. Hence
  **`L(g) = L0 + g·L1` exactly in `Fraction`**, with `L0 = generator(h, 0)` and
  `L1 = generator(h, 1) − generator(h, 0)`. Verified numerically in `Fraction`s at
  `g = 37/11` for `n = 4`: `L(37/11)[a][b] == L0[a][b] + (37/11)·L1[a][b]` for all `a, b`.
- Reading: `R = fine_pooled(h)` (`n × N`), `R[bin][a] = ½·([y_a = bin] + [x_a = bin])`.
- Observability matrix: `O_k(g) = [R; R·L(g); …; R·L(g)^k]` — `((k+1)·n) × N`.
  Each entry of block `j` is a polynomial in `g` of degree `≤ j` (machine-verified:
  max degree in block `6` at `n = 4` is `6`).

**Why this matters:** a linear system `(L, R)` is observable iff
`rank [R; RL; …; RL^{N−1}] = N`. Rank can only drop at those `g` where *all*
`N × N` minors vanish. So one explicitly exhibited minor with a determinant that is
a **nonzero polynomial in `ℚ[g]` with no rational root** certifies full rank for
**every rational `g ∈ ℚ`** — not just sampled ones.

## Method (exact, no floats anywhere)

1. Build `O_{k_sat}(g)` with entries as coefficient lists in `ℚ[g]` (custom polynomial
   arithmetic over `Fraction`).
2. `k_sat = n + 2`. At `g = 0`, pick `N` linearly independent rows by exact
   `Fraction` echelon (`rank O_{k_sat}(0) = N` confirmed at each `n`).
3. The chosen rows give an `N × N` minor `M(g)`; `deg det M ≤ Σ (block index of row)`
   (bound `51` at `n = 4`, `91` at `n = 5`, `148` at `n = 6`).
4. Evaluate `det M(g_i)` **exactly over `ℚ`** (Bareiss fraction-free elimination on
   `Fraction`s) at `deg + 1` rational points `g_i = 0, 1, 2, …`, then Lagrange-interpolate
   to get `det M(g) ∈ ℚ[g]`. Cross-checked against direct exact determinants at fresh rational
   holdout points (`997/31`, `1234/77`, `-55/3`): all match.
5. Factor with SymPy over `ℚ`; list all roots and the rational ones.

## Results (`exact over Q at sizes`)

| n | N = n²+n | k_sat | rank O_{k_sat}(g) at sampled g | deg det M(g) | factorization of det M(g) | rational roots | det M(0) ≠ 0 | verdict |
|---|----------|-------|--------------------------------|--------------|---------------------------|----------------|--------------|---------|
| 4 | 20  | 6 | 20/20 at g ∈ {0, 1, 1/3, 2/7, 1/2, 5, 100, 37/11, −3/5, 7/13, 22/7} | **31** | `c · P(g)`, `P` irreducible degree-31 integer polynomial, listed in `result_n4.json` | **none** | yes | **full rank for every `g ∈ ℚ`** |
| 5 | 30  | 7 | 30/30 at the same sample set | **57** | `c · P(g)`, `P` irreducible degree-57 | **none** | yes | **full rank for every `g ∈ ℚ`** |
| 6 | 42  | 8 | 42/42 at the same sample set | **96** | `c · P(g)`, `P` irreducible degree-96 | **none** | yes | **full rank for every `g ∈ ℚ`** |

(`c` is a nonzero rational scalar; "irreducible" as reported by
`sp.factor_list` — each polynomial came out as a single degree-`d` irreducible
factor times a constant.)

At `n = 4` the degree-31 polynomial is (up to sign/scale):
`993154023874331383162850770998067200·g³¹ − … − 91479789076300168377139200000000`
(full coefficient list in `engine/arena/certs/allg/result_n4.json`, key `det_coeffs`).
`sympy.roots` returns **no rational roots**; `sp.factor_list` gives one
irreducible factor of multiplicity `1`.

### Independent verifications (`verify_witness.py`)

- `rank O_{k_sat}(g) = N` exactly over `ℚ` at eleven rational `g` values per `n`
  (including `0, 1/3, 2/7, 1, 5, 100`, negative `−3/5`).
- Interpolated `det M(g)` equals a directly computed exact determinant at fresh
  rational holdout points (`997/31`, `1234/77`, `-55/3`).
- `det M(g) ≠ 0` at every integer `g` in `0..40`.

### Rank over `ℚ(g)` (SymPy symbolic route)

- Direct `sympy.Matrix.rank()` / `rref` over `QQ(g)` was attempted at `n = 4`
  (`28 × 20` symbolic matrix) but timed out past `600 s`.
- It was completed at smaller sizes: `n = 2` (`N = 6`): rank over `ℚ(g)` = `6`; `n = 3` (`N = 12`):
  rank = `12` (`sympy_rank_n2.json`, `sympy_rank_n3.json`).
- Note the symbolic rank over `ℚ(g)` is implied by the certificate anyway:
  `det M(0) ≠ 0` means `det M(g)` is a nonzero element of `ℚ(g)`, so
  `rank_{ℚ(g)} O_{k_sat}(g) = N`.

## Verdict & Caveat

> **For `n = 4, 5, 6` (`N = 20, 30, 42`, `k_sat = 6, 7, 8`), the `Cone3D` observability
> matrix `O_{n+2}(g)` has full column rank `N` for EVERY rational partner
> strength `g ∈ ℚ`.**

**Caveat:** This proves full rank for **every rational `g ∈ ℚ`** at fixed sizes `n = 4, 5, 6` — **not** for irrational real roots of the degree-31/57/96 polynomials, and **not** for general `n`. (In principle, for irrational real `g`, the exhibited minor could vanish at a real root of `det M(g)`.)

## Files

- `engine/arena/certs/allg/allg2.py` — core exact machinery (polys in `g` over `Fraction`, Bareiss det, echelon rank, Lagrange interpolation); imports `engine/arena/`.
- `engine/arena/certs/allg/allg_main.py` — driver: `python3 engine/arena/certs/allg/allg_main.py --n 4 --n 5 --n 6 --cap 300`.
- `engine/arena/certs/allg/sanity.py`, `step1.py`, `step2.py`, `factor_n4.py` — step-by-step checks.
- `engine/arena/certs/allg/verify_witness.py` — independent re-verification (ranks at sampled `g`, holdout det checks, integer sweep).
- `engine/arena/certs/allg/sympy_small.py` (+ `sympy_rank_n2.json`, `sympy_rank_n3.json`) — symbolic rank over `ℚ(g)` at `n = 2, 3`.
- `engine/arena/certs/allg/rank_Qg_n4.py` (+ `sample_ranks_n{4,5,6}.json`) — sampled-rank table.
- `engine/arena/certs/allg/result_n{4,5,6}.json` — full certificates: det coefficients, factors, roots, row sets, verdicts.
