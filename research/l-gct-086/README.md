# L-gct-086: checks and searches

This folder keeps the scripts and logs of the work on L-gct-086 (level spaces of the permanent at
the all-ones matrix `J`) and on √2 and 45° in the Bethe permanent. Nothing here is Lean. The Lean
results are in `ObeliskV6/Analysis/Bethe*.lean`. The written report is the doc
"√2 and 45° in the Bethe permanent: results for L-gct-086 and Obelisk v6" (6 December 2026).
The open items are in `OPEN.md`, section "Bethe permanent and L-gct-086".

A level space is a linear space `L` of complex `n × n` matrices with `perm(J + t) = n!` for every
`t` in `L`. This holds exactly when `σ₁ = … = σₙ = 0` on `L`, where `σₖ(t)` is the sum of the
`k × k` sub-permanents of `t`.

## checks/ (exact; run with a fresh interpreter)

| Script | Needs | What it checks | Last result |
|---|---|---|---|
| `level_spaces_086_check.py` | sympy | Hook, U- and X-families are level of dimension `2n − 3` (`n ≤ 7`); none can be made larger at `n = 4, 5`; the complex level lines at `n = 3` | 43 of 43 PASS (7 December 2026, Linux, Python 3.13) |
| `sqrt2_45_bethe_check.py` | numpy, sympy | T1: `bethe = max(ad, bc)` on 2×2; T2: `√(per/bethe) = sec φ`; T3: `ad − bc = D² − r²`; T4: block sums | All match (7 December 2026) |

Run: `python3 -I checks/level_spaces_086_check.py`.

## search/ (numerical; evidence, not proof)

Local Levenberg–Marquardt searches, over the complex numbers, for a 6-dimensional 4×4 level
space. None was found in about 27,000 runs. The scripts load each other by path from this folder.

| Script | Search |
|---|---|
| `lsfind.py` | The solver: `σₖ` in batches, the cost, the step |
| `ls6_campaign.py` | General position and `r = 0` (graph of a linear map from the totals part into the doubly centred part) |
| `blocks_r.py`, `blocks_diag.py` | `r ≥ 1`, first chart (has a redundancy of `r·(6 − r)` dimensions) |
| `diag_track.py`, `diag_ratio.py` | The scale-free residual `ρ`; chart coordinates; the gauge-free chart |
| `rerun_rot.py` | Reruns of the lowest runs from randomly rotated charts |
| `ls5_analyse.py` | Types of the 5-dimensional level spaces found |

Here `r = dim(L ∩ DC)`, where `DC` is the space of doubly centred 4×4 matrices (dimension 9).
The `*.log` files are the run outputs; `scale_free_table.json`, `ls5_test.json` and
`rerun_rot*.json` are the summaries that the report uses.

Not in this folder: `track_r1_6.npz`, `track_r2_6.npz`, `track_r3_6.npz`, which
`rerun_rot.py` reads. They were not in the hand-off bundle. To rerun it, first run
`diag_track.py` to make them again.

Calibration: the same searches at dimension 5 find known spaces (general position 70 of 100;
`r = 1` gauge-free 13 of 60). The `r = 2` search finds 1 of 260 and the `r = 3` search 0 of 260,
so a miss at `r = 2` or `r = 3` says little.
