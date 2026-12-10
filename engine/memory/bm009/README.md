# Obelisk BM-009

The balanced global common-three-state optimum is proved, with complete
classification of minimizers and a global linear stability corollary.

Start with `obelisk-balanced-global-optimum-BM009.md`. The proof audit is in
`PROOF-AUDIT.md`, exact artifact status and hashes in `CHECKPOINT.json`, and
the next research target in `HANDOFF.md`.

## Replay

From this directory, with Python 3.12 or later:

```bash
python -S -B checks/replay_all.py
```

Only the Python standard library is required. The command validates the
checkpoint hashes, replays all new global-confinement calculations, and
verifies all 230 rational LP certificates. Replay outputs are temporary.

The analytic universal reductions and accepted predecessor results are
mathematical proof dependencies. Passing a replay is not a substitute for
reading those arguments. Review provenance is self-review.

The original proposal-generating scripts use NumPy, SciPy, and mpmath; they
are retained for provenance, but are unnecessary for exact replay. The two
restricted-core discovery runs are not used to prove global optimality.

The global optimum over asymmetric designs remains open. It is not the same
claim as the now-closed balanced simulator optimum.
