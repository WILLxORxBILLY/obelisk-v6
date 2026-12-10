# engine/memory

The boundary-memory reports: the classical memory cost of the four preparations `±X, ±Z` read by two
probes, and the common-three-state simulator of that table under two gates.

`check.py` (run by `engine/dynamics/check.py`) is standard-library Python with `Fraction`.

- `bm009/` and `bm010/` are the BM-009 and BM-010 packages, vendored unchanged. Their own replays
  (`checks/replay_all.py`, run with site packages off) recheck every pinned file hash and every new
  load-bearing computation: 230 (BM-009) and 228 (BM-010) rational dual certificates, the 60
  Krawczyk parameter slabs and 59 joins of the central branch, the gate confinement and the image
  confinement. These are computer-assisted and self-reviewed; they are not Lean proofs.
- Independent checks: the objective exactly as `ObeliskV6.Analysis.Memory.BoundaryMemory.err`
  defines it (null control: the uniform model with zero readout has error `λ max(1, a, b)/2`, so
  `0` at `λ = 0`); response scaling (scaling the readout by `2λ` multiplies the error by `2λ`); the
  exterior comparison of BM-010's design gap (`ε*_lo − B` exceeds the `1/50000` quadratic term, margin
  about `2.150e−7`) with the balanced design as the rival below the optimum.
- `certs/triangle_certificates.json`: the four rational certificates of
  `ObeliskV6.Analysis.Memory.TriangleDiamond` (BM-001: no triangle in the square holds the diamond
  above `2/3`), expanded here as exact polynomials to `λ (2/3 − λ)`; null control: none expands to
  `λ (3/4 − λ)`.
