# Obelisk BM-010 — global design optimum

Start with `obelisk-global-design-optimum-BM010.md` for the theorem, proof,
interpretation, and exact assumptions. The unique maximizing target is
slightly asymmetric. All closest three-state simulators at that target are
classified, and a quantitative loss away from the optimal design is proved.

Read `PROOF-AUDIT.md` for the adversarial self-audit and accepted dependencies.
Read `DESIGN-GAP-COROLLARY.md` for the short full-domain uniqueness argument.

Replay all new proof arithmetic from this directory:

```bash
python -S -B checks/replay_all_v2.py
```

No numerical libraries are needed for this replay. It verifies checkpoint
hashes, two local certificates, two globally exhaustive model regions, 228
rational LP bounds, 60 parameter-uniform branch slabs, 59 joins, and the
exact design-gap comparisons. Discovery scripts additionally use NumPy,
SciPy or mpmath; their output is not trusted without exact verification.

The `inputs` directory contains copied and attributed accepted proof leaves
and checkpoint data. The report does not claim to independently re-prove
every predecessor theorem. All new code, data, contracts and run provenance
are in this package. The two failed balanced-multiplier transport runs are
retained and are not reported as successful certificates.

Review provenance: self-review. Publication novelty and independent review
remain unassessed. Exact distance equality along the entire nonstationary
branch is not claimed.
