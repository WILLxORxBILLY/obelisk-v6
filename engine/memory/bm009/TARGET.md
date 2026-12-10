# BM-009: global response-triangle coverage

Base: BM-008 CHECKPOINT.json SHA-256
20c803b4532fe6bbe840efa4b9a8100b5dc2679f5b3abb85359d7124df8af610.
All predecessor directories are immutable. This directory is the new write scope.

## Actual goal

Prove the unrestricted balanced global minimax distance equals the exact
BM-007 epsilon_star, or construct an admissible three-state model with strictly
smaller error. A proof of global coverage by the BM-008 exact image boxes
would suffice; their exhaustiveness must not be assumed.

## Live portfolio

1. Global structural confinement: combine small transition leakage, traces,
   and averaged-preparation drift to bound the stationary row and gate entries,
   then bound the response triangle and use quadratic interval constraints.
   First discriminator: establish usable uniform lower bounds on the gate
   separation and obtain explicit coarse full-model bounds.
2. Exact centered-face core: classify the two-free-offdiagonal identity-contrast
   family with saturated gated contrasts, exact centering, and exact support.
   First discriminator: factor its endpoint-pencil relation and evaluate the
   full preparation/readout capacity. A result here is not unrestricted global
   optimality; it identifies which remaining geometric direction matters.
3. Adversarial full-model search: in the quadratic response-image chart, test
   whether competitors outside the two exact boxes can achieve the cutoff,
   optimizing a global localization quantity rather than repeating the old
   minimax fit. Only an exactly admissible smaller-error example settles the
   target. A negative bounded search is not a global lower bound.

## Constraints and evidence

No subagents; no edits to predecessors, canon, Lean or engines; no physical
experiments, lab benchmarks or dataset fits. Bounded mathematical computations
are allowed. No a/b exchange symmetry. Review is self-review. Root and
certificate computations must be distinguished from numerical discovery.
Substantive partial results are checkpoints, not completion of the global goal.
