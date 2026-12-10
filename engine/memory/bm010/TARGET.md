# BM-010: global optimum over experiment designs

Base: BM-009 CHECKPOINT.json SHA-256
544d9ea99946127a3f5e603b4fc0db6c787106d524721e6777785d4bbc6f6570.
All predecessor directories remain immutable.

## Target

Maximize the unrestricted common-three-state table distance over
0<a,b<=1, ab<=1/sqrt(3), 0<lambda<=1/2. Prove a globally maximizing
design and its exact value, or construct an admissible model/design that
falsifies the proposed stationary candidate.

## Chosen proof route

1. Generalize the balanced global contact bounds to unequal gate strengths.
2. Prove the exact unrestricted distance at the BM-007 stationary design,
   using global image confinement and newly certified local boxes.
3. Prove one admissible strictly concave upper envelope throughout the
   central interval left by BM-006; pointwise sharpness elsewhere is unnecessary.
4. Combine with the accepted exterior exclusion and monotonicity to close
   the full domain and establish quantitative uniqueness.

All four obligations are completed in this checkpoint.

## Constraints

No subagents; no edits to predecessor directories, canon, Lean, or engines;
no physical experiments, lab benchmarks or dataset fits. Only bounded
mathematical computations were used. No a/b exchange symmetry. Self-review
is labeled explicitly. Numerical proposals are separated from proof.
