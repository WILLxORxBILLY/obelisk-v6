# Native joint-port computation: state of the lane

Branch `claude/native-joint-ports`, worktree `~/Developer/obelisk-v6-wt/native-joint-ports`, cut
from `origin/main` at `86e8dfb`. Nothing is landed. `Forms.JointPorts` and `Forms.QuaternionSplit`
are on `main` already, so the lane depends on nothing unlanded.

## End goal

A geometric observation or representation, coming from the cells and their joint ports, that is
provably useful and not available at the same cost to a declared rival with the same input access.
An exact impossibility theorem counts as a result too. The seven targets of the brief:

1. Setpoint square class: the operation `J D(p)` of a strict exterior cell, with depth
   `x = 1 − h` and radius `y = r`, has square `(y² − x²)/4`, in the class of `(y + x)/(y − x)`.
2. Native witnesses on the cylinder `r = 1`:
   - depth `7/9` read `(0, 1)`: square `8/81 = 2 (2/9)²`;
   - depth `27/29` read `(20/29, 21/29)`: square `28/841 = 7 (2/29)²`;
   - the two anticommute (their trace pairing is `24/261 − 24/261 = 0`);
   - depth `1/2` has square `3/16`, class 3. No rational partner of class 3 anticommutes with the
     depth-`7/9` operation: by `QuaternionSplit.split_iff_norm` it would give `u² − 2w² = 3`,
     which `JointPorts.no_norm_2_3` rules out.
3. Composition on one meridian, reading `(u, v)`, `u² + v² = 1`, `N = uX + vZ`:
   `D_d = ½(dI + N)`. The four steps:
   - fold: `N D_d = ½(I + dN)`, a state;
   - multiply the two folded operators;
   - normalize to trace one;
   - unfold by `N`.
   The result is `D` at depth `(x + y)/(1 + xy)`, and `ratio = (1 + d)/(1 − d)` multiplies.
   Operator multiplication, normalization and the fold are operations of this reading, not
   locked invariants.
4. Sufficient relational state for partner class 2: the valuation parities at inert primes of
   `ℚ(√2)` represent the norm quotient on the family (squares) · ⟨p₁, …, pₙ⟩. Composition XORs
   the signatures. Two states agree on every future observation exactly when their signatures
   agree, and any sufficient memory needs `n` bits.
5. Observation budgets: the compatibility-only oracle needs `2ⁿ − 1` queries in the worst case,
   coordinate observations need `n`.
6. An independently specified observation that returns the coordinates, plus the semialgebraic
   no-go.
7. Comparison with the strong rival.

## What is written

- `ObeliskV6/Analysis/Substrate/QueryBudget.lean` (items 5 and 7, and the memory bound of
  item 4):
  - `card_le_two_pow`: every yes/no observation model needs `|C| ≤ 2^depth`, so `n` queries for
    `n` bits.
  - `equality_card_le`, `equality_lower`: the compatibility-only model needs `2ⁿ − 1`.
  - `equality_upper`, `coord_upper`: both bounds are met.
  - `separation`: the four statements together.
  - `memory_lower`: a memory sufficient for every future compatibility observation has at least
    `2ⁿ` states.
  - Status: see "Build status" below.
- `core/ObeliskV6/Bridges/SetpointRatio.lean` (items 1–3): `op`, `op_sq` (square
  `(r² − (1 − h)²)/4`), `SameClass`, `setpoint_class`, native `(2, 7)` and `(2, 3)` witnesses, and
  meridian fold composition (`fold_compose`, `ratio_mul`). Landed on `main` (`28017f8`).
- Your certificate `obelisk_boundary_certificate.py` passes: 64 signatures, 4096 composition
  identities, 63 queries against 6.

## Plan for the rest (worked out, not written)

- **Item 4.** Descent: if `d` is not a square mod an odd prime `p`, then `v_p(u² − d v²)` is even
  for every rational `(u, v) ≠ 0`. With `d = 2` and multiplicativity of norms (Brahmagupta), a
  family element is a norm exactly when its signature is zero.
  - XOR: `v_p(ef) = v_p(e) + v_p(f)`.
  - Future equivalence: probe with `f = e`.
  - Memory: `QueryBudget.memory_lower`.
- **Item 6, the observation.** Joint-port existence against a native partner cell whose ratio is
  a prime `qᵢ`, where `qᵢ` is
  - a non-residue mod `pᵢ`,
  - a residue mod every other `pⱼ`,
  - `≡ 1 mod 8`.
  On the family it returns bit `i`:
  - `kᵢ` odd: `v_{pᵢ}` is odd, so the descent gives no norm;
  - `kᵢ` even: explicit representations of the other `pⱼ` as `u² − qᵢ v²`, multiplied together.

  The partner is fixed by the geometry, not by the answer. Nuisance norms from `ℚ(√2)`
  (such as 7) must be excluded from the family, because they can change the `qᵢ`-test.
- **Item 6, the no-go.** Rationals with bit 0 and with bit 1 are both dense in every interval of
  depths. A finite boolean combination of polynomial sign conditions is constant between the
  polynomials' roots. So no such predicate equals the bit.
- **Item 7, the expected outcome.**
  - `n` is optimal for every yes/no observation (`card_le_two_pow`).
  - The joint-port coordinate test meets it.
  - Classical valuation readout with the same access to the input also meets it.
  - Implemented classically, the joint-port test is a Hilbert-symbol computation, which reduces
    to the same valuations and Legendre symbols.

  So the separation `2ⁿ − 1` against `n` is between two observation models of the geometry, and
  against the rival it is a tie.

## Build status (11 December — completed on `main`)

- `ObeliskV6/Analysis/Substrate/QueryBudget.lean` (items 5, 7, and memory lower bound of item 4):
  landed and kernel-checked (`card_le_two_pow`, `equality_lower`, `equality_upper`, `coord_upper`,
  `separation`, `memory_lower`).
- `core/ObeliskV6/Bridges/SetpointRatio.lean` (items 1–3): landed and kernel-checked (`op_sq`,
  `setpoint_class`, `native_2_7_anticomm`, `cell3_class`, `native_2_3_impossible`, `fold_compose`,
  `ratio_mul`).
- `ObeliskV6/Analysis/Substrate/InertValuationSignature.lean` (items 4 and 6): compiled and
  kernel-checked (`inert_even_vp`, `two_inert_primes`, `sigBit_mul_xor`, `cylRatio_compose_xor`,
  `sigVec_familyVal`, `family_isNorm_iff`, `future_compat_iff_eq`, `family_memory_lower`,
  `partner_reads_coordinate_bit`, `native_41_73_partners`, `even_odd_dense_depths`,
  `SignFormula.constant_on_subinterval`, `no_semialgebraic_sigBit`).
