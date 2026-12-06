# Lemmas

This directory is now the index of the lemmas by number. Every lemma is in the Lean root
`ObeliskV6/` (table "Where each lemma is" below). The root builds with `lake build`; the result
list with statements and axioms is `Guardrails/`. Lean core only, no Mathlib import in a layer,
no `sorry`, no `native_decide`. Axioms at most `propext`, `Classical.choice`, `Quot.sound`.
All are counting only (CORE): no metric, no measurement.

**Foundation.** Obelisk's primitives (apex `A`, the 45° cone `Γ`, the two fields meeting along
`Γ`, the two-setpoint rule; the cylinder `r ≤ 1` derived) are unchanged and live in
`Obelisk/Primitives.lean` and `Obelisk/Geometry.lean` (see the top-level README). **No lemma
below imports them yet.** Each lemma is standard mathematics whose link to the two fields and
their boundary is stated only as a *reading*. Making each one a theorem about the primitives
is the open work.

Vocabulary: every technical term is used in the sense of [`DEFINITIONS.md`](DEFINITIONS.md), which
quotes a primary source with location for each. Terms it marks UNSOURCED appear only in passages
marked *reading* (physical interpretation, not defined or proved). Words only Will can define
(two fields, field boundary, interior/exterior, fermions, asymptotic, swap) are listed with
candidate meanings in [`OPEN-ITEMS.md`](OPEN-ITEMS.md); none is chosen. Lean identifier names are
historical; the header text is authoritative.

**Where each lemma is.** No lemma is a file here any more. They are part of the
Lean root, built by `lake build` and locked by `Guardrails/`:
- Lemma 8: `ObeliskV6/Sums.lean` (its sums), `ObeliskV6/Cocycles/Loop.lean` (§1) and
  `ObeliskV6/Cocycles/Cyclic.lean` (§2–§5). Proofs are unchanged.
- Lemma 0: `ObeliskV6/Cocycles/Z3.lean`. Each of its statements is now the `n = 3` case of Lemma 8;
  the module header maps each old name to the new one and keeps the Kapustin–Saulina quotation.
- Lemma 9: `ObeliskV6/Forms/Hyperbolic.lean` (the subgroups `L_d`, every `n`; the checks for
  `n ≤ 7`) and `ObeliskV6/Forms/PrimeSquare.lean` (ℤ/p², ℤ/4). Proofs are unchanged.
- Lemma 2: `ObeliskV6/Forms/Hyperbolic.lean` (the counts 2, 2, 3, now on Lemma 9's enumeration;
  `subs_enumeration_agrees` checks Lemma 2's own enumeration against it),
  `ObeliskV6/Forms/Bilinear.lean` (the three-form table; `extra_is_fermion` is now
  `extra_not_isotropic`) and `ObeliskV6/Forms/PrimeSquare.lean` (`count_Z9`, now the `p = 3` case).
- Lemma 6: `ObeliskV6/Forms/Mu4.lean`. Five names changed to say what is counted
  (`count_invertible` → `count_nondegenerate`, `count_order_two` → `count_symmetric`; the module
  header has the table).
- Lemma 3: `ObeliskV6/Fusion/Ising.lean` (parts 1–3 and the grading; proofs unchanged),
  `ObeliskV6/Forms/Orthogonal.lean` (part 4, now stated on the Lagrangian subgroups of
  `Forms/Hyperbolic.lean`) and `ObeliskV6/Bridges/IsingExchange.lean` (part 5). Part 5 changed:
  `N_sits_at_exchange` took three hypotheses, two of them values of an unspecified function
  `simples`. ENO Prop. 10.8 gives that function as a kernel size, which Lean computes. One
  hypothesis is left, `ObeliskV6.Cited.ENO.GradeOneClass`, with its quotations in
  `ObeliskV6/Cited/ENO.lean`.
- Lemma 1: `ObeliskV6/Tables.lean`. Proofs are unchanged. It keeps its own sum `S` over `Int`;
  `S_eq_Sums` states that it equals `ObeliskV6.Sums.S`.
- Lemma 4: `ObeliskV6/Cocycles/Z2xZ2.lean`. Proofs are unchanged.
- Lemma 5: `ObeliskV6/Cocycles/BraidedZ2.lean`. Parts 1, 2 and 4 are unchanged. Part 3 had its own
  coboundary and loop sum on ℤ/2; they are gone, and `omega_not_coboundary` and
  `omega_not_coboundary_Q` are now the case `n = 2` of Lemma 8.
- Lemma 10: `ObeliskV6/Cocycles/Hexagon.lean`. Its own copy of `h` is gone; it uses
  `Cocycles.Cyclic.h` at `n = 3`.
- Lemma 7: `ObeliskV6/Fusion/Convolution.lean`. Proofs are unchanged.
- Lemma 11: `ObeliskV6/Fusion/TermCount.lean`. Proofs are unchanged.
- The ENO statements that Lemmas 3 and 9 cite were read from the paper (arXiv:0909.3140v2) on
  6 Dec and are quoted in `ObeliskV6/Cited/ENO.lean`. Prop. 10.3 is there as a Lean statement,
  kernel-checked for `n ≤ 7`, cited for general `n`.
- `subs`, `choose` and `allPairs`, which Lemmas 2 and 9 each copied, are once in
  `ObeliskV6/Forms/Enum.lean`.

All stay Lean core only; `scripts/layers.py` checks that.

| Lemma | What it says | Kind | Proved | Cited, not proved |
|---|---|---|---|---|
| 0 | A 3-cocycle on ℤ/3 that is not a coboundary over ℚ/ℤ (loop sum `−ac/3`); KS's boundary associator (*reading*) | invertible | the cocycle, the invariant, non-triviality | the example (Kapustin–Saulina §5.3) |
| 1 | Hidden (zero-margin) tables have a basis of (n−1)² squares; Q ≥ 0 on hidden tables and ≤ 0 on total-zero totals tables | — | all of it, every `n` | — |
| 2 | Lagrangian subgroups of hyperbolic ℤ/n ⊕ ℤ/n: 2, 2, 3 for n = 2, 3, 4; one for (ℤ/9, kx²/9) | invertible | the counts | KS §5.3 (the ℤ/9 metric group and its ℤ/3 subgroup) |
| 3 | Ising fusion ring (EGNO Def. 3.1.7): no basis element y has N ⊗ y = 1; no ℕ-valued character; the only ℤ/2 grading isolates N; conditional case split (`N_sits_at_exchange`) | non-invertible | fusion-ring axioms, no inverse, grading, case split | ENO Cor. 1.2, Thm. 1.3 (as hypotheses) |
| 4 | A 4-cocycle on ℤ/2 × ℤ/2 that is not a coboundary over ℚ/ℤ | invertible | non-triviality over ℚ/ℤ | that such classes are data of fusion 2-categories (2411.05907 Thm. A, Ex. 1.6) |
| 5 | Four braided structures on Vec_ℤ₂ in the ansatz (q = ±1, ±i); the twisted associator is not a coboundary; a swap exchanges the pairs | invertible; 2+1D data | counts, twist over ℚ/ℤ, pair-level swap | completeness up to braided equivalence (DGNO Prop. 2.41); string-end reading and wall φ (2208.07865 §3.2–3.4) |
| 6 | Quadratic forms on ℤ/2 ⊕ ℤ/2 (μ₄): 32 → 16 (Bil₁₂ nondegenerate) → 4 (symmetric); BDSY's data (*reading*) | invertible bimodules | the three counts | identification and criteria (2408.13302 Lemmas 4.2.4–4.2.5, Ex. 4.2.6); non-invertible duality defect (KOZ 5.14) |
| 7 | A constant element under convolution (any law `op`, n > 1) is not a unit; `C·C = n·C` | supports non-invertibility | the algebra, for any `op` | `N × N̄ = c·Σ η(σ)` (2209.11062 eq. 5.13–5.14) |
| 8 | The 3-cocycle h on ℤ/n: pentagon, loop sum −ac/n, not a coboundary over ℚ/ℤ, every n | invertible | all of it, every n (Alpha Trion) | that it generates H³(ℤ/n, U(1)) |
| 9 | Isotropic subgroups L_d of hyperbolic ℤ/n ⊕ ℤ/n, one per divisor, every n; exactly d(n) Lagrangians for n ≤ 7; (ℤ/p², kx²/p²) has exactly one Lagrangian (p = 3, 5, 7) | invertible | L_d isotropic, closed, distinct for every n; counts kernel-checked | every Lagrangian is an L_d (ENO 0909.3140 Prop. 10.3) |
| 10 | Lemma 0's 3-cocycle on ℤ/3 admits no braiding over ℚ/ℤ (5-equation certificate); twisted ℤ/2 does; ansatz parameter counts 2, 4, 3, 8, 5 for n = 1..5 | invertible | no braiding for ℤ/3; counts | hexagon axioms (DGNO §1.1, Joyal–Street); odd n in general |
| 11 | Term count of the KOZ fusion rule N × N̄ on closed orientable M₃: 1, 1, 2, 2, 8 for H₁ of S³, L(3,1), ℝP³, S¹×S², T³ (N = 2) | supports non-invertibility | Hom counts = gcd for m, N ≤ 12; term counts; rule on 8 cases | Hatcher Thm. 3.30, 3.2 and examples; KOZ 5.13–5.14 |

Review: every lemma has had an independent adversarial review (Megatron, 6 Dec: Lemmas 2–7, then
0–1, then 8–11), and all headers a semantics audit (Megatron and Skyfire, 6 Dec). None found a wrong
proof; each overclaim was fixed; two wrong citations found in the audit (DGNO for "fermion" and for
the hexagon form) were replaced. Review notes are kept in the obelisk-v5 workspace under
`.arkenos/research/v6-review/` and `.arkenos/research/semantics/`.
