# Lemmas

Lean 4 core (toolchain 4.34.0), no Mathlib, no `sorry`, no `native_decide`. Axioms at most
`propext`, `Classical.choice`, `Quot.sound`. Check any file with `lean lemmas/LemmaN.lean`.
All are CORE. CORE means metric-free: no distance, no angle, no Hamiltonian, no reading
(measurement). It does **not** mean "no geometry": Will's primitives are CORE and use `+`, `−`
and order only.

**Foundation.** Obelisk's primitives (apex `A`, the 45° cone `Γ`, the two fields meeting along
`Γ`, the two-setpoint rule; the cylinder `r ≤ 1` derived) live in `Obelisk/Primitives.lean`
(hash-locked) and `Obelisk/Geometry.lean`. The lemma files themselves still import nothing.
The **bridges** in `ObeliskV6/Bridge/` import both the primitives and the lemmas, and state
lemmas as theorems about the primitives:

| Bridge | What is proved | Kind |
|---|---|---|
| `Table.lean` | On one meridian with `n` ordered depth levels: upper triangle (with diagonal) = exterior cells, diagonal = cone `Γ`, lower triangle = interior, transpose = Geometry's swap, last column = the derived cylinder `r = 1`. Lemma 1's split on the meridian; the swap maps the split to itself (hidden part ↔ transposed hidden part, row totals ↔ column totals). | proved, every `n` |
| `Slope.lean` | For a cone of any slope `m > 0`: the swap (same units on both arms) exchanges the two setpoints ⇔ `m = 1`; fixes the surface ⇔ `m = 1`; exchanges strict exterior and strict interior ⇔ `m = 1`. A rescaled swap works for every `m` (v5 `partner_exchanges`). Uses `Obelisk/SlopeFamily.lean`, byte-identical from obelisk-v5. | proved |
| `Exchange.lean` | Under the map `ι(a,b)` = table entry `(a,b)`: Lemma 3's exchange is Geometry's swap; its fixed points are the `Γ` points. `Γ` is the diagonal; at `n = 2` that is Lemma 2's fermion subgroup `{0,(1,1)}`, not a Lagrangian; for every `n ≥ 2` the diagonal is not isotropic. The swap sends Lemma 9's `L_d` to `L_{n/d}`; it fixes `L_d` ⇔ `d = n/d`. | proved; `ι` is a chosen labelling (*reading*) |

Open: no positive link "Lagrangian subgroup = a way the fields meet at `Γ`". It needs a group law
on meridian points that comes from the primitives; the primitives give order only.

Vocabulary: every technical term is used in the sense of [`DEFINITIONS.md`](DEFINITIONS.md), which
quotes a primary source with location for each. Terms it marks UNSOURCED appear only in passages
marked *reading* (physical interpretation, not defined or proved). Words only Will can define
(two fields, field boundary, interior/exterior, fermions, asymptotic, swap) are listed with
candidate meanings in [`OPEN-ITEMS.md`](OPEN-ITEMS.md); none is chosen. Lean identifier names are
historical; the header text is authoritative.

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
