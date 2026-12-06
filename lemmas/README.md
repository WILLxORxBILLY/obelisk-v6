# Lemmas

Lean 4 core (toolchain 4.34.0), no Mathlib, no `sorry`, no `native_decide`. Axioms at most
`propext`, `Classical.choice`, `Quot.sound`. Check any file with `lean lemmas/LemmaN.lean`.
All are counting only (CORE): no metric, no measurement.

| Lemma | What it says | Kind | Proved | Cited, not proved |
|---|---|---|---|---|
| 0 | A boundary associator on ℤ/3 that no relabelling removes (loop sum `−ac/3`) | invertible, one rung below | the cocycle, the invariant, non-triviality | the setting (Kapustin–Saulina §5.3) |
| 1 | Row and column totals cannot see the pairing; 2×2 permanents split by sign | invertible | all of it, every `n` | — |
| 2 | Ways a ℤ/n bulk can end: 2, 2, 3 for n = 2, 3, 4; one for the ℤ/9 bulk | invertible | the counts | that twisted ℤ/3 has the ℤ/9 bulk (memory) |
| 3 | Ising: `N` has no inverse, `d(N)² = 2`; the only ℤ/2 grading isolates `N` | non-invertible, 2+1D bulk | fusion ring, no inverse, grading; "`N` is the bulk exchange" only given a counting hypothesis | ENO Cor. 1.2, Thm. 1.3 |
| 4 | A 4-cocycle on ℤ/2 × ℤ/2 that no rational relabelling removes | 3+1D data, invertible | non-triviality over ℚ/ℤ | that `π` is a datum of fusion 2-categories (2411.05907 Thm. A, Ex. 1.6) |
| 5 | Four braided structures on ℤ/2 (q = ±1, ±i); the twisted pair carries a non-removable associator; a swap exchanges the pairs | invertible; computation is 2+1D data | counts, twist over ℚ/ℤ, pair-level swap | the 3+1D string-end reading and the wall φ (2208.07865 §3.2–3.4) |
| 6 | Duality symmetry data for ℤ/2 in 3+1D: 32 → 16 → 4 | 3+1D; non-invertible by citation | the three counts | the identification and criteria (2408.13302 Lemmas 4.2.4–4.2.5, Ex. 4.2.6) |
| 7 | A constant element of a group ring of size > 1 is not a unit; `C·C = n·C` | supports 3+1D non-invertibility | the algebra, for any law `op` | `N × N̄ = c·Σ η(σ)` (2209.11062 eq. 5.13–5.14) |
| 8 | Lemma 0 for every n: the ℤ/n boundary associator is a cocycle, its loop sum is −ac/n, and no rational relabelling removes it | invertible, one rung below | all of it, every n (Alpha Trion) | that it generates H³(ℤ/n, U(1)) |
| 9 | Ways the ℤ/n bulk can end: one isotropic subgroup L_d per divisor, every n; exactly d(n) Lagrangians for n ≤ 7; the ℤ/p² bulk has exactly one (p = 3, 5, 7) | invertible | L_d isotropic, closed, distinct for every n; counts kernel-checked | every Lagrangian is an L_d (ENO 0909.3140 Prop. 10.3) |
| 10 | Lemma 0's ℤ/3 lines cannot braid, over ℚ/ℤ (5-equation integer certificate); twisted ℤ/2 can; ansatz parameter counts 2, 4, 3, 8, 5 for n = 1..5 (1 distinct structure at n = 1) | invertible, boundary-bound | no braiding for ℤ/3; counts | odd n in general (standard); the planar-braiding reading |
| 11 | N × N̄ on a closed orientable M₃ has gcd/power-of-N many terms: 1 on S³ and L(3,1), 2 on ℝP³ and S¹×S², 8 on T³ (N = 2) | supports 3+1D non-invertibility | Hom counts = gcd for m, N ≤ 12; term counts; rule on 8 spaces | H₂(M₃, ℤ_N) ≅ Hom(H₁, ℤ_N); KOZ 5.13–5.14 |

Review: every lemma has had an independent adversarial review (Megatron, 6 Dec: Lemmas 2–7, then
0–1, then 8–11). None found a wrong proof; every checked quote was accurate; each overclaim it found
was fixed before or in the commit that added the lemma. Review notes are kept in the obelisk-v5
workspace under `.arkenos/research/v6-review/`.
