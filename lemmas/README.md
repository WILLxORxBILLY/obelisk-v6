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
| 8 | Label model: the legal configurations under the rank condition are the open constrained chain (Fibonacci count); a write at one end first reaches the other end at order `2L − 1`, with entry `−(2L − 1)!!` | label model only; no claim about the fields | chain = legal configurations, counts, and "every even order is zero", for every `L`; orders below `2L − 1` zero, `−(2L − 1)!!`, the order `2L + 1` closed form, for `L ≤ 7`; values at orders `2L + 3`, `2L + 5` for `L ≤ 6` | items for every `L` beyond parity (hand proof, 5–6 Dec session); the chain is the open PXP chain on the Fibonacci cube (Hsu 1993; arXiv:1203.0385) |

Lemma 8 takes about 45 s to check; the others take seconds. Lemma 8 has had no independent review.

Review: an independent adversarial review of Lemmas 2–7 (Megatron, 6 Dec) found no wrong proof
and every checked quote accurate; its overclaims were fixed in the commit "Lemmas 3–7: fixes from
independent review".
