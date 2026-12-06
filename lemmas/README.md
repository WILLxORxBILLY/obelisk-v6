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
| 8 | Two spin boundaries of the (ℤ/4)⁴ bulk: 45 odd codes in 9 orbits; `\|C ∩ D\|` over all 2025 pairs; GTVW–Enriques share 8 words and two labels anticommute; the Ramond sign separates what the count ties | pair of boundaries; squared junction size 2 by citation | all counts at two blocks, the perfect pairing, the sign rule | annulus and junction readings (1607.08422 Cor. 5.18; 1306.4254 §V; 2612.06187 Thm. 3.2, 4.2, 5.3); four-block numbers are computed by `lemma8_replay.py`, not kernel-checked |

Review: an independent adversarial review of Lemmas 2–7 (Megatron, 6 Dec) found no wrong proof
and every checked quote accurate; its overclaims were fixed in the commit "Lemmas 3–7: fixes from
independent review".

Lemma 8 was added after that review and is not covered by it. Its four-block part
(`lemma8_replay.py`, `lemma8_four_block_orbits.tsv`, `lemma8_replay_output.txt`) is an exact
computation in Python, not a Lean proof: 935 orbits of 382,185 odd codes, seven of them
supersymmetric.
