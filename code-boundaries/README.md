# Code boundaries: two spin boundaries in one bulk

An exact computation in Python. It is not a Lean proof and it is not one of the lemmas.
It is a third, independent run of the classification first done on obelisk-v5.

Setting: Sammani and Sebbar, *An Enriques Orbifold of the GTVW K3 Model from odd ℤ₄ codes*,
arXiv:2612.06187v1 (3 Dec 2026). The bulk is `M_d = (ℤ/4)^(2d)` with `q(a,b) = a·b mod 4` and
`β(x,y) = q(x+y) − q(x) − q(y)`. A **code** is a subgroup `C = C^⊥` for `β`. It is **odd** when
`q ≠ 0` on it (a spin boundary) and **even** when `q = 0` (a bosonic boundary, Lemma 2).

## How to run

```bash
python3 code-boundaries/replay.py 2
```

```bash
python3 code-boundaries/replay.py 4
```

Two blocks take less than a second. Four blocks take about four minutes on four cores and about
2 GB of memory. The script needs numpy. It uses exact integer arithmetic and no sampling.
`replay_output.txt` is the saved output. `four_block_orbits.tsv` is the four-block catalogue.

## Method

The search is complete by construction (reduction modulo two). `U = C mod 2` is a totally
singular subspace of `F₂^(2d)`. `{v : 2v ∈ C} = U^⊥`. `C` is fixed by lifts of a basis of `U`.
The script checks the count at each rank against `n_r · 2^(r(r+1)/2)` (all codes) and
`n_r · 2^(r(r−1)/2)` (even codes), where `n_r` is the number of totally singular `r`-spaces.
This is eq. (A.1) of the paper.

## Two blocks (`d = 2`)

| Target in the paper | Result |
|---|---|
| Table 5 | 67 self-dual codes: 45 odd, 22 even |
| eq. (A.1) | 9 odd codes of rank 1, 36 of rank 2 |
| Theorem 3.2, Table 3 | nine orbits under `G₂` (order 32); the nine published representatives are in nine different orbits, with the published sizes |
| Theorems 4.1, 4.2 | two supersymmetric orbits: GTVW (`M₂\|T`, 1 code) and Enriques (`F₁\|M₁`, 8 codes) |
| §5.1 | `GTVW ∩ Enriques = ⟨1313, 0022⟩`, 8 words, `q = 0` on four and `q = 2` on four |

Pairs of codes in the fixed module:

- `|C ∩ D| = 1, 2, 4, 8, 16` occurs 432, 720, 612, 216, 45 times over the 2025 ordered pairs.
- Each Enriques code meets GTVW in 8 words. It meets the 8 Enriques codes in 4 (six times),
  8 (once), 16 (itself).
- `x = 0011` (Enriques, not GTVW) and `z = 0202` (GTVW, not Enriques) have `β(x,z) = 2`, the
  phase `−1`. Each quotient `C/I` has two labels and the two labels anticommute.
- Ramond sector: the common Ramond labels number `|C ∩ D|` again, all with one relative parity.
  The parity is odd exactly when `rank C + rank D + log₂|C ∩ D|` is odd. 432 ordered pairs are
  odd.
- From an Enriques code, GTVW and one other Enriques code both give the count 8. The sign is `+`
  for GTVW and `−` for the other Enriques code. The count ties; the sign separates.

## Four blocks (`d = 4`)

The paper's last section leaves open the classification of supersymmetric four-block codes up
to `G₄`.

| Residue rank | Odd codes | Orbits under `G₄` | Orbits with a perfect matching on both sides |
|---:|---:|---:|---:|
| 1 | 135 | 8 | 0 |
| 2 | 9,450 | 91 | 1 |
| 3 | 113,400 | 378 | 3 |
| 4 | 259,200 | 458 | 3 |
| **Total** | **382,185** | **935** | **7** |

- There are 418,951 self-dual codes: 36,766 even and 382,185 odd.
- The seven supersymmetric orbits hold 729 codes. Their sizes are 3 (rank 2); 48, 96, 6 (rank 3);
  192, 192, 192 (rank 4). Five have equal left and right matchings. Two have different ones.
- No orbit has a perfect matching on one side only.
- The `B₄` code of Proposition 6.5 is in a size-192 orbit, with left supports 12, 34 and right
  supports 14, 23.
- Pairs: `|C ∩ D|` takes every value 1, 2, 4, …, 256 over the 382,185² ordered pairs. The Ramond
  count equals `|C ∩ D|` and the sign rule holds on every pair. 40,790,547,000 ordered pairs are
  odd.
- Probes: for a probe orbit, take the histogram of `|C ∩ D|` over its placements against a
  fixed code. 276 of the 935 orbits give seven different histograms for the seven supersymmetric
  orbits. The `B₄` orbit does not: it ties the two size-192 orbits with equal matchings.

Orbit numbers in `four_block_orbits.tsv` come from this script's search order. They differ from
the obelisk-v5 run. The orbit sizes, ranks and supports agree.

## FORMAL CANDIDATE BRIDGE

This is a definition with its assumptions. It is not a result.

To a pair of codes `C, D` in the **same marked module** assign `I = C ∩ D`, the pairing
`β : C/I × D/I → ℤ/4`, and the Ramond sign. Reading: the space on an annulus between the two
boundaries has dimension `|I|`. Four junctions between alternating boundaries carry `ℂ[C/I]`,
of dimension `4^d/|I|`, so one junction has squared size `4^d/|I|`. For GTVW–Enriques this is 2,
the same number as `d(N)² = 2` in Lemma 3.

Assumptions:

1. Both codes use the same coordinates, `q` and `β`. Two orbits with no relative placement give
   a distribution of values, not one value.
2. Annulus: two boundary circles, no insertions, vacuum total charge, aligned spin structures,
   no parity projection. The sign uses the paper's Ramond parity (eq. (2.8)). An Arf phase on
   one boundary reverses it.
3. Junctions: the count `4^d/|I|` is Kapustin's count for bosonic boundaries. For odd codes it
   assumes no extra local or Majorana degeneracy at a junction.
4. Nothing here builds the defect category, its associators, or a physical readout.

## Cited, not computed

Each number below was checked against the paper text on 6 Dec 2026.

- Annulus dimension for bosonic boundaries, `hom(1, A_C ⊗ A_D)`: Ai, Kong and Zheng,
  arXiv:1607.08422v3, Theorem 4.10 and Corollary 5.18. For a pointed bulk this is `|C ∩ D|`.
- Spin boundary states: Kawabata, Nishioka, Okuda and Yahagi, arXiv:2502.08084,
  eq. (2.49)–(2.51). For these codes: Sammani and Sebbar, eq. (2.6)–(2.8) and (3.3)–(3.4). The
  reading of the Ramond count as an overlap of those states is part of the bridge. It is not a
  theorem of either paper.
- Junctions: Kapustin, arXiv:1306.4254, §II and §V. Walls between `L` and `L'` are labelled by
  `D/(L + L')`. `2k` alternating segments give degeneracy `(|H₁|/|H₁ ∩ H₂|)^(k−1)`.
- That `M₂|T` and `F₁|M₁` are the GTVW model and its Enriques orbifold: Sammani and Sebbar,
  Proposition 4.3 and Theorem 5.3.
