# Code boundaries: two spin boundaries in one bulk

An exact computation in Python. It is not a Lean proof and it is not one of the lemmas.
It is a third, independent run of the classification first done on obelisk-v5.

Setting: Sammani and Sebbar, *An Enriques Orbifold of the GTVW K3 Model from odd ℤ₄ codes*,
arXiv:2612.06187v1 (3 Dec 2026). The bulk is `M_d = (ℤ/4)^(2d)` with `q(a,b) = a·b mod 4` and
`β(x,y) = q(x+y) − q(x) − q(y)`. A **code** is a subgroup `C = C^⊥` for `β`. It is **odd** when
`q ≠ 0` on it (a spin boundary) and **even** when `q = 0` (a bosonic boundary, Lemma 2).

## How to run

```bash
python3 research/code-boundaries/replay.py 2
```

```bash
python3 research/code-boundaries/replay.py 4
```

```bash
python3 research/code-boundaries/n4_test.py
```

```bash
python3 research/code-boundaries/witten_index.py
```

```bash
python3 research/code-boundaries/n4_closure.py
```

Two blocks take less than a second. Four blocks take about four minutes on four cores and about
2 GB of memory. `replay.py`, `n4_test.py`, `witten_index.py`, and `witten_index_exact.py` use
exact integer arithmetic and no sampling (`n4_closure.py` uses double-precision floating-point
arithmetic with `TOL = 1e-9` for vertex-operator OPE closure; see its section below).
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

## Small N=4 on the seven supersymmetric orbits

`n4_test.py`, output in `n4_test_output.txt`. This answers the second half of the paper's
open question for the N=2 structures that Theorem 4.2 builds.

**What the test uses (all from arXiv:2612.06187v1):**

- A weight-one chiral current needs the word `(2e_j; 2e_j)` in the code (proof of Prop. 6.5).
  Such a word gives su(2)₁ on each of the three coordinates of block `j` (Prop. 4.3,
  "Currents"). Without it, block `j` has only u(1)³.
- Theorem 4.2's N=2 current on one side is `J = Σ_pairs i√2 ∂φ_k`, with one coordinate `k`
  chosen in each matched pair (§4.5 and the proof of Theorem 4.2).

**The test.** `J/2` is the Cartan of an su(2)_{d/2} R-symmetry, the diagonal of one su(2)₁ per
pair, for some choice of `k` exactly when every matched pair holds a block with `(2e_j; 2e_j)`.

**Gate (passed before the four-block run):** at two blocks the test accepts GTVW and rejects
Enriques, as the paper states (Prop. 4.3; §5 item (i)). It also confirms Prop. 6.5: the `B₄` code
has an abelian weight-one algebra.

**Result: 2 of the 7 orbits extend to small N=(4,4).**

| Orbit | Rank | Size | Blocks with su(2)₁³ | Left matching | Right matching | Small N=(4,4) | Product? |
|---:|---:|---:|---|---|---|---|---|
| 92 | 2 | 3 | 1, 2, 3, 4 | 12, 34 | 12, 34 | **yes** | GTVW ⊗ GTVW |
| 402 | 3 | 48 | 3, 4 | 12, 34 | 12, 34 | no | GTVW ⊗ Enriques |
| 468 | 3 | 96 | none | 12, 34 | 12, 34 | no | not a product |
| 475 | 3 | 6 | 1, 2, 3, 4 | 12, 34 | 13, 24 | **yes** | not a product |
| 824 | 4 | 192 | none | 12, 34 | 12, 34 | no | Enriques ⊗ Enriques |
| 864 | 4 | 192 | none | 12, 34 | 12, 34 | no | not a product |
| 931 | 4 | 192 | none | 12, 34 | 13, 24 | no | not a product (holds `B₄`) |

The products behave factor by factor, which is a second check. **Orbit 475 is the new case:**
not a product, different left and right matchings, and small N=(4,4) on both sides.

**Limits of this result:**

- It covers only the N=2 structures of Theorem 4.2. Another supercurrent could give another N=2
  structure. The test says nothing about those.
- "No" is solid within that family: the only weight-one currents of J-charge 2 are the su(2)₁
  raising operators on the chosen coordinates, so a pair with no `(2e_j; 2e_j)` blocks the
  R-symmetry.
- "Yes" is now computed, not argued: see the next section (`n4_closure.py`).
- Not done: which geometry orbit 475 is. Its Ramond–Ramond index would be the first check
  (GTVW ⊗ GTVW gives 24 × 24 = 576).

## Explicit small N=4 closure (`n4_closure.py`)

Output in `n4_closure_output.txt`. This builds the supercurrents from lattice vertex operators
and computes their OPEs. It replaces the argued step of the previous section.

**What it uses (arXiv:2612.06187v1, §4):** the cocycle (4.3), the supercurrent (4.4) with the
pentagon form `Q`, and the holomorphic momenta `n = 2x`, `x ∈ W_a`, from words `(a; a)` (left) and
`(a; −a)` (right). The script checks that (4.3) has the commutator that eq. (2.12) needs, on every
momentum it uses.

**Method.** A double-precision floating-point OPE engine for lattice vertex operators (`TOL = 1e-9`),
computed through pole order 3. For each matched
pair and each coordinate `k` that carries su(2)₁ (`J³ = a_k/√2`, `J^± = V_{±2e_k}`):
`G⁺`, `G⁻` are the terms of (4.4) with `n_k = ±1`; `Ĝ⁻ = J⁻₀ G⁺`; `Ĝ⁺ = J⁺₀ G⁻`. All 16 OPEs among
these four fields must close: pole 3 a constant, pole 2 in span{J³, J⁺, J⁻}, pole 1 equal to
½∂(pole 2) + (pole 3 / 2)·T, with no other weight-two field. That is small N=4 at c = 6, su(2)₁.
Fields of different pairs have `p·q = 0` (no singular OPE) and anticommute, so the diagonal of
the two pairs is small N=4 at c = 12, su(2)₂.

**Gate (passed before the four-block run):**

- (4.4) gives N=1 at c = 6 for GTVW and Enriques, left and right.
- GTVW closes into small N=4 for all 6 choices of `k`, left and right. Enriques has no su(2)₁.
- Negative controls: one flipped sign in (4.4) breaks N=1; one flipped sign in `Ĝ⁻` breaks the
  N=4 closure. So the checks can fail.

**Result.** Orbits 92 and 475 close into small N=(4,4) at c = 12 on every matched pair, for
every choice of `k`. The other five do not have su(2)₁ on every pair. This agrees with the table
above. **Orbit 475 has small N=(4,4). This is now computed.**

## Witten index of the seven supersymmetric orbits

`witten_index.py`, output in `witten_index_output.txt`. It computes the Ramond–Ramond partition
function `Z₁₁ = |η|^{−6d} Σ_{c∈C} (−1)^{f(c)} Π_i Θ_{(c+ν)_i}` (eq. (2.9), (2.10), (3.3)) as an
exact integer series in `q` and `q̄`, and tests whether it is constant. The paper lists `Z₁₁` as
the Witten index only when it is constant (Table 4).

**Gate (passed before the four-block run):** GTVW gives 24 and Enriques gives 12, constant, as
in Table 4.

| Orbit | Size | Small N=(4,4) | Product? | `Z₁₁` |
|---:|---:|---|---|---:|
| 92 | 3 | yes | GTVW ⊗ GTVW | 576 |
| 402 | 48 | no | GTVW ⊗ Enriques | 288 |
| 468 | 96 | no | not a product | 288 |
| **475** | 6 | **yes** | not a product | **288** |
| 824 | 192 | no | Enriques ⊗ Enriques | 144 |
| 864 | 192 | no | not a product | 144 |
| 931 | 192 | no | not a product | 144 |

The three products give 24 × 24, 24 × 12 and 12 × 12, which is a second check.

**Limits:**

- In `witten_index.py`, "constant" was checked by power-series expansion up to weight 3 on each
  side. `witten_index_exact.py` (output in `witten_index_exact_output.txt`) closes **all weights**
  algebraically for `d = 2` (GTVW `24`, Enriques `12`) and all seven `d = 4` supersymmetric orbits
  (`576, 288, 288, 288, 144, 144, 144`) via the 1D Jacobi half-period theta decomposition and
  `2 η(τ)⁶ = ϑ₃(2τ) ϑ₂(2τ) (ϑ₃(2τ)⁴ − ϑ₂(2τ)⁴)`. For non-product **Orbit 475**, all odd-coset
  terms cancel and the 256-codeword Ramond–Ramond numerator factors over `ℤ[A, B, Ā, B̄]` as
  `8 ((T₀₀ + T₂₂) T₀₂ − 2 T₁₁ T₁₃)² = 288 η(τ)¹² η̄(τ̄)¹²` (kernel-checked in Lean 4 core in
  `core/ObeliskV6/Forms/SpinOrbit475.lean`).
- The sign of `Z₁₁` uses the paper's Ramond parity (eq. (2.8)). An Arf phase on one boundary
  reverses it.
- Orbit 475 has small N=(4,4) at c = 12 and index 288. For a sigma model on a compact
  hyperkähler 4-fold the index is the Euler number. 288 is not the Euler number of any of the
  four known deformation types (576, 324, 108, 1920; quoted from memory, not checked here).
  The explicit closure check (previous section) confirms the small N=(4,4). So orbit 475 is not
  a sigma model on a smooth compact hyperkähler 4-fold of a known type. It is an orbifold or a
  non-geometric point. Note 288 = 576 / 2: a Z₂ orbifold of a K3 × K3 type theory is one
  candidate. This is not checked here.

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
