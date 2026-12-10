# engine/sandwich: exact certificates on the sandwich side

`code_boundaries.py` (checked by `check.py`, run in the full gate): the gapped boundaries of the
bulk `(ℤ/4)^4` with `q(a, b) = a·b mod 4` as self-dual codes (setting of Sammani–Sebbar,
arXiv:2612.06187v1, also replayed in `research/code-boundaries/`). Exhaustive, in integers:

- 67 self-dual codes: 45 odd (spin boundaries), 22 even;
- annulus counts `|C ∩ D|` over the 2025 ordered pairs of odd codes: values 1, 2, 4, 8, 16 occur
  432, 720, 612, 216, 45 times;
- residual fusion `A(C) = K^⊥/K`, `K` the bosonic part of `C`: for every odd code it is
  `ℤ/2 × ℤ/2` with `q = 0, 0, 0, 1/2` (in units of 1, the stored values are in units of 1/4):
  the four anyons `1, e, m, f` of the ℤ/2 toric code, the same object for all 45.
- Ramond sector (shadow `ν = 2w` with `β(ν, c) = q(c)` on `C`, signs `(−1)^{q(c)/2}`): the
  signed Ramond overlap is `±|C ∩ D|` on every ordered pair, negative on 432, with sign
  `(−1)^(rank C + rank D + log₂|C ∩ D|)` on all 2025. The sign separates boundaries the count ties.
- null control: for the zero form no subgroup is self-dual.

`four_block.py` (also checked by `check.py`): the four-block counts with little memory. The
totally singular subspaces of `F₂⁸` number 1, 135, 1575, 2025, 270 by rank; for one residue of
each rank the self-dual lifts are counted directly (1, 2, 8, 64, 1024, of which 1, 1, 2, 8, 64
even), giving 382,185 odd and 36,766 even codes (418,951 in all), and the 935 orbits of
`research/code-boundaries/four_block_orbits.tsv` add up to the odd counts rank by rank.

`four_block_orbits.py` (about 30 minutes, not run in the gate; its stored output
`certs/four_block_orbits.json` is compared with the catalogue by `check.py`): Burnside's count over
the block-monomial group `G₄` (order 6144, 105 conjugacy classes), one representative per class
against every residue it fixes and every lift over it: 935 orbits of odd codes, 8, 91, 378, 458 by
residue rank, the same as the union-find run of `research/code-boundaries/`, by a different method.

```bash
python3 engine/sandwich/check.py
```
