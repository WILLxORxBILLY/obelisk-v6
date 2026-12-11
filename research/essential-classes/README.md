# Essential classes: which subgroups see a class on `(ℤ/2)ⁿ`

An exact computation in Python (𝔽₂ linear algebra, no floating point). It is not a Lean proof;
the part of it about `c₁` at `n = 3` is proved in `core/ObeliskV6/Bridges/LadderThree.lean`.

## The question

`Bridges.LadderN` gives, for every `n`, the sign `ω` of `n` anticommuting generators on
`(ℤ/2)ⁿ` and its degree-5 class `c₁/2 = (ω ⌣ Sq¹ω)/2`. Is there, at `n = 3`, a degree-5 class
over `ℚ/ℤ` that vanishes on every proper subgroup, so that only the three generators together
see it?

## The method

A degree-`d` class over `ℚ/ℤ` on `(ℤ/2)ⁿ` is determined by its image under `Sq¹` in degree
`d + 1` of the mod-2 cohomology ring `𝔽₂[x₁ … xₙ]`, and restriction to the subgroup `ker ℓ` is
the quotient by the linear form `ℓ`. (These two facts are classical: the mod-2 cohomology of an
elementary abelian 2-group is the polynomial ring, and its integral cohomology in positive
degrees has exponent 2, so it is the image of `Sq¹`.) `essential.py` counts, for each `n` and
`d`, the classes (the dimension of `im Sq¹` in degree `d + 1`) and those killed by every
restriction to an index-2 subgroup.

```bash
python3 research/essential-classes/essential.py
```

## The result (`essential_output.txt`)

| `n` | first degree with a class seen only by the whole group | how many | degree 5 |
|---|---|---|---|
| 2 | 2 (`ω` itself) | 1 | 1 of 4: `LadderFive`'s `c₁/2` |
| 3 | 6 | 1 | 0 of 13 |
| 4 | 14 | 1 | 0 of 35 |

The first such degree is `2ⁿ − 2`: a class that vanishes on every proper subgroup has its `Sq¹`
image divisible by every nonzero linear form, hence by their product, of degree `2ⁿ − 1`; for
`n ≥ 2` that product is killed by `Sq¹` (the nonzero vectors of `𝔽₂ⁿ` sum to zero), so it is the
image of exactly one class one degree down. So in degree 5 the pair (`n = 2`) has exactly one
class seen only by itself, `c₁/2`, and three or four generators have none.

## The Klein subgroups at `n = 3` (`klein.py`)

`klein.py` restricts `c₁` to each of the seven subgroups `⟨u, w⟩ ≅ ℤ/2 × ℤ/2` of `(ℤ/2)³` and
writes, for each, either a mod-2 6-cycle on which `Σ δc₁ ≡ 2 mod 4` (the class is nonzero) or a
cochain `κ` with `δκ = Sq¹ω` mod 2, so that `(ω ∪ κ)/2` is a primitive (the class is zero). Each
certificate is checked exactly before it is written to `klein.json`; `LadderThree.lean` carries
the same data and the kernel checks it again.

```bash
python3 research/essential-classes/klein.py
```

The class is nonzero on exactly the four subgroups whose generators anticommute, `⟨1, 2⟩`,
`⟨1, 4⟩`, `⟨2, 4⟩`, `⟨3, 5⟩` (words as bit masks), and zero on the three through the central word
`γ₁γ₂γ₃ = 7`.
