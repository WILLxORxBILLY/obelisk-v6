# Dynamics: exact divisibility certificates

`divider.py` builds, in `Fraction` only, the read process `G(k) = R P^k J` of the arena heat law, with the
rational step `P = I + hL` (a stochastic table, checked) in place of `e^{tL}`, for two readings: the pooled
reading (`fine_pooled`) and the fold (forget which field a site is in). For each pair of times it computes the
only candidate divider `G(t) G(s)^{-1}`; one negative entry certifies that the read process is indivisible in
Barandes's sense. It also records the escape rates of the fold's partners.

Result (`certs/divider.json`; `check.py` recomputes it and runs in the full gate):

| Host | pooled n = 4 | fold n = 4 | pooled n = 8 |
|---|---|---|---|
| FlatMeridian | divisible | divisible | divisible |
| Cone3D | indivisible (≈ −0.0078) | indivisible (≈ −1.52) | indivisible (≈ −0.0019) |
| Cone3DExactArea | indivisible | indivisible | |
| MatchedCylinder | indivisible | indivisible | |
| OrderedTableHalfDiagonal | divisible | divisible | |
| WeightedTable | indivisible | divisible | |

Fold fibre `(0, 1)` on `Cone3D(n)`: partner escape rates `4` and `3` for `n = 3..8` (`3` and `5/3` at `n = 2`);
on `FlatMeridian` every fibre's partners escape at equal rates. The Lean side is
`Obelisk.Readings.Dynamics.{Divisible, PooledReading}` and `ObeliskV6.Bridges.DefectShadow`.

`fusion_shadow.py` (also in the gate): the shadow `χ_k(a)²/‖χ_k‖²` of the character transform of a fusion
ring, exact over `ℚ(√d)`. Fibonacci, Ising, `Rep(S₃)` and `Rep(D₄)` all cast indivisible shadows; Ising,
`Rep(S₃)` and `Rep(D₄)` have singular shadows, and Fibonacci's only divider back to the identity is
`[[1 − φ, φ], [φ, 1 − φ]]`. The rational cases are proved in Lean, `ObeliskV6.Bridges.FusionShadow`.

`flow_shadow.py` (also in the gate, `certs/flow_shadow.json`): the flow `p I + q A` of a change of directions,
on rational points of `p² − s q² = 1`, and its shadow. On the line `A_c = [[0, 1], [c, 0]]` the shadow is
divisible on every pair of flow points for `c ≥ 0` (exterior, boundary) and indivisible for `c < 0`
(interior); the zero element is the null control. Conjugated into another basis the interior stays
indivisible while the boundary can fail to divide on a pair. Lean: `ObeliskV6.Bridges.FlowShadow`.

`reading_shadow.py` (in the gate, `certs/reading_shadow.json`): the same flows read in 93 rational bases.
The shadow divides on every tested pair exactly when the reading's two directions are separated by the
ports (or one is a port), `F(e₀) F(e₁) ≤ 0`; otherwise it fails just past `q² = 1/(2 F(e₀) F(e₁))`, where
the shadow collapses. Lean: `ObeliskV6.Bridges.ReadingShadow`.

`memory.py` also checks the three-state model of the turn (`certs/memory.json`, `three_state_turn`): the
triangle `(−1, −1), (1, −1/3), (−1/3, 1)` carries `(x, z) ↦ (−r z, r x)` for `r = 0, 1/4, 1/3, 1/2` with trace
`1` and trace of the square `1 − 2 r²`. Lean: `Obelisk.Readings.Dynamics.MemoryCost` (three states need
`3 r² ≤ 1`, proved from the trace alone, and three suffice exactly then: `wide_turn` checks the triangle `(0, 1), (∓1/(2r), −1/2)` at `r = 1/2, 11/20, 4/7, 15/26` and its failure at `3/5`; four always).

`consolidation.py` (in the gate, `certs/consolidation.json`): the coarsest consolidation finer than the rail
counts that the steps descend to, by partition refinement. Two distinctions: `9` states under the full twist,
`13` under the braiding. `n = 2..7` distinctions under the full twist of any pair: `9, 56, 233, 972, 3981,
16144` against `(n + 1)²` rail counts (the identity step, the null control, needs only the rail counts). The
triangle's gauge walk keeps the holonomy and its orbits are the two holonomy classes. Lean:
`Obelisk.Readings.Dynamics.Consolidation`.

`parity.py` (certificate `certs/parity.json`): the parity process of `n = 2..6` agents, each multiplying
its own sign by its own input from a shared port with law `(1 + λ ∏ s)/2ⁿ`. The step is stochastic, the
parity is lumpable with chain `(1 ± λ)/2`, the next laws fall into two classes for `λ ≠ 0` (one at `λ = 0`,
the null control), and for every proper coalition the next value is uniform and independent of the next
parity, while for the whole it is not. Lean (`n = 3`): `Obelisk.Readings.Dynamics.ParityProcess`.

`port_loops.py` (certificate `certs/port_loops.json`): on `ℂ² ⊗ ℂ²` with the pairwise anticommuting
readings `Z⊗I, X⊗I, Y⊗Z, Y⊗X`, the selected loop through three of them returns to its start with chance
`1/8` and applies `e^{−iπZ/4}` (or `e^{−iπX/4}`) to the internal qubit; the two return maps satisfy the
braid relation and have commutator `iY`; discarding the record is the full dephasing; the
constant-projector loop is the identity (null control). Exact over `ℚ(i)`, the `√2` factors tracked apart.
