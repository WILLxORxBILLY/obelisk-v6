# Games: exact certificates

`two_port_ess.py` (fractions only) computes the evolutionarily stable sets of every two-port game
with integer payoffs in `-3..3` (2401 games) in closed form, checks the closed form against the
definition, and checks that the swap of the two fields (ports exchanged, `(a, b, c, d) -> (d, c, b, a)`,
share `s -> 1 - s`) carries each stable set onto the swapped game's. Null control: without the swap
the sets differ for 1820 of the 2401 games. At every exterior cell off the boundary on a grid of
`1/12`, the port-sharing game (probing the other port pays its arm, probing the same port pays half)
has stable set exactly `{1/2}`, because the radial and vertical arms both equal the departure.

`check.py` recomputes `certs/two_port_ess.json` and runs in the full gate. The Lean side is
`Obelisk.Readings.Games.TwoPort`.

`port_graph.py` (fractions only) takes every graph of agents on at most five ports (1023 edge sets;
an agent is an edge, its two strategies its two ports) under congestion (an agent pays the number
of agents on the port it uses). It checks Rosenthal's identity on all 393660 single moves (the sum of
squared loads changes by twice the mover's change of cost); that the half-and-half mix rests
exactly on the 78 graphs whose parts are regular; that the linearisation there is
`-(1/4)(MᵀM - 2I)`; that on the 53 rest graphs with a cycle a cycle vector `y` has `J y = y/2` (the
mix breaks along it) and on the 25 matchings `J = 0`, so the mix is stable on none. Null control:
coordination on ports flips the sign, and the same cycle directions become stable. It also lists
agents used on the same port in every potential minimiser (410 graphs have one, for instance an
agent hanging off a triangle is pushed to its free port). The Lean side is
`Obelisk.Readings.Games.Congestion`.

`triangle_graph.py` (fractions only) puts the five ports at the directions `[k : 1]`, `k = 0..4`, and
takes every graph of agents on them. It checks that the triple number `tr(A[B, C])` of three
agents is `0` on every star and `-8 [a,b][b,c][c,a]` on every triangle; that the population's
three-agent game (agents that meet play through every third agent meeting both) is a coboundary
exactly when the graph has no triangle; and that adding a payoff read from the contact (shared,
linked, unlinked) to congestion leaves the replicator field unchanged. Control: the contact game is
common interest on every graph, so never cyclic. It tabulates triangles, stars and linked pairs
against rest, coboundary and the least congestion potential (`certs/triangle_graph.json`). The
Lean side is `Obelisk.Readings.Games.Triangle` and `Obelisk.Readings.Games.Linking`.

`commutator.py` (fractions only) takes 100 seeded populations of four rational agents (a
triangle and one more) and moves them by the exact conjugation with the Cayley transform of their
sum `S`, the flow `dA/dt = [A, S]` taken in exact steps. Over 1200 steps no `sq A`, no
`tr(A_i A_j)`, no triple number, no cross-ratio and not the sum changes, and the moved ports stay
ports. Control: one Euler step changes `sq A` in every population. On all 2401 two-port games with
payoffs in `-3..3` some traceless `B` moves the mix exactly as the replicator does exactly when
`a - b - c + d = 0` (231 games); none of the 882 games with an interior rest point is a commutator
flow. It also checks the two splits (exchange of ports = conjugation by `X`; zero-sum = commuting
with `J` at trace 0). The Lean side is `ObeliskV6.Bridges.Games.Commutator`.

`cubic.py` (fractions only) takes all 2401 two-port games with payoffs in `-3..3` and checks
`Obelisk.Readings.Games.Cubic`: the replicator rate at `s` is `C(s, 1 - s)` with
`C = x y (p x + q y)`, `p = a - c`, `q = b - d`; `disc C = (p q)²`; the third rest point is a mix
exactly when the agents `{ports}` and `{rest point, pole x + y = 0}` are linked; the cross-ratio
of ports, rest point and pole is `p / q` and exchanging ports inverts it; an interior rest point
is stable exactly when `κ = p − q < 0`; the Hessian is definite and blind to the sign; as forms
`C(q x, p y) = (p q)² x y (x + y)`; the rate of `D(s* ‖ s)` is `κ (s − s*)²`. Classes: 49 all rest,
588 with a repeated rest point, 182 with the third on the pole, 441 interior stable, 441 interior
unstable, 700 with the third outside the mixes; the interior games carry 12 distinct cross-ratios
up to inversion.

`three_strategy.py` (fractions only) takes every zero-diagonal three-strategy game with payoffs in
`-2..2` (15625 games). The corners, the edge rest points and the interior rest point are all fixed
points of `Q(x) = x ∘ Ax`; 3232 games have all seven distinct. The three edge cross-ratios and the
interior rest point reconstruct the game up to scale (2896 distinct invariant tuples, each a
single game up to scale). Zero-sum games with an interior rest point conserve the relative entropy
to it; rock-paper-scissors' conserved product is `m³ − m s + d` in the `n = 3` invariants; an
interior rest point is inside the triangle exactly when it is linked on two edges. The Lean side
is `ObeliskV6.Bridges.Games.ThreeStrategy`.

`complex_ports.py` (Gaussian rationals as pairs of fractions) checks
`ObeliskV6.Bridges.Games.ComplexPorts` on seeded random data: a complex projective change scales
the cross-ratio's numerator and denominator by `det²`; exchanging agents and reading one the other
way round act as on the line, and `τ = ((χ + 1)/(χ − 1))²` is unchanged; four points are concyclic
exactly when `Im(num · conj(den)) = 0` (against the independent `4 × 4` determinant); on rationally
parametrised circles the pairs separate exactly when `num · conj(den)` is real and negative, and
264 of 400 concyclic samples have a real cross-ratio without separating; for real points
`num · conj(den)` is the real resultant; the triple number is zero on stars and
`−8[a,b][b,c][c,a]` on triangles over `ℚ(i)`.

`hypergraph.py` (fractions only) takes every population of at most four distinct agents with two
or three ports among five (6195 populations). It checks Rosenthal's identity on all 1272800 single
moves; that the uniform mix rests exactly when the ports of every agent have the same weighted
degree `Σ 1/k_j` (95 populations rest); and, for all 120 ordered choices of four distinct ports,
that three agents through one port and three agents sharing ports pairwise meet pairwise alike
while their triple numbers are `0` and `-8[a,b][b,c][c,a] ≠ 0`. The Lean side is
`Obelisk.Readings.Games.Hypergraph`.

`response_game.py` (fractions only) checks `ObeliskV6.Bridges.Games.ResponseGame`: over 3000 seeded
symmetric response laws, the 577 below one bit with no identity majority all have harmonic
conjugation as the strict maximum (the unique stable response); at the sharp witness no response
is a strict maximum; two-response replicator runs multiply the odds by `a/b`, cross the even mix
within the proved number of steps and never go below collision `1/2`; and the coordination game
has `λ²(p + q)² = (2C − 1)(p − q)²`, cross-ratio `−1` at one bit.

`two_cells.py` (fractions, and Gaussian rationals for the `Y` reading) checks
`ObeliskV6.Bridges.Games.TwoCells`: random symmetric two-cell matrices shifted by `ε Q` give the same
value on every real symmetric local effect; the Hermitian effect `(I + Y)/2` on each cell sees `Q`
(`tr = −1`); product states read in rational orthonormal bases give product laws and the Bell
states give `P₀₀P₁₁ − P₀₁P₁₀ = ±1/4`; the coupling `cI + s(J ⊗ X)` is orthogonal on the rational unit
circle, sends `Q` to `(c² − s²)Q − 2cs(I ⊗ Z)`, and makes the two preparations `(I ± Q)/4`, equal on
every local reading before, differ by `4cs` in the mean of `I ⊗ Z` after.

`chsh.py` (fractions, and `ℚ(√2)` as pairs) checks `ObeliskV6.Bridges.Games.CHSH`: for 2000 seeded
quadruples of rational unit vectors the reflections satisfy `C² = 4 − [A₀, A₁] ⊗ [B₀, B₁]` and the
normalised CHSH value on the real Bell state has `S² ≤ 8` (the largest found is below 8: the
optimum needs `√2`); at the derivation's settings (Alice `X`, `Z`; Bob `(X ± Z)/√2`) computed in
`ℚ(√2)`, `S = 2√2` and the CHSH game is won with probability `(2 + √2)/4`; classically the best of
the 16 deterministic strategies wins 3 of 4 input pairs.

`ghz.py` (fractions only) counts the Lagrangian subgroups of the three-cell words (135), the real
ones among them (30, every element carrying `XZ` on an even number of cells) and those entangled
across all three cells (54); the GHZ subgroup `⟨XXX, XZZ, ZXZ⟩` is a real Lagrangian. On its real
joint fixed direction the four questions of Mermin's game on `X` and `Z` are won with probability
exactly 1, while every one of the 64 deterministic strategies wins at most 3 of 4. The Lean side is
`ObeliskV6.Bridges.Games.GHZ`.

`magic_square.py` (integers only) checks `ObeliskV6.Bridges.Games.MagicSquare`: the square
`XI IX XX / IZ ZI ZZ / XZ ZX Q` (`Q = J ⊗ J`) commutes along every row and column, the rows multiply
to `+I, +I, −I` and the columns to `+I`; the best of the 64 × 64 deterministic strategy pairs wins 8
of 9; on two copies of the real Bell state Alice and Bob agree on every word with certainty; of the
16 two-cell words only `Q` closes the third row, and `Q` is orthogonal to all 9 products of real
local readings.

`shared_parity.py` (fractions, with floating-point entropies) checks
`ObeliskV6.Bridges.Games.SharedParity` and `ObeliskV6.Analysis.Games.ParityFit` for 2 to 6 agents
and five contrasts: every marginal on fewer than all agents of `P_ρ(s) = 2⁻ⁿ(1 + ρ ∏ sᵢ)` is
uniform; the shared port (fair bits, then the port's answer `e ⊕ parity`) delivers exactly `P_ρ`;
the entropy is `(n − 1) log 2 + h((1 + ρ)/2)` and the divergence from uniform is
`log 2 − h((1 + ρ)/2)`; and `X` read on each cell of the three-cell direction `ψ` (mixed with
`Z₁ψ`) gives `P_ρ`. Null control: a relation carried by one pair, `2⁻ⁿ(1 + ρ s₁s₂)`, is seen by
that pair's marginal in all 20 cases with `ρ ≠ 0`.

`two_port_gluing.py` (fractions only) checks `ObeliskV6.Bridges.Games.TwoPortGluing` on 40 random
networks with edge weights `1 + r s_u s_v`, by full enumeration of vertex labels: gluing two networks
at one port gives the two-port correlation `c_X c_Y`; gluing at both ports gives
`(c_X + c_Y)/(1 + c_X c_Y)`; `D(c) = (1 − c)/(1 + c)` exchanges the two laws and is an involution;
the two increments of the new bit multiply to `2`. On 200 random graph pairs glued at `m` vertices
the cycle rank adds `m − 1`. Null control: the unconditioned product `c_X c_Y` differs from the
parallel law in all 40 trials.

`parity_wyner.py` (fractions only; logarithms bounded by the artanh series with a rigorous tail,
outward-rounded to `2^-100`) supplies the minorants and points that
`ObeliskV6.Analysis.Games.ParityWyner` turns into values of the common information of the noisy
parity family, for `n = 2, …, 6`. For `n ≥ 3` it brackets the tangent point `a_n`
(`a f'(a) = n f(a)`) to `10^-12`, and certifies the line `κ_lo z` as a minorant of `g_n` on `[0, 1]`
by interval subdivision. It bounds `g_n(z₀)/z₀ ≤ κ_hi` at `z₀ = a_lo^n`, with
`κ_hi − κ_lo ≤ 10^-10 κ_hi`, so `κ_lo|λ| ≤ Ĝ_n(λ) ≤ κ_hi|λ|` for `|λ| ≤ z₀`. Above `z_n` it certifies
12 supporting lines, touching `g_n` within `10^-9`. It brackets `C_n(1/2)` in bits: `0.6095260`,
`1.2656982`, `1.7987388`, `2.3076193`, `2.8102074`. Controls: a line `10^-6` steeper than `κ_hi`
is violated at a certified point, and inside the linear regime the single source at `z = λ` costs
strictly more than the two-point mixture.
