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
