# obelisk-v6
Obelisk v6. The next formal research program after obelisk-v5.

## Foundation: Obelisk's primitives (unchanged)

v6 rests on Will's primitives. They have not changed. They are in `Obelisk/Primitives.lean`,
byte-identical to obelisk-v5's locked file (SHA-256 `8a2bfb28…`, checked by
`scripts/check_primitives.sh` and CI; any edit needs Will's sign-off):

1. The fixed reference `A` at the apex `(r = 0, h = 1)`.
2. The 45° conical interface `Γ`: `r = 1 − h`, `0 ≤ h ≤ 1`.
3. Two fields: the interior domain `I` (`r < 1 − h`) and the exterior sites (`r ≥ 1 − h`),
   meeting along `Γ`. The interior is topological; the exterior may have emergent dynamics.
   (The interior field itself is deliberately left undefined; fermions are about the boundary.)
4. The two-setpoint rule (`IsCell`): both projections of a site land on the cone.

`Obelisk/Geometry.lean` (also from v5, unchanged) derives from these, among others: the outer
cylinder `r ≤ 1` (`isCell_iff_inCellDomain`), equal arms, and the meridional swap
`(r, h) ↦ (1 − h, 1 − r)` that exchanges the strict interior and strict exterior.

The lemmas (now in the Lean root `ObeliskV6/`) do not yet import the primitives; see `lemmas/README.md`.
