# Which other cell reads the pairing after an exterior reset?

**Exact at a stated size.** With instantaneous arms at four depths and four azimuths, the two unwritten cells on the write meridian both detect the incoherent pairing on the first tick after reset. On the cone, cell 12 gives more return power for pairing II, while cell 34 gives more for I. The homogeneous flat and cylinder controls give equal readings at these two cells and both favor I. **The forecast of a cone-specific first receiver or return time failed.** The folded weighted table also produces the cone’s two first-tick preferences. Those two signs alone cannot identify a cone. [Forecast committed before the runs](https://github.com/WILLxORxBILLY/obelisk-v5/blob/66be0ce/arena/write_reset/contract.md) · [Full signed time series and exact-reading hashes](propagation.json)

**Same readings per unit surviving energy.** In this instantaneous mixture experiment, 16.39% of launch energy survives the cone reset for I and 26.62% for II. At the first postreset tick, cell 12 receives 0.351% versus 0.304% of the respective surviving energies; cell 34 receives 2.928% versus 1.612% (rounded from exact four-depth readings). Both cells favor I after normalization, by different margins. The raw opposite preferences mark a difference under depth reversal, from the tip end to the rim end. The folded weighted table shares that asymmetry. The flat meridian and cylinder each give exactly equal readings at 12 and 34, before and after normalization.


For a single-shot read before reset, two synchronized pad powers suffice to recover the middle-bin pairing in this walk. An intervention after the first full tick tests which path carries a change to the other pad. [Measurements and contact interruption](pad-intervention.md)

## Proved in Lean • what a linear setpoint port forgets

Let B be the write port. Identical B-values give identical interior histories whenever the linear exterior evolution preserves the kernel of B. To see the mechanism, follow the difference of two coherent writes. It starts in the exterior kernel with zero interior difference. The interior receives zero difference. Equal interior states feed the same signal back. The next exterior difference stays in the kernel. After a common full exterior reset the two complete states agree. Before reset the exterior amplitudes themselves may differ. The argument permits arbitrary interior dynamics driven by the port, including a linear law with the adjoint return port. [SetpointSignal.lean](../../Obelisk/Bridges/SetpointSignal.lean)

* `weightedSetpointPort_swap` and `weightedSetpointPort_contrast` use the separate radial and vertical totals. Pairing (a,c),(b,d) and pairing (a,d),(b,c) drive exactly the same weighted endpoints for any common mass and any weights indexed by endpoint and role. [Pair totals](../../Obelisk/Pairs.lean)
* `port_respects_of_kernel` and `linear_setpoint_signals_of_kernel` give the general linear-kernel statement for repeated block updates. `return_after_exterior_reset` allows any common subsequent experiment on the reset state. `swapped_writes_return_after_reset` composes that result directly with the two weighted writes.
* `cayley_port_hidden` treats the actual two-sided midpoint equation on rational difference amplitudes. It states injectivity of the minus pencil and solvability of its exterior midpoint equation inside the kernel. `cayley_stationary_exterior` discharges the latter condition for a stationary exterior generator. The usual finite-dimensional extension, in prose, follows because an injective linear endomorphism restricted to an invariant finite-dimensional subspace is onto that subspace. Thus a well-posed Cayley update of a kernel-preserving generator also preserves the hidden differences. Linearity allows the common normalization of the two coherent writes to be factored out. These statements require an evolution that exists; they do not construct a continuum wave operator or prove its well-posedness.

## Exact at a stated size • four-cell flat calibration

Four exterior amplitudes in order 13,24,14,23 meet four interior endpoint amplitudes. This is a **flat table with no cone**. B has unit coefficients at both endpoints. Its reciprocal contact is the unit Cayley step of the block generator with upper-right block −Bᵀ and lower-left block B. Evolve one step, erase the exterior, evolve once more and read power at cell 13. Both preparations have unit initial energy. [Exact certificate](baseline.json) · [Rational replay](baseline.py)

| Write | Pairing I (13,24) | Pairing II (14,23) |
|---|---:|---:|
| Two cells in phase, return power at 13 | 1/8 | 1/8 |
| One cell per trial, expected return power at 13 | 337/1296 | 1/16 |
| Mixture, postreset power at each individual endpoint | 25/144 | 25/144 |
| Mixture, postreset endpoint 1–3 uncentered correlation | 25/144 | −7/144 |

After reset the readback row at cell 13 is (−25/36, 7/36, −1/4, −1/4) on the original write basis. The coherent preparation adds amplitudes before squaring. The mixture averages the squared responses to the separate trials. Cell 13 samples its two ends jointly, including a return from its own write in pairing I. This is a geometry-free joint reading. The displayed correlation is the expected product of the two endpoint amplitudes. If their means are subtracted, the two centered covariances are +1/9 and −1/9.

## Exact at a stated size • which cells and when

The propagation experiment adds two unwritten cells (12,34) on each meridian and three additional meridians. All writes occur at sector 0. Cells in the other sectors were never written. Each tick consists of reciprocal Cayley contact and an interior travelling-wave scatter on a finite graph, with one storage amplitude per site and travelling amplitudes on directed bonds. The no-flight experiment runs four write ticks; the flat calibration above runs one. The reset clears every exterior cell and arm in flight. The interior may already have spread around the ring before that instant. A return time below is the first tick of a nonzero **difference in receiver power** after reset. It is not a source-to-receiver light travel time. [Geometry, law, boundaries, access and clock](contract.md)

On **each** of the cone, homogeneous flat and homogeneous cylinder and in **every** sector, in cell order **12, 13, 14, 23, 24, 34**:

| Write | First postreset discrimination ticks, by cell |
|---|---|
| In phase, instantaneous arms | All tie throughout the 12-tick read; the port argument gives the all-time tie. |
| One cell per trial, instantaneous arms | 1, 1, 1, 1, 1, 1 |
| In phase, arm flight at unit speed | 2, 3, 4, 2, 3, 2 |
| One cell per trial, same flight | 2, 3, 4, 2, 3, 2 |

Each character below identifies the preparation with higher receiver power at that cell’s **own first discrimination tick**: + for I, − for II. Each group uses the six-cell order above. Sectors 1 and 3 have identical raw readings by direct rational comparison. Sector 2 is opposite the write. Later reversals and ties are included in the certificate, with one character per postreset tick 0–12.

| Host, write, arms | Sector 0 | Sectors 1 and 3 | Sector 2 |
|---|---|---|---|
| Cone, mixture, instant | `-+++++` | `++----` | `------` |
| Flat, mixture, instant | `++--++` | `++--++` | `------` |
| Cylinder, mixture, instant | `++--++` | `++--++` | `++--++` |
| Cone, coherent, flight | `----++` | `++++++` | `------` |
| Flat, coherent, flight | `------` | `+++-++` | `------` |
| Cylinder, coherent, flight | `++++++` | `---+--` | `------` |
| Cone, mixture, flight | `----+-` | `++++++` | `------` |
| Flat, mixture, flight | `-+--+-` | `+++-++` | `------` |
| Cylinder, mixture, flight | `++--++` | `-+-++-` | `------` |

## Exact at a stated size • intensity, correlation and route

These are distinct instruments. The first two columns below are read at the reset instant in sector 0. The last two are cell return powers one tick later. Each entry gives I / II as the **floor of one million times the exact reading**. Thus 574 represents the exact interval [574,575) in millionths; the trace command gives the full fractions. All four rows use the instantaneous mixture.

| Host | Endpoint 1 intensity | Endpoints 1–3 correlation | Cell 12 joint power | Cell 34 joint power |
|---|---:|---:|---:|---:|
| Cone | 1972 / 1551 | 3247 / 2291 | 574 / 810 | 4798 / 4291 |
| Flat | 3267 / 3296 | 3007 / 3165 | 2227 / 2026 | 2227 / 2026 |
| Cylinder | 12953 / 8923 | 13600 / 7810 | 5299 / 5038 | 5299 / 5038 |
| Folded weighted table | 1897 / 1637 | 2662 / 2107 | 815 / 875 | 3281 / 2827 |

* **Joint write and joint reading.** In a single mixture trial, the same chosen cell excites both of its ends. The two ensembles can have the same first moment at every pad and different joint second moments. A linear field followed by a squared reading can turn an off-diagonal second moment into single-pad intensity: for a real transfer row r and second-moment matrix M the reading is r M rᵀ. The flat and cylinder exhibit this conversion too. Under four applications of the same apparatus the disconnected null has zero instantaneous mixture contrast at every *single* pad. The physical fixtures show intensity contrasts on individual pads as well as joint powers at unwritten cells. This uses correlation between endpoints within each trial, averaged across trials, and interior propagation with repeated port feedback. It does not violate the coherent theorem.
* **Arm flight.** The two arms of each cell have equal length, but that length depends jointly on its labeled depths. Once the common arm signal takes q ticks, matching endpoint totals at launch no longer matches their timed drive. This is the separation-by-distance route of [Pairs.lean](../../Obelisk/Pairs.lean). After erase, a returning signal needs the contact tick plus q ticks to reach the empty midpoint. The three physical fixtures all attain that earliest permitted tick in the delayed runs. The equal-arm geometry and the equidistant mirror partner supply no distinguished receiving cell or additional arrival in this law. [Arm geometry](../../Obelisk/Geometry.lean)
* **Exterior transport.** Cells have no lateral exterior transport here. The radius-dependent factors occur in the *interior* scattering network. Separations in this experiment do not use the kernel-breaking exterior transport from the [transport arena](../certs/transport_n4.json).
* **Azimuth.** The preparation breaks angular symmetry by choosing sector 0. Adjacent and opposite sectors can favor different pairings. The forecast that the opposite sector would never lead holds by equality of first discrimination ticks on the three physical fixtures; there is no angular onset lag after the four-tick write. Rotation of the apparatus and preparation together relabels identical sector rules. Four sectors do not test a continuum of angles.

The homogeneous controls reproduce the complete first-time pattern; they fail the held-out signed depth pattern. The contrast at 12 and 34 differs in magnitude on every nonzero instantaneous-mixture read tick on the cone, and agrees on each tick on both homogeneous controls. Cone3DExactArea also separates their first signs. The pre-weighted table reproduces that particular sign split, although its later sign history differs. The null, the two other ordered tables, and the weighted table all have their own entries in the [eight-host certificate](propagation.json). The cone’s fixed network predicts a direction of association preference under the specified instrument. Physical cell access, robustness to grid refinement, noise and unique identification of two interacting physical fields remain open.

## Replay and evidence grades

From the v5 checkout run `python3 tools/obelisk.py check`. To print raw rational readings individually, run `python3 arena/write_reset/propagation.py --trace Cone3D` (or `FlatMeridian`, `MatchedCylinder`, or any constructor name in [hosts.py](../hosts.py)). Each record supplies the host, delay toggle, postreset clock, instrument, sector and labels, write convention and exact I/II readings. Use `--certificate` to emit the compact certificate. The replay compares all 53,248 rational readings through per-run hashes, along with each sign history, dimensions, retained energies and the held-out test. The two energy checks straddle the deliberately dissipative erase. For this candidate the eight-host extension prescribes explicit pad/sector lifts, including diagnostic one-table hosts that have no physical interior.

**Float.** None of the write/reset verdicts uses a floating-point comparison. The finite traces concern one fixed mesh, write duration, reset, arm speed and clock.

A fresh referee independently assembled the pad Cayley matrix, interior reflections and flight permutations, compared all 53,248 rational I/II readings and independently compiled the Lean bridge. The comparison agreed on every reading and on the failed timing forecast. The [bounded replay record](receipt/manifest.json) pins the candidate, geometry, forecast and exact certificate.

The [blind preparation test](blind.md) reads one unwritten cell under unknown gains. The [emittance test](emittance.md) asks whether a common distributed band source could explain the existing endpoint walk.
