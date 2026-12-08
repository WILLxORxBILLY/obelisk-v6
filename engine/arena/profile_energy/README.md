# Four-bin static profile energy

Run `python3 arena/profile_energy/replay.py` from the repository root. Python's standard library is sufficient. The command prints each cell energy, the two preparation means, their ratio and the matching 45° material coefficient. It checks every entry against [the v3 readings](v3_entries.csv).

The four depth labels are `(4,5,6,7)/12` in units of cone height. Preparation I gives equal weight to cells 13 and 24, and II gives equal weight to 14 and 23. Both preparations have the same distribution of first endpoints and of second endpoints. The observable is the **average of the individual unit-normalized fields' gradient energies**. No cross-cell interference term enters.

| Half-angle | Localized I | Localized II | Localized II/I | Uniform ring II/I | Matching η at 45° |
|---|---:|---:|---:|---:|---:|
| 30° | 1019.2971 | 2064.2347 | 2.025155 | 2.259347 | 3 |
| 45° | 478.1755 | 1000.7941 | 2.092943 | 2.259347 | 1 |
| 60° | 297.8017 | 646.3139 | 2.170283 | 2.259347 | 1/3 |

### The profile and the calculation

At unit slope the meridional domain is `0 ≤ r ≤ D ≤ 1`. For endpoints `x,y` at depths on the cone surface, let `d=y−x`. Each peak `c∈{x,y}` contributes the lobe `max(0, 1−(|r−c|+|D−c|)/d)`. The two lobes add, with disjoint interiors. All four cells have positive departure, satisfy v3's bound `y≤2x`, and keep the lobes clear of the axis and base. Multiply the sum by either a common-azimuth triangular hat of half-width `w=π/6`, or a constant around the ring (v3 Fejér order zero). Normalize to unit squared norm in volume `r dr dD dθ`.

The replay specializes the v3 integrals to their diagonal entries. To see the reduction, set `s=r+D−2c` and `t=D−r`. The part of a lobe within meridional distance `a=|r−c|+|D−c|` or less maps to the rectangle `−a ≤ s ≤ a, 0 ≤ t ≤ a`. Here `r=c+(s−t)/2` and `dr dD=ds dt/2`. Its integral of `r` is `V(a)=a²(c−a/4)`.

* **Exact rational terms.** Integrating `(1−a/d)² V′(a)` from 0 to `d` gives squared meridional mass `d²(c/6−d/40)` per lobe. Each squared meridional derivative is `1/d²` almost everywhere on its support, giving `V(d)/d²=c−d/4` for each direction. Sum over the two lobes before dividing by total mass. This gives equal unit-slope depth and radial contributions for each diagonal. All uniform-ring entries are rational at these slopes. The common factor `1+1/k²` cancels in II/I, giving exactly **37723892/16696815**.
* **Numerical term.** The derivative of the rectangle integral of `1/r` with respect to `a` is `log((c²−a²/4)/(c−a)²)`, from the three moving edges. Integrate this against `(1−a/d)²` for each lobe and sum. Divide by the total meridional mass and multiply by `∫α′²/∫α²=3/w²` for the hat or zero for the ring. The replay checks composite Simpson integration at 512 and 1024 panels to relative tolerance `1e−10`. V3 used an 8-point-per-axis Gaussian rule on clipped triangles. Across the reported entries the largest relative difference from v3 was below `1e−9` (replay tolerance `1e−8`). These comparisons are numerical checks.

### What the calibrated rival matches

On a cone of slope `k=tan(half-angle)`, carry the profile by substituting `r/k` for unit-slope radius. The volume gains a factor `k²` which cancels under normalization. The squared radial and angular derivatives each acquire a relative `1/k²`. Weighting both of those components by a common positive material coefficient `η` gives

```text
K(k,η) = K_depth + (η/k²)(K_radial + K_angular).
```

This change of variables applies to products of derivatives of any two carried profiles and hence to the whole stiffness matrix. The replay evaluates the four diagonals used by the observable. For each isotropic target angle a single coefficient on the 45° host matches **all four absolute energies** for both angular profiles. The coefficient changes between target angles. Determining slope from these energies would require independent knowledge of directional response. An unrestricted table of per-cell energies also reproduces these averages.

The calculation assumes access to impose each interior profile and read its volume-integrated gradient cost. The four primitives supply neither a preparation procedure nor an exterior meter for that operation. No port drive, release, time series or shared-setpoint transfer is measured here.

### Source record

* The December 4 whole-system review, lines 28–62, specifies the cells, preparations, widths, normalization, angles and reference command. The original run's six mean/ratio rows survive in chat `01a23e4f-7d6c-7000-8255-6b32827e12f3`, December 4 at 10:26 UTC.
* The v3 implementation at revision `60077f138e0fb75b26fc4d6f2fd8c9fb764306e5` is `engine/coherent_bridge/roughness.py`, especially `NativeCell`, `_pair_integrals`, `native_operators`, and `brute_force_pair`. Section 3, N1, of `theory/dynamics/native-cell-profiles.md` gives the hand derivation. The CSV contains the v3 rerun using NumPy 2.5.5, including all individual diagonals.
* The saved finite-difference run in chat `01a24093-b44e-7ba0-a8b3-2322b867d9a6` used 1281 radial, 1280 depth and 1200 angular midpoints for its finest grid. Rerunning v3 at those settings gave localized ratios 2.026097, 2.095756 and 2.175205. The largest relative discrepancy from the v3 polygon integration was 0.227%. This is an observed grid discrepancy.
* The review's 40/40 result comes from a separate v3 synthetic forecasting experiment. Rescoring every saved `test_nmse` in `lab/native_cell_rival_geometry/results.json` selected the generating host in 40 of 40 runs. Those forecasts supply none of the static energies above.
