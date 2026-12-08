# Mirror-exchange controls

On the four-bin cone, the two preparations have identical endpoint totals. With any finite partner exchange strength, their first pooled heat derivatives agree and their **second** derivatives differ. Holding partner densities equal changes the dynamics. The locked system already separates the preparations in its **first** derivative, and a single weighted table reproduces that system.

## Replay

From the repository root, run the standard-library integration check.

```sh
python3 -B arena/mirror_controls/replay.py
```

For the complete saved grid, run the following with a Python environment containing NumPy and SciPy.

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 \
  python3 -B arena/mirror_controls/replay.py --deep
```

Both commands print JSON to stdout and exit with an error on a failed comparison. The fast check runs on every registered arena host at four bins. The deep check replays the operators and sizes used by the December 4 `swap-law-audit`. Its reference values come from the archived `run/readings.txt` (SHA-256 recorded in [saved_values.json](saved_values.json)). The archive used Python 3.12.16, NumPy 2.5.5 and SciPy 1.18.1. The deep command also seeds SciPy’s sparse norm estimator for repeatability. All research inputs ship in this checkout.

## Preparations, evolution and readout

An amount travels along a link at conductance times the density difference. Density is amount divided by site volume. The local pre-exchange generator is $L$, and $G$ adds a link between partners with conductance equal to their mean volume. Finite exchange uses $L+gG$. At lock, partner amounts are summed and redistributed in proportion to their volumes, enforcing equal density. The port reads volumes, links and partner identities from [the shared hosts](../hosts.py). Sharing a diagonal merges its two volumes. A surface store adds one immobile half-cell volume at each diagonal site, linked to both mobile halves. The unequal-speed control doubles the interior transport coefficient.

The signed difference is **II minus I**, the orientation in the saved audit. In zero-based (radius, depth) blocks, I places half its amount on each of (2,0) and (3,1), and II uses (3,0) and (2,1). Each listed block receives half the amount, distributed by its exterior seed weights. The pooled reading $Q$ averages the two endpoint histograms. The reported gap is half the sum of the absolute pooled differences. For waves the entries are signed displacements. The same spatial generator acts in the heat equation $u'=Lu$ and displacement wave equation $u''=Lu$ with zero initial velocity. A heat derivative $QL^k d$ is the wave derivative of order $2k$ at zero.

## Exact four-bin results

- On the cone, $QG=0$. For these preparations the first component of $Q(L+gG)^2 d$ is $1/15$ for every finite $g$, including zero. In the locked system $QL_{\rm table}d=(1/240,0,0,-1/240)$.
- The locked time-one heat difference has signs $(+,-,-,-)$. Uniformization uses the column-stochastic matrix $I+L_{\rm table}/8$, summing terms 0 through 42 in fractions. The omitted tail for each component of $e^8 Qe^{L_{\rm table}}d$ has magnitude at most $2(8^{43}/43!)/(1-8/44)<2.754\times10^{-14}$. The ordinary half-L1 gap is approximately 0.00224079255508.
- The arena checks the projected cone generator against the single-field `WeightedTable`, along with both folded starts and the reading. Off the diagonal the table has weight $r_i+r_j$, with weight $r_i$ on the diagonal. Native transport can take an equal-density state out of that subspace. The table explains the entire locked pooled evolution and the locked coincidence alone cannot identify two fields. The replay only samples how strong finite exchange approaches the locked reading.
- The equal-speed flat slice has autonomous fine pooled evolution and exchange drops out. This applies to the heat trajectories and the zero-velocity wave trajectories. An individual labeled arm can still change. Shell membership also agrees between mirror partners, since their squared distances to the apex agree. If $B$ totals amounts by shell, then $BG=0$. Under subsequent spatial transport the second heat derivative can change by $BLG$. On the cone, unit mass at interior (0,1) gives $BLG$ equal to −2/3, 2, −2 and 2/3 in shell bins 1, 3, 5 and 6 respectively. Instantaneous shell conservation during exchange therefore permits a change in the later shell histogram.

## Moving mass within one mirror pair

At 4 and 8 bins, move one unit from the interior partner to its exterior site. Under sealed heat transport with no exchange, pooling the two endpoints in the fine bins hides every transfer initially. All 10 and 36 transfers on the equal-half cone appear in the first time derivative. With integrated diagonal areas, only the apex-side diagonal pair waits until the second derivative. Its first three native-time entries are $(1,-3/2,1/2)$, followed by zeros. The eight-bin cell and sensor bins are physically smaller. In the equal-half comparison, the radial weights $r^2$ and $1+r$ also reveal every transfer at first order, while a constant weight hides them all. The seal angle stays fixed throughout this PR. These orders describe onset with exact data. Detectability at finite noise requires an instrument model.

The flat meridian and the disconnected null keep every transfer hidden for all time. The pooled sensor is mirror invariant and their generators commute with the mirror. Four other registered hosts have no native mirror. The cone hosts are, site for site, the matched cylinder with its diagonal split and Γ sealed ($C ∪ E$ is the unit cylinder). The sealed traces depend on geometry only through the radial weight, the seal and the declared partner pairs. The open cylinder isolates the seal, and the flat sheets isolate the ring measure. The gate compares site labels, volumes, seeds, endpoint bins and conductances under both area conventions at 2, 3, 4, 8 and 16 bins. [Construction](../fold_memory/cut.py) · [Exact identity check](replay.py)

## What a shell identity can establish

In the continuum write $ρ$ for distance from the apex, $φ$ for polar angle from the depth axis, and $θ$ for azimuth. Inside $0<ρ<1$ the spherical shells meet the reflecting top plane and the conical interface. With equal scalar diffusivity one, regular axis and apex, conservative local contact and zero surface capacity, the shell amount $S(ρ)=\int u\,ρ^2\sin φ\,dφ\,dθ$ satisfies $S_t=S''-(2S/ρ)'$. The angular fluxes cancel when the two sectors are added. A conservative transfer confined to a mirror pair also stays on the same shell. Unequal diffusivities leave separate radial currents for the two media. An immobile surface store contributes to the total while it is unavailable for radial transport.

The equation is local. Beyond radius one the base and cylindrical outer wall cut the spherical shells; the trace supplied at radius one can depend on contact. For a fixed positive mass initially outside and reflecting outer walls, sealed equilibrium is uniform on the exterior sector. Open equilibrium is uniform on the whole cylinder. On a shell of radius less than one, the exterior occupies the fraction $\cos(π/4)=1/\sqrt 2$ of the hemisphere. Thus the sealed-to-open equilibrium shell-amount ratio is $(3/2)/\sqrt 2$, using the cylinder-to-exterior volume ratio. Equal local radial equations can give different shell readings. This argument concerns the specified bounded continuum model. The lattice histograms below concern finite time and finite cells.

## Numerical controls

| Sweep | Readings checked against the archive |
|---|---|
| Flat visibility | At 4 and 8 bins, compare sealed transport against seven contact and partner settings, for six seeded random starts (PCG64 seed 11) plus I and II, at three times per law. The 672 comparisons use fine pooled and single-arm readings. The pooled maxima are within $2\times10^{-8}$ of zero. The single-arm maxima range from 0.435 to 2.176. |
| Store and unequal speed | At four bins and heat time 1, flat stores with link strengths 0.25, 1 and 4 give gaps 0.00485401, 0.00786132 and 0.00815040. Writing $S$ for stored amounts and $H$ for the flat path generator, the check verifies $QL=H(Q-S)$ entry by entry. Doubling the interior coefficient gives 0.00185126 with diagonal contact 0.25 and 0.00725550 with a shared diagonal. The port checks all four signed entries in each case. |
| Finite and locked partners | Four-bin heat at native strengths 0.25, 1, 4, $10^7$ and lock, on the flat and ring-weighted hosts. At 4, 8, 16 and 32 bins, compare ring heat at $10^7$ against the locked table. The time-one locked gap reaches 0.0022527552 at 32 bins. At four bins the locked wave gaps at times 2, 8 and 16 are 0.00806294, 0.04563535 and 0.03818773. |
| Shell histograms | Compare five ring-weighted variants against sealed heat at 32, 64 and 128 bins. For each of the 15 comparisons, check the largest absolute bin difference and its bin index, and check the sealed overflow at each size. At 128 bins the partner and locked maxima are 0.0001903934 and 0.0002001832, both in bin 2. The doubled interior coefficient gives 0.0006964345 in bin 6. |

The partner grid multiplies the native generator by $(n/4)^2$, including its exchange term. The arena's transport sweep instead holds the physical exchange rate fixed during refinement. The flat visibility sweep uses native times 0.3, 1, 3 for heat and 2, 8, 16 for waves. The shell sweep uses preparation I on **eight** coarse bins and heat time $n^2/200$ in native units. Its mirror conductance is $800/n^2$ times the mean partner volume, and each store link has conductance $4r_i/n$. Shells have width 0.1 in midpoint apex distance, with a separate overflow bin for distances at least 1.

The shell comparisons concern one start and one time per size. A shell histogram and a pooled endpoint reading both discard cell identities. Neither measurement recovers both arm values for each cell. These bounded heat and wave runs leave continuum limits and the choice of a physical field law open.
