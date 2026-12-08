# Surface contact and the pooled balance

At four bins, ring-weighted transport with a sealed surface distinguishes preparations I and II in the pooled reading. At fully open contact their pooled readings agree for all times, while their net transfers into the interior still differ. With flat weights the two pooled readings agree at every contact strength. A plain ordered table also distinguishes I and II under transport. A pooled distinction alone therefore leaves its physical origin undetermined.

## Run from the v5 root

```sh
python3 -B -m arena.contact_balance.replay check
python3 -B -m arena.contact_balance.replay rows
```

The fast check uses the Python standard library. It tests exact identities on 224 lattice columns, runs the sealed controls on every registered host at four bins, and compares all 288 numerical readings against the archived CSV. The script also runs by file path. The Python entry points are `arena.contact_balance.replay.check()` and `four_bin_rows()`. [Replay](replay.py) · [Archived readings](readings.csv)

The refinement requires a Python environment with NumPy and SciPy. The first command checks all 18 archived samples, including the 256-bin run. The other two select individual samples. Each output line is JSON.

```sh
python -B -m arena.contact_balance.refine --archive
python -B -m arena.contact_balance.refine 64 128 256 --delta-only
python -B -m arena.contact_balance.refine 32 --flat --time 0.5
```

The callable `arena.contact_balance.refine.sample(n, time=1.0, ring=True, delta_only=False)` returns individual pooled readings or the signed difference, the four-bin difference II − I, its total variation, and the signed diagonal correction. [Sparse implementation](refine.py) · [Archived refinement](refinement.txt)

## Four-bin experiment

Number the endpoint bins 1 through 4. Preparation I puts half a unit on each of (1,3) and (2,4). II uses (1,4) and (2,3). Here the displayed pair is (depth, radius). Both preparations start with the same separate endpoint totals. The empty start has one exterior unit. The mirror start adds another unit by copying each exterior **amount** to its transposed interior address.

The physical grid indices below are zero-based, with radius first. Both half-cells at radius index $k$ receive half the local full-cell weight. Within each side, the jump rate is the shared face conductance divided by the source volume. Flat transport takes constant weight. Ring transport takes the radius-dependent weight and radial face conductances from the v5 host. Intermediate contact couples **only** the coincident diagonal half-cells, at rate $s/(1-s)$ in each direction. The archived settings sealed, 1/3 and 2/3 have rates 0, 1/2 and 2. Open contact merges diagonal halves, runs the full rectangle, and divides each diagonal amount equally for the side readings. The fast check verifies the open generator by exact matrix multiplication. [Host weights and links](../hosts.py)

At time 1 in the original four-bin jump-rate units, `a_bin*` gives the exterior endpoint reading, `b_bin*` gives the exterior plus interior endpoint reading, and `net_into_interior` gives final interior mass minus initial interior mass. Each endpoint receives half the site's amount. Subtracting a from b gives the interior reading. Net transfer can be negative and does not count gross crossings. Selected float64 results follow. The CSV contains all four bins for each of the 32 combinations. [Full readings](readings.csv)

| Host and start | Contact | Exterior bin 1, I / II | Pooled bin 1, I / II | Net inward transfer, I / II |
|---|---|---|---|---|
| Ring, empty | sealed | .228174 / .231091 | .228174 / .231091 | 0 / 0 |
| Ring, empty | 1/3 | .224019 / .226095 | .227640 / .229897 | .034439 / .040789 |
| Ring, empty | open | .208143 / .208143 | .224405 / .224405 | .155329 / .167346 |
| Ring, mirror | 2/3 | .239652 / .240740 | .357997 / .357671 | −.087734 / −.084278 |
| Flat, empty | 2/3 | .226105 / .226105 | .250000 / .250000 | .114430 / .126589 |

At sealed ring contact with an empty interior, the first nonzero time derivative of the pooled difference II − I occurs at order two and equals $(1/15,-1/12,-1/30,1/20)$. The fast check verifies the derivative in exact fractions. The archived samples are rounded to 12 places. The fast check allows absolute error $6\times10^{-13}$ against those decimals. Its small-matrix exponential uses a second implementation, so a displayed final decimal can differ.

## Finite pooled balance

Let $R$ and $Z$ be the radius and depth marginal **amounts** on all $n$ fine bins, summed over the two sides. The pooled reading is $Q=(R+Z)/2$. Let $K_r$ be the reflecting radial jump generator. From radius $k$, its rate to an available neighbor $l=k\pm1$ is $2\max(k,l)/(2k+1)$ for rings and 1 for flat weights. Let $K_z$ have rate 1 to each available neighbor. All matrices act on amount columns.

Write $e_k$ and $i_k$ for the amounts on the exterior and interior diagonal halves. For rings put $d_k=(e_k-i_k)/(2(2k+1))$. For flat weights put $d=0$. In the native, unscaled clock the balance is

$$
\dot Q=\tfrac12(K_r R+K_z Z)+T,\qquad
T_k=\sum_{l\in\{k-1,k+1\}\cap[0,n-1]}(d_l-d_k).
$$

At the first bin $T_0=d_1-d_0$, at the last $T_{n-1}=d_{n-2}-d_{n-1}$, and at $n=1$ it vanishes. For a reading of just one sealed side, use only that side's marginals and diagonal amount. Summing $T$ across consecutive fine bins cancels every internal face. The refinement applies $(n/4)^2$ to the entire right-hand side.

Off the diagonal the ordinary two-axis rates give the marginal term directly. On the diagonal the half volume doubles the surviving face rates. Subtracting the two free marginal columns leaves the neighboring-bin transfers above, with opposite signs on the two sides. Contact transfers mass between identical endpoint addresses, so its direct contribution to $\dot Q$ cancels for every rate. It can still change the subsequent marginals and diagonal imbalance. The fast check compares every basis column on both sides, both weights, and $n=1,2,3,4,8$, including the end bins. It checks the contact coefficient separately at unit rate. Linearity extends the rate identity to every finite strength on each checked grid.

With flat weights $K_r=K_z$ and $\dot Q=K_z Q$. The uniform four-bin start stays uniform. Transposition symmetry also keeps the flat mirror start balanced between sides. For open ring contact the merged generator is exactly the matched cylinder's sum of the independent radius and depth generators. Equal initial radius marginals and equal initial depth marginals therefore remain equal for I and II, including the mirror starts. The cylinder control concerns the pooled reading. The rectangular joint distribution still carries associations that a side-sensitive read can detect.

## Table and volume controls

The sealed four-bin check also runs each repository host with the same exterior preparation and pooled read. The whole-diagonal ordered table separates at derivative order two. Its half-diagonal counterpart ties. The single weighted table separates at order one. Thus even the derivative order of the plain table matches the sealed cone, while the signed vector differs. More directly, a triangular table indexed by the same pairs with the sealed cone's volumes and conductances has the identical exterior generator, preparation and readout. Each numerical result on that exterior can be reproduced on that table by relabeling sites. A table with one entry per unordered mirror pair and folded weights implements a different generator. The archived open membrane merges only coincident diagonal cells.

The no-transport host leaves these off-diagonal starts fixed even with surface exchange. The exact-area cone also separates when sealed, with a different derivative vector. The intermediate and open samples here use the historical equal halves. The exact-area cone has unequal diagonal volumes. A transfer law at unequal volumes would require a further specification. The single-field tables and the native cylinder have no pair of coincident surface half-cells on which to impose the archived membrane.

## What refinement shows

The archived refinement follows the **sealed exterior** at fixed physical time. Each preparation retains half a unit in each original block. That amount is spread over fine cells in proportion to volume. The generator is scaled by $(n/4)^2$. Readings are aggregated back to the same four physical bins before taking differences. At 4 and 8 the sparse implementation checks the exterior generator and preparations against the exact v5 host in its own ordering.

| Fine bins per side | Pooled TV of II − I at time 1 | Largest absolute component of $T^{II}-T^I$ on the four bins |
|---:|---:|---:|
| 4 | .0038474949 | .00126996 |
| 16 | .0028863248 | .0000679346 |
| 64 | .0028417977 | .00000422879 |
| 128 | .0028396061 | .00000105699 |
| 256 | .0028390587 | .000000264234 |

At 256 the archived run evolves II − I directly. At 4 through 128 it saves both ring readings individually. Flat controls through 32 agree to roundoff. The 32-bin time scan covers 0.1, 0.5, 1, 2, 4, 8 and 16; the TV falls to about $6.38\times10^{-8}$ at time 16. Replay compares individual readings where saved, differences, TV and correction vectors with absolute tolerance $5\times10^{-12}$. [All samples](refinement.txt)

These samples support a positive pooled gap at time 1 under refinement while the explicit diagonal correction at that time decreases. $T$ is one contribution to the instantaneous derivative. The pooled reading also depends on the two evolving marginals. One continuum hypothesis is that the scaled correction vanishes weakly and the two scaled marginal terms converge. Under those assumptions the pooled derivative would be the average of the limiting radial and depth terms. Their different operators allow the separate marginals to matter even when their sum agrees. Establishing that passage requires control of the reflecting boundary, the axis and the initial block densities. The sampled sequence supplies neither an error bound nor a positive lower bound for the continuum gap. Intermediate-contact refinement and the continuum membrane law remain open.

## Conditional continuum balance

Write $x=1-h$ for depth and $r$ for radius. Assume smooth axisymmetric diffusion with coefficient one, volume density $f=r u$ (suppressing the constant $2π$), and reflecting outer walls. On the sealed exterior $0<x<r<1$ define $R(s)=\int_0^s f(s,x)\,dx$, $D(s)=\int_s^1 f(r,s)\,dr$ and $w(s)=f(s,s)$. The radial current density is $-\partial_r f+f/r$. The depth current density is $-\partial_x f$. After integration across the transverse coordinate the currents become $J_R=-R'+R/s+w$ and $J_D=-D'-w$. The opposite signs of $w$ follow from differentiating an upper integration endpoint for $R$ and a lower endpoint for $D$.

Mass conservation gives $R_t=R''-(R/s)'-w'$ and $D_t=D''+w'$. The pooled derivative therefore still involves the radial marginal through $(R/s)'$. When both sides are counted, define the marginals over the full cross-section and replace $w$ by $s(u_E-u_I)$ at the interface. This assumes conservative local transmission with no surface storage. Opposite normal fluxes cancel at the same point. The integrated currents vanish at each reflecting endpoint. The axis is regular, with no point source at the apex. These identities concern smooth solutions of this specified continuum law. Certifying convergence of the finite lattice and a nonzero gap in that continuum problem remains separate.

## Source record

The two data files are byte-for-byte copies of the 2026-12-03 archive in visualization session `01a23e4f-7d6c-7000-8255-6b32827e12f3`. The four-bin source is `four-band-contact.bHIYAY/{replay.py,readings.csv,readings.md}`. The balance and refinement sources are `pooled-law-replay/{verify_balances.py,refine.py,results.txt}`. Both original computations used v1's `20261113-cone-state-space/falsifier/cone_lib.py`. The v5 commands above run independently of that checkout and the visualization archive. During the port, all 20 sealed generator blocks (five sizes, two weights and two sides) matched the original v1 matrices in exact fractions. Running the original four-bin script also reproduced its CSV byte for byte.

| Archived input | SHA-256 |
|---|---|
| Four-bin source `replay.py` | `090ab260a31dfd741d70af700b8a714f8f8f06825b8dd7a86dee451dcee1d484` |
| Four-bin `readings.csv` | `c665fce69fadb5d1b26f39b678218cc9009750773285126782b21f37d61684ec` |
| Balance source `verify_balances.py` | `e39ea38fb7e5e453c0233d9f17bea8d9eb29dcd0de2aa0cc524451d3dfd4353a` |
| Refinement source `refine.py` | `677457e4acf135013f170caed38c792bec771d1dc8c92f8aed2d2942278ce81b` |
| Refinement `results.txt` (here `refinement.txt`) | `3d55086fdc957f8af345ecf3ee5c99b33bd94a6acc2d76c171b0d9d1d2a67388` |
| Archived v1 `cone_lib.py` | `21ee512302f4fac590a8e00c53ab54009aa65ff827bd1cfd3a59b3c1b57b97f0` |
