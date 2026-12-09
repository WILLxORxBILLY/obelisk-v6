# What one cell can measure at its setpoints

A cell with access to the field value on its two surface patches can tell the **two previously matched fixtures** apart. It can even do this with one pulse and two reads at its shared patch. A homogeneous flat rival recovers both readings by changing how one mode decays inward while keeping the same surface instrument. All inputs and outputs are on the surface. [Original match](README.md) · [Exact certificate](surface-certificate.json)

| Surface measurement | Cone | Original matched flat | Flat with a changed inward shape |
|---|---:|---:|---:|
| Two sends, four returns, power ratio $\eta$ | 2401/4453 ≈ 0.539187 | 0.53641–0.53646 | 2401/4453 |
| One send at the shared pad, later power / earlier power | 0.182840–0.182946 | 0.178558–0.178729 | Exactly the cone value |

The four primitives name the setpoints. The clock, driven field and receiver below belong to this candidate. The four-bin pairing experiment uses different preparations.

## What is operated

Use the first cell's private setpoint at depth 3/8 and its shared setpoint at depth 1/2, at one azimuth. A second cell already shares that latter setpoint. It supplies the second responding mode. Both trials start from the same empty field. Two pads on the surface suffice. The worked example uses congruent squares of side 1/512 in locally developed surface length coordinates. The receiver integrates the field against a nonnegative area-normalized pad function. The transmitter couples its envelope through the adjoint of that same average projected into the established two-mode space. This gives the driven equation $\dot z=-iHz+C^*f$ and return $Cz$. This forcing and readout are assumptions about contact. They are meaningful for the smooth pieces of these profiles; the pads require only field values on the boundary.

Let $Y_{ij}$ be the demodulated return amplitude at pad $i$ when driving pad $j$, and $P_{ij}=|Y_{ij}|^2$. The number reported is

$$
\eta=\sqrt{\frac{P_{pq}P_{qp}}{P_{pp}P_{qq}}}.
$$

Nonzero constant gain on either transmitter or receiver cancels, even when receive and transmit gains differ. The two drives occur in different trials. Coherent time integration is needed within a receiver's window. The ratio uses the four resulting powers, so a phase offset between pads drops out. Frequency-dependent distortion, background feedthrough during the read window and noise are outside this fixture.

## Why the intervals separate

In a native basis of two bulk-normalized footprints, the Gram matrix has diagonal entries one and off-diagonal entry $g=4/\sqrt{73}$. The private pad sees only the first footprint. The shared pad sees identical unnormalized tangential shapes for both, since their common lobe and angular hat agree there. Let $M$ be the unnormalized bulk Gram and $t=\sqrt{M_{11}/M_{22}}$. The two rows of native surface averages therefore have directions $(1,0)$ and $(1,t)$. Positive pad factors can differ between hosts. This holds for every sufficiently small pad supported within the stated lobes and with a nonzero average. In the orthonormal compact coordinates the surface matrix $C$ is the native row matrix times $G^{-1/2}$.

The chosen pulse windows make $Y$ a common nonzero scalar times $CC^*$. Writing $u=gt=M_{12}/M_{22}$ gives

$$
\eta=\frac{(1-u)^2}{1-2u+u^2/g^2}.
$$

On the cone $u=24/73$. In the matched flat fixture the common tangential and angular integrals cancel. The inward hats have extents $h_1=1/16, h_2=3/32$. Integrating their product and dividing by the second squared norm gives $u=7/[9(1+\lambda_2)]$, where $1.356903<\lambda_2<1.357041$ is certified by the original matching equations. The displayed ratio decreases on $0<u<1$ at fixed $0<g^2<1$. Substitution at both bounds gives the stated rational enclosure. The same normalized boundary Gram separates the fixed-angular-hat variant when its scalar frequency offset is accounted for. With just **one** responding mode, the response has rank one and $\eta=1$ on both fixtures whenever both returns are nonzero. [Original width certificate](certificate.json) · [Rational checks and host controls](terminal_ports.py)

## A finite send and a later read

Let $E_1<E_2$ be the common two-mode energies and use their midpoint as the carrier. Set $T=2π/(E_2-E_1)$. Send a unit-integral rectangular envelope during $[0,T/2]$ and coherently average with the same envelope during $[T,3T/2]$ in the carrier frame. The two modal frequencies in this frame are $\pm π/T$. Each picks up the same factor $-\mathrm{sinc}^2(π/4)=-8/π^2$ from the delay and the two windows. This proves $Y=-(8/π^2)CC^*$ at finite times. The carrier and gap are shared calibrations of the two fixed fixtures. The result concerns their driven two-mode dynamics. Propagation delay, modes above this span and a physical full-wave surface transducer would require a new analysis.

Numerical quadrature over the two congruent pads and integration of the matrix exponential give $T≈0.00784025$ in model time. Rows receive and columns drive, in the order (private, shared). The amplitudes below use unit source and receiver gains. Their absolute units follow the chosen area averages and unit-integral pulse.

| Fixture | Private ← private | Private ← shared | Shared ← private | Shared ← shared | η |
|---|---:|---:|---:|---:|---:|
| Cone | −180600.23 | −121543.82 | −121543.82 | −151707.83 | 0.539187065 |
| Matched flat | −180963.13 | −121568.77 | −121568.77 | −152242.97 | 0.536434471 |
| Flat with a changed inward shape | −186760.20 | −125679.92 | −125679.92 | −156858.47 | 0.539187065 |

The numerical replay integrates the profile norms in bulk to construct the model. Both transmitter and receiver operations in each trial take place entirely on the surface. The exact result is the rational bound above. The table gives numerical amplitudes and no noise or precision guarantee for an experiment. [Independent pulse replay](terminal_pulses.py)

## A single shared pad measures the mix of modes

Send the same pulse at the shared pad. Read that pad during $[T,3T/2]$ and $[3T/2,2T]$. Use a passive receiver, or repeat the preparation and send for each read. Let $w_j$ be the squared coupling of that pad to energy mode $j$. In the early window the two modes contribute with the same sign. In the later window their phases are opposite. The common envelope factor and the pad gain cancel from the power ratio, leaving $(w_1-w_2)^2/(w_1+w_2)^2$. The replay gives **0.1828934630** on the cone and **0.1786442711** on the original flat fixture. The private pad alone has the same normalized time history in both because its row direction and the generator already agree. What changes is the relative amount of each energy mode excited at the shared endpoint. [Exact timing bounds](terminal_timing.py) · [Independent time and area quadrature](terminal_pulses.py)

## A homogeneous flat rival with the same surface instrument

Keep the endpoints, Euclidean medium, surface-value coupling, both inward extents and the surface peak heights of both unnormalized profiles. Change the first cell’s inward shape from $1-v$ to $(1-v)(1+kv)$, where $v=n/h_1$ ranges from zero to one. Refit the four widths the original flat match was already free to choose. Some $-0.05<k<-0.03$ then gives the cone’s normalized overlap $G$, projected stiffness $A$ and relative pad weight $u$. The numerical fit gives $k≈-0.04305070$. The stronger rival uses one extra shape parameter.

Write $X,Y$ for the squared normal integrals of modes one and two and $Z$ for their cross integral. Direct integration gives $X=h_1(1/3+k/6+k^2/30)$, $Y=h_2/3$, and $Z=h_1(7/18+k/9)$. With $g^2=16/73$ and $u=24/73$, the private-to-shared width ratios $\lambda_1=Zu/(Xg^2)-1$ and $\lambda_2=Z/(Yu)-1$ fix the normalized overlap and the relative pad weight. The off-diagonal stiffness then fixes the angular energy once the common tangential energy is known. The two diagonal stiffness equations each give a value, $T_1(k)$ and $T_2(k)$, for that tangential energy. At $k=-0.05$ their difference lies in $[1.969,2.094]$. At $k=-0.03$ it lies in $[-4.062,-3.941]$. The functions are continuous on the bracket. The intermediate value theorem supplies a common solution. The checker gives the stiffness formulas, bounds denominators away from zero, and verifies positive widths, disjoint lobes and room for both pads. [Sign and support check](terminal_rival.py) · [Recorded bounds](surface-certificate.json)

Both dimensionless readings now agree **at unit gain**. For all absolute returns the statement includes calibration. Each boundary row on the flat fixture is a positive multiple of the corresponding cone row. A fixed gain per pad therefore aligns both its drive and its read. With the same $H$, the full response $C e^{-iHt} C^*$ then agrees at every time. The numerical gains in this construction are 0.98337006 and 0.98344484. At externally fixed unit gains the raw amplitudes still differ. This proof concerns the two-mode model.

The inverse-boundary result raised in the Claude session has a different data requirement. Joshi and Lionheart recover the Taylor series of a metric at the boundary from the full symbol of the Dirichlet-to-Neumann map for harmonic forms in dimension greater than two. A single averaged patch responding in two modes supplies much less information. That theorem leaves room for the explicit flat rival here. [Joshi and Lionheart, primary paper](https://arxiv.org/abs/math/9911212)

A subsequent homogeneous flat construction also matches the absolute rows at unit gain by preserving the angular mass and gradient integrals separately at each lobe. [Exact calibrated match](absolute-pads.md)

## Other ways to reproduce the two-mode returns

**Changing the local contact law suffices.** Keep the homogeneous flat profiles, bulk Gram and generator. At each flat pad use the average of $v+\beta\partial_n v$, where $n=(1-h-r)/2$ increases inward. This is a receiver on the surface with a one-sided normal derivative supplied by the model. It uses the adjoint contact for transmission. In this chart physical inward distance is $\sqrt{2}\,n$. The inward hats satisfy $\partial_n v_i=-v_i/h_i$ at the surface. Thus the shared row's relative weight becomes $t_F(1-\beta/h_2)/(1-\beta/h_1)$ and the private row still sees only mode one. For $a=t_C/t_F$, take

$$
\beta=\frac{a-1}{a/h_1-1/h_2}\approx-0.000703
$$

in the model coordinate units. Both resulting factors are positive. One positive gain at each pad now makes the two boundary rows identical to the cone rows. Since the generators also agree, **all** two-terminal drives and returns agree for the two-mode models, at every time. This rival uses a different receiver law. Its existence identifies what requires an independent calibration. An unrestricted two-mode table can copy the same matrices too. This equivalence is an instance of the distinction between observable input-output behavior and its realizations. [Kalman, Theorem 8](https://people.duke.edu/~hpgavin/SystemID/References/Kalman-JSIAM-1963.pdf#page=18)

The exact checker embeds the same two addresses on every registered lattice and tests this assigned table reading. The native lattice transport hosts have no continuum footprint trace or pulse Hamiltonian.

**Changing the material also suffices for these pads.** On the flat chart give the scalar field volume density $2W$ and gradient energy density $\mathrm{diag}(W,W,2/W)$ in coordinates $(s,n,x)$, with $W=(s-n)/q$. Use cone-coordinate profiles and the pulled-back boundary averages. These are exactly the cone's mass, energy and terminal integrals on the chart where $W>0$. This gives an inhomogeneous, directionally weighted rival. It says nothing about a globally regular medium through the axis. The observed gap therefore identifies the two specified fixtures under the declared value-only coupling. Establishing that a physical cell has this coupling and two accessible modes remains open.

## Replay

From the v5 root:

```sh
python3 arena/shared_setpoint/terminal_ports.py
python3 arena/shared_setpoint/terminal_pulses.py
```

The first command uses exact fractions and the checked input certificate. The second uses NumPy and SciPy. It reconstructs both flat fits, integrates the masses, stiffnesses, finite-area pads and finite time windows, compares two quadrature orders and verifies the same per-pad gains at three delays. The standard check runs the first command. The deep check also runs the second.

A [subsequent calibrated sub-pad reading](../../reviews/2026-12-04/aperture.md) separates both fixed flat fits. A [homogeneous flat profile with a second angular slope](../../reviews/2026-12-04/aperture-rival.md) recovers that ratio.
