# Two cells sharing a setpoint

A round cone and a flat three-dimensional half-space give the **same two-cell port readings at every time** for the explicit profiles below. A binary position detector inside the bulk clicks with probability **3375/4096 on the cone and 0 on the fully matched flat fixture**. These statements concern the shared cell interface and a separate bulk instrument.

| Access and input | Quantity returned | Certified comparison |
| --- | --- | --- |
| Reciprocal footprint port, compact state `z ∈ ℂ²` | Complex pair `√G z`, or whitened cell probability `abs(z_i)²` | Exact tie on the full match, also under identical adaptive cell instruments |
| Interior position, normalized field `Qz ∈ L²(dV)` | Click if `abs(x) > 1/256` | Cone `3375/4096`, fully matched flat `0`. Keeping the original flat angular hat gives `3375/4096` on both |
| Interior position, same field | Click in the meridional slab `q+1/128 ≤ s ≤ q+1/64` | Cone `0`, either matched flat fixture strictly positive for every state |

The port cannot determine which of these two interior footprints realizes its measurements. Each spatial test adds a calibrated region and a measurement of the excitation's position there. The shared boundary point locates the peaks. Reading the spatial difference from that point would require a specified endpoint drive or detector. The [surface-terminal comparison](surface-terminals.md) gives two finite-pulse readings under reciprocal value coupling. A homogeneous flat rival with a different inward profile matches both readings using that same contact. A [flat construction with fixed absolute gains](absolute-pads.md) also matches every raw two-mode return. A separate [static experiment](../generated_setpoint/README.md) generates its profiles from the surface drive.

## Geometry, profiles and clock

At one common meridian the two cells have radial/vertical setpoint depths `(3/8,1/2)` and `(1/2,11/16)`. Their shared point `q=1/2` is the vertical setpoint of cell 1 and the radial setpoint of cell 2. The private depths are `p₁=3/8, p₂=11/16`. Write `D=1−h, s=(D+r)/2, n=(D−r)/2, x=qθ`, measuring angle from that meridian. The cone metric is `2ds²+2dn²+W²dx²` with `W=(s−n)/q` and volume `2W ds dn dx`. The flat control uses the same boundary coordinates and calibration at q, with `W=1` throughout.

With `t(y)=max(0,1−|y|)`, each footprint on `n≥0` is bulk-normalized from

```text
[t((s−q)/w) + t((s−p_i)/(λ_i w))] t(n/h_i) t(x/ℓ),
h_i = |p_i−q|/2.
```

The cone has `w=1/512, λ₁=λ₂=1, ℓ=1/16`. The admissible flat rematch varies `w, λ₁, λ₂, ℓ`. Both keep the two peak locations, equal unnormalized peak heights, continuity to the boundary, finite gradient energy and partner-scaled inward extents. These tent products realize v3’s profile assumptions and use its two-mode evolution. The four-bin energy comparison uses v3’s specific half-diamond profiles. The model uses unit gradient coupling and the same clock in model units. The v5 primitives alone specify neither the profiles nor the instrument. The two hosts here are continuum domains. The lattice hosts used for transport have no such continuum footprints or angular position instrument. [v3 profile hypothesis](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/canon/fields_and_state.md) · [Galerkin law](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/native-cell-profiles.md)

### What the overlap alone determines

For the broader family of nonnegative continuous profiles with the same two fixed peaks and inward extent, every overlap strictly between zero and one is attainable on either host. Positivity near the common peak gives a positive integral. Equality in Cauchy–Schwarz would make the two normalized profiles identical, which is incompatible with their distinct private maxima. To approach zero, keep the two private bumps and narrow the common one. To approach one, keep the common bump and narrow the private bumps. Adding a vanishing positive multiple of each original footprint preserves its support and the two equal peak heights before normalization. Continuous interpolation gives the intermediate overlaps. This construction places no common upper bound on gradient energy. The simultaneous stiffness match below concerns a specified pair of profiles.

## Why the port ties

Let `B : ℂ² → L²(dV)` have the normalized footprints as columns. Their Gram is `G=B†B`, with diagonal ones and positive off-diagonal `g` satisfying `g²=16/73`. Thus `Q=B G^(−1/2)` is an isometry. The paired preparation is `(Qz,z)/√2`. The exterior drive `u` excites `Bu`, which has compact coordinates `Q†Bu=√G u`. The raw return of the normalized interior state is `B†Qz=√G z`. Preparing native footprint i uses compact coordinates `z=√G e_i`. Preparing the orthonormal cell code uses `z=e_i`. The overlap generator is `√G`. The stiffness generator is `H=G^(−1/2) A G^(−1/2)` with `A_ij=∫∇φ_i·∇φ_j dV`.

For flat hats set `T=3/(2w²), N_i=3/(2h_i²), N₁₂=3/[h₁h₂(3−h₁/h₂)], E=3/ℓ²`. Integrating the squared hats and their piecewise constant slopes gives

```text
g² = g₀² / [(1+λ₁)(1+λ₂)],             g₀² = 49/54,
A_ii = T/λ_i + N_i + E,                A₁₂/g = T + N₁₂ + E.
```

Only the shared lobe contributes to the cross term. For cone target `A*`, define `a_i=A*_ii−A*₁₂/g−N_i+N₁₂` and `K=g₀²/g²`. Setting `λ_i=T/(T+a_i)` matches the differences `A_ii−A₁₂/g`. The remaining Gram equation is

```text
(4−K)T² + (2−K)(a₁+a₂)T + (1−K)a₁a₂ = 0.
```

The rational checker proves that the leading coefficient is negative, the constant positive, and the unique positive root lies in `(836.60,836.79)`. It verifies positive denominators and disjoint private/shared supports. The resulting widths are approximately `w=0.04234120, λ₁=0.75651008, λ₂=1.35697270`. The witness uses the exact root.

- **Fixed angular energy.** For the original angular hat, flat angular stiffness is `768G` for every meridional width. For cone cell 1 the ratio of angular energy to 768 is at least `1024/729`, by Jensen's inequality applied to `1/W` under the flat squared profile. Holding all cone profiles fixed and restoring the inverse angular metric changes its native timed read in the numerical control (0.144606 to 0.165356 at the common time `π/(4Ω_control) ≈ 0.00649380713`). After the three meridional widths are rematched, keeping the angular hat fixed gives `A_flat−A*=(768−E*)G`. Autonomous normalized state probabilities agree for every time. A coherent external phase reference could measure the scalar energy offset.
- **Rematched angular energy.** Set `E*=A*₁₂/g−T−N₁₂`. The checker proves `393199 < E* < 393201`. The flat angular half-width `ℓ=√(3/E*)≈0.00276219` gives exact agreement of the full stiffness and Gram, hence of both compact generators. The individual angular contributions differ. For identical compact instruments, equality of the initial compact state and drive gives identical outcome probabilities and conditional compact states. Induction over the common outcome history gives identical transcript distributions, including adaptive repetitions. This statement compares the same cell operations on the two hosts. [Paired interface](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/coherent-polar-bridge.md) · [Compact instruments](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/theory/dynamics/smooth-profiles-and-paired-code-interface.md)

## Why one spatial bit separates the fixtures

For a region R, the added binary effect on the compact state is `Q†1_R Q`. The marginal in `x` factors for every state in the span because both cells on each host use the same angular hat and the volume weight is independent of angle. Its squared-hat tail beyond distance `d<ℓ` is `(1−d/ℓ)³`. At `d=1/256` this gives `(15/16)³ I` on the cone. The fully matched flat hat ends before the threshold, giving zero there. The quoted probabilities condition on a normalized interior excitation. For a detector acting solely on the interior sector of the unconditioned paired state, multiply both by 1/2.

The meridional slab misses all cone lobes and lies wholly within the flat shared lobe, away from both private lobes. Its fraction of shared squared tangential mass is

```text
β = [(1−1/(128w))³ − (1−1/(64w))³]/2.
```

In normalized native coordinates the diagonal detector entries are `β/(1+λ_i)` and the cross entry is `βg`. For either flat match the checker brackets the native click probabilities at 8.2–8.4% and 6.1–6.3%. The generalized eigenvalues relative to G are in (0.55%, 0.65%) and (9.6%, 9.8%). The positive lower eigenvalue covers every superposition and every time. Other flat profile families or more cells would require their own comparison.

## Replay and evidence status

From the repository root run

```sh
python3 -B arena/shared_setpoint/check.py
```

The standard-library checker recomputes the certificate. The recorded run includes input and output hashes. [Certificate](certificate.json) · [Verification manifest](manifest.json) It computes the cone mass and meridional stiffness by product Simpson integration at the tent breakpoints. Common volume and angular normalization factors cancel. The polynomial integrands have degree at most three per coordinate. The reciprocal angular weight uses its affine expansion about each rectangle midpoint `m`. Its exact remainder `(W−m)²/(m²W)` has rational lower and upper bounds since `W>0` on support. The implementation subdivides each normal interval into 64 pieces and rounds the resulting stiffness bounds outward. Rational polynomial sign tests then certify the exact matching widths and detector effects. [Quadrature](cone.py) · [Match and detector checker](check.py)

For an independent numerical replay, run the following with NumPy and SciPy installed. The first command also independently checks 30 Gram entries using standard-library fractions.

```sh
python3 -B arena/shared_setpoint/profiles.py
python3 -B arena/shared_setpoint/replay.py
```

The second command compares 16- and 32-node Gauss rules, checks the fixed-profile angular intervention, integrates the rematched flat profiles, and compares both projected readouts with matrix exponentials. The all-time equality follows from the matrix identities above. Provenance is the final flat-match and spatial-readout evidence in the archived `shared-setpoint-overlap` experiment, session `01a20bc4-e1a8-7852-9c29-92d555cedf49`. This port replaces the original Arb feasibility check with rational enclosures. Status is a reproduced, certified two-fixture comparison under the stated law, with a hand proof of the port equivalence. V5 adoption of a physical endpoint-to-bulk instrument remains open.
