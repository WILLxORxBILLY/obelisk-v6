# What a one-field rival can hide, and what calibration exposes

**Certified at four bins.** A connected table with one scalar temperature at each of the ten unordered addresses reproduces the sealed cone’s two-port response for **every time after launch** within the declared ±0.001 read-error bands. It retains all twelve faces, the clock, both terminal masses and the reciprocal drive/read rule. The construction varies internal heat capacities and positive conductances. Each cone convention has its own fitted table. Monitoring the whole thermal history, or choosing when to switch endpoints, cannot guarantee separation under the unit launch budget below. Independent measurement of the host's total accessible heat capacity changes the answer. [Follow-up forecast](all-time-forecast.md) · [Fit parameters](switched_graphs.json) · [Uniform certificate](switched.json)

## The complete switched response

Entries are dimensionless, with common scale D=16/15, the initial return of the pooled unit pulse. Every number in the three middle columns is an outward-rounded upper bound on the absolute difference between the two responses for **all t≥0**, including equilibrium. Reciprocal contacts give identical cross entries in either direction. Each pad can independently inject unit heat or read its volume-weighted mean temperature.

| Target | Private self | Cross | Shared self | Total fitted capacity |
|---|---:|---:|---:|---:|
| Equal-half cone | 0.0002021026 | 0.0001732205 | 0.0001371175 | 231/32 |
| Integrated-area cone | 0.0014438824 | 0.0002255643 | 0.0014380520 | 7200/961 |

Both pad capacities remain 3/8 and 5/8. A one-field vertex has a single temperature, so a receiver averaging two coincident traces with the prescribed shares reads that temperature. Independent trace-specific stimulation or measurement is outside this comparison. No edge has been cut: conductances relative to the native folded table range from approximately 0.1003 to 1.6942 in the equal-half fit and 0.3328 to 3.0042 in the integrated-area fit (rounded descriptions of rational parameters). These are heterogeneous passive tables. The unfitted folded table retains capacity 8 and fails the equilibrium test below.

For the equal-half candidate, least squares fit both self returns and the cross return on 80 logarithmically spaced times from 0.0001 to 1.5. The integrated-area fit also constrained the face multipliers to the interval exp(±1.1) and used 180 logarithmically spaced times from 0.00002 to 2.5. The verifier reads the stored rational parameters, checks that all masses and faces are positive, and bounds the continuous error independently of those fitting grids.

**Why this covers pulse trains.** Let K(t) be the normalized two-by-two impulse matrix and let ε bound every entry of its difference from the rival. Assume a cold start and any two signed input measures with total variation summed over both contacts at most one. Convolution bounds the difference at either receiver, for every time, by ε. Mixing outputs with coefficients of total absolute weight at most one preserves the bound. With errors bounded by ±0.001, predictions separated by at most 0.002 admit a common transcript; an adaptive policy receiving that transcript selects the same next input. This is a worst-case read-error statement. Independently averaging random noise, raising the heat budget, and driving the two sealed traces separately give different data.

## Equilibrium gives a sharp calibration test

The [next-run protocol](capacity-forecast.md) fixes an independent capacity measurement, deadline, gain and settling budget, and a weakly coupled ballast control before scoring.

**Proved on paper for the model, with exact four-bin fractions.** Let Vₑ,Vᵢ be the two sealed component volumes and pₐ the fraction of pad a’s impulse entering the exterior. The long-time matrix has entries
[
K_{ab}(∞) = [p_a p_b/V_e +(1-p_a)(1-p_b)/V_i]/D.
]
Every connected conservative rival with the same unit-gain contacts has the same value 1/(DV) in all entries, where V is its total capacity. At known native capacity V=8, this forces **15/128**. The cone values are:

| Cone convention | Private self | Cross | Shared self | Largest gap from V=8 |
|---|---:|---:|---:|---:|
| Equal halves | 10/77 | 10/77 | 10/77 | 10/77 − 15/128 |
| Integrated areas | 95/768 | 1/8 | 81/640 | 3/320 |

Both gaps exceed 0.002. This test requires calibrated total accessible heat capacity, absolute port gain and equilibration. Free internal rates prevent a universal deadline for equilibration. Reconstructing the cone by cutting the matched cylinder gives the same host. Its identical reading is an implementation check; the connected scalar table is the rival in this capacity test.

If V is free, a connected rival can match the equal-half equilibrium exactly. On the integrated-area cone the two exterior shares are 5/9 and 8/15. The equilibrium determinant is 1/32768. Even the best common constant leaves an entrywise error of at least half the range, **11/7680**. The best constant is **961/7680**. Together with the all-time upper certificate, this brackets the optimal worst-case switched error over connected ten-address tables with these calibrated ports between **0.00143229 and 0.00144389** (outward rounded). Thus the equilibrium obstruction alone nearly fixes the best attainable accuracy for this full transient experiment. A per-read bound below 11/15360 suffices to separate at least one equilibrium entry from any calibrated connected rival with free V.

## Exactly how many decays survive the pooled noise floor?

The equal-half cone has 19 visible modes in ideal arithmetic at four bins. Requiring a passive scalar exponential mixture to match both the initial value and equilibrium exactly, **three positive decay rates are necessary and sufficient** for uniform error at most 0.002. This counts distinct visible decay rates. The explicit reversible realization preserving all four physical trace volumes uses eight vertices. A minimum vertex count with prescribed ports has not been established.

**Lower bound.** Take q=10/77, a=117/500 and g(t)=q+a exp(−117t/5)+(1−q−a)exp(−897t/10). The residual g−h against the native pooled return has the following rigorous signs and lower bounds on its magnitude. The clock and pad calibration are the original ones; these additional reads were chosen to test model order.

| Time | 1/240 | 1/44 | 1/16 | 3/16 |
|---|---:|---:|---:|---:|
| Signed residual, outward consequence | >0.0025731 | <−0.0024035 | >0.0024932 | <−0.0024903 |

If any two-decay model with the same h(0) and q were within 0.002 at all four reads, its difference from g would have three distinct positive zeros between the reads and a fourth at zero. That difference has at most four distinct exponential terms because the equilibrium cancels. A nonzero sum of k real exponentials has at most k−1 distinct zeros: divide by one exponential and apply Rolle’s theorem to the derivative, which has one fewer term. Identically equalling g also fails. The four reads therefore exclude every calibrated two-decay mixture even at the stated per-read error. [Rational residual and modal replay](uniform_fit.py)

**Upper bound.** Rates 13.01559, 41.16020 and 105.20854 with weights 0.0610105, 0.3433310 and 1−q−0.0610105−0.3433310, plus the equilibrium atom q, give a uniform error below 0.000206165. The checker reconstructs the exact rational graph, confirms the annihilating polynomial and the four initial moments, and bounds perturbation to its stored decimal graph by 10⁻¹⁵ for every time. The original ten-vertex graph that fitted eight scheduled reads fails at 3/8192, when its absolute error already exceeds 0.002. Sampling between ticks changes which fitted model survives. [Eight-vertex graph](uniform_fit.json) · [All-time comparison and failing witness](all_time.json)

## How the enclosures cover unsampled times

The verifier constructs lower bounds to the heat matrix with positive uniformization terms and downward rounding. The exact matrix is stochastic, so the largest row-sum deficit bounds its max-norm approximation error. Each step propagates the prior error by contraction and adds its explicit rounding budget. For both port sources it tracks enclosures at the ends of dyadic subintervals. Self-adjointness and Cauchy–Schwarz bound each second time derivative by the arithmetic mean of the two self curvatures at zero. At positive t one also has λ²exp(−tλ)≤1/t². Linear interpolation adds at most the combined curvature bound times the squared interval length divided by eight. Beyond t=1, the heat operator minus the stationary projection is positive semidefinite. Each self residual decreases and bounds the cross residual by Cauchy–Schwarz. Adding the equilibrium mismatch certifies the entire infinite tail. A fresh reviewer checked the signs of the rounded bounds, the bilinear interpolation argument, the tail and the convolution budget. [Two-port verifier](switched.py) · [Pooled verifier](all_time.py)
