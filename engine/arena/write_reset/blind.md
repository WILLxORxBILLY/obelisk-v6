# What one unwritten cell can recognize under blind source mixing

The fixed write/reset experiment supplies mean return powers for two different preparations. Could a cell recognize the finite host if it never saw a pure preparation or a calibrated amplitude? In this protocol it can discriminate the specified equal-half cone from each of the seven other fixed hosts using four ticks. The integrated-area version of the same cone gives a different answer. This is sensitive to the surface convention. [Forecast and quartet choices](blind-contract.md) · [Certificate](blind.json)

Let rₜ=(Pₜ,Qₜ) be the two pure *mixture-protocol* powers (one cell activated per trial). The two experimental batches each choose between those preparations at a different unknown probability. The probabilities and batch intensities are fixed across the four observations. Allow each tick or receiver its own positive gain, common across the two batches. The observed row is gₜ rₜ A. Here A is a common nonnegative invertible two-by-two matrix, whose columns combine mixing fractions and positive batch intensities. Dividing out retained energy separately in each pure preparation is also a common diagonal right action. Keep the clock origin, receiver labels, order, linearity in trial probabilities, and a known or subtracted zero background.

For four ordered nonzero projectively distinct rows write [ij]=det(rᵢ,rⱼ). Then

    C = [13][24] / ([14][23])

survives any such recalibration. The [Lean bridge](../../Obelisk/Bridges/BandIdentity.lean) proves the determinant identity. Each bracket acquires gᵢgⱼ det(A) and every factor cancels. For zero or repeated projective rows retain the zero mask and coincidences. For four distinct points C is a complete invariant under the larger projective group: three points uniquely specify a projectivity, and C fixes the fourth. On the physical positive mixture class, an invariant mismatch suffices for exclusion. A projective match need not provide admissible nonnegative mixing. This is the classical projective cross-ratio applied to *two batch powers per observation*. Unlike the earlier two-pad gain ratio it tolerates unobserved mixtures between the two preparation types. [Projective invariant, §7.2](https://users.cecs.anu.edu.au/~hartley/Papers/stockholm-workshop/final/esprit94.pdf#page=21) · [Earlier two-pad returns](../shared_setpoint/surface-terminals.md)

| Host | Unwritten cell 12, sector 0, ticks 1–4 | Tick 1, cells 12 and 34 in sectors 0 then 1 |
|---|---:|---:|
| Equal-half cone | −1.538176 | 1.755385 |
| Integrated-area cone | 0.112266 | 0.346746 |
| Folded weighted table | 0.369401 | −0.057099 |
| Flat meridian | 0.269370 | A,A,B,B |
| Cylinder | 0.136117 | A,A,B,B |
| Ordered table | 1.386885 | A,A,B,B |
| Half-diagonal ordered table | 0.269370 | A,A,B,B |
| Null | A,A,A,A | A,A,zero,zero |

A and B indicate distinct nonzero projective rows within that host. Rounded values are for display. The code tests exact rational powers and archives one-millionth enclosures. Both quartets and the clock were fixed before computing these coordinates. The temporal cross-ratio is negative on just the equal-half cone; the spatial ratio exceeds one on just that cone among four-distinct configurations. Thus each protocol alone separates that host from the rest of this arena. The flat meridian and half-diagonal table even match the eight listed observations in raw powers. The independent referee replayed the base walk and computed both classifications. [Replay](blind.py)

Holding the physical aperture and read times fixed, both temporal cone ratios are positive at 8, 16 and 32 bins. Neither quartet meets the forecast’s convergence and control-separation tests. [Refinement and signed brackets](refinement.md)

There is no uniform protection from noise. For any positive-sum row (P,Q), use batch fractions (1±ε)/2 and row gain 2/(P+Q). Each observation is then 1±ε(P−Q)/(P+Q). As ε approaches zero, full-rank physical mixing brings the cone and weighted table arbitrarily close to the same data at these observations. A finite-sample identification needs a quantitative lower bound on preparation contrast and measured-power precision.

There is also no identification against arbitrary dynamics. At a fixed real scalar receiver the four single-write amplitudes a,b,c,d obey a+b=c+d whenever the coherent swap is invisible **in amplitude**. Its mixture power contrast is then (a−c)(a−d) by direct expansion. Conversely a table of read rows (√P,−√P,√Q,−√Q) can realize any prescribed pair of nonnegative mixture powers at each indexed observation and preserve the coherent tie. This construction grants the rival a fitted read per observation. It establishes what these measurements alone leave unidentified. The [emittance calculation](emittance.md) takes a different route by fixing the structure of the source and allowing the interior transfer to vary.
