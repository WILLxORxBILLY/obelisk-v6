# Obelisk 2031 · Which relations can a field reveal?

Research brief, 5 December 2026. The eight-endpoint results below are exact finite-model calculations from this investigation. The two-field interpretation, the rule for contact, and the proposed 2031 system have different evidentiary status.

## The research target

An observer can act at a few endpoints. Two preparations agree locally and differ in how their endpoints are paired. Which unobserved interventions can the observer predict? Which predictions are impossible even with unlimited observation time? How much access, energy, time and calibration separate the two regimes?

The ambitious application is a research system that can choose where to investigate a network of relations, predict the outcome of a new intervention, and say which alternatives its evidence leaves unresolved. Obelisk already has a reason to demand the last part: its earlier fifteen-write prediction succeeded on all seven connected hosts. Held-out prediction was real there, but the host identity remained ambiguous. The new objective is a certificate for both the prediction and its limits, with the cost of obtaining it included. [Existing v5 experiment](/Users/will/Developer/obelisk-v5/OPEN.md:20)

## What the literature changes

| Problem | Strong precedent | Consequence for Obelisk |
|---|---|---|
| Local detection of a hidden relation | Gessner et al. detected initially inaccessible correlations through local operations and subsequent dynamics in a trapped-ion experiment. Four-spin valence-bond resonance has also been prepared and measured experimentally. | Converting hidden correlations into a local signal has precedent. The opportunity is to predict exactly which setpoint relations can be distinguished at which exterior ports under a fixed contact rule. [Local detection](https://arxiv.org/abs/1311.4489) · [Plaquette experiment](https://doi.org/10.1103/PhysRevLett.108.205301) |
| Learning from a few probes | Burgarth and Maruyama recover couplings through a gateway under known topology and an access condition. Chen, Cotler and Huang give generic positive single-site results for structured thermal Hamiltonians with a residual inversion symmetry. Algorithms with wider control can even learn unknown interaction structure. | State the access model and its exact symmetries before claiming geometry reconstruction. The task here varies the preparation under a fixed known Hamiltonian. Learning an unknown Hamiltonian is a different inverse problem. [Gateway identification](https://arxiv.org/abs/0903.0612) · [Quantum probe tomography](https://doi.org/10.48550/arXiv.2510.08499) · [Structure learning](https://arxiv.org/abs/2405.00082) |
| From an interaction to a cone and back | Wilming and Werner connect short-time commutator bounds to the spatial decay of bounded-body interactions on specified sites. Szigeti et al. analyze graph-distance onset and interference in continuous-time quantum walks. | A light cone alone cannot recover the endpoints or the metric used in its statement. Reach of an operator, nonzero response in a particular state, and detectability with a finite number of preparations are three distinct questions. [Converse locality theorem](https://arxiv.org/abs/2006.10062) · [Short-time quantum walks](https://arxiv.org/abs/1905.03914) |
| Dynamics of admissible pairings | Dyer, Jerrum and Müller study the classical switch chain on perfect matchings and prove polynomial mixing on monotone bipartite graphs. With ordered depths, the board of allowed pairs in each row is an interval whose lower and upper ends move monotonically. | A constrained matching algorithm is a strong classical comparator. A mixing-time theorem on orthogonal matching configurations does not establish spin-exchange dynamics on overlapping singlets. [Switch-chain theorem](https://arxiv.org/abs/1501.07725) |
| Repeated writing, reset and memory | Operational tests of Markovianity use interventions, and experiments demonstrate that observed memory depends on which instruments are available. | Freeze the reset, the available controls, and the observation budget. A return after reset can witness history dependence under that instrument. Locating the memory uniquely in an interior field requires additional controls. [Operational Markov condition](https://arxiv.org/abs/1801.09811) · [Instrument-specific experiment](https://arxiv.org/abs/2003.14045) |
| How close this is to a live open problem | A recent Hamiltonian-certification paper asks about efficient certification through strictly local probes. Emergent Mind indexed that question explicitly. | A tractable contribution is an exact, robust criterion for a restricted family of ordered setpoint models. The finite example below does not settle general Hamiltonian certification. [Source paper](https://arxiv.org/abs/2603.29809) · [Indexed problem](https://www.emergentmind.com/open-problems/certification-from-strictly-local-probes) |

## A concrete result today

### Chosen model and instrument

There are four lower addresses, 8, 11, 17 and 22, and four upper addresses, 13, 19, 26 and 27. One spin-½ mode sits at each address. Connect lower x to upper y when x ≤ y ≤ 3x. A preparation is a product of four normalized spin singlets along a perfect matching of these edges. The six matching preparations can also be mixed with arbitrary classical probabilities.

Choose the exterior-accessible spin at address 8. In separate preparations rotate that spin about Z by +π/2 and −π/2. Let all allowed exchanges act simultaneously under H = Σ SWAP(x,y), with ℏ and each allowed exchange strength set to one. Measure Z at the same spin. Let C₈(t) be half the difference of the two mean readings, and cₖ(8) the coefficient of tᵏ. Use the same definition at another port when specifying its target response. This protocol requires an oriented, calibrated local control. A passive expectation at one site is always blind here: all preparations are global singlets, exchange commutes with simultaneous spin rotation, and the reduced state of one spin therefore stays I/2 before any control is applied.

The incidence board uses the ArkenOS aspect condition. Putting swaps on every allowed lower-to-upper edge is a **new model choice**. Its sites are endpoint spins. The ArkenOS upper-address swap theorem concerns admissible moves between cells and has a different operator domain. The spin Hamiltonian can evolve beyond the set of prepared product matchings. Depth addresses and coupling strengths are separately specified. No motion in a topological interior or dynamics confined to a smooth surface is assumed. [ArkenOS hypotheses](/Users/will/Developer/obelisk-v5/.arkenos/lemmas/locality/Cells.lean:124)

### First identity and its control

For a site i initially paired to p in a singlet product and a general real exchange H = Σ Jᵢⱼ SWAPᵢⱼ, Cᵢ′(0) = −2Jᵢₚ. Expanding the commutator i[H,Zᵢ] and differencing the two rotations leaves Σ Jᵢⱼ⟨XᵢXⱼ + YᵢYⱼ⟩. Both correlators are −1 for the singlet partner and zero for every other site. Thus the first response is identical for every admissible hidden pairing on a uniform board. Simply getting a response at a port reveals no particular pairing.

For one isolated exchange, evolving for t = π/4 gives the readout operator (XX+YY)/2 for the differenced experiment. It has mean −1 on a singlet and zero on I/4. Its absolute mean on separable two-qubit states is at most 1/2, by the Bloch-vector Cauchy–Schwarz inequality on products and convexity. This is a trusted-control calibration. A global classical simulator with access to the preparation can reproduce the input-output numbers.

### Remote sensitivity, cancellation and counterexample

Write a matching as the upper partners of lower sites in order. P = (13,19,26,27) and Q = (13,26,19,27). Both the observed spin 8 and its own partner 13 are untouched by this re-pairing. All single-spin marginals are identical. Nevertheless

- C₈ for P starts as −2t + (10/3)t³ − (29/15)t⁵.
- C₈ for Q starts as −2t + (11/3)t³ − (47/12)t⁵.

Move the first lower address from 8 to 8.5. Every edge survives and no edge is added, so all traces agree exactly with their original traces at all times. Moving it instead to 8.75 adds precisely the contact to 26. The Q-minus-P contrast now starts at (17/30)t⁵. Adding contact removed the cubic signal. Keeping the old graph and varying just this extra exchange strength g gives cubic coefficient (1−g)/3. The coefficient is a polynomial of degree at most three in g and was evaluated exactly at four distinct integers. Equal weights are therefore a real calibration condition. Small mismatch reinstates a cubic signal.

This example was found by exploring small boards and subsequently checked in full. It is an existence example. Its numerical addresses have no claim to fundamental status. Its construction directly predicts an effect of changing one edge, and equally directly predicts invariance under every deformation that preserves the weighted graph. A flat implementation of the same graph reproduces it exactly.

### A prediction and an impossibility on the same board

For the unmodified board, the six preparations fall into three classes under interchange of the upper sites 26 and 27. As seen by port 8 the classes have the following Taylor coefficients. Each row represents two preparations.

| Upper partners of one representative | c₃(8) | c₅(8) | c₃(17) |
|---|---:|---:|---:|
| 13,19,26,27 | 10/3 | −29/15 | 16/3 |
| 13,26,19,27 | 11/3 | −47/12 | 17/3 |
| 19,13,26,27 | 4 | −113/30 | 17/3 |

The determinant of the two row differences in the middle columns is 32/45. Thus they determine all three *class probabilities*. Linearity gives, for every mixture of the six preparations,

**c₃(17) = 307/64 + (9/128)c₃(8) − (5/32)c₅(8).**

This is exact three-class interpolation on an exhaustively enumerated board. All three class representatives were used to obtain the three affine coefficients. There was no held-out class, board or physical trial. The substantive checks are the nonzero determinant at port 8 and the symmetry of the port-17 target within each class. Port 17 is unmeasured in the input. Conversely, exchanging 26 and 27 preserves H and every operation confined to port 8. Preparations (13,19,26,27) and (13,19,27,26) therefore give identical data at port 8 for all times, even under adaptive port-8-only controls. Their c₃(26) values are 16/3 and 5. No amount of sampling at 8 resolves this particular target. Distinguishability of mixtures here refers to their operational class weights under the specified preparation promise. Arbitrary coherent superpositions or other initial states require a new analysis.

For a finite catalogue the general question is elementary linear algebra. Let columns denote preparations, rows denote calibration responses, and include a row of ones. A target vector is predictable for all mixtures precisely when it belongs to the row span. Otherwise a zero-sum null direction gives two probability distributions with identical calibration readings and different targets. For noisy data also compute the coefficient amplification or an optimization over the confidence region. Identifying classes with an unbounded number of ideal repetitions has little practical value if the smallest separating signal is tiny.

### Numerical practicality

A second calculation used dense Heisenberg commutators and matrix diagonalization in the four-up sector, independently of the integer state-vector Taylor implementation. For P versus Q on the old board, the finite-time port contrast is about 0.000314 at t = 0.1, 0.00430 at t = 0.5, and −0.0521 at t = 1. With the additional edge the three contrasts are about 0.00000540, 0.00525 and +0.0254. A later onset does not imply a smaller signal at all later times.

The two-class-difference calibration matrix for C₈ at times 0.1 and 0.2 has smallest singular value about 0.0000281. At 0.5 and 1 it is about 0.0213. Even the latter finite-time predictor for C₁₇(1) amplifies errors in its two input means with coefficients about 5.02 and 4.26. These are illustrative times and noiseless model values. No physical run, held-out geometry score, or sample-efficiency advantage was obtained.

## What deserves the next research cycle

1. **Classify predictions for ordered contact boards.** Replace enumeration by a criterion that takes admissible endpoints, the couplings, the allowed interventions and the port as inputs. Return both the predictable responses and explicit indistinguishable preparations. Start with symmetries fixing the port, then look for indistinguishability beyond those symmetries. Compare against exact transfer-function and accessible-subspace methods. [System identification](https://doi.org/10.1109/TAC.2020.2973582)
2. **Freeze a blinded benchmark before additional fitting.** Use fresh boards and coupling perturbations. Hold preparation count, total evolution time, port access, pulse strength and timing resolution equal. Include no pulse, no contact, moved addresses with identical contact graph, one-edge changes, and an unconstrained flat implementation of each weighted graph. Compare an endpoint-only predictor, a degree-based predictor, a generic linear response learner, and the ordered-contact predictor. Score prediction intervals on untouched ports and false claims of distinguishability on twin ports. Success for the coordinate model would be a smaller calibration budget on new boards sharing its contact law. Any claim of a geometry-specific signal must survive the exact flat-graph equivalence by specifying an additional physical observable.
3. **Test the original two-field mechanism separately.** Use the established exterior-to-interior footprint B and its return B† in the existing write/reset protocol. Preserve the exterior access and matched sham/shifted-footprint controls. Ask whether any measurable exterior response retains a pairing difference after the reset and after changing the preparation locations. The spin example establishes a method for designing that experiment. Its qubits do not implement that bulk. [Footprint coupling](/Users/will/Developer/obelisk-v3/theory/dynamics/coherent-polar-bridge.md:29) · [Port factorization theorem](/Users/will/Developer/obelisk-v5/Obelisk/Bridges/SetpointSignal.lean:22)
4. **Evaluate the fermionic proposal on equal terms.** Compare fixed-parity Majorana pairings under explicitly even operations and a declared bosonic readout. Specify what boundary quantity is measured. Use a covariance-matrix simulator as the baseline wherever quadratic dynamics and Gaussian preparations suffice. The matching angles alone provide no evidence of a dynamical advantage. A SymTFT description earns a further test when it predicts a gluing or deformation invariant that these controls cannot explain. [Fermionic linear optics](https://arxiv.org/abs/quant-ph/0404180) · [Symmetry TFT and charges](https://arxiv.org/abs/2305.17159)
5. **2031 application criterion.** In a research or ontology graph with sparse costly interventions, conceal which endpoints were assigned together and which edge changed. Train on permitted interventions, predict returns at held-out sites and nominate the next observation. Compare against ordinary graph active learning at equal information and cost. Insist on a counterexample whenever a prediction is declared impossible. A quantum advantage, topology of the interior, and advantage for real research decisions each require separate evidence.

## Provenance and reproduction

alphaXiv surfaced the converse Lieb–Robinson result and supplied its paper text. The Emergent Mind API supplied paper searches, the switch-chain and instrument-specific memory leads, and a reference-backed strictly-local-probe certification problem. Undermind completed a dedicated search on restricted probes and re-pairings. The research contribution above is a checked model calculation and a proposed experimental program; the search establishes no priority claim. [Undermind report](https://app.undermind.ai/projects/57d91100-ac42-4f9b-a1cd-8143dde1ca9b?path=/Inferring%20hidden%20pairing%20dynamics%20from%20restricted%20probes)

Run `python3 check_pairing.py` for exact integer/Fraction calculations and `python3 independent_check.py` with NumPy for the separate dense check. [Exact checker](check_pairing.py) · [Dense checker](independent_check.py) · [Saved output](verification.txt)
