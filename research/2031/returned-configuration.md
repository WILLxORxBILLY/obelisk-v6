# An exchange that returns the complete label-configuration distribution

## Which configuration returns?

November's state canon (§2.1–2.3) allows relations among sites and between fields to be expressed in a configuration. Its measurement canon (§2.4, §3.1–3.6) takes configuration as the argument of an unspecified drawing S and defines G = vol(S) − π/3. V5 identifies a cell with its two setpoints at fixed meridian. It supplies several instruments, including role-weighted endpoint totals, containment bands and arrivals indexed by bin and separation. Decisions 11 and 12 on main (cfbdb4f) keep the choice of joint access open.

In the earlier sixth-site example, the full joint label laws differ at the instant of return: knowing both the placement of 5 at depths 4/5 and the placement of 9 at depths 8/9 distinguishes them. The present experiment matches even the law of the complete assignment of labels. If the expressed configuration is that law, this is exact configuration return. A realization can instead express the phase of the joint amplitude. Its configuration then differs. If the returning configuration is required to be a single definite label configuration in this model, its Hilbert subspace has dimension one. All density matrices with probability one there are the same rank-one projector, so no later common probe can distinguish them. A return to one definite configuration with a distinct trace requires another degree of freedom.

## Exact write and read

Fix depths (2,3,4,5,8,9), upper labels (3,4,5,8,9,11), and one meridian. Dividing all bin labels by 11 puts the addresses inside the v5 range 0 < x ≤ y ≤ 1. The aspect law further requires y ≤ ρx. Each legal permutation of the upper labels is one orthonormal basis configuration. Let H be the real adjacency matrix for unit-amplitude, zero-diagonal exchanges of any two upper labels preserving legality. Fix the two legal configurations

    a = (3,4,5,8,9,11)
    b = (3,4,5,8,11,9).

Addressable coherent contact at the last two sites is an extra control. Use the exchange generator J on those sites for the label pair 9,11. On the indicated two-dimensional invariant subspace it exchanges a and b. The initial π/4 pulse exp(−iπJ/4) on a prepares ψ₋ = (a − ib)/√2. A further π/2 pulse takes ψ₋ to ψ₊ = (a + ib)/√2 up to an irrelevant global phase. Each pulse uses positive duration. During the second pulse the occupation changes and then returns. At both endpoints the law assigns probability 1/2 to a and b and zero to every other complete configuration. If waiting times must match in two arms, isolate the storage with zero Hamiltonian for the sham write. This control and the amplitude isolation are choices.

Evolve both with the same exp(−itH), with ℏ and exchange amplitude set to one. Use unit mass per occupied cell. Let P be the mass at the address (2,3). A state contributes to P exactly when its first upper label equals 3. For the state law at the end of the probe, let e denote the expected address table. V5's arrivalBy(kappa) at bin 2, separation 1 is exactly pX·e(2,3): there is no occupied radial bin below 2 and the offset-zero arrival of a length-one cell carries pX. This is an end-of-probe sampling protocol, with the v5 linear arrival map applied to the sampled table. The arrival step and the Hamiltonian duration are different parameters. For balanced shares pX=pD=1/2 you read P/2. If total mass is normalized to one across all six cells, divide every mass and arrival below by six. The companion Lean file checks the arrival identity over Rat. The same finite-sum identity holds over the reals by direct evaluation. A joint cell read of massAt(2,3) or its four-band formula in BandInversion.lean gives P directly when the instrument permits it.

## How the ninth-order signal is certified

For M(t) = exp(itH)P exp(−itH), the first preparation minus the second has reading 2 Im M(t)[a,b]. The exact integers ad_H^k(P)[a,b] at odd k = 1,3,5,7,9 are 0,0,0,0,−945 at ρ = 2. This gives −t⁹/192 + O(t¹¹) for mass and −t⁹/384 + O(t¹¹) for the balanced arrival. At t = 2 the absolute mass difference is in (0.112077,0.112078). The replay verifies the first nonzero coefficient both by nested commutators and by two-sided walk counts. The fixed-time interval uses rational arithmetic through order 120 and the unitary Taylor remainder bound 2(2t‖H‖)¹²¹/121!, with ‖H‖ ≤ 5. The absolute truncation error is below 10⁻⁴³. This is a model signal, with no estimate of an instrument's detection floor.

An exact description of the retained degree of freedom is possible here. Every exchange changes permutation parity. With parity operator D, we have DHD = −H and DPD = P. Reality gives conjugate(M(t)) = M(−t) = D M(t) D. As a and b have opposite parity, M(t)[a,b] is purely imaginary for every t. This argument works for every real diagonal reading. On states supported on a and b with fixed populations the only potentially consequential coordinate for these reads under H is Im σ[a,b]. The active arrival proves it is sufficient and observable on this family. The real part is invisible to all such reads for every t. The sign of this imaginary component uses the convention H[a,b]=+1. Equivalently one can report the oriented probability current 2 Im(H[a,b] σ[b,a]). This is unchanged by independent basis rephasings. Applying complete configuration dephasing at return makes the two states identical. A channel multiplying their off-diagonal difference by λ multiplies their entire later contrast by λ.

## Which part comes from the added law?

For this entire fixed-label sector the radial mass at each bin is fixed by the site list and the vertical mass by the label multiset. Thus every role-weighted endpoint-total operator acts as a scalar. It stays blind under every unitary on the sector. A passive read of both marginals still ties after the common probe. The aged address table itself has changed and the joint or arrival read accesses it.

### Label-exchange symmetry lemma

For a label v, let L(v) be the set of depths x at which v is legal. Let τ exchange two labels and let its global action permute the legal configurations. Equality of their legal-depth sets is sufficient for that action to exist. Assume the receiver P is invariant under the relabeling. This holds for the (2,3) receiver when τ exchanges 9 and 11.

**Lemma.** If b = τa, then the two preparations (|a⟩ ∓ i|b⟩)/√2 have identical receiver readings for every real t under the unit-weight exchange Hamiltonian.

**Proof.** U|s⟩ = |τs⟩ defines a permutation unitary on the orthonormal configuration basis. Relabeling commutes with each transposition of sites, so adjacency and its unit weights are preserved. Thus U commutes with H. Receiver invariance gives U†PU = P, hence U also fixes exp(itH)P exp(−itH) under conjugation. Since τ is an involution, U exchanges the two preparations up to global phase. Their expectations agree for every t. A receiver that singles out an exchanged label would need its own invariance check. ∎

| Legality | Depths admitting just one of 9 and 11 | Configurations | Leading mass contrast, ψ₋ minus ψ₊ |
|---|---|---:|---|
| ρ = 2 | 5 admits 9 only | 13 | −t⁹/192 |
| ρ = 11/5 | None | 16 | identically zero |
| ρ = 9/4 | 4 admits 9 only | 18 | +t⁹/96 |
| No aspect bound | None | 32 | identically zero |

The depth test correctly classifies these four cases. The two signs come from the commutator calculation. The lemma alone predicts neither sign.

### Converse test

**The converse fails with the original labels and a receiver that changes over time.** Set ρ = 5/2. Depth 4 admits 9 and excludes 11. In fact (3,4,9,5,8,11) is legal and globally exchanging 9 and 11 makes it illegal. Nevertheless both preparations give exactly cos²(t) at the (2,3) receiver.

To see why, label 3 can occupy only the first two sites, and those sites have identical allowed labels {3,4,5}. Specify a configuration by the side holding 3 and the ordered sequence of the other five labels after deleting 3. Either side is possible for each of 11 such sequences. The only exchange moving 3 switches sides without changing the remaining sequence. Every other allowed exchange acts on that sequence in the same way on either side. In these coordinates H has blocks [[K,I],[I,K]], and P has blocks [[I,0],[0,0]]. Both preparations start with 3 on the first side. Their common probability of finding it there at t is cos²(t), whatever happens to the five remaining labels. This proves blindness even though global relabeling fails.

**All aspect ratios for the original labels.** Both preparations are legal from ρ = 8/5 onward. The contrast is nonzero as a function of time exactly on these intervals:

    [2,11/5), [9/4,5/2), [8/3,11/4), [3,11/3), [9/2,11/2).

Each active interval begins at Taylor order nine. The replay tests each breakpoint y/x for the six fixed depths x and labels y above the minimum feasible ratio, including that minimum. Since legality uses y ≤ ρx, each graph is fixed from its left breakpoint up to the next. The last graph also represents no aspect bound.

**More label sets, same receiver.** At ρ = 2 take every six-element subset of {3,…,14} with smallest label 3. Use its increasing assignment as a, exchange its last two labels to obtain b, and retain cases with both assignments legal. This gives 294 sets.

| Legal-depth sets of exchanged labels | All-time zero, constant receiver | All-time zero, nonconstant receiver | Nonzero contrast |
|---|---:|---:|---:|
| Equal | 88 | 90 | 0 |
| Different | 52 | 48 | 16 |

All 16 detected contrasts first occur at order nine. Among the ten sets that still exchange exactly 9 and 11, two give a signal, four have a constant receiver, and four have a nonconstant receiver with identically zero contrast. For example, on (3,4,7,8,9,11), the first two sites must hold 3 and 4. They can exchange with one another but neither can exchange with the other four sites. The receiver again reads cos²(t) on both preparations. Here too the global relabeling fails on an actual configuration: (3,4,7,9,8,11) is legal and its relabeling is illegal.

**Exact zero test.** For N legal configurations, the generator O ↦ i[H,O] acts on a real space of Hermitian matrices of dimension N². Cayley–Hamilton gives a recurrence for the sequence of contrast derivatives. Vanishing through order N²−1 therefore implies vanishing at every order and, by analyticity, at every time. For these real H and P the even derivatives of the contrast vanish automatically. The replay checks the odd orders by integer matrix arithmetic where neither the relabeling lemma nor a constant receiver already proves blindness. Counts in the table apply to the specified label sets and preparation rule.

The [occupant-chain proof and complete product audit](label-exchange-chain.md) classify the 64 varying-receiver cases with unequal raw legal-depth sets, all 294 sets, and every original-label aspect-ratio interval.

## What this identifies

A single transition kernel on complete classical label configurations sends equal input laws to equal output laws under a common intervention. The active example rules out every such description of this protocol. A classical description retaining a hidden current or a real wave amplitude can reproduce it. For example writing ψ = u + iv gives the real equations u' = Hv and v' = −Hu. A graph with exactly the same exchange matrix and receiver also reproduces all the data.

If Cfg is the full occupation law, any drawing from that law gives the same instantaneous gap at the return. The later arrival has a certified difference. To infer a later geometric gap contrast one needs a drawing that distinguishes the two evolved configurations. The November requirements allow the constant drawing S=C, which keeps G zero throughout. As an explicit compatibility example, let Cfg include p=e(2,3), and let S be the cylinder of height one and squared radius 1+λp/π for a fixed λ>0. It contains every legal address and C, and gives G=2π/3+λp. The two drawings make the indeterminacy of a gap claim exact. This cylinder is a countermodel construction, with no proposed physical status. The six-site Hamiltonian has no separate interior or reset channel. An attribution of this trace to the interior field, or of this arrival to contact across Γ, requires such a channel and its controls.

Artifacts: returned_configuration.py checks the finite Hamiltonians; ReturnedArrival.lean proves the receiver identity against the checked-out v5 library. The computation is external to the repository. No primitive, law or project decision was changed.
