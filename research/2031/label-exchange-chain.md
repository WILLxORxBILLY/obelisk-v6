# Which exchanges can reach the receiver?

## Experiment and two lemmas

All configurations are orthonormal assignments of six distinct labels to the fixed depths (2,3,4,5,8,9). At depth x a label y must satisfy x ≤ y ≤ ρx. The Hamiltonian H is the real, zero-diagonal, unit-weight adjacency matrix of legal single exchanges. The increasing configuration a and the configuration b obtained by exchanging its last two occupants are both legal. The diagonal projector P reads label 3 at depth 2. Write R(t) = exp(itH) P exp(−itH). The contrast is the expectation in (|a⟩−i|b⟩)/√2 minus the expectation in (|a⟩+i|b⟩)/√2, hence Δ(t) = 2 Im R(t)[a,b]. A signal means this function is not identically zero.

**Parity lemma.** Give each configuration its permutation sign relative to a and let D be the diagonal matrix of these signs. Each edge reverses the sign, so DHD = −H. Also DPD = P. Entrywise complex conjugation gives conjugate(R(t)) = R(−t) = D R(t) D because H and P are real. The signs of a and b are opposite. Thus conjugate(R(t)[a,b]) = −R(t)[a,b]. At each real t the contrast vanishes exactly when the cross term itself vanishes.

**Product lemma.** Suppose the sector graph is the Cartesian product of two graphs, the receiver is P₁ ⊗ I, and a=(x,y), b=(x,z) with y≠z. Unit adjacency gives H = H₁ ⊗ I + I ⊗ H₂. The terms commute, so R(t) = (exp(itH₁)P₁ exp(−itH₁)) ⊗ I. Its a,b entry contains ⟨y|z⟩ = 0. This proves all-time blindness even when the first factor has a changing reading. The original ρ=5/2 case has factor sizes 2 and 11.

The other certificate used here is a **label symmetry**: a permutation of the label names preserves the whole legal sector and P and exchanges a and b. It then commutes with H. Its values on the fully labelled configuration a uniquely determine the permutation: only the transposition of the final two labels can qualify. Unused raw eligibility may differ even when that transposition preserves every complete legal configuration.

## Proof for the 64 sets at ρ = 2

In the 294-set sweep defined below, a changing receiver requires both 3 and 4. The exchanged labels are legal at both final sites; within the sampled alphabet their raw depth sets differ only when u ∈ {9,10} and v ∈ {11,12,13,14}. Write the increasing assignment as (3,4,m₁,m₂,u,v).

Three cuts prove necessity.

1. If m₂ < 8, the final two sites must take u,v. They can freely exchange them, but no label can cross the cut after the fourth site. The graph is a Cartesian product and the receiver lies in the first factor.
2. If m₂ > 8, the first three sites can use only 3,4,m₁, since the largest of their upper bounds is 8. Those three labels fill those sites. The write occurs entirely on the other side.
3. If m₂ = 8 and m₁ ≥ 7, the first two sites can use only 3 and 4, since their upper bounds are 4 and 6. Again the write lies across a product cut.

In each cut both parts can be assembled independently, and every allowed edge changes just one part. The product lemma applies. The only candidates left have m₁ ∈ {5,6} and m₂ = 8.

**Sufficiency.** For every remaining choice, rank the six labels in increasing order. At site i precisely the labels of ranks j with |i−j| ≤ 1 are admissible. Thus every legal assignment is a collection of disjoint adjacent transpositions of the increasing assignment. Indeed, the first unaccounted site either retains its own label or takes the next one; in the latter case its own label must be at the next site. Induction gives the claim.

Represent the five possible adjacent exchanges by bits. A legal configuration is a five-bit string with no adjacent ones. Two legal strings are joined exactly when they differ in one bit: removing common dimers from two assignments leaves runs of alternating dimers, and a run with k dimers changes the occupant at k+1 sites. A single transposition changes just two sites, hence just one bit. Alternatively, examine a moved label: both swapped labels must be legal at both sites, so the sites must be adjacent, and their only two shared labels have those same two ranks. There are 13 strings. Here a=00000, b=00001, and P is one when the first bit is zero.

The following finite integer calculation proves nonvanishing for this single graph and hence for all 16 sets. Define N₀(x,z)=1[x=z] and Nₖ₊₁(x,z)=Σ_{w adjacent to z} Nₖ(x,w). For k=9 the ten values of Σ_{z:first bit zero} N₉₋ⱼ(a,z) Nⱼ(b,z), in order j=0,…,9, are

    15007, 11351, 10417, 9945, 9803, 9833, 9993, 10455, 11370, 15007.

Their alternating binomial sum is −945, the (a,b) entry of ad_H⁹(P), where ad_H(P)=HP−PH. The same recurrence at k=1,3,5,7 gives zero. Hence Δ(t) = −t⁹/192 + O(t¹¹). The replay computes this certificate both on the abstract bit strings and on every active label graph.

## The occupant chain

For the 64-set theorem the chain runs across the adjacent depth pairs

    (8,9) → (5,8) → (4,5) → (3,4) → (2,3).

In an active set, hold the other exchanges off when inspecting a link. At depth 8 the choice u versus v decides whether depth 5 can take its occupant (u ≤ 10 < v). At depth 5 the choice 8 versus u decides whether depth 4 can take its occupant (8 < u). At depth 4 the choice m₁ versus 8 decides whether depth 3 can take it (m₁ ≤ 6 < 8). At depth 3 the choice 4 versus m₁ decides whether depth 2 can take it (4 < m₁). Only the last exchange moves label 3 at the receiver. The five-bit rule states the full dependence in the presence of other exchanges: a bit can toggle exactly when its neighboring bits are zero. The three cuts above prove that a break in the required label ranges rules out a signal for every other member of the 64. The walk sum proves that the intact chain actually produces one.

**Necessary chain for arbitrary sectors of this label model.** Specify an elementary exchange by both its sites and its two labels. Its real symmetric partial-swap operator T exchanges the two configurations whenever those exact labels occupy those two sites and the result is legal, and is zero otherwise. H is the sum of these terms, each counted once. A nonzero contrast requires a chain from the elementary write exchange to an elementary exchange that changes P. Each consecutive pair shares one site, and firing the first term can change whether the second term with its specified occupants is enabled in some legal configuration.

To prove this, join elementary terms when their commutator is nonzero, and also join P to terms that fail to commute with P. Terms outside the component of P commute with P and with every term inside the component. Consequently their sum cancels from the conjugation defining R(t). If the write term T is outside, R(t) commutes with T and with I−T²+T. The latter is the unitary that executes this swap on its enabled subspace and fixes its complement. It interchanges the two preparations up to phase, forcing equal readings. Nonzero contrast therefore implies the stated path. Disjoint site pairs commute; terms on identical sites with different label pairs annihilate one another. For two noncommuting terms there is consequently one shared site and a nonzero ordered product on some basis configuration. Either order is available somewhere, by taking adjoints. For a firing of the first followed by the second, the occupant at the unshared site of the second is fixed. It needs one specific partner. The first exchange puts that partner in place, changing availability. Each link is an existence statement on legal configurations. A single trajectory need not fire the whole list in order. A path alone does not prevent cancellations or guarantee detection.

**Why the labels matter in the general statement.** If an arrow means that firing an unlabelled site swap changes whether *any* swap is possible at the next site pair, the directed-chain claim fails outside the 64. At ρ=9/4 on the original labels, the swaps reachable by this arrow from (8,9) are exactly (8,9) and (4,8); only (2,3) can change P. The replay enumerates each enabled move on all 18 configurations and compares every next site's swap availability before and after. There is a signal +t⁹/96 nevertheless. A swap may change which labels a subsequent move transports while leaving that site pair enabled.

## Complete case audit

At ρ=2, select all six-element subsets of {3,…,14} starting with 3, and retain those with legal a and b. A product witness uses two factors of at least two vertices and must have P on the first factor and a,b identical in that coordinate. Allowing a one-vertex factor would certify every constant receiver by definition.

| Exclusive outcome | Sets |
|---|---:|
| Both label symmetry and a compatible product | 162 |
| Label symmetry only | 48 |
| Compatible product only | 52 |
| Neither, identically zero | 16 |
| Neither, signal | 16 |

Every zero missed by the two mechanisms is

    (3,d,7,8,u,v),   d ∈ {5,6},   u ∈ {9,10},   v ∈ {11,12,13,14}.

These 2×2×4 cases all have P=I, as the first site must take 3. Each graph has five vertices, so a nontrivial product is impossible. The legal assignment (3,d,7,u,8,v) loses legality at depth 5 when u and v are renamed. There is no qualifying label symmetry. All blind cases with a varying receiver in this audit are covered. There are 210 effective sector symmetries, of which 178 already follow from equal raw depth sets. Using raw equality in place of sector symmetry gives the same list of exceptions here.

For the original six labels, each row below starts at its listed ρ and ends just before the next row. Both configurations first become legal at 8/5; the last row also covers the version with the upper bound removed. The last column is the first nonzero mass-contrast coefficient multiplying t⁹. A zero is an all-time result.

| Left endpoint | Label symmetry | Compatible product sizes | Contrast coefficient |
|---|---|---|---:|
| 8/5 | yes | — | 0 |
| 5/3 | yes | 2 × 2 | 0 |
| 9/5 | no | 2 × 3 | 0 |
| 2 | no | — | −1/192 |
| 11/5 | yes | 8 × 2 | 0 |
| 9/4 | no | — | +1/96 |
| 5/2 | no | 2 × 11 | 0 |
| 8/3 | no | — | +1/48 |
| 11/4 | yes | 13 × 2 | 0 |
| 3 | no | — | −1/10 |
| 11/3 | yes | 7 × 4 | 0 |
| 4 | yes | 15 × 2 | 0 |
| 9/2 | no | — | +1/4 |
| 11/2 | yes | 2 × 16 | 0 |

Thus no original-label interval has an unexplained zero. Breakpoints are exhausted by the ratios of a label to a site depth. For each active row the replay obtains its leading coefficient from integer walk counts and checks the order against the original commutator replay.

**Exhaustiveness of product testing.** Every graph tested is connected (checked by traversal). In a Cartesian product, opposite edges of each induced four-cycle have the same factor direction. Two incident edges of different factors lie in exactly one induced four-cycle, since its fourth vertex must change both coordinates. The checker joins all edges forced to share a direction by these rules. It tries every binary coloring of the resulting classes, assigning the a–b edge to the second factor. Components along each color give the putative other coordinates. A coloring is accepted only when the coordinate pairs are bijective, adjacency agrees on every pair of vertices with the Cartesian product of the projected graphs, the receiver is constant on each fixed-first-coordinate fiber, and a,b have the same first coordinate. Every compatible product induces a coloring tested this way; the four-cycle rules are pruning only.

[Exact replay](label_chain.py) · [Original experiment and symmetry lemma](returned-configuration.md)
