import ObeliskV6.Analysis.V1.TwoPartState

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/PixelNodes.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Pixels and nodes: coarse-graining a fixed lattice (candidate encoding)

Session 62d1a55c, 2026-11-11, **no tracker issue**: Will's rules for this line of work do not use
the tracker (the brief says so, as do the neighbouring modules `FixedCells`, `ConeField`,
`TwoPartState`). Results: `records/runs/20261111-pixel-nodes/lean-RESULTS.md`. Outside the build
root (`Obelisk.lean` does not import it): build it with `lake build ObeliskV1.PixelNodes`; axioms in
`check/PixelNodesAxioms.lean`. Builds on `TwoPartState`, `ConeField`, `FixedCells` (imported, none
edited). Nothing here is adopted; nothing here is theory text.

## What is Will's

* `dec-20261111-pixels-and-lattice-nodes`, a statement he is **considering**, not a ruling:
  [the owner's words; kept in the source repository]
  Nothing is renamed: the existing names (`FixedCells`, cell, place) stay. In the prose below
  "pixel" means **pixel (the word he is considering for cell)**: one label of a fixed lattice, a
  fixed place (W-090: [the owner's words; kept in the source repository]). A **node** is a cluster of pixels.
* An earlier statement (not a ruling): the formula [the owner's words; kept in the source repository].
* The inclusion bar (`dec-20261110-inclusion-bar-hypothesis-testable`): so every definition below
  says ADDED candidate encoding, adopts nothing; the hypothesis it encodes (or [the owner's words; kept in the source repository]); and what would test it.
* The approved text says [the owner's words; kept in the source repository]. **A node is not an
  agent**; nothing here identifies agents with pixels or with nodes.
* The angle test from A is out (W-091): nothing here uses `Interior.pair`, `fromA`, `pairGen`,
  `resultant` or any dual interior. No term is named "distance".

## What is the agent's (ADDED candidate encodings)

The coarse-graining is a map `c : P → N` from pixels to nodes (its fibres are the partition); the
block of a node is the finite set of its pixels (`block`). An aggregation rule (`Agg`) turns the
values on a block into a node value; the node state is the aggregation of the pixel states
(`nodeState`). Candidates: sum (`aggSum`), mean (`aggMean`), max (`aggMax`), majority for
two-valued states (`aggMajority`), and a threshold-majority for real states (`aggThreshold`).

## Results (plain words; section numbers are the file's)

1. **The linear law commutes with sum and mean.** If every pixel follows the same linear law
   `next = a·state + b·field`, the node sum follows that same law with the summed field
   (`sum_commutes`), and the node mean follows it with the mean field, for blocks of any sizes
   (`mean_commutes`). With the summed field the mean follows the law with `b/m` in place of `b`
   when every block has `m` pixels (`mean_summed_field`): the [the owner's words; kept in the source repository]
   with the summed field needs equal block sizes. Specialised to `ConeField`'s response at fixed
   places (`cone_response_sum_commutes`, `cone_response_mean_commutes`). A constant term in the
   law survives the mean but is multiplied by the block size in the sum (`affine_sum`,
   `affine_mean`). Packaged as [the owner's words; kept in the source repository] (`HasNodeLaw`, `sum_hasNodeLaw`,
   `mean_hasNodeLaw`).
2. **When no node law exists.** Two pixel histories under the same field, with the same node
   state at moment 0 and different node states at moment 1, rule out every node law in terms of
   the node state and any reading of the field (`not_hasNodeLaw_of_split`). Witnesses, on a
   lattice of two pixels in one node: the linear law with the threshold-majority aggregate
   (`threshold_no_node_law`) and with the max (`max_no_node_law`); a threshold pixel law with the
   sum (`nonlinear_sum_no_node_law`); a linear law whose coefficient differs between pixels, with
   the sum (`heterogeneous_sum_no_node_law`); and a two-valued switch-on law with the majority
   (`majority_no_node_law`).
3. **Two-part state under aggregation.** A node's aggregate of lasting parts can change only if
   some pixel of its block changes its lasting part, for every aggregation that reads only the
   block (`node_change_needs_pixel_change`, `node_lasting_change_needs_pixel`). Witness: on any
   finite lattice, any coarse-graining, at any node with a pixel, every pixel following the
   `TwoPartState` witness law; the node's summed fast part grows without bound and every
   aggregate of lasting parts never changes (`node_excited_without_updating`). Converse witness:
   a node whose threshold-majority of lasting parts flips while its summed fast part stays within
   `2` (`node_flips_bounded`). Caution: summing fast parts can hide excitation; a pixel excited
   without bound beside one driven the opposite way gives a node sum of `0`
   (`sum_hides_excitation`).
4. **Finitely many nodes; the trivial partition.** A finite lattice has finitely many nodes under
   any onto coarse-graining (`finite_nodes_of_surjective`), any partition given as an equivalence
   relation (`finite_nodes_setoid`) and in the range of any map (`finite_node_range`). With each
   pixel its own node (`c = id`), every block is the one pixel (`block_id`) and every candidate
   gives back the pixel description exactly (`nodeState_sum_id`, `nodeState_mean_id`,
   `nodeState_max_id`, `nodeState_majority_id`, `nodeState_threshold_id`), so the node law is the
   pixel law (`trivial_follows_iff`).
-/

namespace ObeliskV1.PixelNodes

open ObeliskV1 ObeliskV1.FixedPlaces ObeliskV1.ConeField ObeliskV1.TwoPartState Finset

noncomputable section

/-! ## 0. Pixels, nodes, blocks and aggregation -/

section Basic

variable {P N : Type*} [Fintype P] [DecidableEq N]

/-- ADDED candidate encoding, adopts nothing. **The block of a node**: the pixels (pixel, the word
he is considering for cell) that the coarse-graining `c : P → N` sends to the node `k`. The fibres
of `c` are the partition of the lattice into nodes. Hypothesis: none; a tool only. Test: none
needed. -/
def block (c : P → N) (k : N) : Finset P := univ.filter (fun p => c p = k)

theorem mem_block {c : P → N} {k : N} {p : P} : p ∈ block c k ↔ c p = k := by
  simp [block]

end Basic

/-- ADDED candidate encoding, adopts nothing. **An aggregation rule**: from a finite set of
pixels and a value at every pixel, a node value. Hypothesis: none; a tool only (the class of all
rules). Test: none needed. -/
abbrev Agg (P X Y : Type*) := Finset P → (P → X) → Y

/-- ADDED candidate encoding, adopts nothing. **A rule reads only the block**: changing values off
the block does not change the node value. Hypothesis: a node's value is fixed by its own pixels.
Test: two lattices that agree on a block and give the block's node different values. -/
def Agg.Local {P X Y : Type*} (agg : Agg P X Y) : Prop :=
  ∀ (B : Finset P) (f g : P → X), (∀ p ∈ B, f p = g p) → agg B f = agg B g

section NodeState

variable {P N X Y : Type*} [Fintype P] [DecidableEq N]

/-- ADDED candidate encoding, adopts nothing. **The node state**: the aggregation of the pixel
states of the node's block at each moment. Hypothesis: a node has a state, and it is the
aggregate of its pixels' states by the rule `agg`. Test: a node quantity measured independently
of its pixels that differs from the aggregate. -/
def nodeState (agg : Agg P X Y) (c : P → N) (σ : P → ℕ → X) (k : N) (n : ℕ) : Y :=
  agg (block c k) (fun p => σ p n)

end NodeState

/-! ### The candidate aggregation rules -/

section Candidates

variable {P : Type*}

/-- ADDED candidate encoding, adopts nothing. **Sum.** Hypothesis: a node's state is the total of
its pixels' states (an extensive quantity). Test: a node whose measured state is not the total of
its pixels' states; or splitting a node in two and finding the parts do not add up. -/
def aggSum : Agg P ℝ ℝ := fun B f => ∑ p ∈ B, f p

/-- ADDED candidate encoding, adopts nothing. **Mean.** Hypothesis: a node's state is the average
of its pixels' states (an intensive quantity: blocks of different sizes compare directly). Test:
two nodes with equal mean pixel state but different measured node states. -/
def aggMean : Agg P ℝ ℝ := fun B f => (∑ p ∈ B, f p) / B.card

/-- ADDED candidate encoding, adopts nothing. **Max.** Hypothesis: a node is as high as its highest
pixel. Test: raising a pixel that is not the highest and finding the node changes. An empty block
gets `0`: the agent's convention, used nowhere below (every block below has a pixel). -/
def aggMax : Agg P ℝ ℝ := fun B f => if h : B.Nonempty then B.sup' h f else 0

/-- ADDED candidate encoding, adopts nothing. The number of pixels of `B` at which `f` holds. -/
def countTrue (B : Finset P) (f : P → Bool) : ℕ := ∑ p ∈ B, if f p then 1 else 0

/-- ADDED candidate encoding, adopts nothing. **Majority, two-valued states**: the node is on iff
more than half its pixels are on. Hypothesis: a two-valued node state is the vote of its pixels.
Test: a node with more than half its pixels on that is measured off, or the reverse. -/
def aggMajority : Agg P Bool Bool := fun B f => decide (B.card < 2 * countTrue B f)

/-- ADDED candidate encoding, adopts nothing. **Threshold-majority, real states**: the node is on
iff more than half its pixels have state at least `θ`. Hypothesis: as for `aggMajority`, with a
pixel on when its state reaches `θ`. Test: as for `aggMajority`. -/
def aggThreshold (θ : ℝ) : Agg P ℝ Bool := fun B f =>
  decide (B.card < 2 * countTrue B (fun p => decide (θ ≤ f p)))

theorem aggSum_local : Agg.Local (aggSum : Agg P ℝ ℝ) := fun _ _ _ h => sum_congr rfl h

theorem aggMean_local : Agg.Local (aggMean : Agg P ℝ ℝ) := fun B _ _ h => by
  simp only [aggMean, sum_congr rfl h]

theorem aggMax_local : Agg.Local (aggMax : Agg P ℝ ℝ) := fun B f g h => by
  unfold aggMax
  split_ifs with hB
  · exact sup'_congr hB rfl h
  · rfl

theorem countTrue_congr {B : Finset P} {f g : P → Bool} (h : ∀ p ∈ B, f p = g p) :
    countTrue B f = countTrue B g :=
  sum_congr rfl (fun p hp => by rw [h p hp])

theorem aggMajority_local : Agg.Local (aggMajority : Agg P Bool Bool) := fun B _ _ h => by
  simp only [aggMajority, countTrue_congr h]

theorem aggThreshold_local (θ : ℝ) : Agg.Local (aggThreshold θ : Agg P ℝ Bool) := fun B f g h => by
  have : countTrue B (fun p => decide (θ ≤ f p)) = countTrue B (fun p => decide (θ ≤ g p)) :=
    countTrue_congr (fun p hp => by rw [h p hp])
  simp only [aggThreshold, this]

end Candidates

/-! ## 1. The linear law commutes with sum and mean -/

/-- ADDED candidate encoding, adopts nothing. **The linear law** at a pixel: the next state is
`a·state + b·field`. Hypothesis (**the same law holds at every scale**): every pixel follows this
law with the same `a` and `b`, and so does every node, with its aggregated field. Test: a node
whose aggregated state does not follow `a·state + b·field` with the aggregated field while its
pixels do; or pixels of one lattice following the law with different coefficients (see
`heterogeneous_sum_no_node_law`). -/
def linResp (a b : ℝ) : ℝ → ℝ → ℝ := fun x u => a * x + b * u

/-- ADDED candidate encoding, adopts nothing. **The affine law**: the linear law with a constant
term `c0`. Hypothesis: as for `linResp`, with a constant drive. Test: as for `linResp`; the sum
aggregate tells it apart from the linear law by the block size (`affine_sum`). -/
def affResp (a b c0 : ℝ) : ℝ → ℝ → ℝ := fun x u => a * x + b * u + c0

section Linear

variable {P N : Type*} [Fintype P] [DecidableEq N]

/-- **Sum commutes with the linear law.** If every pixel follows `next = a·state + b·field`, every
node's summed state follows the same law with the summed field. -/
theorem sum_commutes {a b : ℝ} {v σ : P → ℕ → ℝ} (hσ : ∀ p, FollowsLaw (linResp a b) (v p) (σ p))
    (c : P → N) (k : N) :
    FollowsLaw (linResp a b) (nodeState aggSum c v k) (nodeState aggSum c σ k) := by
  intro n
  simp only [nodeState, aggSum, hσ _ n, linResp, sum_add_distrib, mul_sum]

/-- **Mean commutes with the linear law**, for blocks of any sizes, with the mean field. -/
theorem mean_commutes {a b : ℝ} {v σ : P → ℕ → ℝ} (hσ : ∀ p, FollowsLaw (linResp a b) (v p) (σ p))
    (c : P → N) (k : N) :
    FollowsLaw (linResp a b) (nodeState aggMean c v k) (nodeState aggMean c σ k) := by
  intro n
  simp only [nodeState, aggMean, hσ _ n, linResp, sum_add_distrib, ← mul_sum, add_div,
    mul_div_assoc]

/-- **Mean with the summed field needs equal block sizes.** If the node's block has `m` pixels
(`m ≠ 0`), the node mean follows the linear law with coefficient `b / m` on the summed field. So
one law, with the summed field, holds at every node only when the blocks have the same size. -/
theorem mean_summed_field {a b : ℝ} {v σ : P → ℕ → ℝ}
    (hσ : ∀ p, FollowsLaw (linResp a b) (v p) (σ p)) (c : P → N) (k : N) {m : ℕ}
    (hm : (block c k).card = m) :
    FollowsLaw (linResp a (b / m)) (nodeState aggSum c v k) (nodeState aggMean c σ k) := by
  intro n
  simp only [nodeState, aggMean, aggSum, hσ _ n, linResp, sum_add_distrib, ← mul_sum, add_div,
    mul_div_assoc, hm]
  ring

/-- **A constant term is multiplied by the block size in the sum.** -/
theorem affine_sum {a b c0 : ℝ} {v σ : P → ℕ → ℝ}
    (hσ : ∀ p, FollowsLaw (affResp a b c0) (v p) (σ p)) (c : P → N) (k : N) :
    FollowsLaw (affResp a b ((block c k).card * c0)) (nodeState aggSum c v k)
      (nodeState aggSum c σ k) := by
  intro n
  simp only [nodeState, aggSum, hσ _ n, affResp, sum_add_distrib, mul_sum, sum_const,
    nsmul_eq_mul]

/-- **A constant term survives the mean** at a node with a pixel. -/
theorem affine_mean {a b c0 : ℝ} {v σ : P → ℕ → ℝ}
    (hσ : ∀ p, FollowsLaw (affResp a b c0) (v p) (σ p)) (c : P → N) (k : N)
    (hk : (block c k).Nonempty) :
    FollowsLaw (affResp a b c0) (nodeState aggMean c v k) (nodeState aggMean c σ k) := by
  intro n
  have hc : ((block c k).card : ℝ) ≠ 0 := by exact_mod_cast hk.card_pos.ne'
  simp only [nodeState, aggMean, hσ _ n, affResp, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul]
  field_simp

/-- **Specialised to `ConeField`**: if the state at fixed places follows `ConeField`'s response
law with the linear response, the summed state of each node follows the same law with the summed
field values at its places. -/
theorem cone_response_sum_commutes {a b : ℝ} (F : FixedCells P ℕ) (φ : ℕ → PointField)
    {σ : P → ℕ → ℝ} (hσ : FollowsResponse F φ (linResp a b) σ) (c : P → N) (k : N) :
    FollowsLaw (linResp a b) (nodeState aggSum c (placeValue F φ) k) (nodeState aggSum c σ k) :=
  sum_commutes ((followsResponse_iff_law F φ _ σ).1 hσ) c k

/-- **Specialised to `ConeField`**, mean form. -/
theorem cone_response_mean_commutes {a b : ℝ} (F : FixedCells P ℕ) (φ : ℕ → PointField)
    {σ : P → ℕ → ℝ} (hσ : FollowsResponse F φ (linResp a b) σ) (c : P → N) (k : N) :
    FollowsLaw (linResp a b) (nodeState aggMean c (placeValue F φ) k)
      (nodeState aggMean c σ k) :=
  mean_commutes ((followsResponse_iff_law F φ _ σ).1 hσ) c k

end Linear

/-! ## 2. When no node law exists -/

section NodeLaw

variable {P X Y Z : Type*}

/-- ADDED candidate encoding, adopts nothing. **A node law exists** for a pixel law `law p` (one
per pixel), a node reading `node` of pixel values and a reading `read` of the pixel field: one
rule `R` gives the node's next state from its present state and the read field, for every field
history and every pixel history that follows the pixel law. Hypothesis (**the coarse lattice obeys
its own rule**): node states evolve by a law of their own. Test: two pixel histories under the
same field, equal at the node level at one moment, whose node states differ at the next moment
(`not_hasNodeLaw_of_split`). -/
def HasNodeLaw (law : P → X → ℝ → X) (node : (P → X) → Y) (read : (P → ℝ) → Z) : Prop :=
  ∃ R : Y → Z → Y, ∀ (v : P → ℕ → ℝ) (σ : P → ℕ → X), (∀ p, FollowsLaw (law p) (v p) (σ p)) →
    ∀ n, node (fun p => σ p (n + 1)) = R (node (fun p => σ p n)) (read (fun p => v p n))

/-- **Two histories that split rule out every node law.** Two pixel histories following the pixel
law under the same field, with the same node value at moment 0 and different node values at
moment 1: no node law exists, whatever reading of the field it may use. -/
theorem not_hasNodeLaw_of_split {law : P → X → ℝ → X} {node : (P → X) → Y}
    (read : (P → ℝ) → Z) {v : P → ℕ → ℝ} {σ σ' : P → ℕ → X}
    (hσ : ∀ p, FollowsLaw (law p) (v p) (σ p)) (hσ' : ∀ p, FollowsLaw (law p) (v p) (σ' p))
    (h0 : node (fun p => σ p 0) = node (fun p => σ' p 0))
    (h1 : node (fun p => σ p 1) ≠ node (fun p => σ' p 1)) : ¬ HasNodeLaw law node read := by
  rintro ⟨R, hR⟩
  apply h1
  rw [hR v σ hσ 0, hR v σ' hσ' 0, h0]

variable [Fintype P] {N : Type*} [DecidableEq N]

/-- The sum aggregate has a node law under the linear law: the same law, with the summed field. -/
theorem sum_hasNodeLaw (a b : ℝ) (c : P → N) (k : N) :
    HasNodeLaw (fun _ => linResp a b) (aggSum (block c k)) (aggSum (block c k)) :=
  ⟨linResp a b, fun _ _ hσ n => sum_commutes hσ c k n⟩

/-- The mean aggregate has a node law under the linear law: the same law, with the mean field. -/
theorem mean_hasNodeLaw (a b : ℝ) (c : P → N) (k : N) :
    HasNodeLaw (fun _ => linResp a b) (aggMean (block c k)) (aggMean (block c k)) :=
  ⟨linResp a b, fun _ _ hσ n => mean_commutes hσ c k n⟩

end NodeLaw

/-! ### Witnesses on a lattice of two pixels in one node (ADDED, witness only, adopt nothing) -/

section Witnesses

/-- With one node, the block is the whole lattice. -/
theorem block_const {P : Type*} [Fintype P] : block (fun _ : P => ()) () = univ := by
  simp [block]

/-- ADDED, witness only, adopts nothing. A pixel history on two pixels: the run of a pixel law from
given starts under a given field. Hypothesis: none; a witness. Test: none. -/
def run2 {X : Type*} (law : Fin 2 → X → ℝ → X) (v : Fin 2 → ℕ → ℝ) (x0 : Fin 2 → X) :
    Fin 2 → ℕ → X := fun p => lawRun (law p) (v p) (x0 p)

theorem run2_follows {X : Type*} (law : Fin 2 → X → ℝ → X) (v : Fin 2 → ℕ → ℝ) (x0 : Fin 2 → X) :
    ∀ p, FollowsLaw (law p) (v p) (run2 law v x0 p) := fun _ => lawRun_follows _ _ _

/-- ADDED, witness only, adopts nothing. The field at moment 0: `1` at pixel 0, `0` at pixel 1
(and the same at every moment). -/
def kick : Fin 2 → ℕ → ℝ := fun p _ => if p = 0 then 1 else 0

theorem countTrue_two (f : Fin 2 → Bool) :
    countTrue univ f = (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
  rw [countTrue, Fin.sum_univ_two]

theorem aggMax_two (f : Fin 2 → ℝ) : aggMax univ f = max (f 0) (f 1) := by
  unfold aggMax
  split_ifs with h
  swap
  · exact absurd univ_nonempty h
  apply le_antisymm
  · exact sup'_le _ _ (fun p _ => by fin_cases p <;> simp)
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

/-- **Threshold-majority: no node law under the linear law.** Pixels follow `next = state +
field`; the node is on iff both pixels reach `1` (more than half of two). Under the same field
`kick`, starts `(0, 1)` and `(0, 0)` are both off at moment 0; at moment 1 the first is on, the
second off. -/
theorem threshold_no_node_law {Z : Type*} (read : (Fin 2 → ℝ) → Z) :
    ¬ HasNodeLaw (fun _ => linResp 1 1) (aggThreshold 1 univ) read := by
  apply not_hasNodeLaw_of_split read (run2_follows _ kick ![0, 1]) (run2_follows _ kick ![0, 0])
  · simp only [aggThreshold, countTrue_two, run2, lawRun]
    norm_num
  · simp only [aggThreshold, countTrue_two, run2, lawRun, linResp, kick]
    norm_num

/-- **Max: no node law under the linear law.** Pixels follow `next = state + field`; under `kick`,
starts `(0, 1)` and `(1, 0)` both have max `1` at moment 0; at moment 1 the maxima are `1` and
`2`. -/
theorem max_no_node_law {Z : Type*} (read : (Fin 2 → ℝ) → Z) :
    ¬ HasNodeLaw (fun _ => linResp 1 1) (aggMax univ) read := by
  apply not_hasNodeLaw_of_split read (run2_follows _ kick ![0, 1]) (run2_follows _ kick ![1, 0])
  · simp [aggMax_two, run2, lawRun]
  · simp only [aggMax_two, run2, lawRun, linResp, kick]
    norm_num

/-- ADDED, witness only, adopts nothing. **A threshold pixel law**: the next state is `1` if state
plus field reaches `1`, else `0`. Hypothesis: none; a witness of a nonlinear law. Test: none. -/
def thrResp : ℝ → ℝ → ℝ := fun x u => if 1 ≤ x + u then 1 else 0

/-- **A nonlinear pixel law: no node law for the sum.** Under the zero field, starts `(1, 0)` and
`(1/2, 1/2)` both sum to `1` at moment 0; at moment 1 the sums are `1` and `0`. -/
theorem nonlinear_sum_no_node_law {Z : Type*} (read : (Fin 2 → ℝ) → Z) :
    ¬ HasNodeLaw (fun _ => thrResp) (aggSum univ) read := by
  apply not_hasNodeLaw_of_split read (run2_follows _ (fun _ _ => 0) ![1, 0])
    (run2_follows _ (fun _ _ => 0) ![1 / 2, 1 / 2])
  · simp only [aggSum, Fin.sum_univ_two, run2, lawRun]
    norm_num
  · simp only [aggSum, Fin.sum_univ_two, run2, lawRun, thrResp]
    norm_num

/-- **Different coefficients at different pixels: no node law for the sum.** Pixel 0 keeps its
state (`a = 1`), pixel 1 forgets it (`a = 0`), field zero. Starts `(1, 0)` and `(0, 1)` both sum
to `1`; at moment 1 the sums are `1` and `0`. This is the test of "the same law at every pixel". -/
theorem heterogeneous_sum_no_node_law {Z : Type*} (read : (Fin 2 → ℝ) → Z) :
    ¬ HasNodeLaw (fun p => linResp (if p = 0 then 1 else 0) 0) (aggSum univ) read := by
  apply not_hasNodeLaw_of_split read (run2_follows _ (fun _ _ => 0) ![1, 0])
    (run2_follows _ (fun _ _ => 0) ![0, 1])
  · simp only [aggSum, Fin.sum_univ_two, run2, lawRun]
    norm_num
  · simp only [aggSum, Fin.sum_univ_two, run2, lawRun, linResp]
    norm_num

/-- ADDED, witness only, adopts nothing. **A switch-on law, two-valued**: a pixel turns on when
the field reaches `1` and stays on. Hypothesis: none; a witness. Test: none. -/
def switchOn : Bool → ℝ → Bool := fun x u => x || decide (1 ≤ u)

/-- **Majority: no node law under the switch-on law.** Under `kick`, starts `(off, on)` and
`(off, off)` are both off at the node at moment 0 (one of two is not more than half); at moment 1
the first is on, the second off. -/
theorem majority_no_node_law {Z : Type*} (read : (Fin 2 → ℝ) → Z) :
    ¬ HasNodeLaw (fun _ => switchOn) (aggMajority univ) read := by
  apply not_hasNodeLaw_of_split read (run2_follows _ kick ![false, true])
    (run2_follows _ kick ![false, false])
  · simp only [aggMajority, countTrue_two, run2, lawRun]
    decide
  · simp only [aggMajority, countTrue_two, run2, lawRun, switchOn, kick]
    norm_num

end Witnesses

/-! ## 3. The two-part state under aggregation -/

section TwoPartNodes

variable {P N : Type*} [Fintype P] [DecidableEq N]

/-- **A node changes only if a pixel of its block changes**, for every rule that reads only the
block. -/
theorem node_change_needs_pixel_change {X Y : Type*} {agg : Agg P X Y} (hloc : agg.Local)
    {c : P → N} {σ : P → ℕ → X} {k : N} {n : ℕ}
    (h : nodeState agg c σ k (n + 1) ≠ nodeState agg c σ k n) :
    ∃ p, c p = k ∧ σ p (n + 1) ≠ σ p n := by
  by_contra hne
  push Not at hne
  exact h (hloc _ _ _ (fun p hp => hne p (mem_block.1 hp)))

/-- **A node's lasting aggregate changes only if a pixel's lasting part changes.** -/
theorem node_lasting_change_needs_pixel {Fa La Y : Type*} {agg : Agg P La Y} (hloc : agg.Local)
    {c : P → N} {σ : P → ℕ → TwoPart Fa La} {k : N} {n : ℕ}
    (h : nodeState agg c (fun p m => (σ p m).last) k (n + 1) ≠
      nodeState agg c (fun p m => (σ p m).last) k n) :
    ∃ p, c p = k ∧ UpdatesLasting (σ p) n :=
  node_change_needs_pixel_change hloc h

/-- **Excited without bound at the node, and no lasting update at the node.** On any finite
lattice, under any coarse-graining, at any node with a pixel: let every pixel follow the
`TwoPartState` witness law `wStep` under the field growing without bound, from fast and lasting
parts `0`. Then the node's summed fast part is excited without bound, and every aggregate of the
lasting parts, by any rule, never changes. -/
theorem node_excited_without_updating (c : P → N) (k : N) (hk : (block c k).Nonempty)
    {Y : Type*} (agg : Agg P ℝ Y) :
    (∀ p, FollowsLaw wStep growing ((fun _ : P => wRun 0) p)) ∧
      ExcitedWithoutBound (nodeState aggSum c (fun _ m => (wRun 0 m).fast) k) ∧
      ∀ n, nodeState agg c (fun _ m => (wRun 0 m).last) k (n + 1) =
        nodeState agg c (fun _ m => (wRun 0 m).last) k n := by
  refine ⟨fun _ => lawRun_follows _ _ _, ?_, fun n => by simp only [nodeState, wRun_last_zero]⟩
  obtain ⟨-, hex, -⟩ := excited_without_updating
  intro M N0
  obtain ⟨n, hn, hlt⟩ := hex M N0
  refine ⟨n, hn, ?_⟩
  have hcard : (1 : ℝ) ≤ (block c k).card := by exact_mod_cast hk.card_pos
  have hnn := wRun_fast_nonneg 0 n
  show M < ∑ p ∈ block c k, (wRun 0 n).fast
  rw [sum_const, nsmul_eq_mul]
  nlinarith

/-- ADDED, witness only, adopts nothing. The run of `wStep` under the field held at `-1`, from
fast and lasting parts `0` (the run of `TwoPartState.gate_can_open`). -/
def openRun : ℕ → TwoPart ℝ ℝ := lawRun wStep (fun _ => -1) ⟨0, 0⟩

theorem openRun_fast_succ (n : ℕ) : (openRun (n + 1)).fast = -1 := rfl

theorem openRun_fast_abs (n : ℕ) : |(openRun n).fast| ≤ 1 := by
  cases n with
  | zero => show |(0 : ℝ)| ≤ 1; norm_num
  | succ n => rw [openRun_fast_succ]; norm_num

/-- **A node's majority of lasting parts flips while its excitation stays bounded.** Two pixels in
one node, each following `wStep` under the field held at `-1`. The node's summed fast part stays
within `2` at every moment; the threshold-majority (at `0`) of the lasting parts is on at moment 1
and off at moment 2; and each pixel's lasting part updates at moment 1, as
`node_lasting_change_needs_pixel` requires. -/
theorem node_flips_bounded :
    (∀ p : Fin 2, FollowsLaw wStep (fun _ => -1) ((fun _ => openRun) p)) ∧
      (∀ n, |nodeState aggSum (fun _ : Fin 2 => ()) (fun _ m => (openRun m).fast) () n| ≤ 2) ∧
      nodeState (aggThreshold 0) (fun _ : Fin 2 => ()) (fun _ m => (openRun m).last) () 1 = true ∧
      nodeState (aggThreshold 0) (fun _ : Fin 2 => ()) (fun _ m => (openRun m).last) () 2 =
        false ∧
      ∀ p : Fin 2, UpdatesLasting ((fun _ => openRun) p) 1 := by
  have h1 : (openRun 1).last = 0 := by simp [openRun, lawRun, wStep, twoPartStep]
  have h2 : (openRun 2).last = -1 := by simp [openRun, lawRun, wStep, twoPartStep]
  refine ⟨fun _ => lawRun_follows _ _ _, fun n => ?_, ?_, ?_, fun _ => ?_⟩
  · simp only [nodeState, block_const, aggSum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [abs_mul]
    have := openRun_fast_abs n
    norm_num
    linarith
  · simp only [nodeState, block_const, aggThreshold, countTrue_two, h1]
    norm_num
  · simp only [nodeState, block_const, aggThreshold, countTrue_two, h2]
    norm_num
  · show (openRun 2).last ≠ (openRun 1).last
    rw [h1, h2]; norm_num

/-- ADDED, witness only, adopts nothing. Opposite drives: `m` at pixel 0 and `-m` at pixel 1 at
moment `m`. Hypothesis: none; a witness. Test: none. -/
def opposite : Fin 2 → ℕ → ℝ := fun p m => if p = 0 then (m : ℝ) else -(m : ℝ)

/-- **Summing fast parts can hide excitation.** Two pixels whose fast part reads the field at once
(`next = field`), one driven by `n` and one by `-n` at moment `n`: pixel 0 is excited without
bound while the node's summed state is `0` at every moment. -/
theorem sum_hides_excitation :
    let σ := run2 (fun _ => linResp 0 1) opposite ![0, 0]
    (∀ p, FollowsLaw (linResp 0 1) (opposite p) (σ p)) ∧
      ExcitedWithoutBound (σ 0) ∧
      ∀ n, nodeState aggSum (fun _ : Fin 2 => ()) σ () n = 0 := by
  intro σ
  have hσ : ∀ p n, σ p (n + 1) = if p = 0 then (n : ℝ) else -(n : ℝ) := by
    intro p n; simp [σ, run2, lawRun, linResp, opposite]
  refine ⟨run2_follows _ _ _, ?_, ?_⟩
  · intro M N0
    refine ⟨N0 + ⌈M⌉₊ + 1 + 1, by omega, ?_⟩
    rw [hσ]
    simp only [ite_true]
    have := Nat.le_ceil M
    push_cast
    linarith [(Nat.cast_nonneg N0 : (0 : ℝ) ≤ N0)]
  · intro n
    simp only [nodeState, block_const, aggSum, Fin.sum_univ_two]
    cases n with
    | zero => simp [σ, run2, lawRun]
    | succ n => rw [hσ, hσ]; simp

end TwoPartNodes

/-! ## 4. Finitely many nodes; the trivial partition -/

section Finiteness

variable {P N : Type*}

/-- **A finite lattice has finitely many nodes** under any onto coarse-graining. -/
theorem finite_nodes_of_surjective [Finite P] (c : P → N) (hc : Function.Surjective c) :
    Finite N :=
  Finite.of_surjective c hc

/-- **A finite lattice has finitely many nodes** under any partition given as an equivalence
relation (the nodes are its classes). -/
theorem finite_nodes_setoid [Finite P] (s : Setoid P) : Finite (Quotient s) :=
  inferInstance

/-- **The nodes reached by any coarse-graining of a finite lattice are finitely many.** -/
theorem finite_node_range [Finite P] (c : P → N) : (Set.range c).Finite :=
  Set.finite_range c

variable [Fintype P] [DecidableEq P]

/-- **The trivial partition**: with each pixel its own node, the block of a pixel is itself. -/
theorem block_id (p : P) : block (id : P → P) p = {p} := by
  ext q; simp [block]

theorem nodeState_sum_id (σ : P → ℕ → ℝ) : nodeState aggSum id σ = σ := by
  funext p n; simp [nodeState, block_id, aggSum]

theorem nodeState_mean_id (σ : P → ℕ → ℝ) : nodeState aggMean id σ = σ := by
  funext p n; simp [nodeState, block_id, aggMean]

theorem nodeState_max_id (σ : P → ℕ → ℝ) : nodeState aggMax id σ = σ := by
  funext p n; simp [nodeState, block_id, aggMax]

theorem nodeState_majority_id (σ : P → ℕ → Bool) : nodeState aggMajority id σ = σ := by
  funext p n
  simp only [nodeState, block_id, aggMajority, countTrue, sum_singleton, card_singleton]
  rcases Bool.eq_false_or_eq_true (σ p n) with h | h <;> simp [h]

theorem nodeState_threshold_id (θ : ℝ) (σ : P → ℕ → ℝ) :
    nodeState (aggThreshold θ) id σ = fun p n => decide (θ ≤ σ p n) := by
  funext p n
  simp only [nodeState, block_id, aggThreshold, countTrue, sum_singleton, card_singleton]
  by_cases h : θ ≤ σ p n <;> simp [h]

/-- **Under the trivial partition the node law is the pixel law**: the node sum follows a law
with the summed field iff every pixel follows it with its own field. -/
theorem trivial_follows_iff (resp : ℝ → ℝ → ℝ) (v σ : P → ℕ → ℝ) :
    (∀ k, FollowsLaw resp (nodeState aggSum id v k) (nodeState aggSum id σ k)) ↔
      ∀ p, FollowsLaw resp (v p) (σ p) := by
  rw [nodeState_sum_id, nodeState_sum_id]

end Finiteness

end

end ObeliskV1.PixelNodes
