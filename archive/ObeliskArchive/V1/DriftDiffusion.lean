import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/DriftDiffusion.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Expression changing at fixed places: three candidate laws on a finite set of linked places

Agent-written (Claude Code session `e13cf057`, 2026-11-11), **tracker #146**
(`records/runs/20261111-lattice-and-law/`). In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.DriftDiffusion`; axioms in `check/DriftDiffusionAxioms.lean`. This module
imports Mathlib only. It uses no declaration of any other Obelisk module, so it rests on none of
the bases since ruled out (the angle test from A, W-091; drawn regions and the tent, W-085 to
W-087; cells that move, W-090; the cylinder as a rule, W-092). Nothing here is adopted; nothing
here is theory text.

## What is Will's (statements, not rulings; quoted from the ledger)

* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* A cell is a fixed place (W-090, a ruling); [the owner's words; kept in the source repository]
* The inclusion bar (`dec-20261110-inclusion-bar-hypothesis-testable`): a measure or rule enters
  only if it is geometrically meaningful as a rule or has a testable hypothesis behind it. So every
  definition below says ADDED candidate encoding, adopts nothing; its hypothesis (or [the owner's words; kept in the source repository]); and what would test it.

## What is the agent's (ADDED candidate encodings)

How expression at a place changes from one moment to the next is open in the record (agent's
note; nothing below settles it).

Places are the elements of a finite type `ι`. The amount of expression at each place is a real
number `u i`. Three candidate laws of change, none of them Will's:

* **Reading (a), the field sets where expression collects.** Expression passes between linked
  places; the rate from `i` to `j` is the link strength times `exp (β (Φ j − Φ i) / 2)`
  (`driftRate`). `Φ` is any field read at the places; `β` is a real number, the strength and sign
  of the pull (`β > 0`: toward higher field; `β < 0`: toward lower; `β = 0`: no pull). `β` is a
  tool only. It is **not** activation and is not read as L2 (W-055, W-082, W-083).
* **Reading (b), the field sets only how easily expression passes.** The rate is the link strength
  times a symmetric ease `m i j`, which may depend on the field in any symmetric way (`easeRate`).
* **Reading (c), change in place.** Nothing passes between places; each place moves toward a level
  set there (`inPlaceStep`).

## Results (plain words)

1. **The total is kept** by any law in which what leaves one place arrives at another, for any
   rates (`total_flowStep`, `total_flowRun`). **Amounts stay non-negative** when the step is small
   enough that no place sends out more than it holds (`flowStep_nonneg`, `flowRun_nonneg`).
2. **Settled states.** If the rates balance pairwise against a profile `π` (`Balanced`), `π` is
   settled (`Balanced.settled`). On a connected set of places with a positive balanced profile the
   settled states are exactly the multiples of `π` (`settled_unique`, `settled_iff_smul`): the
   total fixes the settled state.
3. **Reading (a).** The profile `exp (β Φ)` is settled (`drift_settled`), and on a connected set of
   places every settled state has, between any two places, the logarithm of the amounts differing
   by `β` times the field difference (`drift_settled_log_gradient`). **The agent's reading** of
   Will's sentence is that it holds in this sense under reading (a). By construction: the rate
   was built to balance against `exp (β Φ)`, so that this profile is settled is the construction,
   not a finding. The content is that *every* settled state has it (uniqueness) and that every run
   reaches it (`DriftDiffusionConvergence`). Precisely: what the field fixes is the gradient of
   the *logarithm* of the amount, up to the free scale `β`; and at the settled state nothing
   passes on balance, so "gradient" there is the gradient of the balanced amounts. Any rate
   `c i j * g (Φ j − Φ i)` with `g x / g (−x) = exp (β x)` balances against the same profile; the
   `g` used here is one choice. With `β > 0` more settles where the field is higher
   (`drift_settled_lt`); with `β < 0`, where it is lower. The field can be read back from the
   settled amounts up to a constant when `β ≠ 0` (`drift_field_from_settled`).
4. **Reading (b).** On a connected set of places every settled state is even, whatever the field
   (`ease_settled_even`). The field changes how fast, not where.
5. **Reading (c).** The settled state is the level itself, place by place
   (`inPlaceStep_eq_self_iff`); each place's history depends on that place alone (`inPlace_local`);
   the run closes the distance to the level by the factor `1 − τ` each step (`inPlaceRun_sub`) and
   converges for `0 < τ < 2` (`inPlaceRun_tendsto`). The total is not kept (`inPlace_total`).
6. **The readings can be told apart.** If the field differs between two places of a connected set
   and `β ≠ 0`, no state except the empty one is settled under both (a) and (b)
   (`drift_ease_settled_zero`). Under (a) and (b) the total never changes; under (c) it moves to
   the total of the levels.
7. Under any balanced law with a small enough step, the weighted mean square
   `∑ u i ^ 2 / π i` (`weightedSq`; a tool only, not an energy in any sense of Will's) never
   increases (`weightedSq_flowStep_le`).

Results 1, 2 and 7 and the convergence theorem are the standard facts about a finite chain with
pairwise balance, formalised here; they are real proofs, not discoveries.

True by construction (not findings): `Balanced.settled`, `drift_settled`, `driftRate_balanced`
(the rate was built to balance against `exp (β Φ)`); `easeRate_balanced`, `ease_even_settled`
(a symmetric ease favours no direction); `inPlace_local`, `inPlaceStep_eq_self_iff`,
`inPlace_total` (reading (c) has no term linking places); `sum_netFlow`, `total_flowStep` (what
leaves one place is written as arriving at another); `driftRate_zero`.
-/

namespace ObeliskV1.DriftDiffusion

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## 1. Expression passing between places: the total is kept -/

/-- ADDED candidate encoding, adopts nothing. What place `i` gains in one unit of time when
expression passes between places at rates `k` (`k i j` is the rate from `i` to `j`): what arrives
minus what leaves. Hypothesis: expression passes between places. Test: the total is kept. -/
def netFlow (k : ι → ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ := ∑ j, (k j i * u j - k i j * u i)

/-- ADDED candidate encoding, adopts nothing. One step of size `τ`. -/
def flowStep (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) : ι → ℝ := fun i => u i + τ * netFlow k u i

/-- ADDED candidate encoding, adopts nothing. The run from a start `u0`. -/
def flowRun (τ : ℝ) (k : ι → ι → ℝ) (u0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => u0
  | n + 1 => flowStep τ k (flowRun τ k u0 n)

/-- A tool only: the total amount over all places. -/
def total (u : ι → ℝ) : ℝ := ∑ i, u i

/-- What leaves one place arrives at another: the gains over all places sum to zero. -/
theorem sum_netFlow (k : ι → ι → ℝ) (u : ι → ℝ) : ∑ i, netFlow k u i = 0 := by
  simp only [netFlow, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- **The total is kept**, for any rates and any step size. -/
theorem total_flowStep (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) :
    total (flowStep τ k u) = total u := by
  simp only [total, flowStep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_netFlow, mul_zero,
    add_zero]

theorem total_flowRun (τ : ℝ) (k : ι → ι → ℝ) (u0 : ι → ℝ) (n : ℕ) :
    total (flowRun τ k u0 n) = total u0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flowRun, total_flowStep, ih]

/-- The step written as "what stays plus what arrives". -/
theorem flowStep_eq (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    flowStep τ k u i = (1 - τ * ∑ j, k i j) * u i + τ * ∑ j, k j i * u j := by
  simp only [flowStep, netFlow, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Amounts stay non-negative** when no place sends out more than it holds in one step. -/
theorem flowStep_nonneg {τ : ℝ} {k : ι → ι → ℝ} {u : ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (hu : ∀ i, 0 ≤ u i) (i : ι) :
    0 ≤ flowStep τ k u i := by
  rw [flowStep_eq]
  have h1 : 0 ≤ (1 - τ * ∑ j, k i j) * u i := mul_nonneg (sub_nonneg.mpr (hsmall i)) (hu i)
  have h2 : 0 ≤ τ * ∑ j, k j i * u j :=
    mul_nonneg hτ (Finset.sum_nonneg fun j _ => mul_nonneg (hk j i) (hu j))
  linarith

theorem flowRun_nonneg {τ : ℝ} {k : ι → ι → ℝ} {u0 : ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (hu : ∀ i, 0 ≤ u0 i) (n : ℕ)
    (i : ι) : 0 ≤ flowRun τ k u0 n i := by
  induction n generalizing i with
  | zero => exact hu i
  | succ n ih => exact flowStep_nonneg hτ hk hsmall ih i

/-! ## 2. Settled states -/

/-- ADDED candidate encoding, adopts nothing. A state is settled when no place gains or loses. -/
def Settled (k : ι → ι → ℝ) (u : ι → ℝ) : Prop := ∀ i, netFlow k u i = 0

theorem flowStep_eq_self_iff {τ : ℝ} (hτ : τ ≠ 0) (k : ι → ι → ℝ) (u : ι → ℝ) :
    flowStep τ k u = u ↔ Settled k u := by
  constructor
  · intro h i
    have := congrFun h i
    simp only [flowStep, add_eq_left, mul_eq_zero] at this
    exact this.resolve_left hτ
  · intro h
    funext i
    simp only [flowStep, h i, mul_zero, add_zero]

theorem Settled.flowRun_eq {τ : ℝ} {k : ι → ι → ℝ} {u : ι → ℝ} (h : Settled k u) (n : ℕ) :
    flowRun τ k u n = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flowRun, ih]
    funext i
    simp only [flowStep, h i, mul_zero, add_zero]

/-- ADDED candidate encoding, adopts nothing. The rates balance pairwise against a profile `π`:
what passes from `i` to `j` equals what passes back. A tool only. -/
def Balanced (k : ι → ι → ℝ) (π : ι → ℝ) : Prop := ∀ i j, k i j * π i = k j i * π j

/-- A pairwise balanced profile is settled. True by construction: each pair cancels. -/
theorem Balanced.settled {k : ι → ι → ℝ} {π : ι → ℝ} (h : Balanced k π) : Settled k π := by
  intro i
  simp only [netFlow]
  exact Finset.sum_eq_zero fun j _ => by rw [h j i, sub_self]

theorem Settled.smul {k : ι → ι → ℝ} {u : ι → ℝ} (h : Settled k u) (a : ℝ) :
    Settled k (fun i => a * u i) := by
  intro i
  have h' := h i
  simp only [netFlow] at h' ⊢
  have : ∑ j, (k j i * (a * u j) - k i j * (a * u i)) = a * ∑ j, (k j i * u j - k i j * u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h', mul_zero]

/-- ADDED candidate encoding, adopts nothing. Two places are linked when the rate from the first
to the second is positive. A tool only. -/
def Linked (k : ι → ι → ℝ) (i j : ι) : Prop := 0 < k i j

/-- ADDED candidate encoding, adopts nothing. Every place can be reached from every other along
links. A tool only. -/
def Connected (k : ι → ι → ℝ) : Prop := ∀ i j, Relation.ReflTransGen (Linked k) i j

/-- Under a balanced law, the gain at a place is a weighted sum of the differences, between it and
the other places, of the ratio of the amount to the profile. -/
theorem netFlow_eq_ratio {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hb : Balanced k π)
    (v : ι → ℝ) (i : ι) :
    netFlow k v i = ∑ j, k i j * π i * (v j / π j - v i / π i) := by
  simp only [netFlow]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := (hπ i).ne'
  have hj := (hπ j).ne'
  have h1 : k j i * v j = k i j * π i * (v j / π j) := by
    rw [hb i j]; field_simp
  have h2 : k i j * v i = k i j * π i * (v i / π i) := by
    field_simp
  rw [h1, h2]; ring

/-- The key identity. Under a balanced law with non-negative rates and a positive profile, a
settled state has the same ratio to the profile at the two ends of every link. -/
theorem settled_ratio_link {k : ι → ι → ℝ} {π : ι → ℝ} {v : ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hv : Settled k v) {i j : ι} (hij : Linked k i j) :
    v i / π i = v j / π j := by
  set r : ι → ℝ := fun i => v i / π i with hr
  set w : ι → ι → ℝ := fun i j => k i j * π i with hw
  have hsymm : ∀ i j, w i j = w j i := fun i j => hb i j
  have hwn : ∀ i j, 0 ≤ w i j := fun i j => mul_nonneg (hk i j) (hπ i).le
  have hnet : ∀ i, ∑ j, w i j * (r j - r i) = 0 := fun i => by
    have := hv i
    rwa [netFlow_eq_ratio hπ hb] at this
  have hS : ∑ i, ∑ j, w i j * (r j - r i) * r i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hnet i, zero_mul]
  have hS' : ∑ i, ∑ j, w i j * (r i - r j) * r j = 0 := by
    rw [Finset.sum_comm, ← hS]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]
  have hE : ∑ i, ∑ j, w i j * (r i - r j) ^ 2 = 0 := by
    have : ∑ i, ∑ j, w i j * (r i - r j) ^ 2
        = -(∑ i, ∑ j, w i j * (r j - r i) * r i) - ∑ i, ∑ j, w i j * (r i - r j) * r j := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hS, hS']; simp
  have hterm : ∀ i j, 0 ≤ w i j * (r i - r j) ^ 2 := fun i j => mul_nonneg (hwn i j) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).mp hE i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).mp h1 j (Finset.mem_univ j)
  have hwpos : 0 < w i j := mul_pos hij (hπ i)
  have h3 : (r i - r j) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hwpos.ne'
    · exact h
  have h4 : r i - r j = 0 := by simpa using h3
  exact sub_eq_zero.mp h4

/-- **On a connected set of places the settled state is unique up to its total.** Under a balanced
law with non-negative rates and a positive profile, every settled state has the same ratio to the
profile at every place. -/
theorem settled_unique {k : ι → ι → ℝ} {π : ι → ℝ} {v : ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k) (hv : Settled k v) (i j : ι) :
    v i / π i = v j / π j := by
  have h := hc i j
  induction h with
  | refl => rfl
  | tail _ hlink ih => exact ih.trans (settled_ratio_link hk hπ hb hv hlink)

/-- The settled states on a connected set of places are exactly the multiples of the profile. -/
theorem settled_iff_smul [Nonempty ι] {k : ι → ι → ℝ} {π : ι → ℝ} {v : ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k) :
    Settled k v ↔ ∃ a : ℝ, ∀ i, v i = a * π i := by
  constructor
  · intro hv
    obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨v i0 / π i0, fun i => ?_⟩
    rw [← settled_unique hk hπ hb hc hv i i0]
    field_simp [(hπ i).ne']
  · rintro ⟨a, ha⟩
    have : v = fun i => a * π i := funext ha
    rw [this]
    exact hb.settled.smul a

/-- The total fixes the settled state: a settled state is its total shared out in proportion to
the profile. -/
theorem settled_eq_share {k : ι → ι → ℝ} {π : ι → ℝ} {v : ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k) (hv : Settled k v) (i : ι) :
    v i = total v / total π * π i := by
  have hpos : 0 < total π := by
    have : Nonempty ι := ⟨i⟩
    exact Finset.sum_pos (fun j _ => hπ j) Finset.univ_nonempty
  have hsum : total v = v i / π i * total π := by
    simp only [total]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [settled_unique hk hπ hb hc hv i j]
    field_simp [(hπ j).ne']
  rw [hsum]
  field_simp [(hπ i).ne', hpos.ne']

/-! ## 3. Reading (a): the field sets where expression collects -/

/-- ADDED candidate encoding, adopts nothing. **Reading (a).** The rate from `i` to `j` is the link
strength `c i j` times `exp (β (Φ j − Φ i) / 2)`: passing toward higher field is easier than
passing back when `β > 0`, harder when `β < 0`. Hypothesis: the field sets where expression
collects. Test: the settled amounts follow `exp (β Φ)` (`drift_settled_log_gradient`). `β` is a
tool only and is not activation. -/
def driftRate (c : ι → ι → ℝ) (β : ℝ) (Φ : ι → ℝ) : ι → ι → ℝ :=
  fun i j => c i j * Real.exp (β * (Φ j - Φ i) / 2)

/-- A tool only: the profile `exp (β Φ)`. -/
def collectProfile (β : ℝ) (Φ : ι → ℝ) : ι → ℝ := fun i => Real.exp (β * Φ i)

omit [Fintype ι] in
theorem collectProfile_pos (β : ℝ) (Φ : ι → ℝ) (i : ι) : 0 < collectProfile β Φ i :=
  Real.exp_pos _

omit [Fintype ι] in
theorem driftRate_nonneg {c : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j) (β : ℝ) (Φ : ι → ℝ) (i j : ι) :
    0 ≤ driftRate c β Φ i j := mul_nonneg (hc i j) (Real.exp_pos _).le

omit [Fintype ι] in
theorem driftRate_linked_iff (c : ι → ι → ℝ) (β : ℝ) (Φ : ι → ℝ) (i j : ι) :
    Linked (driftRate c β Φ) i j ↔ Linked c i j := by
  simp only [Linked, driftRate]
  exact ⟨fun h => (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp h,
    fun h => mul_pos h (Real.exp_pos _)⟩

omit [Fintype ι] in
theorem driftRate_connected {c : ι → ι → ℝ} (hc : Connected c) (β : ℝ) (Φ : ι → ℝ) :
    Connected (driftRate c β Φ) := fun i j =>
  Relation.ReflTransGen.mono (fun a b h => (driftRate_linked_iff c β Φ a b).mpr h) i j (hc i j)

omit [Fintype ι] in
/-- With no pull (`β = 0`) reading (a) is plain passing along the links. -/
theorem driftRate_zero (c : ι → ι → ℝ) (Φ : ι → ℝ) : driftRate c 0 Φ = c := by
  funext i j; simp [driftRate]

omit [Fintype ι] in
/-- With symmetric links, the rates of reading (a) balance against `exp (β Φ)`. -/
theorem driftRate_balanced {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (β : ℝ) (Φ : ι → ℝ) :
    Balanced (driftRate c β Φ) (collectProfile β Φ) := by
  intro i j
  simp only [driftRate, collectProfile]
  rw [hc i j, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- **Under reading (a) the profile `exp (β Φ)` is settled.** -/
theorem drift_settled {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (β : ℝ) (Φ : ι → ℝ) :
    Settled (driftRate c β Φ) (collectProfile β Φ) := (driftRate_balanced hc β Φ).settled

/-- Under reading (a), on a connected set of places, every settled state is in proportion to
`exp (β Φ)`. -/
theorem drift_settled_ratio {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (hcn : ∀ i j, 0 ≤ c i j)
    (hconn : Connected c) {β : ℝ} {Φ : ι → ℝ} {v : ι → ℝ} (hv : Settled (driftRate c β Φ) v)
    (i j : ι) : v i * Real.exp (β * Φ j) = v j * Real.exp (β * Φ i) := by
  have h := settled_unique (driftRate_nonneg hcn β Φ) (collectProfile_pos β Φ)
    (driftRate_balanced hc β Φ) (driftRate_connected hconn β Φ) hv i j
  simp only [collectProfile] at h
  have hi := (Real.exp_pos (β * Φ i)).ne'
  have hj := (Real.exp_pos (β * Φ j)).ne'
  field_simp at h
  linarith

/-- **The agent's reading of Will's sentence, under reading (a).** At a settled state with
something at every place, the difference in the logarithm of the amounts between any two places is
`β` times the difference in the field. That `exp (β Φ)` is settled is by construction of the rate;
the content is that every settled state has this gradient (from `settled_unique`). -/
theorem drift_settled_log_gradient {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcn : ∀ i j, 0 ≤ c i j) (hconn : Connected c) {β : ℝ} {Φ : ι → ℝ} {v : ι → ℝ}
    (hv : Settled (driftRate c β Φ) v) (hpos : ∀ i, 0 < v i) (i j : ι) :
    Real.log (v j) - Real.log (v i) = β * (Φ j - Φ i) := by
  have h := drift_settled_ratio hc hcn hconn hv i j
  have h1 := congrArg Real.log h
  rw [Real.log_mul (hpos i).ne' (Real.exp_pos _).ne', Real.log_mul (hpos j).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h1
  linarith

/-- The field can be read back from the settled amounts, up to a constant, when `β ≠ 0`. -/
theorem drift_field_from_settled {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcn : ∀ i j, 0 ≤ c i j) (hconn : Connected c) {β : ℝ} (hβ : β ≠ 0) {Φ : ι → ℝ} {v : ι → ℝ}
    (hv : Settled (driftRate c β Φ) v) (hpos : ∀ i, 0 < v i) (i j : ι) :
    Φ j - Φ i = (Real.log (v j) - Real.log (v i)) / β := by
  rw [drift_settled_log_gradient hc hcn hconn hv hpos i j]
  field_simp

/-- Under reading (a) with `β > 0`, more settles where the field is higher. -/
theorem drift_settled_lt {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (hcn : ∀ i j, 0 ≤ c i j)
    (hconn : Connected c) {β : ℝ} (hβ : 0 < β) {Φ : ι → ℝ} {v : ι → ℝ}
    (hv : Settled (driftRate c β Φ) v) (hpos : ∀ i, 0 < v i) {i j : ι} (hΦ : Φ i < Φ j) :
    v i < v j := by
  have h := drift_settled_log_gradient hc hcn hconn hv hpos i j
  have h1 : 0 < β * (Φ j - Φ i) := mul_pos hβ (sub_pos.mpr hΦ)
  have h2 : Real.log (v i) < Real.log (v j) := by linarith
  exact (Real.log_lt_log_iff (hpos i) (hpos j)).mp h2

/-- Under reading (a) with `β < 0`, more settles where the field is lower. -/
theorem drift_settled_gt {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (hcn : ∀ i j, 0 ≤ c i j)
    (hconn : Connected c) {β : ℝ} (hβ : β < 0) {Φ : ι → ℝ} {v : ι → ℝ}
    (hv : Settled (driftRate c β Φ) v) (hpos : ∀ i, 0 < v i) {i j : ι} (hΦ : Φ i < Φ j) :
    v j < v i := by
  have h := drift_settled_log_gradient hc hcn hconn hv hpos i j
  have h1 : β * (Φ j - Φ i) < 0 := mul_neg_of_neg_of_pos hβ (sub_pos.mpr hΦ)
  have h2 : Real.log (v j) < Real.log (v i) := by linarith
  exact (Real.log_lt_log_iff (hpos j) (hpos i)).mp h2

/-! ## 4. Reading (b): the field sets only how easily expression passes -/

/-- ADDED candidate encoding, adopts nothing. **Reading (b).** The rate between two places is the
link strength times an ease `m i j`. With `m` symmetric (for instance any symmetric function of
the field at the two places) nothing favours one direction. Hypothesis: the field sets only how
fast expression spreads. Test: the settled state does not depend on the field
(`ease_settled_even`). -/
def easeRate (c m : ι → ι → ℝ) : ι → ι → ℝ := fun i j => c i j * m i j

/-- A tool only: an ease read from a field by a function of the field at the two places. -/
def easeOf (g : ℝ → ℝ → ℝ) (Φ : ι → ℝ) : ι → ι → ℝ := fun i j => g (Φ i) (Φ j)

omit [Fintype ι] in
theorem easeOf_symm {g : ℝ → ℝ → ℝ} (hg : ∀ x y, g x y = g y x) (Φ : ι → ℝ) (i j : ι) :
    easeOf g Φ i j = easeOf g Φ j i := hg _ _

omit [Fintype ι] in
theorem easeRate_balanced {c m : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hm : ∀ i j, m i j = m j i) : Balanced (easeRate c m) (fun _ => (1 : ℝ)) := by
  intro i j
  simp only [easeRate, mul_one]
  rw [hc i j, hm i j]

/-- **Under reading (b) every settled state is even**, on a connected set of places, whatever the
field: the field does not set where expression ends up. -/
theorem ease_settled_even {c m : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hm : ∀ i j, m i j = m j i) (hn : ∀ i j, 0 ≤ easeRate c m i j)
    (hconn : Connected (easeRate c m)) {v : ι → ℝ} (hv : Settled (easeRate c m) v) (i j : ι) :
    v i = v j := by
  have h := settled_unique hn (fun _ => one_pos) (easeRate_balanced hc hm) hconn hv i j
  simpa using h

/-- Under reading (b) the even state is settled. -/
theorem ease_even_settled {c m : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hm : ∀ i j, m i j = m j i) (a : ℝ) : Settled (easeRate c m) (fun _ => a) := by
  have h := (easeRate_balanced hc hm).settled.smul a
  simpa using h

/-! ## 5. The readings (a) and (b) can be told apart -/

/-- **No state except the empty one is settled under both readings** when the field differs
between two places of a connected set and `β ≠ 0`. So the two readings are told apart by where
expression settles. -/
theorem drift_ease_settled_zero {c m : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcn : ∀ i j, 0 ≤ c i j) (hconn : Connected c) (hm : ∀ i j, m i j = m j i)
    (hn : ∀ i j, 0 ≤ easeRate c m i j) (hconn' : Connected (easeRate c m)) {β : ℝ} (hβ : β ≠ 0)
    {Φ : ι → ℝ} {i0 j0 : ι} (hΦ : Φ i0 ≠ Φ j0) {v : ι → ℝ}
    (hva : Settled (driftRate c β Φ) v) (hvb : Settled (easeRate c m) v) (i : ι) : v i = 0 := by
  have heven := ease_settled_even hc hm hn hconn' hvb
  have h := drift_settled_ratio hc hcn hconn hva i0 j0
  rw [heven i0 i, heven j0 i] at h
  by_contra hne
  have h1 : Real.exp (β * Φ j0) = Real.exp (β * Φ i0) := mul_left_cancel₀ hne h
  have h2 : β * Φ j0 = β * Φ i0 := Real.exp_injective h1
  exact hΦ (mul_left_cancel₀ hβ h2).symm

/-! ## 6. Reading (c): change in place -/

/-- ADDED candidate encoding, adopts nothing. **Reading (c).** Nothing passes between places; each
place moves a fraction `τ` of the way toward a level set there (for instance a function of the
field at that place). Hypothesis: expression changes where it sits. Test: the total is not kept,
and a place's history does not depend on any other place. -/
def inPlaceStep (τ : ℝ) (level : ι → ℝ) (u : ι → ℝ) : ι → ℝ := fun i => u i + τ * (level i - u i)

/-- ADDED candidate encoding, adopts nothing. The run of reading (c) from a start `u0`. -/
def inPlaceRun (τ : ℝ) (level : ι → ℝ) (u0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => u0
  | n + 1 => inPlaceStep τ level (inPlaceRun τ level u0 n)

omit [Fintype ι] in
theorem inPlaceStep_eq_self_iff {τ : ℝ} (hτ : τ ≠ 0) (level u : ι → ℝ) :
    inPlaceStep τ level u = u ↔ u = level := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [inPlaceStep, add_eq_left, mul_eq_zero] at this
    linarith [this.resolve_left hτ]
  · rintro rfl
    funext i
    simp [inPlaceStep]

omit [Fintype ι] in
/-- Each step closes the distance to the level by the factor `1 − τ`. -/
theorem inPlaceRun_sub (τ : ℝ) (level u0 : ι → ℝ) (n : ℕ) (i : ι) :
    inPlaceRun τ level u0 n i - level i = (1 - τ) ^ n * (u0 i - level i) := by
  induction n with
  | zero => simp [inPlaceRun]
  | succ n ih =>
    have : inPlaceRun τ level u0 (n + 1) i - level i
        = (1 - τ) * (inPlaceRun τ level u0 n i - level i) := by
      simp only [inPlaceRun, inPlaceStep]; ring
    rw [this, ih]; ring

omit [Fintype ι] in
/-- Under reading (c) each place converges to its level, for `0 < τ < 2`. -/
theorem inPlaceRun_tendsto {τ : ℝ} (h0 : 0 < τ) (h2 : τ < 2) (level u0 : ι → ℝ) (i : ι) :
    Filter.Tendsto (fun n => inPlaceRun τ level u0 n i) Filter.atTop (nhds (level i)) := by
  have habs : |1 - τ| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h1 : Filter.Tendsto (fun n : ℕ => (1 - τ) ^ n * (u0 i - level i) + level i) Filter.atTop
      (nhds (0 * (u0 i - level i) + level i)) :=
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const _).add_const _
  have h2 : (fun n => inPlaceRun τ level u0 n i)
      = fun n : ℕ => (1 - τ) ^ n * (u0 i - level i) + level i := by
    funext n
    linarith [inPlaceRun_sub τ level u0 n i]
  rw [h2]
  simpa using h1

omit [Fintype ι] in
/-- Under reading (c) a place's history depends on that place alone. True by construction. -/
theorem inPlace_local {τ : ℝ} {level level' u0 u0' : ι → ℝ} {i : ι} (hl : level i = level' i)
    (hu : u0 i = u0' i) (n : ℕ) : inPlaceRun τ level u0 n i = inPlaceRun τ level' u0' n i := by
  have h1 := inPlaceRun_sub τ level u0 n i
  have h2 := inPlaceRun_sub τ level' u0' n i
  rw [hl, hu] at h1
  linarith

/-- Under reading (c) the total is not kept: one step moves it a fraction `τ` of the way to the
total of the levels. -/
theorem inPlace_total (τ : ℝ) (level u : ι → ℝ) :
    total (inPlaceStep τ level u) = total u + τ * (total level - total u) := by
  simp only [total, inPlaceStep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Reading (c) keeps the total in one step only when the total already equals the total of the
levels (or the step is zero). -/
theorem inPlace_total_kept_iff {τ : ℝ} (hτ : τ ≠ 0) (level u : ι → ℝ) :
    total (inPlaceStep τ level u) = total u ↔ total u = total level := by
  rw [inPlace_total]
  constructor
  · intro h
    have : τ * (total level - total u) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hτ
    · linarith
  · intro h; rw [h]; ring

/-! ## 7. The weighted mean square never increases under a balanced law -/

/-- A tool only: the mean square of the state weighted against the profile. Not an energy in any
sense of Will's ([the owner's words; kept in the source repository] is his statement about coordinates; this is unrelated). -/
def weightedSq (π : ι → ℝ) (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2 / π i

/-- Under a balanced law with non-negative rates, a positive profile, and a step
small enough that no place sends out more than it holds, the weighted mean square of the state
never increases. -/
theorem weightedSq_flowStep_le {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (u : ι → ℝ) :
    weightedSq π (flowStep τ k u) ≤ weightedSq π u := by
  classical
  -- ratio coordinates and the one-step weights
  set r : ι → ℝ := fun i => u i / π i with hr
  set P : ι → ι → ℝ := fun i j => τ * k i j + if i = j then 1 - τ * ∑ l, k i l else 0 with hP
  have hPn : ∀ i j, 0 ≤ P i j := fun i j => by
    simp only [hP]
    have h1 : 0 ≤ τ * k i j := mul_nonneg hτ (hk i j)
    split_ifs
    · linarith [sub_nonneg.mpr (hsmall i)]
    · linarith
  have hPsum : ∀ i, ∑ j, P i j = 1 := fun i => by
    simp only [hP, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  -- the step in ratio coordinates is an average
  have hstep : ∀ i, flowStep τ k u i / π i = ∑ j, P i j * r j := fun i => by
    have hi := (hπ i).ne'
    have h1 : ∑ j, P i j * r j = τ * ∑ j, k i j * r j + (1 - τ * ∑ l, k i l) * r i := by
      simp only [hP, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
    have h2 : ∑ j, k j i * u j = π i * ∑ j, k i j * r j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := (hπ j).ne'
      simp only [hr]
      rw [← mul_assoc, mul_comm (π i), hb i j]
      field_simp
    rw [h1, flowStep_eq, h2]
    simp only [hr]
    field_simp
    ring
  -- Jensen for each place
  have hjensen : ∀ i, (∑ j, P i j * r j) ^ 2 ≤ ∑ j, P i j * r j ^ 2 := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (P i j))
      (fun j => Real.sqrt (P i j) * r j)
    have e1 : ∀ j, Real.sqrt (P i j) * (Real.sqrt (P i j) * r j) = P i j * r j := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (hPn i j)]
    have e2 : ∀ j, Real.sqrt (P i j) ^ 2 = P i j := fun j => Real.sq_sqrt (hPn i j)
    have e3 : ∀ j, (Real.sqrt (P i j) * r j) ^ 2 = P i j * r j ^ 2 := fun j => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3, hPsum i, one_mul] at h
    exact h
  -- the profile is kept by the one-step weights
  have hstat : ∀ j, ∑ i, π i * P i j = π j := fun j => by
    simp only [hP, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have : ∑ i, π i * (τ * k i j) = τ * π j * ∑ i, k j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination τ * hb i j
    rw [this]; ring
  calc weightedSq π (flowStep τ k u)
      = ∑ i, π i * (∑ j, P i j * r j) ^ 2 := by
        simp only [weightedSq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hstep i]
        have hi := (hπ i).ne'
        field_simp
    _ ≤ ∑ i, π i * ∑ j, P i j * r j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hπ i).le
    _ = ∑ j, (∑ i, π i * P i j) * r j ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = weightedSq π u := by
        simp only [weightedSq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hstat j]
        have hj := (hπ j).ne'
        simp only [hr]
        field_simp

end

end ObeliskV1.DriftDiffusion
