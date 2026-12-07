import ObeliskV6.Analysis.V1.FieldWave
import ObeliskV6.Analysis.V1.BalancedOrDriven

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WaveToFlow.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Joining the two-heading walk that carries a field to the first-order flow law (candidate encoding)

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #168** (`records/runs/20261112-wave-to-flow/RESULTS.md`; exact small-case checks
`records/runs/20261112-wave-to-flow/WaveToFlow-explore.py`). Outside the build root: build it
with `lake build ObeliskV1.WaveToFlow`; axioms in `check/WaveToFlowAxioms.lean`. It imports
`Obelisk.FieldWave` (record C-048) and `Obelisk.BalancedOrDriven` (hence
`Obelisk.DriftDiffusionConvergence` and `Obelisk.DriftDiffusion`, records C-046 and C-050), uses
their definitions unchanged, and changes none of them. Nothing here is Will's, nothing here is
theory text, no law is chosen, and nothing here is read as activation or measures it. The two laws
related here are both candidates; this module is about how they are related.

## Plain words

The walk of C-048 keeps, at every place, an amount heading right and an amount heading left. At a
place the right-heading amount turns with chance `aR x`, the left-heading one with chance `aL x`,
then everything moves one place, and the two ends reflect.

1. *No memory.* If `aR x + aL x = 1` at every place, what leaves a place goes right with chance
   `aL x` and left with chance `aR x` whichever way it came, so the totals obey a first-order law
   exactly, for every state (`occ_step_nm`); at the ends the share that would leave the line
   stays put. Conversely, on two or more places, totals that obey a law of their own for every
   state force `aR + aL = 1` at every place (`noMemory_of_closedLaw`); on one place the converse
   is false (`closedLaw_zero_not_noMemory`).
2. *It is a law of C-046's kind.* The totals step is exactly `DriftDiffusion.flowStep` with step
   `1` and rates `aL x` to the right neighbour and `aR x` to the left one (`flowStep_nm`,
   `occ_walk_eq_flowRun`). At inner places every place sends out everything (the boundary step of
   C-050 item 6, `nm_out_inner`); at the two ends it does not: an end keeps the share that would
   leave the line (`nm_out_zero`, `nm_out_last`). The reflecting end is the one place where the
   two encodings differ in kind.
3. *It is balanced.* Against `nmProfile x = (∏_{k<x} odds k) / aR x` when no chance is `0` or `1`
   (`nm_balanced`, `nmProfile_pos`, `nm_connected`); that profile is exactly C-048's settled total
   (`settled_occ_eq_profile`), and the first-order law's settled states are its multiples
   (`flow_settled_iff`).
4. *With a field.* Turning odds `exp (β (Φ (x+1) − Φ x))` with no memory fix the chances
   (`field_nm_chances`), the law is balanced against `exp (β Φ x) + exp (β Φ (x+1))`
   (`field_nm_balanced`), and it is balanced against C-046 item 4's `exp (β Φ)` exactly where the
   field is straight (`field_nm_balanced_exp_iff`).
5. *Alternation, corrected.* With every chance strictly between `0` and `1` an end keeps a share,
   so a run does not alternate between even and odd places (`end_keeps`, `two_places_settle`).
   It alternates for ever exactly when the ends keep nothing (`parity_alternates`,
   `parity_not_tendsto`). A lazy version is strictly inside the step condition and converges to
   the share of the profile (`occ_lazyWalk_eq_flowRun`, `lazy_tendsto`).
6. *The family.* Every step of the walk is, exactly and for every state, a mixture: with
   `aR + aL = 1 − k` at every place it is `1 − k` times a no-memory step with the same bias
   `aL / aR` plus `k` times the pure wave (`step_mix`, `memory_mix`, `occ_memory_mix`); with equal
   chances `a` this reads `2a` times the averaging step plus `1 − 2a` times the pure wave
   (`uniform_mix`). On two or more places the uniform walk's totals obey a law of their own exactly
   when `a = 1/2` (`uniform_closed_iff`).
-/

namespace ObeliskV1.WaveToFlow

open Finset Filter Topology
open ObeliskV1.FieldWave

noncomputable section

/-! ## 1. The no-memory point is a first-order law -/

/-- ADDED candidate encoding, adopts nothing. **No memory of heading**: at every place the two
turning chances add to one, so which way an amount leaves a place does not depend on which way it
came. A tool only; hypothesis: none (it is the condition studied). -/
def NoMemory (N : ℕ) (aR aL : ℕ → ℝ) : Prop := ∀ x ≤ N, aR x + aL x = 1

/-- ADDED candidate encoding, adopts nothing. **The first-order law of the no-memory walk**, on
totals `p`: place `y` receives `aL (y-1)` of what place `y - 1` held (it went right) and `aR (y+1)`
of what place `y + 1` held (it went left); place `0` keeps `aR 0` of its own (what would leave the
line to the left is reflected) and place `N` keeps `aL N` of its own. -/
def nmLaw (N : ℕ) (aR aL : ℕ → ℝ) (p : ℕ → ℝ) (y : ℕ) : ℝ :=
  (if y = 0 then aR 0 * p 0 else aL (y - 1) * p (y - 1)) +
  (if y = N then aL N * p N else aR (y + 1) * p (y + 1))

theorem turnR_nm {aR aL : ℕ → ℝ} {x : ℕ} (h : aR x + aL x = 1) (u : State) :
    turnR aR aL u x = aL x * occ u x := by
  unfold turnR occ
  rw [show 1 - aR x = aL x by linarith]; ring

theorem turnL_nm {aR aL : ℕ → ℝ} {x : ℕ} (h : aR x + aL x = 1) (u : State) :
    turnL aR aL u x = aR x * occ u x := by
  unfold turnL occ
  rw [show 1 - aL x = aR x by linarith]; ring

/-- **The no-memory walk's totals obey the first-order law exactly, for every state**, at every
place including the two ends. -/
theorem occ_step_nm {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (u : State) {y : ℕ}
    (hy : y ≤ N) : occ (step N aR aL u) y = nmLaw N aR aL (occ u) y := by
  have e1 : (step N aR aL u).1 y =
      if y = 0 then aR 0 * occ u 0 else aL (y - 1) * occ u (y - 1) := by
    simp only [step]
    split_ifs with h0
    · exact turnL_nm (h 0 (Nat.zero_le _)) u
    · exact turnR_nm (h (y - 1) (by omega)) u
  have e2 : (step N aR aL u).2 y =
      if y = N then aL N * occ u N else aR (y + 1) * occ u (y + 1) := by
    simp only [step]
    split_ifs with hN
    · exact turnR_nm (h N le_rfl) u
    · exact turnL_nm (h (y + 1) (by omega)) u
  unfold nmLaw
  rw [occ, e1, e2]

/-- ADDED candidate encoding, adopts nothing. **The totals obey a closed one-step law**: any two
states with the same totals at every place have the same totals one step later. A tool only. -/
def ClosedLaw (N : ℕ) (aR aL : ℕ → ℝ) : Prop :=
  ∀ u v : State, (∀ x ≤ N, occ u x = occ v x) →
    ∀ y ≤ N, occ (step N aR aL u) y = occ (step N aR aL v) y

theorem closedLaw_of_noMemory {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) :
    ClosedLaw N aR aL := by
  intro u v huv y hy
  rw [occ_step_nm h u hy, occ_step_nm h v hy]
  unfold nmLaw
  have a0 := huv 0 (Nat.zero_le _)
  have aN := huv N le_rfl
  split_ifs with h0 hN hN
  · rw [a0, aN]
  · rw [a0, huv (y + 1) (by omega)]
  · rw [huv (y - 1) (by omega), aN]
  · rw [huv (y - 1) (by omega), huv (y + 1) (by omega)]

/-- **The converse, on two or more places.** If the totals obey a closed one-step law for every
state, then no place keeps a memory of heading: `aR x + aL x = 1` at every place. -/
theorem noMemory_of_closedLaw {N : ℕ} (hN : 1 ≤ N) {aR aL : ℕ → ℝ} (h : ClosedLaw N aR aL) :
    NoMemory N aR aL := by
  intro x hx
  set δ : ℕ → ℝ := fun z => if z = x then 1 else 0 with hδ
  set u : State := (δ, fun _ => 0) with hu
  set v : State := (fun _ => 0, δ) with hv
  have huv : ∀ z ≤ N, occ u z = occ v z := fun z _ => by simp [occ, hu, hv]
  rcases Nat.lt_or_ge x N with hxN | hxN
  · have key := h u v huv (x + 1) (by omega)
    rw [occ, occ, step_fst_succ, step_fst_succ] at key
    have hx2 : x + 2 ≠ x := by omega
    by_cases hxe : x + 1 = N
    · rw [← hxe, step_snd_last, step_snd_last] at key
      simp [turnR, hu, hv, hδ] at key
      linarith
    · rw [step_snd_ne _ _ _ hxe, step_snd_ne _ _ _ hxe] at key
      simp [turnR, turnL, hu, hv, hδ, hx2] at key
      linarith
  · have hxe : x = N := le_antisymm hx hxN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    subst hxe
    have key := h u v huv m (by omega)
    have hm : m ≠ m + 1 := by omega
    rw [occ, occ, step_snd_ne _ _ _ hm, step_snd_ne _ _ _ hm] at key
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [step_fst_zero, step_fst_zero] at key
      simp [turnL, hu, hv, hδ] at key
      linarith
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [step_fst_succ, step_fst_succ] at key
      have hn : n ≠ n + 1 + 1 := by omega
      simp [turnR, turnL, hu, hv, hδ, hn] at key
      linarith

/-- On one place the totals always obey a closed law (the total is conserved), whatever the
chances. -/
theorem closedLaw_zero (aR aL : ℕ → ℝ) : ClosedLaw 0 aR aL := by
  intro u v huv y hy
  obtain rfl : y = 0 := by omega
  have hu : occ (step 0 aR aL u) 0 = occ u 0 := by
    rw [occ, step_fst_zero, step_snd_last, add_comm, turn_sum]; rfl
  have hv : occ (step 0 aR aL v) 0 = occ v 0 := by
    rw [occ, step_fst_zero, step_snd_last, add_comm, turn_sum]; rfl
  rw [hu, hv, huv 0 le_rfl]

/-- **So the converse is false on one place.** With one place and no turning at all the totals
obey a closed law, and the chances do not add to one. -/
theorem closedLaw_zero_not_noMemory :
    ClosedLaw 0 (fun _ => 0) (fun _ => 0) ∧ ¬ NoMemory 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨closedLaw_zero _ _, fun h => ?_⟩
  have := h 0 le_rfl
  norm_num at this

/-! ## 2. It is a flow law of C-046's kind, at its boundary step -/

/-- ADDED candidate encoding, adopts nothing. The rates of the no-memory law between places
`x` and `y` on the line: `aL x` to the right neighbour, `aR x` to the left neighbour, nothing
else (no rate from a place to itself). -/
def nmR (aR aL : ℕ → ℝ) (x y : ℕ) : ℝ :=
  (if y = x + 1 then aL x else 0) + (if x = y + 1 then aR x else 0)

/-- ADDED candidate encoding, adopts nothing. The same rates on the places `Fin (N + 1)` of
`Obelisk.DriftDiffusion`. -/
def nmRate (N : ℕ) (aR aL : ℕ → ℝ) : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j => nmR aR aL i j

/-- What a place sends out per unit step. -/
theorem nmR_out (N : ℕ) (aR aL : ℕ → ℝ) {x : ℕ} (hxN : x ≤ N) :
    ∑ j ∈ range (N + 1), nmR aR aL x j =
      (if x < N then aL x else 0) + (if 0 < x then aR x else 0) := by
  simp only [nmR, sum_add_distrib, sum_ite_eq', mem_range]
  congr 1
  · by_cases hx : x < N <;> simp [hx]
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff, sum_ite_eq, mem_range]
      simp [show m < N + 1 by omega]

/-- What a place receives per unit step. -/
theorem nmR_in (N : ℕ) (aR aL : ℕ → ℝ) (p : ℕ → ℝ) {y : ℕ} (hy : y ≤ N) :
    ∑ i ∈ range (N + 1), nmR aR aL i y * p i =
      (if 0 < y then aL (y - 1) * p (y - 1) else 0) +
      (if y < N then aR (y + 1) * p (y + 1) else 0) := by
  simp only [nmR, add_mul, ite_mul, zero_mul, sum_add_distrib]
  congr 1
  · rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff, sum_ite_eq, mem_range]
      simp [show m < N + 1 by omega]
  · rw [sum_ite_eq']
    simp only [mem_range]
    by_cases h : y < N <;> simp [h]

theorem nmRate_out (N : ℕ) (aR aL : ℕ → ℝ) (i : Fin (N + 1)) :
    ∑ j, nmRate N aR aL i j =
      (if (i : ℕ) < N then aL i else 0) + (if 0 < (i : ℕ) then aR i else 0) := by
  rw [← nmR_out N aR aL (Nat.lt_succ_iff.mp i.2)]
  exact Fin.sum_univ_eq_sum_range (fun j => nmR aR aL i j) (N + 1)

theorem nmRate_in (N : ℕ) (aR aL : ℕ → ℝ) (p : ℕ → ℝ) (j : Fin (N + 1)) :
    ∑ i, nmRate N aR aL i j * p i =
      (if 0 < (j : ℕ) then aL (j - 1) * p (j - 1) else 0) +
      (if (j : ℕ) < N then aR (j + 1) * p (j + 1) else 0) := by
  rw [← nmR_in N aR aL p (Nat.lt_succ_iff.mp j.2)]
  exact Fin.sum_univ_eq_sum_range (fun i => nmR aR aL i j * p i) (N + 1)

/-- **The identification.** At the no-memory point the first-order law is exactly
`DriftDiffusion.flowStep` with step `1` and the rates `nmRate`. -/
theorem flowStep_nm {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (p : ℕ → ℝ)
    (i : Fin (N + 1)) :
    DriftDiffusion.flowStep 1 (nmRate N aR aL) (fun j => p j) i = nmLaw N aR aL p i := by
  rw [DriftDiffusion.flowStep_eq, nmRate_out, nmRate_in]
  obtain ⟨x, hx⟩ := i
  have hx' : x ≤ N := Nat.lt_succ_iff.mp hx
  have hm := h x hx'
  simp only
  unfold nmLaw
  rcases Nat.eq_zero_or_pos x with rfl | hz
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp only [lt_irrefl, ↓reduceIte]
      linear_combination (-(p 0)) * hm
    · have hN0' : (0 : ℕ) ≠ N := by omega
      simp only [hN0, lt_irrefl, ↓reduceIte, hN0']
      linear_combination (-(p 0)) * hm
  · have hz' : x ≠ 0 := by omega
    rcases Nat.lt_or_ge x N with hl | hl
    · have hne : x ≠ N := by omega
      simp only [hz, hl, hz', hne, ↓reduceIte]
      linear_combination (-(p x)) * hm
    · obtain rfl : x = N := le_antisymm hx' hl
      simp only [hz, lt_irrefl, hz', ↓reduceIte]
      linear_combination (-(p x)) * hm

/-- The totals after one step of the no-memory walk are one `flowStep` of their totals. -/
theorem occ_step_eq_flowStep {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (u : State) :
    (fun i : Fin (N + 1) => occ (step N aR aL u) i) =
      DriftDiffusion.flowStep 1 (nmRate N aR aL) (fun i => occ u i) := by
  funext i
  rw [flowStep_nm h (occ u) i, occ_step_nm h u (Nat.lt_succ_iff.mp i.2)]

/-- **Every run of the no-memory walk, read in totals, is a run of the flow law** with step `1`. -/
theorem occ_walk_eq_flowRun {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (u0 : State)
    (t : ℕ) :
    (fun i : Fin (N + 1) => occ (walk N aR aL u0 t) i) =
      DriftDiffusion.flowRun 1 (nmRate N aR aL) (fun i => occ u0 i) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DriftDiffusion.flowRun, ← ih]
    exact occ_step_eq_flowStep h _

/-- **At an inner place every place sends out everything in one step** (the boundary step of
C-050 item 6). -/
theorem nm_out_inner {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {i : Fin (N + 1)}
    (h0 : 0 < (i : ℕ)) (hN : (i : ℕ) < N) : 1 * ∑ j, nmRate N aR aL i j = 1 := by
  rw [nmRate_out]
  simp [h0, hN]
  linarith [h i (by omega)]

/-- **At the left end the place sends out only `aL 0`**: it keeps `aR 0`, the share that would
leave the line. This is where the two encodings differ: the reflection is a place keeping a
share, and the step there is strictly inside the boundary when `aR 0 > 0`. -/
theorem nm_out_zero {N : ℕ} (hN : 0 < N) (aR aL : ℕ → ℝ) :
    ∑ j, nmRate N aR aL 0 j = aL 0 := by
  rw [nmRate_out]
  simp [hN]

/-- At the right end the place sends out only `aR N` and keeps `aL N`. -/
theorem nm_out_last {N : ℕ} (hN : 0 < N) (aR aL : ℕ → ℝ) :
    ∑ j, nmRate N aR aL (Fin.last N) j = aR N := by
  rw [nmRate_out]
  simp [hN]

/-- With chances in `[0, 1]` and no memory, no place sends out more than it holds. -/
theorem nm_out_le {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (hR : ∀ x ≤ N, 0 ≤ aR x)
    (hL : ∀ x ≤ N, 0 ≤ aL x) (i : Fin (N + 1)) : ∑ j, nmRate N aR aL i j ≤ 1 := by
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  rw [nmRate_out]
  have := h i hi; have := hR i hi; have := hL i hi
  split_ifs <;> linarith

/-- The rates are non-negative when the chances are. -/
theorem nmRate_nonneg {N : ℕ} {aR aL : ℕ → ℝ} (hR : ∀ x ≤ N, 0 ≤ aR x)
    (hL : ∀ x ≤ N, 0 ≤ aL x) (i j : Fin (N + 1)) : 0 ≤ nmRate N aR aL i j := by
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  simp only [nmRate, nmR]
  have := hR i hi; have := hL i hi
  split_ifs <;> linarith

/-- A rate from a place to itself would change nothing: `flowStep` depends only on the rates
between distinct places. So writing the reflection as a self-rate instead (so that every place
"sends out everything") gives the same law. -/
theorem flowStep_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) {k k' : ι → ι → ℝ}
    (hk : ∀ i j, i ≠ j → k i j = k' i j) (u : ι → ℝ) :
    DriftDiffusion.flowStep τ k u = DriftDiffusion.flowStep τ k' u := by
  funext i
  simp only [DriftDiffusion.flowStep, DriftDiffusion.netFlow]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · subst hij; ring
  · rw [hk j i hij, hk i j (Ne.symm hij)]

/-! ## 3. It is balanced, and its settled pattern is C-048's settled total -/

/-- Pairwise balance of the line law follows from balance across each link. -/
theorem link_balanced {N : ℕ} {aR aL π : ℕ → ℝ}
    (hlink : ∀ x < N, aL x * π x = aR (x + 1) * π (x + 1)) :
    DriftDiffusion.Balanced (nmRate N aR aL) (fun i => π i) := by
  intro i j
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.2
  simp only [nmRate, nmR]
  by_cases h1 : (j : ℕ) = i + 1
  · have h2 : ¬ ((i : ℕ) = (i : ℕ) + 1 + 1) := by omega
    simp only [h1, h2, ↓reduceIte, add_zero, zero_add]
    exact hlink i (by omega)
  · by_cases h2 : (i : ℕ) = j + 1
    · have h3 : ¬ ((j : ℕ) = (j : ℕ) + 1 + 1) := by omega
      simp only [h2, h3, ↓reduceIte, add_zero, zero_add]
      exact (hlink j (by omega)).symm
    · simp [h1, h2]

/-- ADDED candidate encoding, adopts nothing. A tool only. The profile of the no-memory law:
`(∏_{k<x} odds k) / aR x`, with `odds` C-048's turning odds `(1 - aR) / (1 - aL)`. -/
def nmProfile (aR aL : ℕ → ℝ) (x : ℕ) : ℝ := (∏ k ∈ range x, odds aR aL k) / aR x

/-- At the no-memory point the turning odds are `aL / aR`. -/
theorem odds_nm {aR aL : ℕ → ℝ} {x : ℕ} (h : aR x + aL x = 1) : odds aR aL x = aL x / aR x := by
  unfold odds
  rw [show 1 - aR x = aL x by linarith, show 1 - aL x = aR x by linarith]

/-- The profile balances across every link. -/
theorem nmProfile_link {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL)
    (hR : ∀ x ≤ N, 0 < aR x) {x : ℕ} (hx : x < N) :
    aL x * nmProfile aR aL x = aR (x + 1) * nmProfile aR aL (x + 1) := by
  unfold nmProfile
  rw [prod_range_succ, odds_nm (h x hx.le)]
  have h1 := (hR x hx.le).ne'
  have h2 := (hR (x + 1) hx).ne'
  field_simp

theorem nmProfile_pos {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL)
    (hR : ∀ x ≤ N, 0 < aR x) (hL : ∀ x ≤ N, 0 < aL x) {x : ℕ} (hx : x ≤ N) :
    0 < nmProfile aR aL x := by
  unfold nmProfile
  refine div_pos (prod_pos fun k hk => ?_) (hR x hx)
  have hk' : k ≤ N := by simp at hk; omega
  have := h k hk'; have := hR k hk'; have := hL k hk'
  exact odds_pos (by linarith) (by linarith)

/-- **The no-memory law is balanced against its profile.** -/
theorem nm_balanced {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (hR : ∀ x ≤ N, 0 < aR x) :
    DriftDiffusion.Balanced (nmRate N aR aL) (fun i => nmProfile aR aL i) :=
  link_balanced fun _ hx => nmProfile_link h hR hx

/-- **The places are connected** along the line when no chance is `0`. -/
theorem nm_connected {N : ℕ} {aR aL : ℕ → ℝ} (hR : ∀ x ≤ N, 0 < aR x)
    (hL : ∀ x ≤ N, 0 < aL x) : DriftDiffusion.Connected (nmRate N aR aL) := by
  have up : ∀ m (hm : m < N),
      DriftDiffusion.Linked (nmRate N aR aL) ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := fun m hm => by
    simp only [DriftDiffusion.Linked, nmRate, nmR]
    simp [show ¬ (m = m + 1 + 1) by omega, hL m hm.le]
  have down : ∀ m (hm : m < N),
      DriftDiffusion.Linked (nmRate N aR aL) ⟨m + 1, by omega⟩ ⟨m, by omega⟩ := fun m hm => by
    simp only [DriftDiffusion.Linked, nmRate, nmR]
    simp [show ¬ (m = m + 1 + 1) by omega, hR (m + 1) hm]
  have from0 : ∀ m (hm : m ≤ N),
      Relation.ReflTransGen (DriftDiffusion.Linked (nmRate N aR aL)) 0 ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih => intro hm; exact (ih (by omega)).tail (up m (by omega))
  have to0 : ∀ m (hm : m ≤ N),
      Relation.ReflTransGen (DriftDiffusion.Linked (nmRate N aR aL)) ⟨m, by omega⟩ 0 := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih => intro hm; exact Relation.ReflTransGen.head (down m (by omega)) (ih (by omega))
  intro i j
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.2
  exact (to0 i hi).trans (from0 j hj)

/-- **C-048's settled total is the profile.** At the no-memory point, every settled pattern of the
two-heading walk (`FieldWave.Settled`) has total `u.1 0 · nmProfile x` at every place. -/
theorem settled_occ_eq_profile {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL)
    (hR : ∀ x ≤ N, 0 < aR x) {u : State} (hu : FieldWave.Settled N aR aL u) :
    ∀ x ≤ N, occ u x = u.1 0 * nmProfile aR aL x := by
  have hL1 : ∀ x ≤ N, aL x ≠ 1 := fun x hx => by
    have := h x hx; have := hR x hx; intro e; linarith
  have c := (settled_closed_form hL1 u).mp hu
  intro x hx
  rw [occ, (c x hx).1, (c x hx).2, prod_range_succ, odds_nm (h x hx)]
  unfold nmProfile
  have h1 := (hR x hx).ne'
  have hs : aL x = 1 - aR x := by linarith [h x hx]
  rw [hs]
  field_simp
  ring

/-- **The first-order law's settled states are exactly the multiples of the profile** (no chance
`0` or `1`). -/
theorem flow_settled_iff {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL)
    (hR : ∀ x ≤ N, 0 < aR x) (hL : ∀ x ≤ N, 0 < aL x) (v : Fin (N + 1) → ℝ) :
    DriftDiffusion.Settled (nmRate N aR aL) v ↔ ∃ a : ℝ, ∀ i, v i = a * nmProfile aR aL i :=
  DriftDiffusion.settled_iff_smul (nmRate_nonneg (fun x hx => (hR x hx).le)
    (fun x hx => (hL x hx).le)) (fun i => nmProfile_pos h hR hL (Nat.lt_succ_iff.mp i.2))
    (nm_balanced h hR) (nm_connected hR hL)

/-! ## 4. With a field -/

/-- **A field with no memory fixes the chances**: writing `e x = exp (β (Φ (x+1) − Φ x))`,
`aR x = 1 / (1 + e x)` and `aL x = e x / (1 + e x)`. -/
theorem field_nm_chances {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ} {Φ : ℕ → ℝ}
    (hF : FieldTurning N aR aL β Φ) {x : ℕ} (hx : x ≤ N) :
    aR x = 1 / (1 + Real.exp (β * (Φ (x + 1) - Φ x))) ∧
    aL x = Real.exp (β * (Φ (x + 1) - Φ x)) / (1 + Real.exp (β * (Φ (x + 1) - Φ x))) := by
  have ho := hF x hx
  rw [odds_nm (h x hx)] at ho
  set e := Real.exp (β * (Φ (x + 1) - Φ x)) with he
  have epos : 0 < e := Real.exp_pos _
  have hRne : aR x ≠ 0 := by
    intro h0; rw [h0, div_zero] at ho; linarith
  have hLe : aL x = e * aR x := by rw [← ho]; field_simp
  have hs := h x hx
  have hR' : aR x = 1 / (1 + e) := by
    field_simp; linarith
  refine ⟨hR', ?_⟩
  rw [hLe, hR']; field_simp

/-- ADDED candidate encoding, adopts nothing. A tool only. The field's profile at a place plus
the field's profile one place to the right: `exp (β Φ x) + exp (β Φ (x + 1))`. -/
def fieldTotal (β : ℝ) (Φ : ℕ → ℝ) (x : ℕ) : ℝ := Real.exp (β * Φ x) + Real.exp (β * Φ (x + 1))

theorem exp_step (β : ℝ) (Φ : ℕ → ℝ) (x : ℕ) :
    Real.exp (β * Φ (x + 1)) = Real.exp (β * Φ x) * Real.exp (β * (Φ (x + 1) - Φ x)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Across every link the current each way at `fieldTotal` is `exp (β Φ (x + 1))`. -/
theorem field_nm_link {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ} {Φ : ℕ → ℝ}
    (hF : FieldTurning N aR aL β Φ) {x : ℕ} (hx : x < N) :
    aL x * fieldTotal β Φ x = Real.exp (β * Φ (x + 1)) ∧
    aR (x + 1) * fieldTotal β Φ (x + 1) = Real.exp (β * Φ (x + 1)) := by
  obtain ⟨_, hLx⟩ := field_nm_chances h hF hx.le
  obtain ⟨hRx1, _⟩ := field_nm_chances h hF (show x + 1 ≤ N by omega)
  unfold fieldTotal
  have p1 : 0 < 1 + Real.exp (β * (Φ (x + 1) - Φ x)) := by positivity
  have p2 : 0 < 1 + Real.exp (β * (Φ (x + 1 + 1) - Φ (x + 1))) := by positivity
  constructor
  · rw [hLx, exp_step β Φ x]
    field_simp
  · rw [hRx1, exp_step β Φ (x + 1)]
    field_simp

/-- **With a field and no memory, the first-order law is balanced against
`exp (β Φ x) + exp (β Φ (x + 1))`**, and its settled states are the multiples of it. -/
theorem field_nm_balanced {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ} {Φ : ℕ → ℝ}
    (hF : FieldTurning N aR aL β Φ) :
    DriftDiffusion.Balanced (nmRate N aR aL) (fun i => fieldTotal β Φ i) :=
  link_balanced fun x hx => by
    obtain ⟨a, b⟩ := field_nm_link h hF hx
    rw [a, b]

/-- Under a field with no memory no chance is `0` or `1`. -/
theorem field_nm_pos {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ} {Φ : ℕ → ℝ}
    (hF : FieldTurning N aR aL β Φ) : (∀ x ≤ N, 0 < aR x) ∧ (∀ x ≤ N, 0 < aL x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [(field_nm_chances h hF hx).1]; positivity
  · rw [(field_nm_chances h hF hx).2]; positivity

theorem field_flow_settled_iff {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ}
    {Φ : ℕ → ℝ} (hF : FieldTurning N aR aL β Φ) (v : Fin (N + 1) → ℝ) :
    DriftDiffusion.Settled (nmRate N aR aL) v ↔ ∃ a : ℝ, ∀ i, v i = a * fieldTotal β Φ i := by
  obtain ⟨hR, hL⟩ := field_nm_pos h hF
  exact DriftDiffusion.settled_iff_smul (nmRate_nonneg (fun x hx => (hR x hx).le)
    (fun x hx => (hL x hx).le)) (fun i => by unfold fieldTotal; positivity)
    (field_nm_balanced h hF) (nm_connected hR hL)

/-- **Compared with C-046 item 4.** With a field and no memory, the first-order law is balanced
against `exp (β Φ)` if and only if the field's step `β (Φ (x + 1) − Φ x)` is the same on every
two consecutive links `x, x + 1` with `x + 1 ≤ N` (the last of these uses the boundary value
`Φ (N + 1)`): exactly where the field is straight. -/
theorem field_nm_balanced_exp_iff {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ}
    {Φ : ℕ → ℝ} (hF : FieldTurning N aR aL β Φ) :
    DriftDiffusion.Balanced (nmRate N aR aL) (fun i => Real.exp (β * Φ i)) ↔
      ∀ x < N, β * (Φ (x + 2) - Φ (x + 1)) = β * (Φ (x + 1) - Φ x) := by
  have key : ∀ x < N, (aL x * Real.exp (β * Φ x) = aR (x + 1) * Real.exp (β * Φ (x + 1)) ↔
      β * (Φ (x + 2) - Φ (x + 1)) = β * (Φ (x + 1) - Φ x)) := fun x hx => by
    obtain ⟨_, hLx⟩ := field_nm_chances h hF hx.le
    obtain ⟨hRx1, _⟩ := field_nm_chances h hF (show x + 1 ≤ N by omega)
    rw [hLx, hRx1, exp_step β Φ x]
    set e1 := Real.exp (β * (Φ (x + 1) - Φ x)) with he1
    set e2 := Real.exp (β * (Φ (x + 1 + 1) - Φ (x + 1))) with he2
    have q1 : 0 < e1 := Real.exp_pos _
    have q2 : 0 < e2 := Real.exp_pos _
    have q0 : 0 < Real.exp (β * Φ x) := Real.exp_pos _
    rw [show x + 2 = x + 1 + 1 by ring]
    constructor
    · intro hh
      have : e2 = e1 := by
        field_simp at hh
        nlinarith [mul_pos q0 q1]
      exact Real.exp_injective (by rw [← he1, ← he2]; exact this)
    · intro hh
      have : e2 = e1 := by rw [he1, he2, hh]
      rw [this]
      field_simp
  constructor
  · intro hb x hx
    have := hb ⟨x, by omega⟩ ⟨x + 1, by omega⟩
    simp only [nmRate, nmR] at this
    simp [show ¬ (x = x + 1 + 1) by omega] at this
    exact (key x hx).mp this
  · intro hs
    exact link_balanced fun x hx => (key x hx).mpr (hs x hx)

/-- ADDED candidate encoding, adopts nothing. A tool only. Symmetric link strength `C` between
neighbours on the line, nothing elsewhere. -/
def lineLinks (N : ℕ) (C : ℝ) : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j =>
  if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then C else 0

/-- **At a straight field the no-memory law is C-046's reading (a) exactly.** If the field's step
is `β (Φ (x + 1) − Φ x) = s` at every place (including the boundary value `Φ (N + 1)`), the
no-memory field rates are `driftRate` with symmetric neighbour links of strength
`1 / (exp (s/2) + exp (-s/2))`. -/
theorem straight_field_drift {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {β : ℝ}
    {Φ : ℕ → ℝ} (hF : FieldTurning N aR aL β Φ) {s : ℝ}
    (hΦ : ∀ x ≤ N, β * (Φ (x + 1) - Φ x) = s) :
    nmRate N aR aL = DriftDiffusion.driftRate
      (lineLinks N (1 / (Real.exp (s / 2) + Real.exp (-(s / 2))))) β (fun i => Φ i) := by
  have hq : 0 < Real.exp (s / 2) := Real.exp_pos _
  have hneg : Real.exp (-(s / 2)) = (Real.exp (s / 2))⁻¹ := Real.exp_neg _
  have hsq : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  funext i j
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.2
  simp only [nmRate, nmR, DriftDiffusion.driftRate, lineLinks]
  by_cases h1 : (j : ℕ) = i + 1
  · have h2 : ¬ ((i : ℕ) = (i : ℕ) + 1 + 1) := by omega
    simp only [h1, h2, true_or, ↓reduceIte, add_zero]
    rw [(field_nm_chances h hF hi).2, hΦ i hi]
    rw [hsq, hneg]
    field_simp
    ring
  · by_cases h2 : (i : ℕ) = j + 1
    · have h3 : ¬ ((j : ℕ) = (j : ℕ) + 1 + 1) := by omega
      simp only [h2, h3, or_true, ↓reduceIte, zero_add]
      rw [(field_nm_chances h hF (show (j : ℕ) + 1 ≤ N by omega)).1, hΦ (j + 1) (by omega)]
      rw [show β * (Φ (j : ℕ) - Φ ((j : ℕ) + 1)) / 2 = -(s / 2) by
        rw [← hΦ j hj]; ring]
      rw [hsq, hneg]
      field_simp
      ring
    · simp [h1, h2]

/-! ## 5. Alternation at the boundary step (corrected), and the lazy version -/

/-- **An end keeps a share.** At the no-memory point, on two or more places, a run that starts
with everything at place `0` still holds `aR 0` of it at place `0` after one step. So with
`aR 0 > 0` the run does not alternate between even and odd places. -/
theorem end_keeps {N : ℕ} (hN : 0 < N) {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) {u0 : State}
    (hu : ∀ y ≤ N, y ≠ 0 → occ u0 y = 0) :
    occ (walk N aR aL u0 1) 0 = aR 0 * occ u0 0 := by
  show occ (step N aR aL u0) 0 = _
  rw [occ_step_nm h u0 (Nat.zero_le _)]
  unfold nmLaw
  have hN' : (0 : ℕ) ≠ N := by omega
  simp only [↓reduceIte, hN', zero_add, hu 1 (by omega) one_ne_zero, mul_zero, add_zero]

/-- **The exact small case: two places, equal chances `1/2`.** From one unit at place `0` the
totals are `(1/2, 1/2)` after one step and at every step after: the run settles at once and does
not alternate. -/
theorem two_places_settle (t : ℕ) :
    occ (walk 1 (fun _ => 1 / 2) (fun _ => 1 / 2)
        ((fun x => if x = 0 then 1 else 0), fun _ => 0) (t + 1)) 0 = 1 / 2 ∧
    occ (walk 1 (fun _ => 1 / 2) (fun _ => 1 / 2)
        ((fun x => if x = 0 then 1 else 0), fun _ => 0) (t + 1)) 1 = 1 / 2 := by
  have h : NoMemory 1 (fun _ => (1 : ℝ) / 2) (fun _ => 1 / 2) := fun _ _ => by norm_num
  induction t with
  | zero =>
    show occ (step 1 _ _ _) 0 = 1 / 2 ∧ occ (step 1 _ _ _) 1 = 1 / 2
    rw [occ_step_nm h _ (by norm_num), occ_step_nm h _ (by norm_num)]
    norm_num [nmLaw, occ, walk]
  | succ t ih =>
    show occ (step 1 _ _ _) 0 = 1 / 2 ∧ occ (step 1 _ _ _) 1 = 1 / 2
    rw [occ_step_nm h _ (by norm_num), occ_step_nm h _ (by norm_num)]
    simp only [nmLaw, ↓reduceIte, one_ne_zero, Nat.sub_self, zero_add]
    rw [ih.1, ih.2]
    norm_num

/-- **Alternation, where it holds.** At the no-memory point, if the ends keep nothing
(`aR 0 = 0` and `aL N = 0`, so every place sends out everything), a run whose total sits on
places of one parity sits, after `t` steps, on places of the parity shifted by `t`. -/
theorem parity_alternates {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (h0 : aR 0 = 0)
    (hN : aL N = 0) {u0 : State} {x0 : ℕ} (hu : ∀ y ≤ N, (y + x0) % 2 = 1 → occ u0 y = 0)
    (t : ℕ) : ∀ y ≤ N, (y + x0 + t) % 2 = 1 → occ (walk N aR aL u0 t) y = 0 := by
  induction t with
  | zero => exact fun y hy hp => hu y hy (by simpa using hp)
  | succ t ih =>
    intro y hy hp
    show occ (step N aR aL _) y = 0
    rw [occ_step_nm h _ hy]
    unfold nmLaw
    have t1 : (if y = 0 then aR 0 * occ (walk N aR aL u0 t) 0
        else aL (y - 1) * occ (walk N aR aL u0 t) (y - 1)) = 0 := by
      split_ifs with hy0
      · rw [h0, zero_mul]
      · rw [ih (y - 1) (by omega) (by omega), mul_zero]
    have t2 : (if y = N then aL N * occ (walk N aR aL u0 t) N
        else aR (y + 1) * occ (walk N aR aL u0 t) (y + 1)) = 0 := by
      split_ifs with hyN
      · rw [hN, zero_mul]
      · rw [ih (y + 1) (by omega) (by omega), mul_zero]
    rw [t1, t2, add_zero]

/-- **When the ends keep nothing the run never settles.** From one unit at a place `x0`, at the
no-memory point with `aR 0 = 0` and `aL N = 0`, the totals do not converge at every place: the
amount on places of the parity of `x0` is `1` at even steps and `0` at odd steps. -/
theorem parity_not_tendsto {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (h0 : aR 0 = 0)
    (hN : aL N = 0) {u0 : State} {x0 : ℕ} (hx0 : x0 ≤ N) (hu : ∀ y ≤ N, y ≠ x0 → occ u0 y = 0)
    (h1 : occ u0 x0 = 1) :
    ¬ ∀ y ≤ N, ∃ L, Tendsto (fun t => occ (walk N aR aL u0 t) y) atTop (𝓝 L) := by
  intro hconv
  have hu' : ∀ y ≤ N, (y + x0) % 2 = 1 → occ u0 y = 0 := fun y hy hp =>
    hu y hy (by rintro rfl; omega)
  have par := parity_alternates h h0 hN hu'
  set E := (range (N + 1)).filter (fun y => (y + x0) % 2 = 0) with hE
  set S : ℕ → ℝ := fun t => ∑ y ∈ E, occ (walk N aR aL u0 t) y with hS
  have tot : ∀ t, ∑ y ∈ range (N + 1), occ (walk N aR aL u0 t) y = 1 := fun t => by
    have := total_walk N aR aL u0 t
    unfold FieldWave.total at this
    rw [this, sum_eq_single_of_mem x0 (by simp; omega) (fun y hy hne => hu y (by simp at hy; omega) hne),
      h1]
  have even : ∀ n, S (2 * n) = 1 := fun n => by
    rw [← tot (2 * n), ← sum_filter_add_sum_filter_not (range (N + 1))
      (fun y => (y + x0) % 2 = 0)]
    have : ∑ y ∈ (range (N + 1)).filter (fun y => ¬ (y + x0) % 2 = 0),
        occ (walk N aR aL u0 (2 * n)) y = 0 :=
      sum_eq_zero fun y hy => by
        simp only [mem_filter, mem_range] at hy
        exact par (2 * n) y (by omega) (by omega)
    rw [this, add_zero]
  have odd : ∀ n, S (2 * n + 1) = 0 := fun n =>
    sum_eq_zero fun y hy => by
      simp only [hE, mem_filter, mem_range] at hy
      exact par (2 * n + 1) y (by omega) (by omega)
  have hL : ∀ y ∈ E, ∃ L, Tendsto (fun t => occ (walk N aR aL u0 t) y) atTop (𝓝 L) :=
    fun y hy => hconv y (by simp only [hE, mem_filter, mem_range] at hy; omega)
  choose L hL using hL
  have hSt : Tendsto S atTop (𝓝 (∑ y ∈ E.attach, L y.1 y.2)) := by
    have : S = fun t => ∑ y ∈ E.attach, occ (walk N aR aL u0 t) y.1 := by
      funext t; rw [hS, sum_attach E (fun y => occ (walk N aR aL u0 t) y)]
    rw [this]
    exact tendsto_finsetSum _ fun y _ => hL y.1 y.2
  have t2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have t3 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have a1 := hSt.comp t2
  have a2 := hSt.comp t3
  have e1 : S ∘ (fun n : ℕ => 2 * n) = fun _ => 1 := funext even
  have e2 : S ∘ (fun n : ℕ => 2 * n + 1) = fun _ => 0 := funext odd
  rw [e1] at a1
  rw [e2] at a2
  have := (tendsto_nhds_unique a1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique a2 tendsto_const_nhds)
  norm_num at this

/-- ADDED candidate encoding, adopts nothing. **The lazy walk**: each amount stays where it is,
on its heading, with chance `s`; otherwise it takes one step of the walk. -/
def lazyStep (N : ℕ) (aR aL : ℕ → ℝ) (s : ℝ) (u : State) : State :=
  (fun x => s * u.1 x + (1 - s) * (step N aR aL u).1 x,
   fun x => s * u.2 x + (1 - s) * (step N aR aL u).2 x)

/-- The run of the lazy walk. -/
def lazyWalk (N : ℕ) (aR aL : ℕ → ℝ) (s : ℝ) (u0 : State) : ℕ → State
  | 0 => u0
  | t + 1 => lazyStep N aR aL s (lazyWalk N aR aL s u0 t)

/-- **The lazy no-memory walk's totals are a run of the flow law with step `1 - s`.** -/
theorem occ_lazyWalk_eq_flowRun {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (s : ℝ)
    (u0 : State) (t : ℕ) :
    (fun i : Fin (N + 1) => occ (lazyWalk N aR aL s u0 t) i) =
      DriftDiffusion.flowRun (1 - s) (nmRate N aR aL) (fun i => occ u0 i) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DriftDiffusion.flowRun, ← ih]
    funext i
    have e := congrFun (occ_step_eq_flowStep h (lazyWalk N aR aL s u0 t)) i
    simp only [DriftDiffusion.flowStep] at e ⊢
    show occ (lazyStep N aR aL s _) i = _
    simp only [lazyStep, occ] at e ⊢
    linear_combination (1 - s) * e

/-- **The lazy version is strictly inside the step condition and converges.** At the no-memory
point with no chance `0` or `1`, for `0 < s < 1`, every run of the lazy walk converges in totals,
place by place, to its total shared out in proportion to the profile (which is C-048's settled
total, `settled_occ_eq_profile`). -/
theorem lazy_tendsto {N : ℕ} {aR aL : ℕ → ℝ} (h : NoMemory N aR aL) (hR : ∀ x ≤ N, 0 < aR x)
    (hL : ∀ x ≤ N, 0 < aL x) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u0 : State)
    (i : Fin (N + 1)) :
    Tendsto (fun t => occ (lazyWalk N aR aL s u0 t) i) atTop
      (𝓝 (DriftDiffusion.total (fun j : Fin (N + 1) => occ u0 j) /
        DriftDiffusion.total (fun j : Fin (N + 1) => nmProfile aR aL j) * nmProfile aR aL i)) := by
  have e : (fun t => occ (lazyWalk N aR aL s u0 t) i) =
      fun t => DriftDiffusion.flowRun (1 - s) (nmRate N aR aL) (fun j => occ u0 j) t i :=
    funext fun t => congrFun (occ_lazyWalk_eq_flowRun h s u0 t) i
  rw [e]
  have hR0 : ∀ x ≤ N, 0 ≤ aR x := fun x hx => (hR x hx).le
  have hL0 : ∀ x ≤ N, 0 ≤ aL x := fun x hx => (hL x hx).le
  refine DriftDiffusion.flowRun_tendsto (by linarith) (nmRate_nonneg hR0 hL0)
    (fun j => nmProfile_pos h hR hL (Nat.lt_succ_iff.mp j.2)) (nm_balanced h hR)
    (nm_connected hR hL) (fun j => ?_) _ i
  have := nm_out_le h hR0 hL0 j
  have hpos : 0 < 1 - s := by linarith
  nlinarith

/-! ## 6. The family: every step is a mixture of the first-order step and the pure wave -/

/-- At any chances, the switch at a place sends the no-memory share by the total and keeps the
memory share `keep x = 1 - aR x - aL x` on its heading. -/
theorem turn_split (aR aL : ℕ → ℝ) (u : State) (x : ℕ) :
    turnR aR aL u x = aL x * occ u x + keep aR aL x * u.1 x ∧
    turnL aR aL u x = aR x * occ u x + keep aR aL x * u.2 x := by
  unfold turnR turnL occ keep
  constructor <;> ring

/-- **One step is linear in the chances.** For any two sets of chances and any `c`, the step at
the mixed chances is the same mixture of the two steps, at every place and for every state. -/
theorem step_mix (N : ℕ) (aR₁ aL₁ aR₂ aL₂ : ℕ → ℝ) (c : ℝ) (u : State) (y : ℕ) :
    (step N (fun x => c * aR₁ x + (1 - c) * aR₂ x) (fun x => c * aL₁ x + (1 - c) * aL₂ x) u).1 y
        = c * (step N aR₁ aL₁ u).1 y + (1 - c) * (step N aR₂ aL₂ u).1 y ∧
    (step N (fun x => c * aR₁ x + (1 - c) * aR₂ x) (fun x => c * aL₁ x + (1 - c) * aL₂ x) u).2 y
        = c * (step N aR₁ aL₁ u).2 y + (1 - c) * (step N aR₂ aL₂ u).2 y := by
  simp only [step, turnR, turnL]
  constructor <;> split_ifs <;> ring

/-- **A fixed memory share `k` is a mixture.** For any chances and any `k ≠ 1`, one step of the
walk is `1 - k` times a step at the chances `aR / (1 - k)`, `aL / (1 - k)` plus `k` times the pure
wave (no turning). -/
theorem memory_mix (N : ℕ) (aR aL : ℕ → ℝ) {k : ℝ} (hk : k ≠ 1) (u : State) (y : ℕ) :
    (step N aR aL u).1 y = (1 - k) * (step N (fun x => aR x / (1 - k)) (fun x => aL x / (1 - k)) u).1 y
        + k * (step N (fun _ => 0) (fun _ => 0) u).1 y ∧
    (step N aR aL u).2 y = (1 - k) * (step N (fun x => aR x / (1 - k)) (fun x => aL x / (1 - k)) u).2 y
        + k * (step N (fun _ => 0) (fun _ => 0) u).2 y := by
  have hk' : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have eR : aR = fun x => (1 - k) * (aR x / (1 - k)) + (1 - (1 - k)) * 0 := by
    funext x; field_simp; ring
  have eL : aL = fun x => (1 - k) * (aL x / (1 - k)) + (1 - (1 - k)) * 0 := by
    funext x; field_simp; ring
  have m := step_mix N (fun x => aR x / (1 - k)) (fun x => aL x / (1 - k)) (fun _ => 0)
    (fun _ => 0) (1 - k) u y
  rw [← eR, ← eL] at m
  rw [m.1, m.2]
  constructor <;> ring

/-- Where the memory share is `k` at every place (`aR x + aL x = 1 - k`, `k ≠ 1`), the rescaled
chances have no memory, and keep the bias `aL / aR`. -/
theorem memory_mix_noMemory {N : ℕ} {aR aL : ℕ → ℝ} {k : ℝ} (hk : k ≠ 1)
    (hs : ∀ x ≤ N, aR x + aL x = 1 - k) :
    NoMemory N (fun x => aR x / (1 - k)) (fun x => aL x / (1 - k)) := fun x hx => by
  have hk' : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  rw [← add_div, hs x hx, div_self hk']

/-- **The exact sense in which the first-order law is one end of the family.** Where the memory
share is `k` at every place, the walk's totals after one step are `1 - k` times the first-order
law (with the same bias, rescaled to no memory) plus `k` times the totals of the pure wave, for
every state and at every place including the ends. -/
theorem occ_memory_mix {N : ℕ} {aR aL : ℕ → ℝ} {k : ℝ} (hk : k ≠ 1)
    (hs : ∀ x ≤ N, aR x + aL x = 1 - k) (u : State) {y : ℕ} (hy : y ≤ N) :
    occ (step N aR aL u) y =
      (1 - k) * nmLaw N (fun x => aR x / (1 - k)) (fun x => aL x / (1 - k)) (occ u) y
        + k * occ (step N (fun _ => 0) (fun _ => 0) u) y := by
  obtain ⟨m1, m2⟩ := memory_mix N aR aL hk u y
  rw [← occ_step_nm (memory_mix_noMemory hk hs) u hy]
  unfold occ
  rw [m1, m2]; ring

/-- **Equal chances `a`: `2a` times the averaging step plus `1 - 2a` times the pure wave.** The
averaging step is the walk at `a = 1/2`, which is the first-order law; `1 - 2a` is the memory
share, and `2a` is the damping rate of C-043 item 4's telegraph law. -/
theorem uniform_mix (N : ℕ) (a : ℝ) (u : State) (y : ℕ) :
    (step N (fun _ => a) (fun _ => a) u).1 y =
        2 * a * (step N (fun _ => 1 / 2) (fun _ => 1 / 2) u).1 y
          + (1 - 2 * a) * (step N (fun _ => 0) (fun _ => 0) u).1 y ∧
    (step N (fun _ => a) (fun _ => a) u).2 y =
        2 * a * (step N (fun _ => 1 / 2) (fun _ => 1 / 2) u).2 y
          + (1 - 2 * a) * (step N (fun _ => 0) (fun _ => 0) u).2 y := by
  have e : (fun _ : ℕ => a) = fun x => 2 * a * (fun _ : ℕ => (1 : ℝ) / 2) x
      + (1 - 2 * a) * (fun _ : ℕ => (0 : ℝ)) x := by
    funext x; ring
  have m := step_mix N (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) (2 * a) u y
  rw [← e] at m
  exact m

/-- **On two or more places, the walk with equal chances `a` everywhere has a first-order law in
its totals exactly when `a = 1/2`.** -/
theorem uniform_closed_iff {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ClosedLaw N (fun _ => a) (fun _ => a) ↔ a = 1 / 2 := by
  constructor
  · intro hc
    have := noMemory_of_closedLaw hN hc 0 (Nat.zero_le _)
    linarith
  · rintro rfl
    exact closedLaw_of_noMemory fun _ _ => by norm_num

end

end ObeliskV1.WaveToFlow
