import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FieldWave.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A two-heading walk on a finite line of fixed places whose turning a field may bias
# (candidate encoding)

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code, alpha-trion, 2026-11-11), **tracker #160**
(`records/runs/20261111-formal-edition/FieldWave-RESULTS.md`; exact exploration
`records/runs/20261111-formal-edition/FieldWave-explore.py`). Outside the build root: build it
with `lake build ObeliskV1.FieldWave`; axioms in `check/FieldWaveAxioms.lean`. Mathlib only; no
other module is imported or edited. Nothing here is adopted and nothing here is theory text; no
law of change is chosen.

## The model (all ADDED candidate encodings)

* Places `0, 1, …, N` on a line (`N + 1` fixed places). A state gives, at every place, an amount
  heading right (`u.1 x`) and an amount heading left (`u.2 x`). Values at indices above `N` are
  carried by the type but play no part: every statement is about places `x ≤ N`.
* One step: at each place `x` the right-heading amount switches to left with chance `aR x`, the
  left-heading amount switches to right with chance `aL x` (`turnR`, `turnL`); then everything
  moves one place in the heading it now holds.
* **Ends (chosen here: reflecting).** What would move right off place `N` stays at `N` and heads
  left; what would move left off place `0` stays at `0` and heads right. Nothing enters or leaves.
* A field enters only through the two switching chances, which may differ by place and by heading.
  Hypothesis: a field biases which way the medium turns, not how fast it travels. Test: under a
  field the settled heading amounts satisfy the exact log-gradient law `settled_log_gradient`;
  under no switching a disturbance returns exactly after `2 (N + 1)` steps (`noSwitch_period`).

Contrast with `Obelisk.WaveOnLattice` (one switching chance, infinite line, no field) and with
`Obelisk.DriftDiffusion` (a first-order relaxing law on places, which cannot carry a wave).
-/

namespace ObeliskV1.FieldWave

open Finset

/-- ADDED candidate encoding, adopts nothing. A state on places `0..N`: amount heading right,
amount heading left, at each place. -/
abbrev State := (ℕ → ℝ) × (ℕ → ℝ)

/-- Amount heading right at place `x` after switching there. -/
def turnR (aR aL : ℕ → ℝ) (u : State) (x : ℕ) : ℝ := (1 - aR x) * u.1 x + aL x * u.2 x

/-- Amount heading left at place `x` after switching there. -/
def turnL (aR aL : ℕ → ℝ) (u : State) (x : ℕ) : ℝ := aR x * u.1 x + (1 - aL x) * u.2 x

/-- Switching does not change the amount at a place. -/
theorem turn_sum (aR aL : ℕ → ℝ) (u : State) (x : ℕ) :
    turnR aR aL u x + turnL aR aL u x = u.1 x + u.2 x := by
  unfold turnR turnL; ring

/-- ADDED candidate encoding, adopts nothing. One step: switch at each place (chances `aR x` right
to left, `aL x` left to right), then move one place; **reflecting ends** at `0` and `N`.
Hypothesis and test: module docstring. -/
def step (N : ℕ) (aR aL : ℕ → ℝ) (u : State) : State :=
  (fun y => if y = 0 then turnL aR aL u 0 else turnR aR aL u (y - 1),
   fun y => if y = N then turnR aR aL u N else turnL aR aL u (y + 1))

/-- The state after `t` steps. -/
def walk (N : ℕ) (aR aL : ℕ → ℝ) (u₀ : State) : ℕ → State
  | 0 => u₀
  | t + 1 => step N aR aL (walk N aR aL u₀ t)

theorem step_fst_zero (N : ℕ) (aR aL : ℕ → ℝ) (u : State) :
    (step N aR aL u).1 0 = turnL aR aL u 0 := by simp [step]

theorem step_fst_succ (N : ℕ) (aR aL : ℕ → ℝ) (u : State) (y : ℕ) :
    (step N aR aL u).1 (y + 1) = turnR aR aL u y := by simp [step]

theorem step_snd_last (N : ℕ) (aR aL : ℕ → ℝ) (u : State) :
    (step N aR aL u).2 N = turnR aR aL u N := by simp [step]

theorem step_snd_ne {N : ℕ} (aR aL : ℕ → ℝ) (u : State) {y : ℕ} (hy : y ≠ N) :
    (step N aR aL u).2 y = turnL aR aL u (y + 1) := by simp [step, hy]

/-- Total amount at a place (both headings). -/
def occ (u : State) (x : ℕ) : ℝ := u.1 x + u.2 x

/-- Total amount over the places `0..N`. -/
def total (N : ℕ) (u : State) : ℝ := ∑ x ∈ range (N + 1), occ u x

/-! ## 1. Conservation -/

/-- **The total is conserved by one step**, for every real switching chance. -/
theorem total_step (N : ℕ) (aR aL : ℕ → ℝ) (u : State) :
    total N (step N aR aL u) = total N u := by
  unfold total occ
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∑ x ∈ range (N + 1), (step N aR aL u).1 x =
      turnL aR aL u 0 + ∑ x ∈ range N, turnR aR aL u x := by
    rw [sum_range_succ', step_fst_zero]
    simp only [step_fst_succ]
    ring
  have h2 : ∑ x ∈ range (N + 1), (step N aR aL u).2 x =
      ∑ x ∈ range N, turnL aR aL u (x + 1) + turnR aR aL u N := by
    rw [sum_range_succ, step_snd_last]
    congr 1
    exact sum_congr rfl fun x hx => step_snd_ne aR aL u (by simp at hx; omega)
  have h3 : ∑ x ∈ range (N + 1), (u.1 x + u.2 x) =
      ∑ x ∈ range (N + 1), turnR aR aL u x + ∑ x ∈ range (N + 1), turnL aR aL u x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (turn_sum aR aL u x).symm
  rw [h1, h2, ← sum_add_distrib, h3, sum_range_succ (fun x => turnR aR aL u x),
    sum_range_succ' (fun x => turnL aR aL u x)]
  ring

/-- **The total is conserved** along the whole walk, for every real switching chance. -/
theorem total_walk (N : ℕ) (aR aL : ℕ → ℝ) (u₀ : State) (t : ℕ) :
    total N (walk N aR aL u₀ t) = total N u₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk, total_step, ih]

/-- With switching chances in `[0, 1]`, amounts that start non-negative stay non-negative. -/
theorem walk_nonneg {N : ℕ} {aR aL : ℕ → ℝ} (hR : ∀ x, 0 ≤ aR x ∧ aR x ≤ 1)
    (hL : ∀ x, 0 ≤ aL x ∧ aL x ≤ 1) {u₀ : State} (h0 : ∀ x, 0 ≤ u₀.1 x ∧ 0 ≤ u₀.2 x) (t : ℕ) :
    ∀ x, 0 ≤ (walk N aR aL u₀ t).1 x ∧ 0 ≤ (walk N aR aL u₀ t).2 x := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have pR : ∀ y, 0 ≤ turnR aR aL (walk N aR aL u₀ t) y := fun y => by
      unfold turnR
      have := hR y; have := hL y; have := ih y
      nlinarith
    have pL : ∀ y, 0 ≤ turnL aR aL (walk N aR aL u₀ t) y := fun y => by
      unfold turnL
      have := hR y; have := hL y; have := ih y
      nlinarith
    intro x
    simp only [walk, step]
    constructor
    · split_ifs <;> simp [pR, pL]
    · split_ifs <;> simp [pR, pL]

/-! ## 2. The settled patterns -/

/-- A pattern is settled when one step leaves every place's two amounts unchanged. -/
def Settled (N : ℕ) (aR aL : ℕ → ℝ) (u : State) : Prop :=
  ∀ x ≤ N, (step N aR aL u).1 x = u.1 x ∧ (step N aR aL u).2 x = u.2 x

/-- **The exact settled condition.** A pattern is settled if and only if (a) on every link the
amount arriving heading right equals the amount leaving heading left,
`u.1 (x + 1) = u.2 x`, and (b) at every place the amounts that keep their heading balance,
`(1 - aR x) u.1 x = (1 - aL x) u.2 x`. No hypothesis on the switching chances. -/
theorem settled_iff (N : ℕ) (aR aL : ℕ → ℝ) (u : State) :
    Settled N aR aL u ↔
      (∀ x < N, u.1 (x + 1) = u.2 x) ∧ (∀ x ≤ N, (1 - aR x) * u.1 x = (1 - aL x) * u.2 x) := by
  constructor
  · intro hS
    -- every place sends back left exactly what arrived heading right
    have key : ∀ x ≤ N, turnL aR aL u x = u.1 x := by
      intro x
      induction x with
      | zero =>
        intro _
        have := (hS 0 (Nat.zero_le _)).1
        rwa [step_fst_zero] at this
      | succ x ih =>
        intro hx
        have hx' : x ≤ N := by omega
        have hsum := turn_sum aR aL u x
        have hr : turnR aR aL u x = u.2 x := by linarith [ih hx']
        have a1 := (hS (x + 1) hx).1
        have a2 := (hS x hx').2
        rw [step_fst_succ] at a1
        rw [step_snd_ne aR aL u (by omega)] at a2
        rw [a2, ← hr, a1]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have a1 := (hS (x + 1) (by omega)).1
      rw [step_fst_succ] at a1
      have hr : turnR aR aL u x = u.2 x := by
        linarith [key x (by omega), turn_sum aR aL u x]
      rw [← a1, hr]
    · have := key x hx
      unfold turnL at this
      linarith
  · rintro ⟨hb, hp⟩ x hx
    have hl : ∀ y ≤ N, turnL aR aL u y = u.1 y := fun y hy => by
      unfold turnL; linarith [hp y hy]
    have hr : ∀ y ≤ N, turnR aR aL u y = u.2 y := fun y hy => by
      unfold turnR; linarith [hp y hy]
    constructor
    · rcases x with _ | y
      · rw [step_fst_zero]; exact hl 0 (Nat.zero_le _)
      · rw [step_fst_succ, hr y (by omega), hb y (by omega)]
    · by_cases hN : x = N
      · subst hN; rw [step_snd_last]; exact hr x le_rfl
      · rw [step_snd_ne aR aL u hN, hl (x + 1) (by omega), hb x (by omega)]

/-- The turning odds at a place: `(1 - aR x) / (1 - aL x)`. -/
noncomputable def odds (aR aL : ℕ → ℝ) (x : ℕ) : ℝ := (1 - aR x) / (1 - aL x)

/-- **The settled pattern in closed form.** If no place switches left-heading amounts with
certainty (`aL x ≠ 1`), a pattern is settled if and only if
`u.1 x = u.1 0 · ∏_{k < x} odds k` and `u.2 x = u.1 0 · ∏_{k ≤ x} odds k` at every place. -/
theorem settled_closed_form {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) (u : State) :
    Settled N aR aL u ↔ ∀ x ≤ N,
      u.1 x = u.1 0 * ∏ k ∈ range x, odds aR aL k ∧
      u.2 x = u.1 0 * ∏ k ∈ range (x + 1), odds aR aL k := by
  have place : ∀ x ≤ N, ((1 - aR x) * u.1 x = (1 - aL x) * u.2 x ↔
      u.2 x = u.1 x * odds aR aL x) := fun x hx => by
    have h : (1 - aL x) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hL x hx))
    unfold odds
    constructor
    · intro e; field_simp; linarith
    · intro e; rw [e]; field_simp
  rw [settled_iff]
  constructor
  · rintro ⟨hb, hp⟩ x
    induction x with
    | zero =>
      intro h0
      refine ⟨by simp, ?_⟩
      rw [(place 0 h0).mp (hp 0 h0)]; simp
    | succ x ih =>
      intro hx
      obtain ⟨_, h2⟩ := ih (by omega)
      have e1 : u.1 (x + 1) = u.1 0 * ∏ k ∈ range (x + 1), odds aR aL k := by
        rw [hb x (by omega), h2]
      refine ⟨e1, ?_⟩
      rw [(place (x + 1) hx).mp (hp (x + 1) hx), e1, prod_range_succ _ (x + 1)]
      ring
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => (place x hx).mpr ?_⟩
    · rw [(h (x + 1) (by omega)).1, (h x (by omega)).2]
    · rw [(h x hx).2, (h x hx).1, prod_range_succ]; ring

/-- With switching chances below `1`, every turning odds is positive. -/
theorem odds_pos {aR aL : ℕ → ℝ} {x : ℕ} (hR : aR x < 1) (hL : aL x < 1) :
    0 < odds aR aL x :=
  div_pos (by linarith) (by linarith)

/-- **The settled pattern is unique for a given total.** With all switching chances below `1`,
two settled patterns with the same total agree at every place. -/
theorem settled_unique {N : ℕ} {aR aL : ℕ → ℝ} (hR : ∀ x ≤ N, aR x < 1) (hL : ∀ x ≤ N, aL x < 1)
    {u v : State} (hu : Settled N aR aL u) (hv : Settled N aR aL v)
    (htot : total N u = total N v) : ∀ x ≤ N, u.1 x = v.1 x ∧ u.2 x = v.2 x := by
  have hL' : ∀ x ≤ N, aL x ≠ 1 := fun x hx => ne_of_lt (hL x hx)
  have cu := (settled_closed_form hL' u).mp hu
  have cv := (settled_closed_form hL' v).mp hv
  set W : ℝ := ∑ x ∈ range (N + 1),
    (∏ k ∈ range x, odds aR aL k + ∏ k ∈ range (x + 1), odds aR aL k) with hW
  have tot : ∀ w : State, (∀ x ≤ N, w.1 x = w.1 0 * ∏ k ∈ range x, odds aR aL k ∧
      w.2 x = w.1 0 * ∏ k ∈ range (x + 1), odds aR aL k) → total N w = w.1 0 * W := by
    intro w hw
    unfold total occ
    rw [hW, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x ≤ N := by simp at hx; omega
    rw [(hw x hx').1, (hw x hx').2]; ring
  have pos : ∀ m ≤ N + 1, 0 < ∏ k ∈ range m, odds aR aL k := fun m hm =>
    prod_pos fun k hk => odds_pos (hR k (by simp at hk; omega)) (hL k (by simp at hk; omega))
  have hWpos : 0 < W := by
    rw [hW]
    refine sum_pos (fun x hx => ?_) (by simp)
    have hx' : x ≤ N := by simp at hx; omega
    exact add_pos (pos x (by omega)) (pos (x + 1) (by omega))
  have h0 : u.1 0 = v.1 0 := by
    have := htot
    rw [tot u cu, tot v cv] at this
    exact mul_right_cancel₀ hWpos.ne' this
  intro x hx
  rw [(cu x hx).1, (cu x hx).2, (cv x hx).1, (cv x hx).2, h0]
  exact ⟨rfl, rfl⟩

/-! ## 3. Equal switching chances for the two headings: the settled total is even -/

/-- **Equal chances give an even settled pattern.** If at every place the two headings switch
with the same chance `a x` (which may vary from place to place) and no place switches with
certainty, a pattern is settled if and only if both headings hold the same amount at every
place. The settled total is even, whatever the chances: it is not weighted by them. -/
theorem even_settled {N : ℕ} {a : ℕ → ℝ} (ha : ∀ x ≤ N, a x ≠ 1) (u : State) :
    Settled N a a u ↔ ∀ x ≤ N, u.1 x = u.1 0 ∧ u.2 x = u.1 0 := by
  have h1 : ∀ x ≤ N, odds a a x = 1 := fun x hx => by
    unfold odds; exact div_self (sub_ne_zero.mpr (Ne.symm (ha x hx)))
  rw [settled_closed_form ha]
  have hp : ∀ m ≤ N + 1, ∏ k ∈ range m, odds a a k = 1 := fun m hm =>
    prod_eq_one fun k hk => h1 k (by simp at hk; omega)
  refine forall₂_congr fun x hx => ?_
  rw [hp x (by omega), hp (x + 1) (by omega), mul_one]

/-- The even settled total: each place holds the total divided by the number of places. -/
theorem even_settled_occ {N : ℕ} {a : ℕ → ℝ} (ha : ∀ x ≤ N, a x ≠ 1) {u : State}
    (hu : Settled N a a u) : ∀ x ≤ N, occ u x = total N u / (N + 1) := by
  have h := (even_settled ha u).mp hu
  have ht : total N u = (N + 1) * (2 * u.1 0) := by
    unfold total occ
    rw [sum_congr rfl fun x hx => by
      rw [(h x (by simp at hx; omega)).1, (h x (by simp at hx; omega)).2]]
    simp; ring
  intro x hx
  rw [ht, occ, (h x hx).1, (h x hx).2]
  field_simp
  ring

/-- **The hypothesis is needed.** With two places, the first switching with certainty
(`a 0 = 1`, `a 1 = 0`), the pattern "one unit heading right at place 0, nothing else" is
settled and uneven. -/
theorem even_needs_no_certain_switch :
    let a : ℕ → ℝ := fun x => if x = 0 then 1 else 0
    let u : State := (fun x => if x = 0 then 1 else 0, fun _ => 0)
    Settled 1 a a u ∧ occ u 0 ≠ occ u 1 := by
  intro a u
  refine ⟨fun x hx => ?_, by simp [occ, u]⟩
  interval_cases x <;> simp [step, turnR, turnL, a, u]

/-! ## 4. Turning biased by a field: how the settled total's gradient depends on the bias -/

/-- **The bias is the settled log-gradient of the heading amounts.** With switching chances
below `1` and a settled pattern with a positive amount heading right at place `0`, across every
place `x < N`:
`log u.1 (x + 1) - log u.1 x = log (1 - aR x) - log (1 - aL x)`, and at every place
`log u.2 x - log u.1 x` is the same quantity. -/
theorem settled_log_gradient {N : ℕ} {aR aL : ℕ → ℝ} (hR : ∀ x ≤ N, aR x < 1)
    (hL : ∀ x ≤ N, aL x < 1) {u : State} (hu : Settled N aR aL u) (h0 : 0 < u.1 0) :
    (∀ x < N, Real.log (u.1 (x + 1)) - Real.log (u.1 x) =
      Real.log (1 - aR x) - Real.log (1 - aL x)) ∧
    (∀ x ≤ N, Real.log (u.2 x) - Real.log (u.1 x) =
      Real.log (1 - aR x) - Real.log (1 - aL x)) := by
  have c := (settled_closed_form (fun x hx => ne_of_lt (hL x hx)) u).mp hu
  have pos : ∀ m ≤ N + 1, 0 < ∏ k ∈ range m, odds aR aL k := fun m hm =>
    prod_pos fun k hk => odds_pos (hR k (by simp at hk; omega)) (hL k (by simp at hk; omega))
  have lg : ∀ x ≤ N, Real.log (odds aR aL x) = Real.log (1 - aR x) - Real.log (1 - aL x) :=
    fun x hx => Real.log_div (by linarith [hR x hx]) (by linarith [hL x hx])
  have step1 : ∀ x ≤ N, Real.log (u.1 0 * ∏ k ∈ range (x + 1), odds aR aL k) -
      Real.log (u.1 0 * ∏ k ∈ range x, odds aR aL k) =
        Real.log (1 - aR x) - Real.log (1 - aL x) := fun x hx => by
    rw [prod_range_succ, ← mul_assoc, Real.log_mul (mul_pos h0 (pos x (by omega))).ne'
      (odds_pos (hR x hx) (hL x hx)).ne', lg x hx]
    ring
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [(c (x + 1) (by omega)).1, (c x (by omega)).1]; exact step1 x (by omega)
  · rw [(c x hx).2, (c x hx).1]; exact step1 x hx

/-- **The settled total's gradient in terms of the bias.** In a settled pattern (no certain
left-to-right switch), for every `x < N`:
`occ (x + 1) · (1 + odds x) = odds x · (1 + odds (x + 1)) · occ x`. -/
theorem settled_occ_ratio {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) {u : State}
    (hu : Settled N aR aL u) {x : ℕ} (hx : x < N) :
    occ u (x + 1) * (1 + odds aR aL x) =
      odds aR aL x * (1 + odds aR aL (x + 1)) * occ u x := by
  have c := (settled_closed_form hL u).mp hu
  rw [occ, occ, (c x (by omega)).1, (c x (by omega)).2, (c (x + 1) (by omega)).1,
    (c (x + 1) (by omega)).2, prod_range_succ _ (x + 1), prod_range_succ _ x]
  ring

/-- **Constant bias gives a geometric total.** If the turning odds are the same number `q` at
every place, the settled total is geometric: `occ (x + 1) = q · occ x`. -/
theorem constant_bias_geometric {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) {q : ℝ}
    (hq : ∀ x ≤ N, odds aR aL x = q) (hq0 : 0 ≤ q) {u : State} (hu : Settled N aR aL u)
    {x : ℕ} (hx : x < N) : occ u (x + 1) = q * occ u x := by
  have h := settled_occ_ratio hL hu hx
  rw [hq x (by omega), hq (x + 1) (by omega)] at h
  have : (1 + q) ≠ 0 := by linarith
  have h' : occ u (x + 1) * (1 + q) = (q * occ u x) * (1 + q) := by rw [h]; ring
  exact mul_right_cancel₀ this h'

/-- ADDED candidate encoding, adopts nothing. **Field-biased turning.** The turning odds at place
`x` are `exp (β (Φ (x + 1) - Φ x))`: a place turns left-heading amounts toward the right more
readily the higher the field one place to its right. Needs a field value `Φ (N + 1)` one place
beyond the last; that value is a boundary choice. Hypothesis: a field biases turning in this
way. Test: `field_turning_settled` predicts the heading amounts exactly. -/
def FieldTurning (N : ℕ) (aR aL : ℕ → ℝ) (β : ℝ) (Φ : ℕ → ℝ) : Prop :=
  ∀ x ≤ N, odds aR aL x = Real.exp (β * (Φ (x + 1) - Φ x))

/-- **Under field-biased turning the heading amounts are exactly `exp (βΦ)`.** In a settled
pattern, `u.1 x = u.1 0 · exp (β (Φ x - Φ 0))` and `u.2 x = u.1 0 · exp (β (Φ (x + 1) - Φ 0))`;
the total at a place is the sum of the two, the field's profile at the place and one place to
the right. -/
theorem field_turning_settled {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) {β : ℝ}
    {Φ : ℕ → ℝ} (hF : FieldTurning N aR aL β Φ) {u : State} (hu : Settled N aR aL u) :
    ∀ x ≤ N, u.1 x = u.1 0 * Real.exp (β * (Φ x - Φ 0)) ∧
      u.2 x = u.1 0 * Real.exp (β * (Φ (x + 1) - Φ 0)) := by
  have c := (settled_closed_form hL u).mp hu
  have pe : ∀ m ≤ N + 1, ∏ k ∈ range m, odds aR aL k = Real.exp (β * (Φ m - Φ 0)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [prod_range_succ, ih (by omega), hF m (by omega), ← Real.exp_add]
      congr 1; ring
  intro x hx
  rw [(c x hx).1, (c x hx).2, pe x (by omega), pe (x + 1) (by omega)]
  exact ⟨rfl, rfl⟩

/-- **When field-biased turning reproduces the `exp (βΦ)` profile in the total.** Under
`FieldTurning`, in a settled pattern with `u.1 0 > 0`, for `x + 1 ≤ N`:
`log occ (x + 1) - log occ x = β (Φ (x + 1) - Φ x)` **if and only if**
`β (Φ (x + 2) - Φ (x + 1)) = β (Φ (x + 1) - Φ x)`: the settled total tracks the field exactly
across a link only where the field's step is the same on that link and the next. -/
theorem field_turning_total_iff {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) {β : ℝ}
    {Φ : ℕ → ℝ} (hF : FieldTurning N aR aL β Φ) {u : State} (hu : Settled N aR aL u)
    (h0 : 0 < u.1 0) {x : ℕ} (hx : x < N) :
    Real.log (occ u (x + 1)) - Real.log (occ u x) = β * (Φ (x + 1) - Φ x) ↔
      β * (Φ (x + 2) - Φ (x + 1)) = β * (Φ (x + 1) - Φ x) := by
  have s := field_turning_settled hL hF hu
  set E : ℕ → ℝ := fun m => Real.exp (β * (Φ m - Φ 0)) with hE
  have Epos : ∀ m, 0 < E m := fun m => Real.exp_pos _
  have o0 : occ u x = u.1 0 * (E x + E (x + 1)) := by
    rw [occ, (s x (by omega)).1, (s x (by omega)).2]; ring
  have o1 : occ u (x + 1) = u.1 0 * (E (x + 1) + E (x + 2)) := by
    rw [occ, (s (x + 1) (by omega)).1, (s (x + 1) (by omega)).2]; ring
  have p0 : 0 < occ u x := by rw [o0]; exact mul_pos h0 (add_pos (Epos _) (Epos _))
  have p1 : 0 < occ u (x + 1) := by rw [o1]; exact mul_pos h0 (add_pos (Epos _) (Epos _))
  -- E (m + 1) = E m * exp (β (Φ (m+1) - Φ m))
  have Esucc : ∀ m, E (m + 1) = E m * Real.exp (β * (Φ (m + 1) - Φ m)) := fun m => by
    simp only [hE]; rw [← Real.exp_add]; congr 1; ring
  rw [← Real.log_div p1.ne' p0.ne']
  constructor
  · intro h
    have h' : occ u (x + 1) / occ u x = Real.exp (β * (Φ (x + 1) - Φ x)) := by
      rw [← h, Real.exp_log (div_pos p1 p0)]
    rw [o1, o0, Esucc (x + 1), Esucc x] at h'
    set e1 := Real.exp (β * (Φ (x + 1) - Φ x))
    set e2 := Real.exp (β * (Φ (x + 1 + 1) - Φ (x + 1)))
    have hEx := Epos x
    have he1 : 0 < e1 := Real.exp_pos _
    have hden : u.1 0 * (E x + E x * e1) ≠ 0 := by positivity
    rw [div_eq_iff hden] at h'
    have : e2 = e1 := by
      have k : u.1 0 * E x * e1 * (e2 - e1) = 0 := by linear_combination h'
      rcases mul_eq_zero.mp k with k | k
      · exact absurd k (by positivity)
      · linarith
    have := Real.exp_injective this
    simpa using this
  · intro h
    have e : Real.exp (β * (Φ (x + 2) - Φ (x + 1))) = Real.exp (β * (Φ (x + 1) - Φ x)) := by
      rw [h]
    rw [o1, o0, Esucc (x + 1), e, Esucc x]
    have hEx := Epos x
    have : u.1 0 * (E x * Real.exp (β * (Φ (x + 1) - Φ x)) +
        E x * Real.exp (β * (Φ (x + 1) - Φ x)) * Real.exp (β * (Φ (x + 1) - Φ x))) /
        (u.1 0 * (E x + E x * Real.exp (β * (Φ (x + 1) - Φ x)))) =
        Real.exp (β * (Φ (x + 1) - Φ x)) := by
      have : 0 < Real.exp (β * (Φ (x + 1) - Φ x)) := Real.exp_pos _
      field_simp
    rw [this, Real.log_exp]

/-- **A linear field is reproduced exactly.** Under `FieldTurning` with a field of constant step
`Φ (x + 1) - Φ x = s` on places `0..N + 1`, the settled total is exactly
`occ x = occ 0 · exp (β (Φ x - Φ 0))`. -/
theorem linear_field_exp {N : ℕ} {aR aL : ℕ → ℝ} (hL : ∀ x ≤ N, aL x ≠ 1) {β s : ℝ}
    {Φ : ℕ → ℝ} (hΦ : ∀ x ≤ N, Φ (x + 1) - Φ x = s) (hF : FieldTurning N aR aL β Φ)
    {u : State} (hu : Settled N aR aL u) :
    ∀ x ≤ N, occ u x = occ u 0 * Real.exp (β * (Φ x - Φ 0)) := by
  have s' := field_turning_settled hL hF hu
  intro x hx
  have e : ∀ m, Real.exp (β * (Φ (m + 1) - Φ 0)) =
      Real.exp (β * (Φ m - Φ 0)) * Real.exp (β * (Φ (m + 1) - Φ m)) := fun m => by
    rw [← Real.exp_add]; congr 1; ring
  rw [occ, occ, (s' x hx).1, (s' x hx).2, (s' 0 (Nat.zero_le _)).1, (s' 0 (Nat.zero_le _)).2,
    e x, e 0, hΦ x hx, hΦ 0 (Nat.zero_le _)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- **No bias can make a settled total peak above its neighbours' sum.** In any settled pattern
with non-negative amounts, under any switching chances, at every inner place
`occ x ≤ occ (x - 1) + occ (x + 1)` (written for place `x + 1`, `x + 2 ≤ N`). -/
theorem settled_occ_le_neighbours {N : ℕ} {aR aL : ℕ → ℝ} {u : State} (hu : Settled N aR aL u)
    (hn : ∀ x ≤ N, 0 ≤ u.1 x ∧ 0 ≤ u.2 x) {x : ℕ} (hx : x + 2 ≤ N) :
    occ u (x + 1) ≤ occ u x + occ u (x + 2) := by
  obtain ⟨hb, _⟩ := (settled_iff N aR aL u).mp hu
  have e1 := hb x (by omega)
  have e2 := hb (x + 1) (by omega)
  unfold occ
  rw [e1, ← e2]
  linarith [(hn x (by omega)).1, (hn (x + 2) hx).2]

/-- **So the `exp (βΦ)` profile is out of reach for a sharply peaked field (the natural
statement "some bias reproduces `exp (βΦ)` for every field" is false).** If a non-negative settled
pattern has total `c · exp (β Φ x)` with `c > 0` at three consecutive places, then
`exp (β Φ (x + 1)) ≤ exp (β Φ x) + exp (β Φ (x + 2))`. -/
theorem settled_exp_profile_bound {N : ℕ} {aR aL : ℕ → ℝ} {u : State} (hu : Settled N aR aL u)
    (hn : ∀ x ≤ N, 0 ≤ u.1 x ∧ 0 ≤ u.2 x) {c β : ℝ} {Φ : ℕ → ℝ} (hc : 0 < c)
    (hp : ∀ x ≤ N, occ u x = c * Real.exp (β * Φ x)) {x : ℕ} (hx : x + 2 ≤ N) :
    Real.exp (β * Φ (x + 1)) ≤ Real.exp (β * Φ x) + Real.exp (β * Φ (x + 2)) := by
  have h := settled_occ_le_neighbours hu hn hx
  rw [hp x (by omega), hp (x + 1) (by omega), hp (x + 2) hx] at h
  have h' : c * Real.exp (β * Φ (x + 1)) ≤ c * (Real.exp (β * Φ x) + Real.exp (β * Φ (x + 2))) := by
    linarith
  exact le_of_mul_le_mul_left h' hc

/-- The concrete instance: totals `(1, 10, 1)` on three places are the settled total of no
non-negative settled pattern, under any switching chances. -/
theorem no_settled_one_ten_one (aR aL : ℕ → ℝ) (u : State) (hu : Settled 2 aR aL u)
    (hn : ∀ x ≤ 2, 0 ≤ u.1 x ∧ 0 ≤ u.2 x) :
    ¬ (occ u 0 = 1 ∧ occ u 1 = 10 ∧ occ u 2 = 1) := by
  rintro ⟨h0, h1, h2⟩
  have := settled_occ_le_neighbours (x := 0) hu hn (by norm_num)
  rw [h0, h1, h2] at this
  norm_num at this

/-! ## 5. No switching: a pure wave with reflection, and the second-order law -/

/-- With no switching, one step is pure transport: everything moves one place in its heading,
reflecting at the ends. This holds whatever field is present, because in this model a field acts
only through the switching chances (true by construction). -/
theorem noSwitch_step (N : ℕ) (u : State) :
    step N (fun _ => 0) (fun _ => 0) u =
      (fun y => if y = 0 then u.2 0 else u.1 (y - 1),
       fun y => if y = N then u.1 N else u.2 (y + 1)) := by
  simp [step, turnR, turnL]

/-- Running `s` steps after `t` steps is running `s + t` steps. -/
theorem walk_add (N : ℕ) (aR aL : ℕ → ℝ) (u₀ : State) (s t : ℕ) :
    walk N aR aL (walk N aR aL u₀ t) s = walk N aR aL u₀ (s + t) := by
  induction s with
  | zero => simp [walk]
  | succ s ih => rw [walk, ih, show s + 1 + t = (s + t) + 1 by omega, walk]

/-- **The pure wave with reflection, exactly, for up to `N + 1` steps.** With no switching,
after `t ≤ N + 1` steps the right-heading amount at `x` is what headed right from `x - t` if
`t ≤ x`, and otherwise what headed left from `t - 1 - x` and reflected at place `0`; the
left-heading amount at `x` is what headed left from `x + t` if `x + t ≤ N`, and otherwise what
headed right from `2N + 1 - x - t` and reflected at place `N`. -/
theorem noSwitch_walk (N : ℕ) (u₀ : State) {t : ℕ} (ht : t ≤ N + 1) {x : ℕ} (hx : x ≤ N) :
    (walk N (fun _ => 0) (fun _ => 0) u₀ t).1 x =
        (if t ≤ x then u₀.1 (x - t) else u₀.2 (t - 1 - x)) ∧
    (walk N (fun _ => 0) (fun _ => 0) u₀ t).2 x =
        (if x + t ≤ N then u₀.2 (x + t) else u₀.1 (2 * N + 1 - x - t)) := by
  induction t generalizing x with
  | zero =>
    simp only [walk, Nat.zero_le, hx, ↓reduceIte, Nat.sub_zero, Nat.add_zero, and_self]
  | succ t ih =>
    have ns := noSwitch_step N (walk N (fun _ => 0) (fun _ => 0) u₀ t)
    constructor
    · rcases x with _ | y
      · rw [walk, ns, (ih (by omega) (Nat.zero_le _)).2]
        simp only [↓reduceIte]
        split_ifs <;> first | omega | exact congrArg _ (by omega)
      · rw [walk, ns]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [(ih (by omega) (by omega)).1]
        split_ifs <;> first | omega | exact congrArg _ (by omega)
    · by_cases hN : x = N
      · subst hN
        rw [walk, ns, (ih (by omega) le_rfl).1]
        simp only [↓reduceIte]
        split_ifs <;> first | omega | exact congrArg _ (by omega)
      · rw [walk, ns]
        simp only [hN, ↓reduceIte]
        rw [(ih (by omega) (by omega)).2]
        split_ifs <;> first | omega | exact congrArg _ (by omega)

/-- **After `N + 1` steps with no switching, the pattern is mirrored with headings exchanged.** -/
theorem noSwitch_half_period (N : ℕ) (u₀ : State) {x : ℕ} (hx : x ≤ N) :
    (walk N (fun _ => 0) (fun _ => 0) u₀ (N + 1)).1 x = u₀.2 (N - x) ∧
    (walk N (fun _ => 0) (fun _ => 0) u₀ (N + 1)).2 x = u₀.1 (N - x) := by
  obtain ⟨h1, h2⟩ := noSwitch_walk N u₀ le_rfl hx
  have c1 : ¬ (N + 1 ≤ x) := by omega
  have c2 : ¬ (x + (N + 1) ≤ N) := by omega
  rw [h1, h2]
  simp only [c1, c2, ↓reduceIte]
  exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩

/-- **With no switching the walk is a pure wave: it returns exactly after `2 (N + 1)` steps**,
whatever the starting pattern and whatever field is present (the field acts only through the
switching chances). Nothing settles unless it is already even (`even_settled` at `a = 0`). -/
theorem noSwitch_period (N : ℕ) (u₀ : State) {x : ℕ} (hx : x ≤ N) :
    (walk N (fun _ => 0) (fun _ => 0) u₀ (2 * (N + 1))).1 x = u₀.1 x ∧
    (walk N (fun _ => 0) (fun _ => 0) u₀ (2 * (N + 1))).2 x = u₀.2 x := by
  rw [show 2 * (N + 1) = (N + 1) + (N + 1) by ring, ← walk_add]
  obtain ⟨a1, a2⟩ := noSwitch_half_period N (walk N (fun _ => 0) (fun _ => 0) u₀ (N + 1)) hx
  obtain ⟨b1, _⟩ := noSwitch_half_period N u₀ (show N - x ≤ N by omega)
  obtain ⟨_, b2'⟩ := noSwitch_half_period N u₀ (show N - x ≤ N by omega)
  rw [a1, a2, b1, b2', show N - (N - x) = x by omega]
  exact ⟨rfl, rfl⟩

/-- `1 - aR y - aL y`: what is left of the memory of heading at place `y`. -/
def keep (aR aL : ℕ → ℝ) (y : ℕ) : ℝ := 1 - aR y - aL y

/-- **The exact second-order law for the total with place-dependent switching (inner places).**
For `2 ≤ x` and `x + 2 ≤ N`, writing `p_t` for the totals after `t` steps and `r_t x`, `l_t x`
for the amounts heading right and left at `x` after switching at step `t`:
`p_{t+2} x = (1 - aR (x-1)) p_{t+1} (x-1) + (1 - aL (x+1)) p_{t+1} (x+1)
            - keep (x-1) · l_t x - keep (x+1) · r_t x`. -/
theorem second_order (N : ℕ) (aR aL : ℕ → ℝ) (u₀ : State) (t : ℕ) {x : ℕ} (h2 : 2 ≤ x)
    (hN : x + 2 ≤ N) :
    occ (walk N aR aL u₀ (t + 2)) x =
      (1 - aR (x - 1)) * occ (walk N aR aL u₀ (t + 1)) (x - 1)
        + (1 - aL (x + 1)) * occ (walk N aR aL u₀ (t + 1)) (x + 1)
        - keep aR aL (x - 1) * turnL aR aL (walk N aR aL u₀ t) x
        - keep aR aL (x + 1) * turnR aR aL (walk N aR aL u₀ t) x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
  set v := walk N aR aL u₀ t
  have e1 : walk N aR aL u₀ (t + 1) = step N aR aL v := rfl
  have e2 : walk N aR aL u₀ (t + 2) = step N aR aL (step N aR aL v) := rfl
  rw [e1, e2]
  have n1 : y + 2 ≠ N := by omega
  have n2 : y + 1 ≠ N := by omega
  have n3 : y + 3 ≠ N := by omega
  simp only [occ, step, turnR, turnL, keep, Nat.add_sub_cancel, n1, n2, n3,
    show y + 2 - 1 = y + 1 by omega, show y + 1 - 1 = y by omega, show y + 2 + 1 = y + 3 by omega,
    show y + 1 + 1 = y + 2 by omega, show y + 3 - 1 = y + 2 by omega,
    show y + 3 + 1 = y + 4 by omega, Nat.succ_ne_zero, ↓reduceIte]
  ring

/-- **When the memory is the same two places apart, the law closes in the total.** If
`keep (x - 1) = keep (x + 1) = k` (for instance when `aR + aL` is the same at every place, a
biased turning with a fixed overall switching rate), then
`p_{t+2} x = (1 - aR (x-1)) p_{t+1} (x-1) + (1 - aL (x+1)) p_{t+1} (x+1) - k · p_t x`.
With `aR = aL = a` constant this is the telegraph law of `Obelisk.WaveOnLattice`; with no
switching it is the lattice wave rule `p_{t+2} x = p_{t+1} (x-1) + p_{t+1} (x+1) - p_t x`. -/
theorem second_order_closed (N : ℕ) (aR aL : ℕ → ℝ) (u₀ : State) (t : ℕ) {x : ℕ} (h2 : 2 ≤ x)
    (hN : x + 2 ≤ N) {k : ℝ} (hk1 : keep aR aL (x - 1) = k) (hk2 : keep aR aL (x + 1) = k) :
    occ (walk N aR aL u₀ (t + 2)) x =
      (1 - aR (x - 1)) * occ (walk N aR aL u₀ (t + 1)) (x - 1)
        + (1 - aL (x + 1)) * occ (walk N aR aL u₀ (t + 1)) (x + 1)
        - k * occ (walk N aR aL u₀ t) x := by
  have h : occ (walk N aR aL u₀ t) x =
      turnR aR aL (walk N aR aL u₀ t) x + turnL aR aL (walk N aR aL u₀ t) x :=
    (turn_sum aR aL _ x).symm
  rw [second_order N aR aL u₀ t h2 hN, hk1, hk2, h]
  ring

/-- The no-switching case of `second_order_closed`: the lattice wave rule at inner places. -/
theorem noSwitch_second_order (N : ℕ) (u₀ : State) (t : ℕ) {x : ℕ} (h2 : 2 ≤ x)
    (hN : x + 2 ≤ N) :
    occ (walk N (fun _ => 0) (fun _ => 0) u₀ (t + 2)) x =
      occ (walk N (fun _ => 0) (fun _ => 0) u₀ (t + 1)) (x - 1)
        + occ (walk N (fun _ => 0) (fun _ => 0) u₀ (t + 1)) (x + 1)
        - occ (walk N (fun _ => 0) (fun _ => 0) u₀ t) x := by
  rw [second_order_closed N _ _ u₀ t h2 hN (k := 1) (by simp [keep]) (by simp [keep])]
  ring

/-- **Otherwise no law in the total alone exists (the natural statement is false).** On five
places with no switching except left-to-right at place `3` with chance `1/2` (so
`keep 1 = 1 ≠ 1/2 = keep 3`), two non-negative patterns have the same totals at every place at
steps `0` and `1`, but different totals at place `2` at step `2`. -/
theorem no_closed_law :
    let aR : ℕ → ℝ := fun _ => 0
    let aL : ℕ → ℝ := fun x => if x = 3 then 1 / 2 else 0
    let u : State := (fun x => if x = 1 then 4 else if x = 3 then 5 else 2,
                      fun x => if x = 1 then 2 else if x = 3 then 1 else 4)
    let v : State := (fun _ => 3, fun _ => 3)
    (∀ x ≤ 4, occ u x = occ v x) ∧
    (∀ x ≤ 4, occ (walk 4 aR aL u 1) x = occ (walk 4 aR aL v 1) x) ∧
    occ (walk 4 aR aL u 2) 2 ≠ occ (walk 4 aR aL v 2) 2 := by
  intro aR aL u v
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · interval_cases x <;> norm_num [occ, u, v]
  · interval_cases x <;> norm_num [occ, walk, step, turnR, turnL, u, v, aR, aL]
  · norm_num [occ, walk, step, turnR, turnL, u, v, aR, aL]

end ObeliskV1.FieldWave
