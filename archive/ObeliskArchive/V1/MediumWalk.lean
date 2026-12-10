import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/MediumWalk.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The medium between a place and the surface: the two-cast walk (candidate encoding)

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code, alpha-trion, 2026-11-11), **tracker #160**
(`records/runs/20261111-formal-edition/MediumWalk-RESULTS.md`). In the build root since 2026-11-13
(imported by `Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build`
builds it, as does `lake build ObeliskV1.MediumWalk`; axioms in `check/MediumWalkAxioms.lean`. Nothing here is
adopted; nothing here is theory text. No other module is edited or imported (Mathlib only).

Source statements: results M1, M2, M5, M6 and M8 of section 2.3 D of
`records/runs/20261111-surface-rule-change/input/handover/swarm/assemble/THEORY-CANDIDATE.md`
(another session's scratch work), with their definitions in its section 2.1 (D1 geometry, D3
medium). Their proofs there point to p04-medium (Lemma 1, Prop. 1, Cor. 1, Prop. 4, Prop. 5) and
p10-work-and-stirring (Theorem 1, Theorem 2, Corollary 2.1).

## What is Will's

* D1, the cone `r = 1 - h` and departure `d = r + h - 1`, is approved (`theory/CURRENT-POSITION.md`).
  Only the departure arithmetic is used here, restated locally (Mathlib only).
* Nothing else here is his. The medium (switching chance `a`, removal `γ`) is a candidate, not
  his words, and is not adopted.

## What is the agent's (ADDED candidate encodings)

* The two-cast walk as a deterministic split of amounts on (strip index, heading). Strip index
  `k` counts down steps so far; `k = 0` is the across cast point, `k = d` the down cast point.
  `walk a pD pX t` is the state after `t + 1` steps, so cast length `d = t + 1`. Convention: no
  switch before the first step (the one that reproduces p04's figures). Hypothesis: the medium
  smears without loss. Test: p04 H1 (two straight lines in `d`).
* Removal `q = e^{-γ}` per step, the same for both headings (`walkRem`). Hypothesis: the medium
  removes a fixed share per step. Test: p04 H1.
* Sums of `φ` over (cell, heading) or over cells only: a tool only (the work measures of p10).
-/

namespace ObeliskV1.MediumWalk

open Finset

/-! ## Geometry used (D1): the departure drops by one cell per step -/

/-- ADDED candidate encoding, adopts nothing: departure `r + h - 1` (restated from D1 so that this
module imports Mathlib only). A tool only. -/
def departure (r h : ℝ) : ℝ := r + h - 1

/-- After `i` down steps and `j` across steps of size `ε`, the departure has dropped by
`(i + j) ε`: the cone's 45° side makes both kinds of step cost the same. -/
theorem departure_after_steps (r h ε : ℝ) (i j : ℕ) :
    departure (r - j * ε) (h - i * ε) = departure r h - (i + j) * ε := by
  unfold departure; ring

/-- **M1 (arrival), geometric part.** A place with departure `n ε` (`ε > 0`): a path of `i` down
and `j` across steps is strictly outside the cone while `i + j < n`. -/
theorem outside_before_arrival (r h ε : ℝ) (n i j : ℕ) (hε : 0 < ε)
    (hd : departure r h = n * ε) (hij : i + j < n) :
    0 < departure (r - j * ε) (h - i * ε) := by
  rw [departure_after_steps, hd]
  have : ((i + j : ℕ) : ℝ) < n := by exact_mod_cast hij
  push_cast at this
  nlinarith

/-- **M1, geometric part.** It is on the surface exactly when `i + j = n`. -/
theorem on_surface_iff (r h ε : ℝ) (n i j : ℕ) (hε : 0 < ε) (hd : departure r h = n * ε) :
    departure (r - j * ε) (h - i * ε) = 0 ↔ i + j = n := by
  rw [departure_after_steps, hd]
  constructor
  · intro h0
    have : ((i + j : ℕ) : ℝ) = n := by
      push_cast
      have h1 : ((n : ℝ) - (i + j)) * ε = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 hε.ne'
    exact_mod_cast this
  · intro h0
    have : ((i : ℝ) + j) = n := by exact_mod_cast h0
    rw [this]; ring

/-- **M1, geometric part: inside the strip.** A walker that arrives with `k ≤ n` down steps lands
on the surface, at height `h - k ε`, between the down cast point's height `1 - r` and the across
cast point's height `h`. -/
theorem landing_in_strip (r h ε : ℝ) (n k : ℕ) (hε : 0 ≤ ε) (hd : departure r h = n * ε)
    (hk : k ≤ n) :
    r - ((n - k : ℕ) : ℝ) * ε = 1 - (h - k * ε) ∧ 1 - r ≤ h - k * ε ∧ h - k * ε ≤ h := by
  unfold departure at hd
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_sub hk]; linarith
  · nlinarith
  · nlinarith

/-- **M1, geometric part, corrected: "inside the strip" means on the drawn cone only when
`r ≤ 1`.** For a place in the cell domain (`h ≤ 1`) with `r ≤ 1`, every landing height lies in
`[0, 1]`, on the drawn surface. -/
theorem landing_on_cone (r h ε : ℝ) (n k : ℕ) (hε : 0 ≤ ε) (hd : departure r h = n * ε)
    (hk : k ≤ n) (hr : r ≤ 1) (hh : h ≤ 1) : 0 ≤ h - k * ε ∧ h - k * ε ≤ 1 := by
  obtain ⟨_, h2, h3⟩ := landing_in_strip r h ε n k hε hd hk
  constructor <;> linarith

/-- **M1, the failing case.** For `r > 1` the down cast point (`k = n`) lands at height
`1 - r < 0`, below the base, where there is no drawn surface (p04 E5, left open by Will's word). -/
theorem down_point_below_base (r h ε : ℝ) (n : ℕ) (hd : departure r h = n * ε) (hr : 1 < r) :
    h - n * ε < 0 := by
  unfold departure at hd; linarith

/-! ## The walk -/

/-- ADDED candidate encoding, adopts nothing. Amounts at strip index `k`: (heading down,
heading across). A tool only. -/
abbrev Amt := ℕ → ℝ × ℝ

/-- ADDED candidate encoding, adopts nothing. After the first step: share `pD` has moved down
(index 1, heading down), share `pX` across (index 0, heading across). No switch before the first
step. Hypothesis and test: as for `step`. -/
def init (pD pX : ℝ) : Amt := fun k => if k = 1 then (pD, 0) else if k = 0 then (0, pX) else (0, 0)

/-- ADDED candidate encoding, adopts nothing (D3, the two-cast walk). One step: switch heading
with chance `a`, then move one cell; down moves the index up by one, across keeps it.
Hypothesis: the medium smears without loss. Test: p04 H1 (two straight lines in `d`). -/
def step (a : ℝ) (u : Amt) : Amt := fun k =>
  ((if k = 0 then 0 else (1 - a) * (u (k - 1)).1 + a * (u (k - 1)).2),
   (1 - a) * (u k).2 + a * (u k).1)

/-- The state after `t + 1` steps (cast length `d = t + 1`). -/
def walk (a pD pX : ℝ) : ℕ → Amt
  | 0 => init pD pX
  | t + 1 => step a (walk a pD pX t)

/-- Total at an index (both headings). -/
def tot (u : Amt) (k : ℕ) : ℝ := (u k).1 + (u k).2

/-! ### M1, amount-level: nothing lands outside the strip -/

/-- **M1 (arrival), amount-level.** After `t + 1` steps nothing sits beyond index `t + 1`. -/
theorem walk_support (a pD pX : ℝ) (t k : ℕ) (hk : t + 1 < k) : walk a pD pX t k = (0, 0) := by
  induction t generalizing k with
  | zero =>
    have h1 : k ≠ 1 := by omega
    have h0 : k ≠ 0 := by omega
    simp [walk, init, h1, h0]
  | succ t ih =>
    have h0 : k ≠ 0 := by omega
    have e1 := ih (k - 1) (by omega)
    have e2 := ih k (by omega)
    simp only [walk, step, h0, ite_false, e1, e2]
    simp

/-- Nothing heads down at index 0; nothing heads across at the far end. -/
theorem walk_ends_zero (a pD pX : ℝ) (t : ℕ) :
    (walk a pD pX t 0).1 = 0 ∧ (walk a pD pX t (t + 1)).2 = 0 := by
  cases t with
  | zero => simp [walk, init]
  | succ t =>
    refine ⟨by simp [walk, step], ?_⟩
    have e := walk_support a pD pX t (t + 1 + 1) (by omega)
    simp only [walk, step, e]
    simp

/-! ### Sum lemmas for one step -/

lemma sum_step_fst (F : ℝ → ℝ) (a : ℝ) (u : Amt) (T : ℕ) :
    ∑ k ∈ range (T + 2), F (step a u k).1 =
      F 0 + ∑ j ∈ range (T + 1), F ((1 - a) * (u j).1 + a * (u j).2) := by
  rw [Finset.sum_range_succ' _ (T + 1)]
  simp [step, add_comm]

lemma sum_step_snd (F : ℝ → ℝ) (a : ℝ) (u : Amt) (T : ℕ) (hu : u (T + 1) = (0, 0)) :
    ∑ k ∈ range (T + 2), F (step a u k).2 =
      ∑ j ∈ range (T + 1), F ((1 - a) * (u j).2 + a * (u j).1) + F 0 := by
  rw [Finset.sum_range_succ _ (T + 1)]
  simp [step, hu]

lemma walk_succ_out (a pD pX : ℝ) (t : ℕ) : walk a pD pX t (t + 1 + 1) = (0, 0) :=
  walk_support a pD pX t _ (by omega)

/-! ### M2: the cast-point share -/

/-- **M2, the two cast points separately.** After `t + 1` steps the down cast point (index
`t + 1`, heading down) holds `pD (1 - a)^t` and the across cast point (index 0, heading across)
holds `pX (1 - a)^t`. -/
theorem cast_points (a pD pX : ℝ) (t : ℕ) :
    (walk a pD pX t (t + 1)).1 = pD * (1 - a) ^ t ∧ (walk a pD pX t 0).2 = pX * (1 - a) ^ t := by
  induction t with
  | zero => simp [walk, init]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨z1, z2⟩ := walk_ends_zero a pD pX t
    constructor
    · simp only [walk, step]
      simp only [show t + 1 + 1 ≠ 0 by omega, ite_false, show t + 1 + 1 - 1 = t + 1 by omega,
        ih1, z2]
      ring
    · simp only [walk, step, ih2, z1]
      ring

/-- **M2 (cast-point share), as stated, for any split.** The two cast points together receive
`(pD + pX)(1 - a)^(d-1)` at cast length `d = t + 1`; with the emission normalised to one
(`pD + pX = 1`) this is `(1 - a)^(d-1)` for every split. -/
theorem cast_point_share (a pD pX : ℝ) (t : ℕ) :
    tot (walk a pD pX t) 0 + tot (walk a pD pX t) (t + 1) = (pD + pX) * (1 - a) ^ t := by
  obtain ⟨c1, c2⟩ := cast_points a pD pX t
  obtain ⟨z1, z2⟩ := walk_ends_zero a pD pX t
  unfold tot
  rw [c1, c2, z1, z2]; ring

theorem cast_point_share_normalised (a pD pX : ℝ) (hp : pD + pX = 1) (d : ℕ) (hd : 1 ≤ d) :
    tot (walk a pD pX (d - 1)) 0 + tot (walk a pD pX (d - 1)) d = (1 - a) ^ (d - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  simpa [hp] using cast_point_share a pD pX t

/-! ### M6 (i): smearing keeps the amount -/

theorem sum_tot_step (a : ℝ) (u : Amt) (T : ℕ) (hu : u (T + 1) = (0, 0)) :
    ∑ k ∈ range (T + 2), tot (step a u) k = ∑ j ∈ range (T + 1), tot u j := by
  have h1 := sum_step_fst (fun x => x) a u T
  have h2 := sum_step_snd (fun x => x) a u T hu
  unfold tot
  rw [Finset.sum_add_distrib, h1, h2]
  rw [zero_add, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **M6 (i).** The total in flight is the emitted amount at every step; with `walk_support` and
the geometric part of M1, all of it arrives at step `d`, inside the strip. -/
theorem walk_mass (a pD pX : ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 2), tot (walk a pD pX t) k = pD + pX := by
  induction t with
  | zero => simp [Finset.sum_range_succ, tot, walk, init]; ring
  | succ t ih =>
    show ∑ k ∈ range (t + 1 + 2), tot (step a (walk a pD pX t)) k = pD + pX
    rw [sum_tot_step a _ (t + 1) (walk_succ_out a pD pX t)]
    exact ih

/-! ### M6 (ii): the heading imbalance decays as `(1 - 2a)` per step -/

theorem sum_imb_step (a : ℝ) (u : Amt) (T : ℕ) (hu : u (T + 1) = (0, 0)) :
    ∑ k ∈ range (T + 2), ((step a u k).1 - (step a u k).2) =
      (1 - 2 * a) * ∑ j ∈ range (T + 1), ((u j).1 - (u j).2) := by
  have h1 := sum_step_fst (fun x => x) a u T
  have h2 := sum_step_snd (fun x => x) a u T hu
  rw [Finset.sum_sub_distrib, h1, h2, Finset.mul_sum]
  rw [zero_add, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **M6 (ii).** After `t + 1` steps the heading imbalance is `(1 - 2a)^t (pD - pX)`: it shrinks
by `1 - 2a` per step (the candidate's `(1 - 2a)^(t-1)` with `t` counting steps). -/
theorem imbalance (a pD pX : ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 2), ((walk a pD pX t k).1 - (walk a pD pX t k).2) =
      (1 - 2 * a) ^ t * (pD - pX) := by
  induction t with
  | zero => simp [Finset.sum_range_succ, walk, init]
  | succ t ih =>
    show ∑ k ∈ range (t + 1 + 2), ((step a (walk a pD pX t) k).1 - (step a (walk a pD pX t) k).2)
      = _
    rw [sum_imb_step a _ (t + 1) (walk_succ_out a pD pX t)]
    have ih' : ∑ j ∈ range (t + 1 + 1), ((walk a pD pX t j).1 - (walk a pD pX t j).2) =
        (1 - 2 * a) ^ t * (pD - pX) := ih
    rw [ih']; ring

/-! ### M6 (iii), corrected: when each heading total is conserved -/

/-- Down total after `t + 1` steps. -/
def downTot (a pD pX : ℝ) (t : ℕ) : ℝ := ∑ k ∈ range (t + 2), (walk a pD pX t k).1

/-- Across total after `t + 1` steps. -/
def acrossTot (a pD pX : ℝ) (t : ℕ) : ℝ := ∑ k ∈ range (t + 2), (walk a pD pX t k).2

theorem downTot_eq (a pD pX : ℝ) (t : ℕ) :
    downTot a pD pX t = ((pD + pX) + (1 - 2 * a) ^ t * (pD - pX)) / 2 := by
  have hm := walk_mass a pD pX t
  have hi := imbalance a pD pX t
  unfold tot at hm
  rw [Finset.sum_add_distrib] at hm
  rw [Finset.sum_sub_distrib] at hi
  unfold downTot
  linarith

theorem acrossTot_eq (a pD pX : ℝ) (t : ℕ) :
    acrossTot a pD pX t = ((pD + pX) - (1 - 2 * a) ^ t * (pD - pX)) / 2 := by
  have hm := walk_mass a pD pX t
  have hi := imbalance a pD pX t
  unfold tot at hm
  rw [Finset.sum_add_distrib] at hm
  rw [Finset.sum_sub_distrib] at hi
  unfold acrossTot
  linarith

/-- **M6 (iii), as corrected by p04/verify.** The down total is the same after every step iff
`a = 0` or the split is even. (p04's original "only for `a ∈ {0, 1}`" is wrong: at `a = 1` with an
uneven split the two totals alternate.) -/
theorem downTot_conserved_iff (a pD pX : ℝ) :
    (∀ t, downTot a pD pX (t + 1) = downTot a pD pX t) ↔ (a = 0 ∨ pD = pX) := by
  simp only [downTot_eq]
  constructor
  · intro h
    have h0 := h 0
    simp at h0
    have : a * (pD - pX) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h) t
    · subst h; simp
    · subst h; simp

/-- **M6 (iii), corrected, the across heading.** -/
theorem acrossTot_conserved_iff (a pD pX : ℝ) :
    (∀ t, acrossTot a pD pX (t + 1) = acrossTot a pD pX t) ↔ (a = 0 ∨ pD = pX) := by
  simp only [acrossTot_eq]
  constructor
  · intro h
    have h0 := h 0
    simp at h0
    have : a * (pD - pX) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h) t
    · subst h; simp
    · subst h; simp

/-! ### M6 (iv): the sum of squares never rises (exact identity) -/

/-- Sum over (cell, heading) of `φ`, over the first `N` indices. A tool only. -/
def jointSum (φ : ℝ → ℝ) (u : Amt) (N : ℕ) : ℝ := ∑ k ∈ range N, (φ (u k).1 + φ (u k).2)

/-- Sum over cells only of `φ` of the cell total, over the first `N` indices. A tool only. -/
def cellSum (φ : ℝ → ℝ) (u : Amt) (N : ℕ) : ℝ := ∑ k ∈ range N, φ (tot u k)

theorem jointSum_step (φ : ℝ → ℝ) (a : ℝ) (u : Amt) (T : ℕ) (hu : u (T + 1) = (0, 0)) :
    jointSum φ (step a u) (T + 2) =
      2 * φ 0 + ∑ j ∈ range (T + 1),
        (φ ((1 - a) * (u j).1 + a * (u j).2) + φ ((1 - a) * (u j).2 + a * (u j).1)) := by
  unfold jointSum
  rw [Finset.sum_add_distrib, sum_step_fst φ a u T, sum_step_snd φ a u T hu,
    Finset.sum_add_distrib]
  ring

/-- **M6 (iv), exact form.** One step lowers the sum of squares by exactly
`2a(1 - a) Σ (down - across)²`. -/
theorem sq_step (a : ℝ) (u : Amt) (T : ℕ) (hu : u (T + 1) = (0, 0)) :
    jointSum (fun x => x ^ 2) (step a u) (T + 2) =
      jointSum (fun x => x ^ 2) u (T + 1) -
        2 * a * (1 - a) * ∑ j ∈ range (T + 1), ((u j).1 - (u j).2) ^ 2 := by
  rw [jointSum_step _ a u T hu]
  unfold jointSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **M6 (iv).** For `0 ≤ a ≤ 1` the sum of squares over (cell, heading) never rises from one
step to the next. -/
theorem sq_walk_le (a pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℕ) :
    jointSum (fun x => x ^ 2) (walk a pD pX (t + 1)) (t + 3) ≤
      jointSum (fun x => x ^ 2) (walk a pD pX t) (t + 2) := by
  show jointSum (fun x => x ^ 2) (step a (walk a pD pX t)) (t + 1 + 2) ≤ _
  rw [sq_step a _ (t + 1) (walk_succ_out a pD pX t)]
  have : 0 ≤ 2 * a * (1 - a) * ∑ j ∈ range (t + 1 + 1),
      ((walk a pD pX t j).1 - (walk a pD pX t j).2) ^ 2 := by
    apply mul_nonneg
    · nlinarith
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-! ## M8: smoothing never raises work -/

/-- **M8, p10 Theorem 1.** A doubly stochastic smoothing `B = S A` of a finite profile never
raises `Σ φ` for any `φ` convex on a convex set containing the profile. (For a finite square
matrix with both row and column sums one, `φ 0 = 0` is not needed; it is needed for the walk on
the half-line, `walk_step_convex_le`, where index 0 receives nothing heading down.) -/
theorem smoothing_never_raises {n : Type*} [Fintype n] (S : n → n → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, ∑ j, S i j = 1) (hcol : ∀ j, ∑ i, S i j = 1) {s : Set ℝ} (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ s φ) (A : n → ℝ) (hA : ∀ j, A j ∈ s) :
    ∑ i, φ (∑ j, S i j * A j) ≤ ∑ j, φ (A j) := by
  have h1 : ∀ i, φ (∑ j, S i j * A j) ≤ ∑ j, S i j * φ (A j) := by
    intro i
    have := hφ.map_sum_le (t := Finset.univ) (w := S i) (p := A)
      (fun j _ => hS i j) (hrow i) (fun j _ => hA j)
    simpa [smul_eq_mul] using this
  calc ∑ i, φ (∑ j, S i j * A j) ≤ ∑ i, ∑ j, S i j * φ (A j) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ j, (∑ i, S i j) * φ (A j) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ j, φ (A j) := by simp [hcol]

/-- The smoothing keeps the amount. -/
theorem smoothing_keeps_amount {n : Type*} [Fintype n] (S : n → n → ℝ)
    (hcol : ∀ j, ∑ i, S i j = 1) (A : n → ℝ) :
    ∑ i, ∑ j, S i j * A j = ∑ j, A j := by
  rw [Finset.sum_comm]; simp [← Finset.sum_mul, hcol]

/-- Two-point convexity step used by the walk. -/
lemma pair_convex_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {a x y : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    φ ((1 - a) * x + a * y) + φ ((1 - a) * y + a * x) ≤ φ x + φ y := by
  have h1 := hφ.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) (by linarith : (0:ℝ) ≤ 1 - a) ha0
    (by ring)
  have h2 := hφ.2 (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx) (by linarith : (0:ℝ) ≤ 1 - a) ha0
    (by ring)
  simp only [smul_eq_mul] at h1 h2
  nlinarith

/-- **M8, p10 Theorem 2, one step.** For `0 ≤ a ≤ 1`, any `φ` convex on `[0, ∞)` with `φ 0 = 0`,
and a non-negative profile, one step of the walk never raises `Σ φ` over (cell, heading). -/
theorem step_convex_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ (Set.Ici 0) φ) (hφ0 : φ 0 = 0) (u : Amt) (T : ℕ)
    (hu : u (T + 1) = (0, 0)) (hnn : ∀ k, 0 ≤ (u k).1 ∧ 0 ≤ (u k).2) :
    jointSum φ (step a u) (T + 2) ≤ jointSum φ u (T + 1) := by
  rw [jointSum_step φ a u T hu, hφ0, mul_zero, zero_add]
  unfold jointSum
  exact Finset.sum_le_sum fun j _ => pair_convex_le hφ ha0 ha1 (hnn j).1 (hnn j).2

/-- The walk's amounts are non-negative for a non-negative split and `0 ≤ a ≤ 1`. -/
theorem walk_nonneg (a pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 0 ≤ pD) (hX : 0 ≤ pX)
    (t k : ℕ) : 0 ≤ (walk a pD pX t k).1 ∧ 0 ≤ (walk a pD pX t k).2 := by
  induction t generalizing k with
  | zero =>
    unfold walk init
    split_ifs <;> simp [hD, hX]
  | succ t ih =>
    have hb : 0 ≤ 1 - a := by linarith
    simp only [walk, step]
    refine ⟨?_, ?_⟩
    · split_ifs
      · exact le_refl 0
      · have := ih (k - 1)
        nlinarith [this.1, this.2]
    · have := ih k
      nlinarith [this.1, this.2]

/-- **M8, p10 Theorem 2, at every step.** `Σ φ` over (cell, heading) of the arrival is
non-increasing in the cast length, for every `0 ≤ a ≤ 1`, every non-negative split and every `φ`
convex on `[0, ∞)` with `φ 0 = 0` (no removal). -/
theorem walk_convex_antitone (a pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 0 ≤ pD)
    (hX : 0 ≤ pX) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Ici 0) φ) (hφ0 : φ 0 = 0) {t t' : ℕ}
    (htt : t ≤ t') :
    jointSum φ (walk a pD pX t') (t' + 2) ≤ jointSum φ (walk a pD pX t) (t + 2) := by
  induction t', htt using Nat.le_induction with
  | base => exact le_refl _
  | succ t' _ ih =>
    refine le_trans ?_ ih
    show jointSum φ (step a (walk a pD pX t')) (t' + 1 + 2) ≤ jointSum φ (walk a pD pX t') (t' + 1 + 1)
    exact step_convex_le a ha0 ha1 φ hφ hφ0 _ (t' + 1) (walk_succ_out a pD pX t')
      (walk_nonneg a pD pX ha0 ha1 hD hX t')

/-- The barrier work `Σ (x - b)_+` (p10 Definition 2) is a measure of the form covered, for a
barrier `b ≥ 0`: convex, and zero at zero. -/
theorem barrier_convex (b : ℝ) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ici 0) (fun x => max (x - b) 0) ∧ max ((0:ℝ) - b) 0 = 0 := by
  refine ⟨?_, by simp [hb]⟩
  have h1 : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x => x - b) :=
    (convexOn_id (convex_Ici 0)).sub (concaveOn_const b (convex_Ici 0))
  exact h1.sup (convexOn_const 0 (convex_Ici 0))

/-- **M8, barrier work never rises under smearing.** -/
theorem walk_barrier_work_antitone (a pD pX b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 0 ≤ pD)
    (hX : 0 ≤ pX) (hb : 0 ≤ b) {t t' : ℕ} (htt : t ≤ t') :
    jointSum (fun x => max (x - b) 0) (walk a pD pX t') (t' + 2) ≤
      jointSum (fun x => max (x - b) 0) (walk a pD pX t) (t + 2) :=
  walk_convex_antitone a pD pX ha0 ha1 hD hX _ (barrier_convex b hb).1 (barrier_convex b hb).2 htt

/-! ### M8, counted by cell only: a rise of at most `ln 2` per unit emitted -/

/-- Two-cell entropy bounds: `x log x + y log y ≤ (x + y) log (x + y) ≤ x log x + y log y +
(x + y) log 2` for `x, y ≥ 0`. -/
lemma mul_log_pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * Real.log x + y * Real.log y ≤ (x + y) * Real.log (x + y) ∧
      (x + y) * Real.log (x + y) ≤ x * Real.log x + y * Real.log y + (x + y) * Real.log 2 := by
  constructor
  · have hx' : x * Real.log x ≤ x * Real.log (x + y) := by
      rcases hx.eq_or_lt with h | h
      · subst h; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hx
    have hy' : y * Real.log y ≤ y * Real.log (x + y) := by
      rcases hy.eq_or_lt with h | h
      · subst h; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hy
    nlinarith
  · rcases (add_nonneg hx hy).eq_or_lt with h | h
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0; subst hy0; simp
    · have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      have hm : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
      rw [hm, Real.log_div h.ne' (by norm_num)] at hc
      nlinarith

/-- Cell-only and heading-resolved `Σ x log x` differ by between `0` and `mass · log 2`. -/
theorem cell_joint_bounds (u : Amt) (N : ℕ) (hnn : ∀ k, 0 ≤ (u k).1 ∧ 0 ≤ (u k).2) :
    jointSum (fun x => x * Real.log x) u N ≤ cellSum (fun x => x * Real.log x) u N ∧
      cellSum (fun x => x * Real.log x) u N ≤
        jointSum (fun x => x * Real.log x) u N + (∑ k ∈ range N, tot u k) * Real.log 2 := by
  unfold jointSum cellSum
  constructor
  · exact Finset.sum_le_sum fun k _ => (mul_log_pair _ _ (hnn k).1 (hnn k).2).1
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (mul_log_pair _ _ (hnn k).1 (hnn k).2).2

/-- **M8, p10 Corollary 2.1.** Counted by cell only, `Σ x log x` of the arrival (the cell-count
free-energy work up to terms fixed by the amount and the reference) can rise with cast length by at
most `(pD + pX) log 2`, i.e. by at most `ln 2` per unit emitted. -/
theorem cell_work_rise_le_log_two (a pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 0 ≤ pD)
    (hX : 0 ≤ pX) {t t' : ℕ} (htt : t ≤ t') :
    cellSum (fun x => x * Real.log x) (walk a pD pX t') (t' + 2) ≤
      cellSum (fun x => x * Real.log x) (walk a pD pX t) (t + 2) + (pD + pX) * Real.log 2 := by
  have hnn := walk_nonneg a pD pX ha0 ha1 hD hX
  have b' := cell_joint_bounds (walk a pD pX t') (t' + 2) (hnn t')
  have b := cell_joint_bounds (walk a pD pX t) (t + 2) (hnn t)
  have hm := walk_mass a pD pX t'
  have hmono := walk_convex_antitone a pD pX ha0 ha1 hD hX (fun x => x * Real.log x)
    Real.convexOn_mul_log (by simp) htt
  rw [hm] at b'
  linarith [b'.2, b.1]

/-! ## M5: removal factorises -/

/-- ADDED candidate encoding, adopts nothing (D3, removal and smearing together): each step keeps
the share `q` of what moves, the same for both headings. Hypothesis: removal is a fixed share per
step, heading-blind. Test: p04 H1. -/
def walkRem (a q pD pX : ℝ) : ℕ → Amt
  | 0 => fun k => q • init pD pX k
  | t + 1 => fun k => q • step a (walkRem a q pD pX t) k

lemma step_smul (a c : ℝ) (u : Amt) (k : ℕ) :
    step a (fun j => c • u j) k = c • step a u k := by
  simp only [step, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext
  · simp only
    split_ifs <;> ring
  · simp only; ring

theorem walkRem_eq (a q pD pX : ℝ) (t k : ℕ) :
    walkRem a q pD pX t k = q ^ (t + 1) • walk a pD pX t k := by
  induction t generalizing k with
  | zero => simp [walkRem, walk]
  | succ t ih =>
    have hfun : walkRem a q pD pX t = fun j => q ^ (t + 1) • walk a pD pX t j := funext ih
    simp only [walkRem, walk]
    rw [hfun, step_smul, smul_smul, pow_succ]
    ring_nf

/-- **M5 (factorisation), as stated.** With removal `e^{-γ}` per step, the same for both
headings, the arrival at every strip index and heading after `d = t + 1` steps is `e^{-γ d}` times
the smearing law. -/
theorem removal_factorises (a γ pD pX : ℝ) (t k : ℕ) :
    walkRem a (Real.exp (-γ)) pD pX t k = Real.exp (-γ * (t + 1 : ℕ)) • walk a pD pX t k := by
  rw [walkRem_eq, ← Real.exp_nat_mul]
  congr 2
  ring

/-! ### M8 with removal: the corrected form -/

/-- **M8 with removal, corrected.** With removal `0 ≤ q ≤ 1` per step and `φ` convex on `[0, ∞)`
with `φ 0 = 0`, one step multiplies the heading-resolved `Σ φ` by at most `q`:
`Σ φ(after) ≤ q · Σ φ(before)`. It is therefore non-increasing only when `Σ φ(before) ≥ 0`
(for instance the barrier work, `φ ≥ 0`); see `removal_can_raise_sum` for the failure. -/
theorem walkRem_convex_step (a q pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hD : 0 ≤ pD) (hX : 0 ≤ pX) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ0 : φ 0 = 0) (t : ℕ) :
    jointSum φ (walkRem a q pD pX (t + 1)) (t + 3) ≤ q * jointSum φ (walkRem a q pD pX t) (t + 2) := by
  -- scaling: φ (q x) ≤ q φ x on [0, ∞)
  have hscale : ∀ x, 0 ≤ x → φ (q * x) ≤ q * φ x := by
    intro x hx
    have := hφ.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (le_refl (0:ℝ))) hq0
      (by linarith : (0:ℝ) ≤ 1 - q) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hφ0] at this
    exact this
  set v := walkRem a q pD pX t with hv
  have hvfun : v = fun j => q ^ (t + 1) • walk a pD pX t j := funext (walkRem_eq a q pD pX t)
  have hvnn : ∀ k, 0 ≤ (v k).1 ∧ 0 ≤ (v k).2 := by
    intro k
    rw [hvfun]
    have := walk_nonneg a pD pX ha0 ha1 hD hX t k
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_nonneg (pow_nonneg hq0 _) this.1, mul_nonneg (pow_nonneg hq0 _) this.2⟩
  have hvout : v (t + 1 + 1) = (0, 0) := by
    rw [hvfun]; simp [walk_succ_out]
  have hsnn : ∀ k, 0 ≤ (step a v k).1 ∧ 0 ≤ (step a v k).2 := by
    intro k
    have hb : 0 ≤ 1 - a := by linarith
    simp only [step]
    refine ⟨?_, ?_⟩
    · split_ifs
      · exact le_refl 0
      · have := hvnn (k - 1); nlinarith [this.1, this.2]
    · have := hvnn k; nlinarith [this.1, this.2]
  have h1 : jointSum φ (walkRem a q pD pX (t + 1)) (t + 3) ≤ q * jointSum φ (step a v) (t + 3) := by
    unfold jointSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [walkRem, ← hv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e1 := hscale _ (hsnn k).1
    have e2 := hscale _ (hsnn k).2
    linarith
  have h2 : jointSum φ (step a v) (t + 1 + 2) ≤ jointSum φ v (t + 1 + 1) :=
    step_convex_le a ha0 ha1 φ hφ hφ0 v (t + 1) hvout hvnn
  calc jointSum φ (walkRem a q pD pX (t + 1)) (t + 3) ≤ q * jointSum φ (step a v) (t + 3) := h1
    _ ≤ q * jointSum φ v (t + 2) := mul_le_mul_of_nonneg_left h2 hq0

/-- **The uncorrected removal claim fails.** p10 Theorem 2 says `Σ φ` is non-increasing in `d`
for every convex `φ` with `φ 0 = 0` "and every `γ ≥ 0`". With `φ x = -x` (convex, zero at zero),
no switching, all emission heading down and removal `q = 1/2`, `Σ φ` rises from `-1/2` to `-1/4`. -/
theorem removal_can_raise_sum :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => -x) ∧ (fun x : ℝ => -x) 0 = 0 ∧
      jointSum (fun x => -x) (walkRem 0 (1 / 2) 1 0 0) 2 = -1 / 2 ∧
      jointSum (fun x => -x) (walkRem 0 (1 / 2) 1 0 1) 3 = -1 / 4 := by
  refine ⟨(concaveOn_id (convex_Ici 0)).neg, by simp, ?_, ?_⟩
  · simp [jointSum, Finset.sum_range_succ, walkRem, init]; norm_num
  · simp [jointSum, Finset.sum_range_succ, walkRem, step, init]; norm_num

end ObeliskV1.MediumWalk
