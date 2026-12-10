import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WaveOnLattice.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The wave reading of the cast: the lattice rule, its continuous counterpart, and the
# two-heading walk on a line (candidate encoding)

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code, alpha-trion, 2026-11-11), **tracker #160**
(`records/runs/20261111-formal-edition/WaveOnLattice-RESULTS.md`). Outside the build root: build
it with `lake build ObeliskV1.WaveOnLattice`; axioms in `check/WaveOnLatticeAxioms.lean`. Nothing
here is adopted; nothing here is theory text. No other module is edited or imported (Mathlib only).

Source statements: W2 of section 2.3 B and M4, M6 of section 2.3 D of
`records/runs/20261111-surface-rule-change/input/handover/swarm/assemble/THEORY-CANDIDATE.md`
(another session's scratch work; proofs there point to p03 S4.4 and p04 Prop. 3, Prop. 5).

## What is Will's

* Nothing here is his. The wave reading (the law [the owner's words; kept in the source repository], `φ_rh = 0`) is a
  reading the candidate names as a choice, not a ruling; the two-heading walk is a candidate medium.

## What is the agent's (ADDED candidate encodings)

* `LatticeRule φ`: on an integer grid, `φ(i+1,j+1) = φ(i+1,j) + φ(i,j+1) - φ(i,j)`.
  Hypothesis: a field on the place lattice obeys the wave reading with one cell per step in each
  of the two cast directions. Test: on any recorded grid of values, every unit square's
  alternating corner sum is zero (equivalently, the values split as a row part plus a column part).
* The two-heading walk on the integer line (`lineWalk`): an amount heading right or left; each
  step it keeps its heading with chance `1 - a`, switches with chance `a`, then moves one cell in
  its (new) heading. It switches at every step, including the first (this differs from the
  strip walk of `MediumWalk`, which forbids a switch before the first step; that is why the decay
  exponent here is `t`, not `t - 1`). Hypothesis: the medium smears without loss. Test: p04 H1.
-/

namespace ObeliskV1.WaveOnLattice

/-! ## 1. W2, the lattice rule on the integer grid -/

/-- ADDED candidate encoding, adopts nothing. The lattice rule (W2): every unit square's corners
satisfy `φ(i+1,j+1) = φ(i+1,j) + φ(i,j+1) - φ(i,j)`. Hypothesis and test: module docstring. -/
def LatticeRule (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, φ (i + 1) (j + 1) = φ (i + 1) j + φ i (j + 1) - φ i j

/-- A function on `ℤ` that does not change from each integer to the next is constant. -/
lemma int_const_of_succ {g : ℤ → ℝ} (hg : ∀ i, g (i + 1) = g i) (i : ℤ) : g i = g 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [hg, ih]
  | pred n ih =>
    have := hg (-(n : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

/-- **W2, the split direction (explicit).** Under the lattice rule the value at `(i, j)` is the
value on the row through the origin plus the value on the column through the origin, less the
origin's value counted twice. -/
theorem latticeRule_explicit {φ : ℤ → ℤ → ℝ} (hφ : LatticeRule φ) (i j : ℤ) :
    φ i j = φ i 0 + φ 0 j - φ 0 0 := by
  -- the vertical step `φ(i, j+1) - φ(i, j)` does not depend on `i`
  have hv : ∀ j i, φ i (j + 1) - φ i j = φ 0 (j + 1) - φ 0 j := by
    intro j i
    refine int_const_of_succ (g := fun i => φ i (j + 1) - φ i j) ?_ i
    intro i; rw [hφ i j]; ring
  -- so `φ(i, j) - φ(0, j)` does not depend on `j`
  have hh : φ i j - φ 0 j = φ i 0 - φ 0 0 := by
    refine int_const_of_succ (g := fun j => φ i j - φ 0 j) ?_ j
    intro j
    have := hv j i
    linarith
  linarith

/-- **W2 (proved as stated).** On the integer grid, a field obeys the lattice rule at every unit
square if and only if it splits as a part depending on the first index alone plus a part
depending on the second index alone. -/
theorem latticeRule_iff_split (φ : ℤ → ℤ → ℝ) :
    LatticeRule φ ↔ ∃ F G : ℤ → ℝ, ∀ i j, φ i j = F i + G j := by
  constructor
  · intro hφ
    exact ⟨fun i => φ i 0, fun j => φ 0 j - φ 0 0, fun i j => by
      rw [latticeRule_explicit hφ i j]; ring⟩
  · rintro ⟨F, G, h⟩ i j
    rw [h, h, h, h]; ring

/-- The split is unique up to moving a constant between the two parts. -/
theorem split_unique {F G F' G' : ℤ → ℝ} (h : ∀ i j, F i + G j = F' i + G' j) :
    ∃ c : ℝ, (∀ i, F' i = F i + c) ∧ ∀ j, G' j = G j - c := by
  refine ⟨F' 0 - F 0, fun i => ?_, fun j => ?_⟩
  · have h1 := h i 0; have h2 := h 0 0; linarith
  · have h1 := h 0 j; linarith

/-- **W2, determination by the two edges.** Two fields obeying the lattice rule that agree on the
row and the column through the origin agree everywhere. -/
theorem latticeRule_determined {φ ψ : ℤ → ℤ → ℝ} (hφ : LatticeRule φ) (hψ : LatticeRule ψ)
    (hrow : ∀ i, φ i 0 = ψ i 0) (hcol : ∀ j, φ 0 j = ψ 0 j) (i j : ℤ) : φ i j = ψ i j := by
  rw [latticeRule_explicit hφ, latticeRule_explicit hψ, hrow, hcol, hcol]

/-- The lattice rule on the quadrant grid `ℕ × ℕ` (a grid with a corner). -/
def LatticeRuleNat (φ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, φ (i + 1) (j + 1) = φ (i + 1) j + φ i (j + 1) - φ i j

lemma nat_const_of_succ {g : ℕ → ℝ} (hg : ∀ i, g (i + 1) = g i) (i : ℕ) : g i = g 0 := by
  induction i with
  | zero => rfl
  | succ n ih => rw [hg, ih]

/-- **W2 on the quadrant grid (proved as stated).** The same equivalence on `ℕ × ℕ`: the field is
fixed by its values on the two edges through the corner. -/
theorem latticeRuleNat_iff_split (φ : ℕ → ℕ → ℝ) :
    LatticeRuleNat φ ↔ ∃ F G : ℕ → ℝ, ∀ i j, φ i j = F i + G j := by
  constructor
  · intro hφ
    have hv : ∀ j i, φ i (j + 1) - φ i j = φ 0 (j + 1) - φ 0 j := by
      intro j i
      refine nat_const_of_succ (g := fun i => φ i (j + 1) - φ i j) ?_ i
      intro i; rw [hφ i j]; ring
    refine ⟨fun i => φ i 0, fun j => φ 0 j - φ 0 0, fun i j => ?_⟩
    have hh : φ i j - φ 0 j = φ i 0 - φ 0 0 := by
      refine nat_const_of_succ (g := fun j => φ i j - φ 0 j) ?_ j
      intro j
      have := hv j i
      linarith
    simp only; linarith
  · rintro ⟨F, G, h⟩ i j
    rw [h, h, h, h]; ring

/-! ## 2. The continuous counterpart: vanishing mixed rate of change -/

/-- **Continuous W2, split direction (proved, with weaker hypotheses than "twice
differentiable").** Suppose that at every point the field `φ(r, h)` has a rate of change in `h`,
call it `ψ(r, h)`, and that this rate has rate of change `0` in `r` at every point. Then
`φ(r, h) = φ(r, 0) + φ(0, h) - φ(0, 0)`: a part in `r` alone plus a part in `h` alone. No
continuity of the mixed derivative and no second derivative in either variable alone is needed. -/
theorem split_of_mixed_zero {φ ψ : ℝ → ℝ → ℝ}
    (hh : ∀ r h, HasDerivAt (fun h' => φ r h') (ψ r h) h)
    (hr : ∀ r h, HasDerivAt (fun r' => ψ r' h) 0 r) (r h : ℝ) :
    φ r h = φ r 0 + φ 0 h - φ 0 0 := by
  -- the `h`-rate does not depend on `r`
  have hψ : ∀ h r, ψ r h = ψ 0 h := by
    intro h r
    have hd : Differentiable ℝ (fun r' => ψ r' h) := fun r' => (hr r' h).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun r' => (hr r' h).deriv) r 0
  -- so `φ(r, ·) - φ(0, ·)` has zero rate in `h`
  have hg : ∀ h', HasDerivAt (fun h'' => φ r h'' - φ 0 h'') 0 h' := by
    intro h'
    have := (hh r h').sub (hh 0 h')
    rw [hψ h' r, sub_self] at this
    exact this
  have hd : Differentiable ℝ (fun h'' => φ r h'' - φ 0 h'') := fun h' => (hg h').differentiableAt
  have := is_const_of_deriv_eq_zero hd (fun h' => (hg h').deriv) h 0
  linarith

/-- **Continuous W2, split direction, existence form.** Same hypotheses: there are `F`, `G` with
`φ(r, h) = F(r) + G(h)` everywhere. -/
theorem exists_split_of_mixed_zero {φ ψ : ℝ → ℝ → ℝ}
    (hh : ∀ r h, HasDerivAt (fun h' => φ r h') (ψ r h) h)
    (hr : ∀ r h, HasDerivAt (fun r' => ψ r' h) 0 r) :
    ∃ F G : ℝ → ℝ, ∀ r h, φ r h = F r + G h :=
  ⟨fun r => φ r 0, fun h => φ 0 h - φ 0 0, fun r h => by
    rw [split_of_mixed_zero hh hr r h]; ring⟩

/-- **Continuous W2, converse (proved).** If `φ(r, h) = F(r) + G(h)` with `G` differentiable,
then `φ` has `h`-rate `G'(h)` at every point and that rate has `r`-rate `0`: the mixed rate of
change vanishes. (`F` need not be differentiable at all.) -/
theorem mixed_zero_of_split (F G : ℝ → ℝ) (hG : Differentiable ℝ G) :
    (∀ r h, HasDerivAt (fun h' => F r + G h') (deriv G h) h) ∧
      ∀ r h, HasDerivAt (fun _ : ℝ => deriv G h) 0 r := by
  refine ⟨fun r h => ?_, fun r h => hasDerivAt_const r _⟩
  simpa using (hG h).hasDerivAt.const_add (F r)

/-- **Continuous W2 as an equivalence.** For a field `φ` differentiable in `h` at every point,
with `h`-rate `ψ`: `ψ` has `r`-rate `0` everywhere iff `φ` splits as `F(r) + G(h)` with `G`
differentiable. -/
theorem mixed_zero_iff_split {φ ψ : ℝ → ℝ → ℝ}
    (hh : ∀ r h, HasDerivAt (fun h' => φ r h') (ψ r h) h) :
    (∀ r h, HasDerivAt (fun r' => ψ r' h) 0 r) ↔
      ∃ F G : ℝ → ℝ, Differentiable ℝ G ∧ ∀ r h, φ r h = F r + G h := by
  constructor
  · intro hr
    refine ⟨fun r => φ r 0, fun h => φ 0 h - φ 0 0, ?_, fun r h => ?_⟩
    · exact fun h => ((hh 0 h).differentiableAt).sub_const _
    · rw [split_of_mixed_zero hh hr r h]; ring
  · rintro ⟨F, G, hG, hsplit⟩ r h
    -- the `h`-rate of `φ r ·` is `G' h`, for every `r`
    have hψ : ∀ r', ψ r' h = deriv G h := by
      intro r'
      have h1 := hh r' h
      have h2 : HasDerivAt (fun h' => φ r' h') (deriv G h) h := by
        have : (fun h' => φ r' h') = fun h' => F r' + G h' := funext fun h' => hsplit r' h'
        rw [this]; simpa using (hG h).hasDerivAt.const_add (F r')
      exact h1.unique h2
    have : (fun r' => ψ r' h) = fun _ => deriv G h := funext hψ
    rw [this]; exact hasDerivAt_const r _

/-! ## 3. The two-heading walk on a line: telegraph law, conservation, imbalance decay -/

/-- ADDED candidate encoding, adopts nothing. A state of the two-heading walk on the integer
line: amount heading right, amount heading left, at each cell. A tool only. -/
abbrev LineState := (ℤ → ℝ) × (ℤ → ℝ)

/-- ADDED candidate encoding, adopts nothing. One step: keep heading with chance `1 - a`,
switch with chance `a`, then move one cell in the heading now held. Hypothesis: the medium
smears without loss. Test: p04 H1 (two straight lines in the cast length). -/
def lineStep (a : ℝ) (u : LineState) : LineState :=
  (fun x => (1 - a) * u.1 (x - 1) + a * u.2 (x - 1),
   fun x => (1 - a) * u.2 (x + 1) + a * u.1 (x + 1))

/-- The state after `t` steps from `u₀`. -/
def lineWalk (a : ℝ) (u₀ : LineState) : ℕ → LineState
  | 0 => u₀
  | t + 1 => lineStep a (lineWalk a u₀ t)

/-- Total occupancy at a cell (both headings). -/
def occ (u : LineState) (x : ℤ) : ℝ := u.1 x + u.2 x

/-- **Discrete telegraph law (M4's lattice form; proved, for every real `a`).** The total
occupancy `p_t(x)` obeys the exact second-order recurrence
`p_{t+2}(x) = (1 - a) (p_{t+1}(x - 1) + p_{t+1}(x + 1)) - (1 - 2a) p_t(x)`. -/
theorem telegraph (a : ℝ) (u₀ : LineState) (t : ℕ) (x : ℤ) :
    occ (lineWalk a u₀ (t + 2)) x =
      (1 - a) * (occ (lineWalk a u₀ (t + 1)) (x - 1) + occ (lineWalk a u₀ (t + 1)) (x + 1))
        - (1 - 2 * a) * occ (lineWalk a u₀ t) x := by
  simp only [lineWalk, lineStep, occ]
  have e1 : x - 1 + 1 = x := by ring
  have e2 : x + 1 - 1 = x := by ring
  rw [e1, e2]
  ring

/-- **Discrete telegraph law, difference form.** Second difference in time, plus `2a` times the
first difference in time, equals `1 - a` times the second difference in space:
`(p_{t+2} - 2 p_{t+1} + p_t) + 2a (p_{t+1} - p_t) = (1 - a) (p_{t+1}(x+1) - 2 p_{t+1}(x) +
p_{t+1}(x-1))`; the lattice form of `∂_tt p + 2β ∂_t p = c² ∂_xx p` with damping `a` per step and
squared speed `1 - a`. -/
theorem telegraph_difference (a : ℝ) (u₀ : LineState) (t : ℕ) (x : ℤ) :
    (occ (lineWalk a u₀ (t + 2)) x - 2 * occ (lineWalk a u₀ (t + 1)) x + occ (lineWalk a u₀ t) x)
      + 2 * a * (occ (lineWalk a u₀ (t + 1)) x - occ (lineWalk a u₀ t) x) =
    (1 - a) * (occ (lineWalk a u₀ (t + 1)) (x + 1) - 2 * occ (lineWalk a u₀ (t + 1)) x
      + occ (lineWalk a u₀ (t + 1)) (x - 1)) := by
  rw [telegraph]; ring

/-- The heading field (right minus left) obeys the same second-order recurrence (both are linear
readings of a state whose step has trace `(1 - a)(shift + shift⁻¹)` and determinant `1 - 2a`). -/
theorem telegraph_heading (a : ℝ) (u₀ : LineState) (t : ℕ) (x : ℤ) :
    let j : LineState → ℤ → ℝ := fun u y => u.1 y - u.2 y
    j (lineWalk a u₀ (t + 2)) x =
      (1 - a) * (j (lineWalk a u₀ (t + 1)) (x - 1) + j (lineWalk a u₀ (t + 1)) (x + 1))
        - (1 - 2 * a) * j (lineWalk a u₀ t) x := by
  simp only [lineWalk, lineStep]
  have e1 : x - 1 + 1 = x := by ring
  have e2 : x + 1 - 1 = x := by ring
  rw [e1, e2]
  ring

/-- **Bridge to W2.** With no switching (`a = 0`) the total occupancy is a right-moving profile
plus a left-moving profile: `p_t(x) = R₀(x - t) + L₀(x + t)`, the split of W2 in the coordinates
`x - t`, `x + t`. -/
theorem walk_zero_split (u₀ : LineState) (t : ℕ) (x : ℤ) :
    (lineWalk 0 u₀ t).1 x = u₀.1 (x - t) ∧ (lineWalk 0 u₀ t).2 x = u₀.2 (x + t) := by
  induction t generalizing x with
  | zero => simp [lineWalk]
  | succ t ih =>
    simp only [lineWalk, lineStep, sub_zero, one_mul, zero_mul, add_zero]
    rw [(ih (x - 1)).1, (ih (x + 1)).2]
    exact ⟨congrArg u₀.1 (by push_cast; ring), congrArg u₀.2 (by push_cast; ring)⟩

theorem occ_walk_zero (u₀ : LineState) (t : ℕ) (x : ℤ) :
    occ (lineWalk 0 u₀ t) x = u₀.1 (x - t) + u₀.2 (x + t) := by
  rw [occ, (walk_zero_split u₀ t x).1, (walk_zero_split u₀ t x).2]

/-! ### Conservation and imbalance decay (M6), for amounts with a finite total -/

/-- Shifting the cell does not change a sum over the line (no summability needed). -/
lemma tsum_shift (f : ℤ → ℝ) (c : ℤ) : ∑' x, f (x + c) = ∑' x, f x :=
  (Equiv.addRight c).tsum_eq f

lemma tsum_shift_sub (f : ℤ → ℝ) (c : ℤ) : ∑' x, f (x - c) = ∑' x, f x := by
  simpa [sub_eq_add_neg] using tsum_shift f (-c)

lemma summable_shift {f : ℤ → ℝ} (hf : Summable f) (c : ℤ) : Summable fun x => f (x + c) :=
  (Equiv.addRight c).summable_iff.mpr hf

/-- A state has a finite total in each heading (each heading's amounts are summable). -/
def FiniteTotal (u : LineState) : Prop := Summable u.1 ∧ Summable u.2

lemma lineStep_finite {a : ℝ} {u : LineState} (hu : FiniteTotal u) : FiniteTotal (lineStep a u) := by
  obtain ⟨h1, h2⟩ := hu
  constructor
  · have s1 := summable_shift h1 (-1); have s2 := summable_shift h2 (-1)
    simp only [← sub_eq_add_neg] at s1 s2
    exact (s1.mul_left (1 - a)).add (s2.mul_left a)
  · exact ((summable_shift h2 1).mul_left (1 - a)).add ((summable_shift h1 1).mul_left a)

lemma lineWalk_finite {a : ℝ} {u₀ : LineState} (hu : FiniteTotal u₀) (t : ℕ) :
    FiniteTotal (lineWalk a u₀ t) := by
  induction t with
  | zero => exact hu
  | succ t ih => exact lineStep_finite ih

/-- One step's heading totals: right total becomes `(1 - a) R + a L`, left total `a R + (1 - a) L`. -/
lemma lineStep_totals {a : ℝ} {u : LineState} (hu : FiniteTotal u) :
    ∑' x, (lineStep a u).1 x = (1 - a) * ∑' x, u.1 x + a * ∑' x, u.2 x ∧
      ∑' x, (lineStep a u).2 x = a * ∑' x, u.1 x + (1 - a) * ∑' x, u.2 x := by
  obtain ⟨h1, h2⟩ := hu
  constructor
  · simp only [lineStep]
    rw [Summable.tsum_add, tsum_mul_left, tsum_mul_left, tsum_shift_sub, tsum_shift_sub]
    · exact (by simpa [sub_eq_add_neg] using summable_shift h1 (-1) : Summable fun x => u.1 (x - 1)).mul_left _
    · exact (by simpa [sub_eq_add_neg] using summable_shift h2 (-1) : Summable fun x => u.2 (x - 1)).mul_left _
  · simp only [lineStep]
    rw [Summable.tsum_add, tsum_mul_left, tsum_mul_left, tsum_shift, tsum_shift]
    · ring
    · exact (summable_shift h2 1).mul_left _
    · exact (summable_shift h1 1).mul_left _

/-- Total amount of a state (both headings, all cells). -/
noncomputable def total (u : LineState) : ℝ := ∑' x, u.1 x + ∑' x, u.2 x

/-- Heading imbalance of a state: right total minus left total. -/
noncomputable def imbalanceOf (u : LineState) : ℝ := ∑' x, u.1 x - ∑' x, u.2 x

/-- **Conservation (M6 (i), proved, for every real `a`).** For an initial state with a finite
total in each heading, the total amount never changes. -/
theorem total_conserved {a : ℝ} {u₀ : LineState} (hu : FiniteTotal u₀) (t : ℕ) :
    total (lineWalk a u₀ t) = total u₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨e1, e2⟩ := lineStep_totals (a := a) (lineWalk_finite (a := a) hu t)
    show ∑' x, (lineStep a _).1 x + ∑' x, (lineStep a _).2 x = _
    rw [e1, e2, ← ih, total]; ring

/-- Conservation, cellwise-sum form: the summed total occupancy over the line is constant. -/
theorem occ_tsum_conserved {a : ℝ} {u₀ : LineState} (hu : FiniteTotal u₀) (t : ℕ) :
    ∑' x, occ (lineWalk a u₀ t) x = ∑' x, occ u₀ x := by
  have hf := lineWalk_finite (a := a) hu t
  simp only [occ]
  rw [Summable.tsum_add hf.1 hf.2, Summable.tsum_add hu.1 hu.2]
  exact total_conserved hu t

/-- **Imbalance decay (M6 (ii), proved after correcting the exponent).** For an initial state with
a finite total in each heading, the heading imbalance after `t` steps is `(1 - 2a)^t` times the
initial imbalance: it shrinks by the factor `1 - 2a` each step. (The candidate's `(1 - 2a)^(t-1)`
belongs to the convention with no switch before the first step; here switching starts at step 1.) -/
theorem imbalance_decay {a : ℝ} {u₀ : LineState} (hu : FiniteTotal u₀) (t : ℕ) :
    imbalanceOf (lineWalk a u₀ t) = (1 - 2 * a) ^ t * imbalanceOf u₀ := by
  induction t with
  | zero => simp [lineWalk]
  | succ t ih =>
    obtain ⟨e1, e2⟩ := lineStep_totals (a := a) (lineWalk_finite (a := a) hu t)
    show ∑' x, (lineStep a _).1 x - ∑' x, (lineStep a _).2 x = _
    rw [e1, e2, pow_succ]
    have : ∑' x, (lineWalk a u₀ t).1 x - ∑' x, (lineWalk a u₀ t).2 x =
        (1 - 2 * a) ^ t * imbalanceOf u₀ := ih
    linear_combination (1 - 2 * a) * this

/-- Each heading total separately: `R_t = (T + (1 - 2a)^t I)/2`, `L_t = (T - (1 - 2a)^t I)/2`,
with `T` the total and `I` the initial imbalance. So each heading total is conserved iff `a = 0`
or the initial imbalance is zero (for `t ≥ 1`). -/
theorem heading_totals {a : ℝ} {u₀ : LineState} (hu : FiniteTotal u₀) (t : ℕ) :
    ∑' x, (lineWalk a u₀ t).1 x = (total u₀ + (1 - 2 * a) ^ t * imbalanceOf u₀) / 2 ∧
      ∑' x, (lineWalk a u₀ t).2 x = (total u₀ - (1 - 2 * a) ^ t * imbalanceOf u₀) / 2 := by
  have h1 := total_conserved (a := a) hu t
  have h2 := imbalance_decay (a := a) hu t
  unfold total at h1 ⊢; unfold imbalanceOf at h2 ⊢
  constructor <;> linarith

/-- For `0 < a < 1` the imbalance tends to zero: `|1 - 2a| < 1`. -/
theorem imbalance_tendsto_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {u₀ : LineState}
    (hu : FiniteTotal u₀) :
    Filter.Tendsto (fun t => imbalanceOf (lineWalk a u₀ t)) Filter.atTop (nhds 0) := by
  have h : |1 - 2 * a| < 1 := by rw [abs_lt]; constructor <;> linarith
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const (imbalanceOf u₀)
  rw [zero_mul] at this
  exact this.congr fun t => (imbalance_decay hu t).symm

end ObeliskV1.WaveOnLattice
