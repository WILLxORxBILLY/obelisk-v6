import ObeliskV6.Analysis.V1.InteriorStore

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/StoreRestRise.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# How little the rest curve can rise under C-045 item 2 (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-13 UTC),
**tracker #200**. Brief and results: `records/runs/20261113-store-rest-rise/`. Outside the build
root (`Obelisk.lean` does not bring it in): build it with `lake build ObeliskV1.StoreRestRise`;
axioms in `check/StoreRestRiseAxioms.lean`. It builds on `Obelisk.InteriorStore` and changes
nothing in it.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**: the rate taken in at a
rest, the ramp share, the plain share as a member of the family, the plain law's fitted level and
its predicted rate. No law is chosen. Every theorem is a research consequence with proof status
only. Nothing here is about soil, rain or any real record, nothing is read as or measures
activation (L2 is not used), and no definition is motivated by Canonicle or any other application.

## Picture

A bucket whose lid closes as it fills (the share sent back, `r`, never falls as the store grows).
What it takes in at rest equals what leaks out, `λ s / k`, so it is fixed by the resting level. If
the lid stays open up to a level `s0` and is shut from `s1` on, every resting level under strong
enough arrivals sits between `s0` and `s1`, so the rate taken in at rest can change by at most
`λ (s1 - s0) / k` however the arrivals change. A thin closing band gives a rise as small as one
likes, but never zero while something is taken in: harder arrivals always settle a little higher.
A lid that snaps shut at one level has no resting level at all (unless its value at the snap point
is chosen to balance one single arrival rate).
-/

namespace ObeliskV1.StoreRestRise

open ObeliskV1.InteriorStore

noncomputable section

/-! ## 1. At rest, what is taken in is what leaks -/

/-- ADDED candidate encoding, adopts nothing. **The rate taken in** at store `s` under arrival rate
`I`: `(1 - r s) I`. Hypothesis: as for `storeRate` (the store grows by `k` times this). -/
def takenIn (r : ℝ → ℝ) (I s : ℝ) : ℝ := (1 - r s) * I

/-- **Statement 1.** At a rest (`storeRate k I λ r s = 0`) with `k > 0`, the rate taken in equals
the leak divided by `k`: `(1 - r s) I = λ s / k`. No other hypothesis. -/
theorem takenIn_eq_leak {k I lam : ℝ} {r : ℝ → ℝ} (hk : 0 < k) {s : ℝ}
    (hs : storeRate k I lam r s = 0) : takenIn r I s = lam * s / k := by
  unfold storeRate at hs
  unfold takenIn
  rw [eq_div_iff hk.ne']
  linear_combination hs

/-! ## 2. The rest curve never falls, and rises by at most the extra arrivals times the share
taken in -/

/-- **Statement 2, first part.** Under hardening (`r` monotone, values in `[0, 1]`), `k > 0`,
`λ > 0`, `0 ≤ I < I'`: what is taken in at a rest under `I'` is at least what is taken in at a rest
under `I`. -/
theorem takenIn_mono {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0) :
    takenIn r I s ≤ takenIn r I' s' := by
  rw [takenIn_eq_leak hk hs, takenIn_eq_leak hk hs']
  have h := storeRest_mono_light hr h01 hk.le hI hII.le hl hs hs'
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hl.le) hk.le

/-- **Statement 2, second part.** Strictly more when the patch still takes in at the lower rest
(`r s < 1`); same hypotheses otherwise. -/
theorem takenIn_strictMono {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0)
    (hsoft : r s < 1) : takenIn r I s < takenIn r I' s' := by
  rw [takenIn_eq_leak hk hs, takenIn_eq_leak hk hs']
  have h := storeRest_strictMono_light hr h01 hk hI hII hl hs hs' hsoft
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hl) hk

/-- **Statement 2, third part.** The rise is at most the extra arrivals times the share taken in at
the lower rest: `(1 - r s') I' - (1 - r s) I ≤ (1 - r s)(I' - I)`. Same hypotheses as the first
part. -/
theorem takenIn_rise_le {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0) :
    takenIn r I' s' - takenIn r I s ≤ (1 - r s) * (I' - I) := by
  have hss := storeRest_mono_light hr h01 hk.le hI hII.le hl hs hs'
  have h := mul_nonneg (sub_nonneg.2 (hr hss)) (hI.trans hII.le)
  unfold takenIn
  nlinarith

/-! ## 3. The band -/

/-- **Statement 3, general form.** If `r ≤ a` at every level up to `s0` and `r ≥ b` at every level
from `s1` on, then under `k ≥ 0`, `I ≥ 0`, `λ > 0`, with `λ s0 ≤ k (1 - a) I` and
`k (1 - b) I ≤ λ s1`, every rest lies in `[s0, s1]`. Neither monotonicity nor continuity of `r` is
used. -/
theorem rest_mem_band {k I lam a b s0 s1 : ℝ} {r : ℝ → ℝ} (hk : 0 ≤ k) (hI : 0 ≤ I)
    (hl : 0 < lam) (hlo : ∀ s, s ≤ s0 → r s ≤ a) (hhi : ∀ s, s1 ≤ s → b ≤ r s)
    (h0 : lam * s0 ≤ k * (1 - a) * I) (h1 : k * (1 - b) * I ≤ lam * s1) {s : ℝ}
    (hs : storeRate k I lam r s = 0) : s0 ≤ s ∧ s ≤ s1 := by
  unfold storeRate at hs
  have hkI := mul_nonneg hk hI
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have h := mul_nonneg hkI (sub_nonneg.2 (hlo s hlt.le))
    nlinarith
  · by_contra hlt
    rw [not_le] at hlt
    have h := mul_nonneg hkI (sub_nonneg.2 (hhi s hlt.le))
    nlinarith

/-- **Statement 3, the brief's form.** If `r = 0` at every level up to `s0` and `r = 1` at every
level from `s1` on, with `0 ≤ s1`, `k ≥ 0`, `I ≥ 0`, `λ > 0` and `k I ≥ λ s0`, every rest lies in
`[s0, s1]`. (The hypothesis `0 ≤ s1` is needed: `band_needs_nonneg` is the counterexample.) -/
theorem rest_mem_band01 {k I lam s0 s1 : ℝ} {r : ℝ → ℝ} (hk : 0 ≤ k) (hI : 0 ≤ I)
    (hl : 0 < lam) (hs1 : 0 ≤ s1) (hlo : ∀ s, s ≤ s0 → r s = 0) (hhi : ∀ s, s1 ≤ s → r s = 1)
    (hI0 : lam * s0 ≤ k * I) {s : ℝ} (hs : storeRate k I lam r s = 0) : s0 ≤ s ∧ s ≤ s1 :=
  rest_mem_band (a := 0) (b := 1) hk hI hl (fun s h => (hlo s h).le) (fun s h => (hhi s h).ge)
    (by simpa using hI0) (by simpa using mul_nonneg hl.le hs1) hs

/-- **Statement 3, the consequence.** Under the hypotheses of `rest_mem_band01` at two rates `I`,
`I'` (with `k > 0`), the rates taken in at rest differ by at most `λ (s1 - s0) / k`. -/
theorem takenIn_band_diff {k I I' lam s0 s1 : ℝ} {r : ℝ → ℝ} (hk : 0 < k) (hI : 0 ≤ I)
    (hI' : 0 ≤ I') (hl : 0 < lam) (hs1 : 0 ≤ s1) (hlo : ∀ s, s ≤ s0 → r s = 0)
    (hhi : ∀ s, s1 ≤ s → r s = 1) (hI0 : lam * s0 ≤ k * I) (hI0' : lam * s0 ≤ k * I') {s s' : ℝ}
    (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0) :
    |takenIn r I' s' - takenIn r I s| ≤ lam * (s1 - s0) / k := by
  obtain ⟨h1, h2⟩ := rest_mem_band01 hk.le hI hl hs1 hlo hhi hI0 hs
  obtain ⟨h1', h2'⟩ := rest_mem_band01 hk.le hI' hl hs1 hlo hhi hI0' hs'
  rw [takenIn_eq_leak hk hs, takenIn_eq_leak hk hs', abs_le]
  constructor
  · rw [← neg_div, div_sub_div_same]
    exact div_le_div_of_nonneg_right (by nlinarith) hk.le
  · rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by nlinarith) hk.le

/-! ## 4. The ramp: as small as one likes -/

/-- ADDED candidate encoding, adopts nothing. **The ramp share**: `0` up to `s0`, a straight line
to `1` at `s0 + w`, `1` after. Hypothesis: the lid stays open until the store is nearly full and
shuts over a stretch of width `w`. Test: rates taken in at rest under different arrival rates
above `λ s0 / k` differ by at most `λ w / k` (`takenIn_band_diff`). -/
def ramp (s0 w s : ℝ) : ℝ := min 1 (max 0 ((s - s0) / w))

theorem ramp_continuous (s0 w : ℝ) : Continuous (ramp s0 w) := by
  unfold ramp
  exact continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).div_const w))

theorem ramp_monotone {s0 w : ℝ} (hw : 0 < w) : Monotone (ramp s0 w) := fun a b hab =>
  min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (by linarith) hw.le))

theorem ramp_mem (s0 w s : ℝ) : 0 ≤ ramp s0 w s ∧ ramp s0 w s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem ramp_of_le {s0 w s : ℝ} (hw : 0 < w) (h : s ≤ s0) : ramp s0 w s = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
  exact min_eq_right zero_le_one

theorem ramp_of_ge {s0 w s : ℝ} (hw : 0 < w) (h : s0 + w ≤ s) : ramp s0 w s = 1 := by
  unfold ramp
  have h1 : 1 ≤ (s - s0) / w := by rw [le_div_iff₀ hw]; linarith
  rw [max_eq_right (zero_le_one.trans h1)]
  exact min_eq_left h1

theorem ramp_of_mem {s0 w s : ℝ} (hw : 0 < w) (h1 : s0 ≤ s) (h2 : s ≤ s0 + w) :
    ramp s0 w s = (s - s0) / w := by
  unfold ramp
  have h3 : 0 ≤ (s - s0) / w := div_nonneg (by linarith) hw.le
  have h4 : (s - s0) / w ≤ 1 := by rw [div_le_iff₀ hw]; linarith
  rw [max_eq_right h3]
  exact min_eq_right h4

/-- ADDED candidate encoding, adopts nothing. The ramp's resting store above `λ s0 / k`:
`k I (w + s0) / (λ w + k I)`. -/
def rampRest (k I lam s0 w : ℝ) : ℝ := k * I * (w + s0) / (lam * w + k * I)

/-- The brief's form of the same number, `k I (1 + s0/w) / (λ + k I / w)`, for `w > 0` and
`λ w + k I ≠ 0`. -/
theorem rampRest_eq_brief {k I lam s0 w : ℝ} (hw : 0 < w) (hD : lam * w + k * I ≠ 0) :
    rampRest k I lam s0 w = k * I * (1 + s0 / w) / (lam + k * I / w) := by
  unfold rampRest
  have hD' : lam + k * I / w ≠ 0 := by
    rw [← mul_div_cancel_right₀ lam hw.ne', ← add_div]; exact div_ne_zero hD hw.ne'
  field_simp

/-- **Statement 4, the rest.** For `λ > 0`, `w > 0`, `0 ≤ s0` and `λ s0 < k I`: the ramp's
rest is `rampRest`, strictly inside the climb (`s0 < s < s0 + w`), and it is the only rest. -/
theorem ramp_rest {k I lam s0 w : ℝ} (hl : 0 < lam) (hw : 0 < w) (hs0 : 0 ≤ s0)
    (hI : lam * s0 < k * I) :
    s0 < rampRest k I lam s0 w ∧ rampRest k I lam s0 w < s0 + w ∧
      storeRate k I lam (ramp s0 w) (rampRest k I lam s0 w) = 0 ∧
      ∀ s, storeRate k I lam (ramp s0 w) s = 0 → s = rampRest k I lam s0 w := by
  have hkI : 0 < k * I := lt_of_le_of_lt (mul_nonneg hl.le hs0) hI
  have hD : 0 < lam * w + k * I := by positivity
  have hlo : s0 < rampRest k I lam s0 w := by
    unfold rampRest
    rw [lt_div_iff₀ hD]
    nlinarith [mul_lt_mul_of_pos_right hI hw]
  have hhi : rampRest k I lam s0 w < s0 + w := by
    unfold rampRest
    rw [div_lt_iff₀ hD]
    nlinarith [mul_pos (mul_pos (by linarith : 0 < s0 + w) hl) hw]
  have hrest : storeRate k I lam (ramp s0 w) (rampRest k I lam s0 w) = 0 := by
    rw [storeRate, ramp_of_mem hw hlo.le hhi.le]
    unfold rampRest
    field_simp
    ring
  refine ⟨hlo, hhi, hrest, fun s hs => ?_⟩
  exact (storeRate_strictAnti (ramp_monotone hw) hkI.le hl).injective (hs.trans hrest.symm)

/-! ## 5. Never nothing -/

/-- **Statement 5.** Under hardening (`r` monotone, values in `[0, 1]`), `k > 0`, `λ > 0`,
`0 ≤ I < I'`: if the rate taken in at a rest under `I` is positive, the rate taken in at any rest
under `I'` is strictly larger. No continuity is used. -/
theorem takenIn_strict_of_pos {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0)
    (hpos : 0 < takenIn r I s) : takenIn r I s < takenIn r I' s' := by
  refine takenIn_strictMono hr h01 hk hI hII hl hs hs' ?_
  by_contra h
  rw [not_lt] at h
  have h1 : r s = 1 := le_antisymm (h01 s).2 h
  unfold takenIn at hpos
  rw [h1, sub_self, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- **Statement 5, no fixed capacity.** Under the same hypotheses, no member takes in the same
positive amount at rest under two different rates. -/
theorem no_fixed_capacity {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0)
    (hpos : 0 < takenIn r I s) : takenIn r I s ≠ takenIn r I' s' :=
  (takenIn_strict_of_pos hr h01 hk hI hII hl hs hs' hpos).ne

/-- A zero rise is inside the family only at zero intake: the share that is `1` everywhere has its
rest at `0` under every rate and takes in nothing there. -/
theorem const_one_takes_nothing (k I lam : ℝ) :
    storeRate k I lam (fun _ => 1) 0 = 0 ∧ takenIn (fun _ => 1) I 0 = 0 := by
  unfold storeRate takenIn
  constructor <;> ring

/-- **Statement 5, the share that jumps.** Let `r = 0` below `s0` and `r = 1` above `s0`, any value
at `s0`, with `0 < s0`, `λ > 0` and `λ s0 < k I`. Then any rest is `s0` itself, and only when
`k (1 - r s0) I = λ s0`. Neither monotonicity nor continuity is assumed. -/
theorem step_rest {k I lam s0 : ℝ} {r : ℝ → ℝ} (hlo : ∀ s, s < s0 → r s = 0)
    (hhi : ∀ s, s0 < s → r s = 1) (hs0 : 0 < s0) (hl : 0 < lam) (hI : lam * s0 < k * I)
    {s : ℝ} (hs : storeRate k I lam r s = 0) : s = s0 ∧ k * (1 - r s0) * I = lam * s0 := by
  unfold storeRate at hs
  rcases lt_trichotomy s s0 with h | h | h
  · rw [hlo s h] at hs
    nlinarith [mul_lt_mul_of_pos_left h hl]
  · subst h
    exact ⟨rfl, by linarith⟩
  · rw [hhi s h] at hs
    nlinarith [mul_pos hl (hs0.trans h)]

/-- **Statement 5, no rest for the jump.** With the hypotheses of `step_rest` and the value at
`s0` equal to `0` or `1` (either way of placing the jump), there is no rest at any rate with
`k I > λ s0`. -/
theorem step_no_rest {k I lam s0 : ℝ} {r : ℝ → ℝ} (hlo : ∀ s, s < s0 → r s = 0)
    (hhi : ∀ s, s0 < s → r s = 1) (hs0 : 0 < s0) (hl : 0 < lam) (hI : lam * s0 < k * I)
    (hval : r s0 = 0 ∨ r s0 = 1) : ∀ s, storeRate k I lam r s ≠ 0 := by
  intro s hs
  obtain ⟨-, h⟩ := step_rest hlo hhi hs0 hl hI hs
  rcases hval with h0 | h1
  · rw [h0] at h; linarith
  · rw [h1] at h; nlinarith [mul_pos hl hs0]

/-- ADDED candidate encoding, adopts nothing. **The share that jumps from 0 to 1 at `s0`** (value
`1` at `s0`). -/
def jump (s0 s : ℝ) : ℝ := if s0 ≤ s then 1 else 0

theorem jump_monotone (s0 : ℝ) : Monotone (jump s0) := by
  intro a b hab
  unfold jump
  split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (h1.trans hab) h2

theorem jump_mem (s0 s : ℝ) : 0 ≤ jump s0 s ∧ jump s0 s ≤ 1 := by
  unfold jump; split_ifs <;> norm_num

/-- The jump has no rest at any rate with `k I > λ s0`, for `s0 > 0`, `λ > 0`. -/
theorem jump_no_rest {k I lam s0 : ℝ} (hs0 : 0 < s0) (hl : 0 < lam) (hI : lam * s0 < k * I) :
    ∀ s, storeRate k I lam (jump s0) s ≠ 0 :=
  step_no_rest (fun _ h => by simp [jump, not_le.2 h]) (fun _ h => by simp [jump, h.le]) hs0 hl hI
    (Or.inr (by simp [jump]))

/-- **Statement 4, as small as one likes.** For `k > 0`, `λ > 0`, `ε > 0`, `0 ≤ s0`, and two rates
`λ s0 / k < I < I'` (stated as `λ s0 < k I`, `I < I'`): there is a member of item 2's family
(continuous, non-decreasing, values in `[0, 1]`: a ramp from `s0`) that has a rest under each rate,
and for which every pair of rests gives a rise in the rate taken in that is positive and below
`ε`. -/
theorem rise_arbitrarily_small {k lam I I' s0 ε : ℝ} (hk : 0 < k) (hl : 0 < lam) (hε : 0 < ε)
    (hs0 : 0 ≤ s0) (hI : lam * s0 < k * I) (hII : I < I') :
    ∃ r : ℝ → ℝ, Continuous r ∧ Monotone r ∧ (∀ s, 0 ≤ r s ∧ r s ≤ 1) ∧
      (∃ s, storeRate k I lam r s = 0) ∧ (∃ s', storeRate k I' lam r s' = 0) ∧
      ∀ s s', storeRate k I lam r s = 0 → storeRate k I' lam r s' = 0 →
        0 < takenIn r I' s' - takenIn r I s ∧ takenIn r I' s' - takenIn r I s < ε := by
  set w := ε * k / lam / 2 with hw_def
  have hw : 0 < w := by positivity
  have hkI : 0 < k * I := lt_of_le_of_lt (mul_nonneg hl.le hs0) hI
  have hI0 : 0 ≤ I := by
    by_contra h; rw [not_le] at h; nlinarith [mul_neg_of_pos_of_neg hk h]
  have hI' : lam * s0 < k * I' := hI.trans (mul_lt_mul_of_pos_left hII hk)
  refine ⟨ramp s0 w, ramp_continuous s0 w, ramp_monotone hw, ramp_mem s0 w,
    ⟨_, (ramp_rest hl hw hs0 hI).2.2.1⟩, ⟨_, (ramp_rest hl hw hs0 hI').2.2.1⟩,
    fun s s' hs hs' => ⟨?_, ?_⟩⟩
  · have hpos : 0 < takenIn (ramp s0 w) I s := by
      rw [takenIn_eq_leak hk hs, (ramp_rest hl hw hs0 hI).2.2.2 s hs]
      have := (ramp_rest hl hw hs0 hI).1
      have : 0 < rampRest k I lam s0 w := lt_of_le_of_lt hs0 this
      positivity
    have := takenIn_strict_of_pos (ramp_monotone hw) (ramp_mem s0 w) hk hI0 hII hl hs hs' hpos
    linarith
  · have hb := takenIn_band_diff (s1 := s0 + w) hk hI0 (hI0.trans hII.le) hl (by linarith)
      (fun t ht => ramp_of_le hw ht) (fun t ht => ramp_of_ge hw ht) hI.le hI'.le hs hs'
    have he : lam * (s0 + w - s0) / k = ε / 2 := by
      rw [hw_def]; field_simp; ring
    rw [he] at hb
    have := le_abs_self (takenIn (ramp s0 w) I' s' - takenIn (ramp s0 w) I s)
    linarith

/-! ## 7. Same rate, same rest -/

/-- **Statement 7, sharpened.** Under hardening (`r` monotone; no continuity, no bounds), `k I ≥ 0`
and `λ > 0`, two rests at the same rate are equal, so their rates taken in are equal. -/
theorem same_rate_same_rest {k I lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r) (hkI : 0 ≤ k * I)
    (hl : 0 < lam) {s s' : ℝ} (hs : storeRate k I lam r s = 0)
    (hs' : storeRate k I lam r s' = 0) : s = s' ∧ takenIn r I s = takenIn r I s' := by
  have h : s = s' := (storeRate_strictAnti hr hkI hl).injective (hs.trans hs'.symm)
  exact ⟨h, by rw [h]⟩

/-- **Statement 7, in the brief's form** (from `storeRest_unique`): for a continuous member
(non-decreasing, values in `[0, 1]`), `k I ≥ 0`, `λ > 0`, two rests at the same rate are equal and
take in the same. -/
theorem same_rate_same_rest_of_unique {k I lam : ℝ} {r : ℝ → ℝ} (hc : Continuous r)
    (hr : Monotone r) (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hkI : 0 ≤ k * I) (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I lam r s' = 0) :
    s = s' ∧ takenIn r I s = takenIn r I s' := by
  have h : s = s' := (storeRest_unique hc hr h01 hkI hl).unique hs hs'
  exact ⟨h, by rw [h]⟩

/-! ## 3, counterexample: the band needs `0 ≤ s1` -/

/-- **Correction to statement 3.** Without `0 ≤ s1` the band fails: the ramp from `-2` to `-1`
(continuous, non-decreasing, values in `[0, 1]`, `0` up to `-2`, `1` from `-1` on) has a rest at
`0` under every `k`, `I`, `λ`, and `0` is not in `[-2, -1]`; the hypothesis `k I ≥ λ s0` holds
whenever `k I ≥ 0`. -/
theorem band_needs_nonneg (k I lam : ℝ) :
    Continuous (ramp (-2) 1) ∧ Monotone (ramp (-2) 1) ∧ (∀ s, 0 ≤ ramp (-2) 1 s ∧ ramp (-2) 1 s ≤ 1)
      ∧ (∀ s, s ≤ -2 → ramp (-2) 1 s = 0) ∧ (∀ s, -1 ≤ s → ramp (-2) 1 s = 1) ∧
      storeRate k I lam (ramp (-2) 1) 0 = 0 ∧ ¬ ((0 : ℝ) ≤ -1) := by
  refine ⟨ramp_continuous _ _, ramp_monotone one_pos, ramp_mem _ _,
    fun s h => ramp_of_le one_pos h, fun s h => ramp_of_ge one_pos (by linarith), ?_, by norm_num⟩
  rw [storeRate, ramp_of_ge one_pos (by norm_num)]
  ring

/-! ## 6. Against the plain law, from the same base -/

/-- ADDED candidate encoding, adopts nothing. **The plain share as a member of the family**: the
share equal to the store on `[0, 1]`, held at `0` below and `1` above (the hold is a tool so the
law is defined on all of `ℝ`; the rests lie in `[0, 1]`, where it is `plainRate`). -/
def plainShare (s : ℝ) : ℝ := min 1 (max 0 s)

theorem plainShare_eq_ramp : plainShare = ramp 0 1 := by
  funext s; simp [plainShare, ramp]

/-- **Statement 6, the plain member's rest curve.** For `k > 0`, `λ > 0`, `I ≥ 0`, every rest of
the plain member takes in `λ I / (k I + λ)`. -/
theorem plain_takenIn {k I lam : ℝ} (hk : 0 < k) (hl : 0 < lam) (hI : 0 ≤ I) {s : ℝ}
    (hs : storeRate k I lam plainShare s = 0) : takenIn plainShare I s = lam * I / (k * I + lam) := by
  have hkI : 0 ≤ k * I := mul_nonneg hk.le hI
  have hpos : 0 < k * I + lam := by linarith
  have hmem := plainRest_mem hkI hl.le hpos
  have hp : plainShare (plainRest k I lam) = plainRest k I lam := by
    unfold plainShare; rw [max_eq_right hmem.1, min_eq_right hmem.2]
  have hrest : storeRate k I lam plainShare (plainRest k I lam) = 0 := by
    have h := (plain_rest_iff (κ := k) (ρ := plainRest k I lam) hpos).2 rfl
    rw [storeRate, hp]; exact h
  have hmono : Monotone plainShare := plainShare_eq_ramp ▸ ramp_monotone one_pos
  have he : s = plainRest k I lam :=
    (storeRate_strictAnti hmono hkI hl).injective (hs.trans hrest.symm)
  rw [takenIn_eq_leak hk hs, he]
  unfold plainRest
  field_simp

/-- ADDED candidate encoding, adopts nothing. The plain law's rate taken in at rest written with
its level `m = λ / k`: `m I / (m + I)`. -/
def plainIntake (m I : ℝ) : ℝ := m * I / (m + I)

/-- ADDED candidate encoding, adopts nothing. The level `m` of the plain law fitted to taking in
`T0` at rest under the base rate `I0`: `T0 I0 / (I0 - T0)`. -/
def plainFit (I0 T0 : ℝ) : ℝ := T0 * I0 / (I0 - T0)

/-- **Statement 6, the fit.** For `0 < T0 < I0`, the plain member with any `k > 0` and
`λ = plainFit I0 T0 · k` takes in exactly `T0` at rest under `I0`, and `plainIntake (plainFit I0
T0) I` at rest under any `I ≥ 0`. -/
theorem plain_fit_reproduces {k I0 T0 I : ℝ} (hk : 0 < k) (hT0 : 0 < T0) (hT : T0 < I0)
    (hI : 0 ≤ I) {s s0 : ℝ}
    (hs0 : storeRate k I0 (plainFit I0 T0 * k) plainShare s0 = 0)
    (hs : storeRate k I (plainFit I0 T0 * k) plainShare s = 0) :
    takenIn plainShare I0 s0 = T0 ∧ takenIn plainShare I s = plainIntake (plainFit I0 T0) I := by
  have hm : 0 < plainFit I0 T0 := by unfold plainFit; exact div_pos (by nlinarith) (by linarith)
  have hl : 0 < plainFit I0 T0 * k := mul_pos hm hk
  have gen : ∀ {J t : ℝ}, 0 ≤ J → storeRate k J (plainFit I0 T0 * k) plainShare t = 0 →
      takenIn plainShare J t = plainIntake (plainFit I0 T0) J := by
    intro J t hJ ht
    rw [plain_takenIn hk hl hJ ht]
    unfold plainIntake
    have h2 : plainFit I0 T0 + J ≠ 0 := by linarith
    have h3 : k * J + plainFit I0 T0 * k ≠ 0 := by nlinarith
    field_simp
    ring
  refine ⟨?_, gen hI hs⟩
  rw [gen (by linarith) hs0]
  unfold plainIntake
  have h1 : 0 < I0 - T0 := by linarith
  have hfit : plainFit I0 T0 * (I0 - T0) = T0 * I0 := by unfold plainFit; field_simp
  rw [div_eq_iff (by linarith)]
  linear_combination hfit

/-- The plain law fitted at the base predicts a definite positive rise from `I0` to `I1 > I0`. -/
theorem plain_rise_pos {I0 I1 T0 : ℝ} (hT0 : 0 < T0) (hT : T0 < I0) (hI : I0 < I1) :
    0 < plainIntake (plainFit I0 T0) I1 - T0 := by
  unfold plainIntake plainFit
  have h1 : 0 < I0 - T0 := by linarith
  set m := T0 * I0 / (I0 - T0) with hm_def
  have hm : m * (I0 - T0) = T0 * I0 := by rw [hm_def]; field_simp
  have hmpos : 0 < m := div_pos (by nlinarith) h1
  have key : (I0 - T0) * (m * I1 - T0 * (m + I1)) = T0 ^ 2 * (I1 - I0) := by
    linear_combination (I1 - T0) * hm
  have hpos : 0 < (I0 - T0) * (m * I1 - T0 * (m + I1)) := by
    rw [key]; exact mul_pos (pow_pos hT0 2) (by linarith)
  have hq : 0 < m * I1 - T0 * (m + I1) := by nlinarith
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  linarith

/-- **Statement 6, against the plain law.** For `k > 0`, `λ > 0`, `0 < T0 < I0 < I1`, `ε > 0`:
there is a ramp member (with these `k`, `λ`) such that every rest under `I0` takes in `T0` to
within `ε`, and every pair of rests under `I0` and `I1` gives a rise that is positive and below `ε`
times the plain law's predicted rise from the same base. -/
theorem ramp_beats_plain {k lam I0 I1 T0 ε : ℝ} (hk : 0 < k) (hl : 0 < lam) (hT0 : 0 < T0)
    (hT : T0 < I0) (hI : I0 < I1) (hε : 0 < ε) :
    ∃ s0 w, 0 ≤ s0 ∧ 0 < w ∧ (∃ s, storeRate k I0 lam (ramp s0 w) s = 0) ∧
      (∃ s', storeRate k I1 lam (ramp s0 w) s' = 0) ∧
      ∀ s s', storeRate k I0 lam (ramp s0 w) s = 0 → storeRate k I1 lam (ramp s0 w) s' = 0 →
        |takenIn (ramp s0 w) I0 s - T0| < ε ∧
        0 < takenIn (ramp s0 w) I1 s' - takenIn (ramp s0 w) I0 s ∧
        takenIn (ramp s0 w) I1 s' - takenIn (ramp s0 w) I0 s <
          ε * (plainIntake (plainFit I0 T0) I1 - T0) := by
  have hP := plain_rise_pos hT0 hT hI
  set P := plainIntake (plainFit I0 T0) I1 - T0
  set δ := min ε (ε * P) with hδ_def
  have hδ : 0 < δ := lt_min hε (mul_pos hε hP)
  set w := δ * k / lam / 2 with hw_def
  have hw : 0 < w := by positivity
  set s0 := k * T0 / lam with hs0_def
  have hs0 : 0 ≤ s0 := by positivity
  have hls0 : lam * s0 = k * T0 := by rw [hs0_def]; field_simp
  have hI0 : lam * s0 < k * I0 := by rw [hls0]; exact mul_lt_mul_of_pos_left hT hk
  have hI1 : lam * s0 < k * I1 := by rw [hls0]; exact mul_lt_mul_of_pos_left (hT.trans hI) hk
  have hI0n : 0 ≤ I0 := by linarith
  have he : lam * (s0 + w - s0) / k = δ / 2 := by rw [hw_def]; field_simp; ring
  refine ⟨s0, w, hs0, hw, ⟨_, (ramp_rest hl hw hs0 hI0).2.2.1⟩,
    ⟨_, (ramp_rest hl hw hs0 hI1).2.2.1⟩, fun s s' hs hs' => ?_⟩
  have hlo := fun t (ht : t ≤ s0) => ramp_of_le hw ht
  have hhi := fun t (ht : s0 + w ≤ t) => ramp_of_ge hw ht
  obtain ⟨hb1, hb2⟩ := rest_mem_band01 hk.le hI0n hl (by linarith) hlo hhi hI0.le hs
  have hT0eq : takenIn (ramp s0 w) I0 s = lam * s / k := takenIn_eq_leak hk hs
  have hbase1 : T0 ≤ takenIn (ramp s0 w) I0 s := by
    rw [hT0eq, le_div_iff₀ hk]; nlinarith
  have hbase2 : takenIn (ramp s0 w) I0 s ≤ T0 + δ / 2 := by
    rw [hT0eq, div_le_iff₀ hk]
    have : δ / 2 * k = lam * w := by rw [hw_def]; field_simp
    nlinarith
  have hδε : δ ≤ ε := min_le_left _ _
  have hδP : δ ≤ ε * P := min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · have := takenIn_strict_of_pos (ramp_monotone hw) (ramp_mem s0 w) hk hI0n hI hl hs hs'
      (by linarith)
    linarith
  · have hb := takenIn_band_diff (s1 := s0 + w) hk hI0n (hI0n.trans hI.le) hl (by linarith)
      hlo hhi hI0.le hI1.le hs hs'
    rw [he] at hb
    have := le_abs_self (takenIn (ramp s0 w) I1 s' - takenIn (ramp s0 w) I0 s)
    linarith

end

end ObeliskV1.StoreRestRise
