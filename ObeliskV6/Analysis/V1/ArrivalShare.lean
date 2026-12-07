import ObeliskV6.Analysis.V1.StoreRestRise

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ArrivalShare.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A share sent back that depends on the arrival as well as the store
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-13 UTC),
**tracker #202**. Brief and results: `records/runs/20261113-arrival-share/`. Outside the build
root (`Obelisk.lean` does not bring it in): build it with `lake build ObeliskV1.ArrivalShare`;
axioms in `check/ArrivalShareAxioms.lean`. It builds on `Obelisk.StoreRestRise` (and through it
`Obelisk.InteriorStore`) and changes nothing in either.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**: the share that depends on
the arrival rate (B1), the capacity member, the law with several kinds of arrival (B2), the pooled
share, the two worked cases. No law is chosen. Every theorem is a research consequence with proof
status only. Nothing here says the share does depend on the arrival in any system; nothing is about
rain, soil, an encyclopedia or any real record; a "kind" is any partition of arrivals and is given
no meaning; nothing is read as or measures activation (L2 is not used); no definition is motivated
by Canonicle or any other application. The module declares no instances.

## Picture

A doorway with a queue behind it. How many get through each minute depends on how full the room
is (the store). It may also depend on how fast people arrive (B1: a doorway passes only so many a
minute) and on who they are (B2: kinds with their own shares). If the door's answer depends only on
the room and is continuous in it, the share turned away cannot jump when a crowd arrives; if it
depends on the crowd too, it can. With a fixed doorway capacity the rate let in at rest is exactly
flat above a threshold, which no share of the room alone gives. Counting kinds together can show a
room that turns away more of each kind as turning away fewer overall. And whether a room has one
resting level or several can depend on which kind arrives.
-/

namespace ObeliskV1.ArrivalShare

open ObeliskV1.InteriorStore ObeliskV1.StoreRestRise
open Set Filter Topology

noncomputable section

/-! ## B1, 1. The jump -/

/-- **Statement 1(a).** A share of the store alone, continuous at the store's value, along a store
path continuous at `t0`, is continuous at `t0`. The arrival rate does not enter. -/
theorem storeOnly_share_continuousAt {r : ℝ → ℝ} {s : ℝ → ℝ} {t0 : ℝ}
    (hr : ContinuousAt r (s t0)) (hs : ContinuousAt s t0) :
    ContinuousAt (fun t => r (s t)) t0 :=
  hr.comp hs

/-- **Statement 1(a), along a run.** If the store has a derivative at `t0` (it follows the store law
under any arrival-rate path `Ipath`, stepped or not) and `r` is continuous, the share sent back
along the run is continuous at `t0`. -/
theorem storeOnly_share_continuousAt_run {k lam t0 : ℝ} {r : ℝ → ℝ} (hr : Continuous r)
    {Ipath s : ℝ → ℝ} (hs : HasDerivAt s (storeRate k (Ipath t0) lam r (s t0)) t0) :
    ContinuousAt (fun t => r (s t)) t0 :=
  storeOnly_share_continuousAt hr.continuousAt hs.continuousAt

/-- ADDED candidate encoding, adopts nothing. **An arrival rate stepped at `t0`**: `I` before,
`I'` from `t0` on. -/
def stepRate (t0 I I' t : ℝ) : ℝ := if t < t0 then I else I'

/-- **Statement 1(b), from before.** For a share `r s I` continuous in the store at the rate `I`,
and a store path continuous at `t0`, the share sent back along the path under the stepped rate
tends to `r (s t0) I` as `t` rises to `t0`. -/
theorem stepShare_left {r : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t0 I I' : ℝ}
    (hr : Continuous fun x => r x I) (hs : ContinuousAt s t0) :
    Tendsto (fun t => r (s t) (stepRate t0 I I' t)) (𝓝[<] t0) (𝓝 (r (s t0) I)) := by
  have hg : ContinuousAt (fun t => r (s t) I) t0 := (hr.continuousAt).comp hs
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [stepRate, show t < t0 from ht]

/-- **Statement 1(b), from after.** Under the same hypotheses with `r s I'` continuous in the store,
the share tends to `r (s t0) I'` as `t` falls to `t0` (and equals it at `t0`). -/
theorem stepShare_right {r : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t0 I I' : ℝ}
    (hr : Continuous fun x => r x I') (hs : ContinuousAt s t0) :
    Tendsto (fun t => r (s t) (stepRate t0 I I' t)) (𝓝[≥] t0) (𝓝 (r (s t0) I')) := by
  have hg : ContinuousAt (fun t => r (s t) I') t0 := (hr.continuousAt).comp hs
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [stepRate, not_lt.2 (show t0 ≤ t from ht)]

/-- **Statement 1(b), the jump.** With `r` continuous in the store at both rates and the store path
continuous at `t0`, the share sent back along the path is continuous at `t0` exactly when
`r (s t0) I = r (s t0) I'`: it jumps there exactly when the two differ. -/
theorem stepShare_continuousAt_iff {r : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t0 I I' : ℝ}
    (hrI : Continuous fun x => r x I) (hrI' : Continuous fun x => r x I')
    (hs : ContinuousAt s t0) :
    ContinuousAt (fun t => r (s t) (stepRate t0 I I' t)) t0 ↔ r (s t0) I = r (s t0) I' := by
  have hL := stepShare_left (I' := I') hrI hs
  have hR := stepShare_right (I := I) hrI' hs
  have hv : r (s t0) (stepRate t0 I I' t0) = r (s t0) I' := by simp [stepRate]
  constructor
  · intro h
    have h1 : Tendsto (fun t => r (s t) (stepRate t0 I I' t)) (𝓝[<] t0)
        (𝓝 (r (s t0) (stepRate t0 I I' t0))) := h.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv] at h1
    exact tendsto_nhds_unique hL h1
  · intro heq
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [ContinuousWithinAt, hv, ← heq]
      have hg : ContinuousAt (fun t => r (s t) I) t0 := (hrI.continuousAt).comp hs
      refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (show t ≤ t0 from ht).lt_or_eq with hlt | heq'
      · simp [stepRate, hlt]
      · subst heq'; simp [stepRate, heq]
    · rw [ContinuousWithinAt, hv]
      exact hR

/-! ## B1, 2. A fixed capacity is a member, and no store-only share is one -/

/-- **Statement 2(a).** For any share of the store alone (no other hypothesis on `r`), with
`k ≠ 0`: if one level `s` is a rest at two different rates, everything is sent back there and
nothing is taken in at either rate. -/
theorem storeOnly_two_rates_rest {k I I' lam : ℝ} {r : ℝ → ℝ} (hk : k ≠ 0) (hII : I ≠ I')
    {s : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s = 0) :
    r s = 1 ∧ takenIn r I s = 0 ∧ takenIn r I' s = 0 := by
  unfold storeRate at hs hs'
  have h : k * (1 - r s) * (I - I') = 0 := by linear_combination hs - hs'
  have h1 : 1 - r s = 0 := by
    rcases mul_eq_zero.1 h with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_left hk
    · exact absurd (sub_eq_zero.1 h2) hII
  refine ⟨by linarith, ?_, ?_⟩ <;> simp [takenIn, h1]

/-- **Statement 2(a), the consequence.** For any share of the store alone, with `k > 0` and
`λ ≠ 0`: two rests at two different rates with the same rate taken in take in nothing. -/
theorem storeOnly_equal_intake_zero {k I I' lam : ℝ} {r : ℝ → ℝ} (hk : 0 < k) (hl : lam ≠ 0)
    (hII : I ≠ I') {s s' : ℝ} (hs : storeRate k I lam r s = 0)
    (hs' : storeRate k I' lam r s' = 0) (heq : takenIn r I s = takenIn r I' s') :
    takenIn r I s = 0 ∧ takenIn r I' s' = 0 := by
  rw [takenIn_eq_leak hk hs, takenIn_eq_leak hk hs'] at heq
  have hss : s = s' := by
    have := (div_left_inj' hk.ne').1 heq
    exact mul_left_cancel₀ hl this
  subst hss
  obtain ⟨-, h1, h2⟩ := storeOnly_two_rates_rest hk.ne' hII hs hs'
  exact ⟨h1, h2⟩

/-- ADDED candidate encoding, adopts nothing. **The capacity member** (B1): the patch keeps at most
`c s` per unit time, so the share sent back at store `s` and rate `I` is `0` when `I ≤ c s` and
`1 - c s / I` otherwise. Hypothesis: what is kept is the smaller of `I` and `c s`
(`capShare_takenIn`). -/
def capShare (c : ℝ → ℝ) (s I : ℝ) : ℝ := if I ≤ c s then 0 else 1 - c s / I

/-- For `I > 0` the capacity share is `max 0 (1 - c s / I)`. -/
theorem capShare_eq_max {c : ℝ → ℝ} {I : ℝ} (hI : 0 < I) (s : ℝ) :
    capShare c s I = max 0 (1 - c s / I) := by
  unfold capShare
  split_ifs with h
  · symm; apply max_eq_left
    have : 1 ≤ c s / I := by rw [le_div_iff₀ hI]; linarith
    linarith
  · push Not at h
    symm; apply max_eq_right
    have : c s / I < 1 := by rw [div_lt_iff₀ hI]; linarith
    linarith

/-- **What is kept is the smaller of `I` and `c s`**, for `I > 0`. -/
theorem capShare_takenIn {c : ℝ → ℝ} {I : ℝ} (hI : 0 < I) (s : ℝ) :
    takenIn (fun x => capShare c x I) I s = min I (c s) := by
  unfold takenIn capShare
  dsimp only
  split_ifs with h
  · rw [min_eq_left h]; ring
  · push Not at h
    rw [min_eq_right h.le]
    field_simp
    ring

/-- For `I > 0` and `c` never rising, the capacity share never falls as the store grows. -/
theorem capShare_monotone {c : ℝ → ℝ} (hc : Antitone c) {I : ℝ} (hI : 0 < I) :
    Monotone fun x => capShare c x I := by
  intro a b hab
  simp only [capShare_eq_max hI]
  apply max_le_max le_rfl
  have : c b / I ≤ c a / I := div_le_div_of_nonneg_right (hc hab) hI.le
  linarith

/-- The capacity share lies in `[0, 1]` wherever `c s ≥ 0` (for `I > 0`). Where `c s < 0` it is
above `1`; that does not arise at a rest of `capacity_rest` and is harmless there. -/
theorem capShare_mem {c : ℝ → ℝ} {I s : ℝ} (hI : 0 < I) (hcs : 0 ≤ c s) :
    0 ≤ capShare c s I ∧ capShare c s I ≤ 1 := by
  rw [capShare_eq_max hI]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have : 0 ≤ c s / I := div_nonneg hcs hI.le
  linarith

/-- **The capacity level exists, is positive and unique.** With `k > 0`, `λ > 0`, `c` continuous,
never rising and positive at the empty store, there is a level `s_c > 0` with `k c s_c = λ s_c`,
and no other level (positive or not) solves that equation. No further hypothesis on `c` is
needed. -/
theorem capLevel_existsUnique {k lam : ℝ} {c : ℝ → ℝ} (hk : 0 < k) (hl : 0 < lam)
    (hc : Continuous c) (ha : Antitone c) (h0 : 0 < c 0) :
    ∃ sc, 0 < sc ∧ k * c sc = lam * sc ∧ ∀ y, k * c y = lam * y → y = sc := by
  set g : ℝ → ℝ := fun x => k * c x - lam * x with hg
  have hanti : StrictAnti g := by
    intro a b hab
    simp only [hg]
    have := mul_le_mul_of_nonneg_left (ha hab.le) hk.le
    nlinarith
  set b := k * c 0 / lam with hb
  have hb0 : 0 ≤ b := by positivity
  have hgb : g b ≤ 0 := by
    simp only [hg]
    have e : lam * b = k * c 0 := by rw [hb]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left (ha hb0) hk.le
    linarith
  have hg0 : 0 ≤ g 0 := by simp only [hg]; nlinarith
  have hcont : ContinuousOn g (Icc 0 b) := by simp only [hg]; fun_prop
  obtain ⟨sc, -, hsc⟩ := intermediate_value_Icc' hb0 hcont ⟨hgb, hg0⟩
  have hsc' : k * c sc = lam * sc := by simp only [hg] at hsc; linarith
  have hpos : 0 < sc := by
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · have := hanti hlt; simp only [hg] at this hsc; nlinarith
    · subst heq; simp only [hg] at hsc; nlinarith
  refine ⟨sc, hpos, hsc', fun y hy => hanti.injective ?_⟩
  simp only [hg]; linarith

/-- **Statement 2(b), the capacity member's rests.** With `k > 0`, `λ > 0`, `c` continuous, never
rising and positive at the empty store, let `s_c` be the capacity level (`k c s_c = λ s_c`,
`s_c > 0`) and `C = λ s_c / k`. At every arrival rate `I ≥ 0` there is exactly one rest, and the
rate kept there is `min I C`. -/
theorem capacity_rest {k lam : ℝ} {c : ℝ → ℝ} (hk : 0 < k) (hl : 0 < lam) (ha : Antitone c)
    {sc : ℝ} (hsc : k * c sc = lam * sc) (hsc0 : 0 < sc) {I : ℝ} (hI : 0 ≤ I) :
    (∃! s, storeRate k I lam (fun x => capShare c x I) s = 0) ∧
      ∀ s, storeRate k I lam (fun x => capShare c x I) s = 0 →
        takenIn (fun x => capShare c x I) I s = min I (lam * sc / k) := by
  have hC : lam * sc / k = c sc := by rw [← hsc]; field_simp
  rcases hI.lt_or_eq with hIpos | hI0
  · have hmono := capShare_monotone ha hIpos
    have hkI : 0 ≤ k * I := by positivity
    have hsa := storeRate_strictAnti hmono hkI hl
    -- the rate in the form `k * min I (c s) - λ s`
    have hform : ∀ x, storeRate k I lam (fun y => capShare c y I) x = k * min I (c x) - lam * x :=
      fun x => by
        have := capShare_takenIn (c := c) hIpos x
        unfold takenIn at this
        unfold storeRate
        rw [← this]; ring
    -- the witness
    obtain ⟨s0, hs0, hkept⟩ : ∃ s0, storeRate k I lam (fun y => capShare c y I) s0 = 0 ∧
        min I (c s0) = min I (lam * sc / k) := by
      by_cases hIC : I ≤ c sc
      · refine ⟨k * I / lam, ?_, ?_⟩
        · have hle : k * I / lam ≤ sc := by
            rw [div_le_iff₀ hl]; nlinarith
          have hcI : I ≤ c (k * I / lam) := hIC.trans (ha hle)
          rw [hform, min_eq_left hcI]; field_simp; ring
        · have hle : k * I / lam ≤ sc := by
            rw [div_le_iff₀ hl]; nlinarith
          rw [hC, min_eq_left (hIC.trans (ha hle)), min_eq_left hIC]
      · push Not at hIC
        refine ⟨sc, ?_, by rw [hC]⟩
        rw [hform, min_eq_right hIC.le]; linarith
    refine ⟨⟨s0, hs0, fun y hy => hsa.injective (hy.trans hs0.symm)⟩, fun s hs => ?_⟩
    have : s = s0 := hsa.injective (hs.trans hs0.symm)
    rw [this, capShare_takenIn hIpos, hkept]
  · subst hI0
    have hrest : ∀ s, storeRate k 0 lam (fun x => capShare c x 0) s = 0 ↔ s = 0 := fun s => by
      unfold storeRate
      constructor
      · intro h; have : lam * s = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hl.ne'
      · intro h; subst h; ring
    refine ⟨⟨0, (hrest 0).2 rfl, fun y hy => (hrest y).1 hy⟩, fun s _ => ?_⟩
    have hCpos : 0 < lam * sc / k := by positivity
    rw [min_eq_left hCpos.le]
    simp [takenIn]

/-- **Statement 2(b), flat above `C`.** Under the hypotheses of `capacity_rest`, at any two rates
`I, I' ≥ C = λ s_c / k` the rates kept at rest are equal, and positive: a rest curve exactly flat
with something taken in. By `storeOnly_equal_intake_zero` no share of the store alone gives this. -/
theorem capacity_flat {k lam : ℝ} {c : ℝ → ℝ} (hk : 0 < k) (hl : 0 < lam) (ha : Antitone c)
    {sc : ℝ} (hsc : k * c sc = lam * sc) (hsc0 : 0 < sc) {I I' : ℝ}
    (hI : lam * sc / k ≤ I) (hI' : lam * sc / k ≤ I') {s s' : ℝ}
    (hs : storeRate k I lam (fun x => capShare c x I) s = 0)
    (hs' : storeRate k I' lam (fun x => capShare c x I') s' = 0) :
    takenIn (fun x => capShare c x I) I s = takenIn (fun x => capShare c x I') I' s' ∧
      0 < takenIn (fun x => capShare c x I) I s := by
  have hC : 0 < lam * sc / k := by positivity
  rw [(capacity_rest hk hl ha hsc hsc0 (hC.le.trans hI)).2 s hs,
    (capacity_rest hk hl ha hsc hsc0 (hC.le.trans hI')).2 s' hs', min_eq_right hI,
    min_eq_right hI']
  exact ⟨rfl, hC⟩

/-! ## B1, 3. Never two rests at one rate -/

/-- **Statement 3, at most one.** If `r s I` never falls as the store grows at the rate `I`, with
`k > 0`, `I ≥ 0`, `λ > 0`, two rests at that rate are equal (`same_rate_same_rest`). -/
theorem rate_share_rest_le_one {k I lam : ℝ} {r : ℝ → ℝ → ℝ} (hr : Monotone fun x => r x I)
    (hk : 0 < k) (hI : 0 ≤ I) (hl : 0 < lam) {s s' : ℝ}
    (hs : storeRate k I lam (fun x => r x I) s = 0)
    (hs' : storeRate k I lam (fun x => r x I) s' = 0) : s = s' :=
  (same_rate_same_rest hr (mul_nonneg hk.le hI) hl hs hs').1

/-- **Statement 3, exactly one.** If also `r · I` is continuous in the store with values in
`[0, 1]`, there is exactly one rest at the rate `I` (`storeRest_unique`). -/
theorem rate_share_rest_unique {k I lam : ℝ} {r : ℝ → ℝ → ℝ} (hc : Continuous fun x => r x I)
    (hr : Monotone fun x => r x I) (h01 : ∀ x, 0 ≤ r x I ∧ r x I ≤ 1) (hk : 0 < k) (hI : 0 ≤ I)
    (hl : 0 < lam) : ∃! s, storeRate k I lam (fun x => r x I) s = 0 :=
  storeRest_unique hc hr h01 (mul_nonneg hk.le hI) hl

/-! ## B2, 4. The mix is the law -/

variable {ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. **The store law with kinds** (B2): kinds `i` arrive
at rates `I i`, each sent back with its own share `r i s` of the one store; one uptake constant `k`:
`k Σᵢ (1 - rᵢ s) Iᵢ - λ s`. -/
def kindRate (k lam : ℝ) (I : ι → ℝ) (r : ι → ℝ → ℝ) (s : ℝ) : ℝ :=
  k * ∑ i, (1 - r i s) * I i - lam * s

/-- ADDED candidate encoding, adopts nothing. **The pooled share**: `Σᵢ Iᵢ rᵢ s / Σᵢ Iᵢ`. -/
def pooled (I : ι → ℝ) (r : ι → ℝ → ℝ) (s : ℝ) : ℝ := (∑ i, I i * r i s) / ∑ i, I i

/-- **Statement 4, the mix is the law.** With total rate `T = Σ Iᵢ > 0`, the law with kinds is
C-045 item 2's law at the rate `T` with the pooled share. -/
theorem kindRate_eq_storeRate {k lam : ℝ} {I : ι → ℝ} {r : ι → ℝ → ℝ} (hT : 0 < ∑ i, I i)
    (s : ℝ) : kindRate k lam I r s = storeRate k (∑ i, I i) lam (pooled I r) s := by
  unfold kindRate storeRate pooled
  have h : ∑ i, (1 - r i s) * I i = ∑ i, I i - ∑ i, I i * r i s := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  field_simp

/-- **Statement 4, the pooled share is the share of all arrivals sent back**: pooled share times
total rate is the total rate sent back. -/
theorem pooled_mul_total {I : ι → ℝ} {r : ι → ℝ → ℝ} (hT : 0 < ∑ i, I i) (s : ℝ) :
    pooled I r s * ∑ i, I i = ∑ i, I i * r i s := by
  unfold pooled; field_simp

/-- The pooled share never falls when every kind's share never falls (rates `≥ 0`). -/
theorem pooled_monotone {I : ι → ℝ} {r : ι → ℝ → ℝ} (hI : ∀ i, 0 ≤ I i) (hT : 0 < ∑ i, I i)
    (hr : ∀ i, Monotone (r i)) : Monotone (pooled I r) := by
  intro a b hab
  unfold pooled
  apply div_le_div_of_nonneg_right _ hT.le
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i hab) (hI i)

/-- The pooled share is continuous when every kind's share is. -/
theorem pooled_continuous {I : ι → ℝ} {r : ι → ℝ → ℝ} (hr : ∀ i, Continuous (r i)) :
    Continuous (pooled I r) := by
  unfold pooled
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)).div_const _

/-- The pooled share lies in `[0, 1]` when every kind's share does (rates `≥ 0`, total `> 0`). -/
theorem pooled_mem {I : ι → ℝ} {r : ι → ℝ → ℝ} (hI : ∀ i, 0 ≤ I i) (hT : 0 < ∑ i, I i)
    (h01 : ∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) (s : ℝ) : 0 ≤ pooled I r s ∧ pooled I r s ≤ 1 := by
  unfold pooled
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hI i) (h01 i s).1) hT.le
  · rw [div_le_one hT]
    exact Finset.sum_le_sum fun i _ => by nlinarith [(h01 i s).2, hI i]

/-- **Statement 4, at most one rest.** Every kind's share never falls, rates `≥ 0`, total `> 0`,
`k ≥ 0`, `λ > 0`: two rests of the law with kinds are equal. -/
theorem kindRate_rest_le_one {k lam : ℝ} {I : ι → ℝ} {r : ι → ℝ → ℝ} (hk : 0 ≤ k)
    (hl : 0 < lam) (hI : ∀ i, 0 ≤ I i) (hT : 0 < ∑ i, I i) (hr : ∀ i, Monotone (r i)) {s s' : ℝ}
    (hs : kindRate k lam I r s = 0) (hs' : kindRate k lam I r s' = 0) : s = s' := by
  rw [kindRate_eq_storeRate hT] at hs hs'
  exact (same_rate_same_rest (pooled_monotone hI hT hr) (mul_nonneg hk hT.le) hl hs hs').1

/-- **Statement 4, exactly one rest** when also every kind's share is continuous with values in
`[0, 1]`. -/
theorem kindRate_rest_unique {k lam : ℝ} {I : ι → ℝ} {r : ι → ℝ → ℝ} (hk : 0 ≤ k)
    (hl : 0 < lam) (hI : ∀ i, 0 ≤ I i) (hT : 0 < ∑ i, I i) (hr : ∀ i, Monotone (r i))
    (hc : ∀ i, Continuous (r i)) (h01 : ∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) :
    ∃! s, kindRate k lam I r s = 0 := by
  simp only [kindRate_eq_storeRate hT]
  exact storeRest_unique (pooled_continuous hc) (pooled_monotone hI hT hr) (pooled_mem hI hT h01)
    (mul_nonneg hk hT.le) hl

/-- ADDED candidate encoding, adopts nothing. **Kinds with their own uptake constants** `kᵢ`:
`Σᵢ kᵢ (1 - rᵢ s) Iᵢ - λ s`. -/
def kindRateUptake (lam : ℝ) (k I : ι → ℝ) (r : ι → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i, k i * (1 - r i s) * I i - lam * s

/-- ADDED candidate encoding, adopts nothing. **The pooled share weighted by uptake times rate**:
`Σᵢ kᵢ Iᵢ rᵢ s / Σᵢ kᵢ Iᵢ`. -/
def pooledUptake (k I : ι → ℝ) (r : ι → ℝ → ℝ) (s : ℝ) : ℝ :=
  (∑ i, k i * I i * r i s) / ∑ i, k i * I i

/-- **Statement 4, general weights.** With `K = Σ kᵢ Iᵢ > 0`, the law with kinds of their own
uptake is C-045 item 2's law with uptake `1`, rate `K` and the share weighted by `kᵢ Iᵢ`. -/
theorem kindRateUptake_eq_storeRate {lam : ℝ} {k I : ι → ℝ} {r : ι → ℝ → ℝ}
    (hK : 0 < ∑ i, k i * I i) (s : ℝ) :
    kindRateUptake lam k I r s = storeRate 1 (∑ i, k i * I i) lam (pooledUptake k I r) s := by
  unfold kindRateUptake storeRate pooledUptake
  have h : ∑ i, k i * (1 - r i s) * I i = ∑ i, k i * I i - ∑ i, k i * I i * r i s := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  field_simp

/-! ## B2, 5. Pooled counts can read hardening as softening -/

/-- ADDED candidate encoding, adopts nothing. Kind A of the worked case: sent back `1/20 + s/100`. -/
def shareA (s : ℝ) : ℝ := 1 / 20 + s / 100

/-- ADDED candidate encoding, adopts nothing. Kind B of the worked case: sent back `1/2 + s/100`. -/
def shareB (s : ℝ) : ℝ := 1 / 2 + s / 100

/-- The two kinds' shares of the worked case. -/
def twoShares : Fin 2 → ℝ → ℝ := ![shareA, shareB]

/-- The first mix: rates `(20, 80)`. -/
def mix1 : Fin 2 → ℝ := ![20, 80]

/-- The second mix: rates `(5880/47, 1960/141)`. -/
def mix2 : Fin 2 → ℝ := ![5880 / 47, 1960 / 141]

/-- **Statement 5.** One patch (`k = 1`, `λ = 49/10`, the two kinds `shareA`, `shareB`, each
strictly rising with the store), two mixes: the store `10` is the only rest under `mix1` and the
store `20` the only rest under `mix2`; each kind is sent back strictly more at the fuller rest; the
pooled share is strictly lower there (`51/100` against `59/200`). -/
theorem pooled_reverses :
    StrictMono shareA ∧ StrictMono shareB ∧
      kindRate 1 (49 / 10) mix1 twoShares 10 = 0 ∧
      (∀ s, kindRate 1 (49 / 10) mix1 twoShares s = 0 → s = 10) ∧
      kindRate 1 (49 / 10) mix2 twoShares 20 = 0 ∧
      (∀ s, kindRate 1 (49 / 10) mix2 twoShares s = 0 → s = 20) ∧
      shareA 10 < shareA 20 ∧ shareB 10 < shareB 20 ∧
      pooled mix1 twoShares 10 = 51 / 100 ∧ pooled mix2 twoShares 20 = 59 / 200 ∧
      pooled mix2 twoShares 20 < pooled mix1 twoShares 10 := by
  have hA : StrictMono shareA := fun a b h => by unfold shareA; linarith
  have hB : StrictMono shareB := fun a b h => by unfold shareB; linarith
  have hmono : ∀ i, Monotone (twoShares i) := by
    intro i; fin_cases i
    · exact hA.monotone
    · exact hB.monotone
  have h1 : ∀ i, 0 ≤ mix1 i := by intro i; fin_cases i <;> norm_num [mix1]
  have h2 : ∀ i, 0 ≤ mix2 i := by intro i; fin_cases i <;> norm_num [mix2]
  have hT1 : 0 < ∑ i, mix1 i := by simp [Fin.sum_univ_two, mix1]; norm_num
  have hT2 : 0 < ∑ i, mix2 i := by simp [Fin.sum_univ_two, mix2]; norm_num
  have r1 : kindRate 1 (49 / 10) mix1 twoShares 10 = 0 := by
    simp [kindRate, Fin.sum_univ_two, mix1, twoShares, shareA, shareB]; norm_num
  have r2 : kindRate 1 (49 / 10) mix2 twoShares 20 = 0 := by
    simp [kindRate, Fin.sum_univ_two, mix2, twoShares, shareA, shareB]; norm_num
  refine ⟨hA, hB, r1, fun s hs => kindRate_rest_le_one zero_le_one (by norm_num) h1 hT1 hmono hs r1,
    r2, fun s hs => kindRate_rest_le_one zero_le_one (by norm_num) h2 hT2 hmono hs r2,
    hA (by norm_num), hB (by norm_num), ?_, ?_, ?_⟩
  · simp [pooled, Fin.sum_univ_two, mix1, twoShares, shareA, shareB]; norm_num
  · simp [pooled, Fin.sum_univ_two, mix2, twoShares, shareA, shareB]; norm_num
  · simp [pooled, Fin.sum_univ_two, mix1, mix2, twoShares, shareA, shareB]; norm_num

/-! ## B2, 6. Whether a place can remember can depend on what arrives -/

/-- ADDED candidate encoding, adopts nothing. A kind sent back more as the store grows: the store's
level cut off at none and all (`plainShare`). -/
def hardKind (s : ℝ) : ℝ := plainShare s

/-- ADDED candidate encoding, adopts nothing. A kind sent back less as the store grows:
one minus the square of the cut-off level. -/
def softKind (s : ℝ) : ℝ := 1 - plainShare s ^ 2

theorem plainShare_continuous : Continuous plainShare := by
  unfold plainShare; fun_prop

theorem plainShare_monotone : Monotone plainShare := by
  intro a b h; unfold plainShare
  exact min_le_min le_rfl (max_le_max le_rfl h)

theorem plainShare_mem (s : ℝ) : 0 ≤ plainShare s ∧ plainShare s ≤ 1 := by
  unfold plainShare
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem hardKind_continuous : Continuous hardKind := plainShare_continuous

theorem hardKind_monotone : Monotone hardKind := plainShare_monotone

theorem hardKind_mem (s : ℝ) : 0 ≤ hardKind s ∧ hardKind s ≤ 1 := plainShare_mem s

theorem softKind_continuous : Continuous softKind := by
  unfold softKind; have := plainShare_continuous; fun_prop

theorem softKind_antitone : Antitone softKind := by
  intro a b h; unfold softKind
  have h1 := plainShare_monotone h
  have h2 := (plainShare_mem a).1
  nlinarith

theorem softKind_mem (s : ℝ) : 0 ≤ softKind s ∧ softKind s ≤ 1 := by
  unfold softKind
  obtain ⟨h0, h1⟩ := plainShare_mem s
  constructor <;> nlinarith

/-- The two kinds of statement 6. -/
def hardSoft : Fin 2 → ℝ → ℝ := ![hardKind, softKind]

/-- All arrivals of the hard kind, at total rate `2`. -/
def allHard : Fin 2 → ℝ := ![2, 0]

/-- All arrivals of the soft kind, at total rate `2`. -/
def allSoft : Fin 2 → ℝ := ![0, 2]

/-- **Statement 6.** One patch (`k = λ = 1`, the kinds `hardKind`, `softKind`, both continuous with
values in `[0, 1]`, the first never falling, the second never rising) and one total rate `2`:
with every arrival of the hard kind the only rest is `2/3`; with every arrival of the soft kind the
rests are exactly `0`, `1/2` and `2`. -/
theorem memory_depends_on_kind :
    (∀ s, kindRate 1 1 allHard hardSoft s = 0 ↔ s = 2 / 3) ∧
      (∀ s, kindRate 1 1 allSoft hardSoft s = 0 ↔ s = 0 ∨ s = 1 / 2 ∨ s = 2) := by
  have eH : ∀ s, kindRate 1 1 allHard hardSoft s = storeRate 1 2 1 hardKind s := fun s => by
    simp [kindRate, storeRate, Fin.sum_univ_two, allHard, hardSoft]
  have eS : ∀ s, kindRate 1 1 allSoft hardSoft s = 2 * plainShare s ^ 2 - s := fun s => by
    simp [kindRate, Fin.sum_univ_two, allSoft, hardSoft, softKind]; ring
  constructor
  · intro s
    rw [eH]
    have hrest : storeRate 1 2 1 hardKind (2 / 3) = 0 := by
      have : hardKind (2 / 3) = 2 / 3 := by
        simp only [hardKind, plainShare]; norm_num
      simp only [storeRate, this]; norm_num
    constructor
    · intro hs
      exact (same_rate_same_rest hardKind_monotone (by norm_num) one_pos hs hrest).1
    · intro h; rw [h]; exact hrest
  · intro s
    rw [eS]
    unfold plainShare
    constructor
    · intro hs
      rcases le_or_gt s 0 with h0 | h0
      · rw [max_eq_left h0, min_eq_right zero_le_one] at hs
        left; linarith
      · rcases le_or_gt s 1 with h1 | h1
        · rw [max_eq_right h0.le, min_eq_right h1] at hs
          have : s * (2 * s - 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · left; exact h
          · right; left; linarith
        · rw [max_eq_right h0.le, min_eq_left h1.le] at hs
          right; right; linarith
    · rintro (rfl | rfl | rfl) <;> norm_num

/-- A mix at total rate `2`: one tenth hard, nine tenths soft. -/
def mixNineTenths : Fin 2 → ℝ := ![1 / 5, 9 / 5]

/-- **Statement 6, a mixed case.** Same patch and total rate, with one tenth of arrivals of the hard
kind and nine tenths of the soft kind: the rests are exactly `1/3` and `9/5`. (At `1/3` the rate
touches zero without crossing it: `(3 s - 1)^2 / 5` on `[0, 1]`.) The count of rests at total rate
`2` as the mix moves from hard to soft is in `numerics/after_proof.log`. -/
theorem memory_mixed_ninetenths (s : ℝ) :
    kindRate 1 1 mixNineTenths hardSoft s = 0 ↔ s = 1 / 3 ∨ s = 9 / 5 := by
  have e : kindRate 1 1 mixNineTenths hardSoft s =
      (1 - plainShare s) * (1 / 5) + plainShare s ^ 2 * (9 / 5) - s := by
    simp [kindRate, Fin.sum_univ_two, mixNineTenths, hardSoft, hardKind, softKind]
  rw [e]
  unfold plainShare
  constructor
  · intro hs
    rcases le_or_gt s 0 with h0 | h0
    · rw [max_eq_left h0, min_eq_right zero_le_one] at hs
      linarith
    · rcases le_or_gt s 1 with h1 | h1
      · rw [max_eq_right h0.le, min_eq_right h1] at hs
        have : (3 * s - 1) ^ 2 = 0 := by nlinarith
        left; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this; linarith
      · rw [max_eq_right h0.le, min_eq_left h1.le] at hs
        right; linarith
  · rintro (rfl | rfl) <;> norm_num

end

end ObeliskV1.ArrivalShare
