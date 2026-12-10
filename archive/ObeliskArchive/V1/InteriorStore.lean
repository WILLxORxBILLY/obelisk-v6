import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/InteriorStore.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The interior's store: plain saturation, hardening, preheating under a latch, gradient flows
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code session e13cf057, alpha-trion, 2026-11-11), **tracker #160**.
Results: `records/runs/20261111-formal-edition/InteriorStore-RESULTS.md`. In the build root since
2026-11-13 (`Obelisk.lean` imports it as a module the trunk uses, tracker #211; outside it before):
`lake build` builds it, as does `lake build ObeliskV1.InteriorStore`; axioms in
`check/InteriorStoreAxioms.lean`.

Source of the statements: `records/runs/20261111-surface-rule-change/input/handover/swarm/
assemble/THEORY-CANDIDATE.md`, Part 2, sections 2.3 G and H: results **H3** (first part only),
**H8**, **B8**, **B12**; definitions D5 (interior store) and L6 (barrier), §2.1 and §2.2.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. None of the laws below is
approved by Will; all are agent constructions from the swarm handover (p01, p07, p10, p13, p14 in
its labels), closure family K-build (H3, H8) and K-rel (B8), and the reading of B12 is pure
mathematics. Nothing here is theory text. Every theorem is a research consequence with proof status
only. No definition is motivated by Canonicle or any other application. Activation (L2) is not
used or mentioned. Nothing here uses `Interior.pair`, `fromA` or any angle test from A (W-091).

`InteriorDynamics` and `TwoPartState` (session 62d1a55c scratch work) were read first: they are
discrete-step coupled systems and hold nothing on continuous-time store laws, so nothing is
imported from them; this module imports Mathlib only.

Solutions are encoded as functions `ℝ → ℝ` (or `ℝ → E`) with a derivative at every time `t ≥ 0`
(or every `t`, for B12). Existence of solutions is not proved; every statement is about whatever
solution is given.
-/

namespace ObeliskV1.InteriorStore

open Real Set Filter Topology

noncomputable section

/-! ## 0. Tools (mathematics only; hypothesis: none) -/

/-- A function with a derivative on `[a, ∞)` that is never positive there is antitone there. -/
theorem antitoneOn_Ici_of_hasDerivAt {a : ℝ} {W W' : ℝ → ℝ}
    (h : ∀ t, a ≤ t → HasDerivAt W (W' t) t) (hn : ∀ t, a ≤ t → W' t ≤ 0) :
    AntitoneOn W (Ici a) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Ici a)
    (fun y hy => (h y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ici] at hy; exact (h y (le_of_lt hy)).hasDerivWithinAt
  · rw [interior_Ici] at hy; exact hn y (le_of_lt hy)

/-- A function with derivative zero on `[0, ∞)` is constant there. -/
theorem const_of_hasDerivAt_zero_Ici {W : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivAt W 0 t) :
    ∀ t, 0 ≤ t → W t = W 0 := fun t ht =>
  constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun y hy => (h y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (h y hy.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- **Closed form of `x' = -c x`** on `[0, ∞)`: `x t = x 0 · e^{-c t}`. -/
theorem linear_closed_form {x : ℝ → ℝ} {c : ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (-c * x t) t) :
    ∀ t, 0 ≤ t → x t = x 0 * exp (-c * t) := by
  have hW : ∀ t, 0 ≤ t → HasDerivAt (fun t => x t * exp (c * t)) 0 t := by
    intro t ht
    have h1 := (hx t ht).mul (((hasDerivAt_id' t).const_mul c).exp)
    convert h1 using 1
    ring
  intro t ht
  have h := const_of_hasDerivAt_zero_Ici hW t ht
  simp only [mul_zero, exp_zero, mul_one] at h
  have he : exp (c * t) * exp (-c * t) = 1 := by rw [← exp_add]; simp
  calc x t = x t * exp (c * t) * exp (-c * t) := by rw [mul_assoc, he, mul_one]
    _ = x 0 * exp (-c * t) := by rw [h]

/-- **Squared decay (Grönwall form).** If `x x' ≤ -c x²` on `[0, ∞)`, then
`x t² ≤ x 0² · e^{-2 c t}` there. -/
theorem sq_decay {x x' : ℝ → ℝ} {c : ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t)
    (h : ∀ t, 0 ≤ t → x t * x' t ≤ -c * x t ^ 2) :
    ∀ t, 0 ≤ t → x t ^ 2 ≤ x 0 ^ 2 * exp (-2 * c * t) := by
  have hW : ∀ t, 0 ≤ t → HasDerivAt (fun t => x t * x t * exp (2 * c * t))
      (2 * exp (2 * c * t) * (x t * x' t + c * x t ^ 2)) t := by
    intro t ht
    have h1 := ((hx t ht).mul (hx t ht)).mul (((hasDerivAt_id' t).const_mul (2 * c)).exp)
    convert h1 using 1
    simp only [Pi.mul_apply]
    ring
  have hanti := antitoneOn_Ici_of_hasDerivAt hW fun t ht => by
    have := h t ht
    have : x t * x' t + c * x t ^ 2 ≤ 0 := by linarith
    have hp : 0 ≤ 2 * exp (2 * c * t) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hp this
  intro t ht
  have h0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, exp_zero, mul_one] at h0
  have he : exp (2 * c * t) * exp (-2 * c * t) = 1 := by rw [← exp_add]; simp
  have hpos : 0 ≤ exp (-2 * c * t) := (exp_pos _).le
  calc x t ^ 2 = x t * x t * exp (2 * c * t) * exp (-2 * c * t) := by
        rw [mul_assoc (x t * x t), he, mul_one, sq]
    _ ≤ x 0 * x 0 * exp (-2 * c * t) := mul_le_mul_of_nonneg_right h0 hpos
    _ = x 0 ^ 2 * exp (-2 * c * t) := by rw [sq]

/-- From the squared bound: `|x t| ≤ |x 0| · e^{-c t}`. -/
theorem abs_le_of_sq_decay {a b c t : ℝ} (h : a ^ 2 ≤ b ^ 2 * exp (-2 * c * t)) :
    |a| ≤ |b| * exp (-c * t) := by
  have he : exp (-2 * c * t) = exp (-c * t) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  rw [he, ← mul_pow] at h
  have := sq_le_sq.1 h
  rwa [abs_mul, abs_of_pos (exp_pos _)] at this

/-- `|b| e^{-c t} → 0` for `c > 0`. -/
theorem tendsto_exp_decay {b c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => |b| * exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => exp (-(c * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h2 := h1.const_mul |b|
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  ring_nf

/-- A run with `|x t - p| ≤ |x 0 - p| e^{-c t}` on `[0, ∞)`, `c > 0`, tends to `p`. -/
theorem tendsto_of_exp_bound {x : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (h : ∀ t, 0 ≤ t → |x t - p| ≤ |x 0 - p| * exp (-c * t)) : Tendsto x atTop (𝓝 p) := by
  have : Tendsto (fun t => x t - p) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_decay (b := x 0 - p) hc)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]; exact h t ht
  simpa using this.add_const p

/-! ## 1. H3, first part: plain saturation with loss

Plain words. A patch's hardness `ρ` (the share it sends back) grows under steady light `I` at the
rate `κ (1 - ρ) I` (only the part not yet hard can harden) and is lost at the rate `λ ρ`. Before:
any two patches under the same light, one soft (`ρ = 0`) and one hard (`ρ = 1`). After: both end at
the same hardness `κI / (κI + λ)`, and the gap between each and that value shrinks by the factor
`e^{-(κI+λ)t}`, exactly. The surviving picture is one resting hardness per light level, reached
from every start: no memory of where a patch began. -/

/-- ADDED candidate encoding, adopts nothing. **Plain saturation with loss** (p07, K-build): the
rate of change of the hardness `ρ` of one patch, `κ (1 - ρ) I - λ ρ`. Hypothesis: hardening is
proportional to the light and to the part not yet hard, and hardness decays at a constant rate.
Test: under steady light every patch relaxes to the same hardness along one exponential with rate
`κI + λ`; two resting states, or a rest that depends on the start, refute it. -/
def plainRate (κ I lam ρ : ℝ) : ℝ := κ * (1 - ρ) * I - lam * ρ

/-- ADDED candidate encoding, adopts nothing. Its resting hardness `κI / (κI + λ)`. Hypothesis: as
for `plainRate`. -/
def plainRest (κ I lam : ℝ) : ℝ := κ * I / (κ * I + lam)

theorem plainRate_eq (κ I lam ρ : ℝ) (hpos : 0 < κ * I + lam) :
    plainRate κ I lam ρ = -(κ * I + lam) * (ρ - plainRest κ I lam) := by
  unfold plainRate plainRest
  field_simp
  ring

/-- **One rest state.** When `κI + λ > 0`, the rate vanishes exactly at `κI / (κI + λ)`. -/
theorem plain_rest_iff {κ I lam ρ : ℝ} (hpos : 0 < κ * I + lam) :
    plainRate κ I lam ρ = 0 ↔ ρ = plainRest κ I lam := by
  rw [plainRate_eq κ I lam ρ hpos, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (neg_eq_zero.1 h) hpos.ne'
    · exact h
  · exact Or.inr

/-- The rest state lies in `[0, 1]` when `κI ≥ 0` and `λ ≥ 0` (with `κI + λ > 0`). -/
theorem plainRest_mem {κ I lam : ℝ} (hκI : 0 ≤ κ * I) (hl : 0 ≤ lam) (hpos : 0 < κ * I + lam) :
    0 ≤ plainRest κ I lam ∧ plainRest κ I lam ≤ 1 := by
  unfold plainRest
  exact ⟨div_nonneg hκI hpos.le, (div_le_one hpos).2 (by linarith)⟩

/-- **Exact relaxation.** Every run of plain saturation with loss satisfies
`ρ t = ρ* + (ρ 0 - ρ*) e^{-(κI+λ) t}` for `t ≥ 0`. -/
theorem plain_closed_form {κ I lam : ℝ} (hpos : 0 < κ * I + lam) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (plainRate κ I lam (ρ t)) t) :
    ∀ t, 0 ≤ t → ρ t = plainRest κ I lam +
      (ρ 0 - plainRest κ I lam) * exp (-(κ * I + lam) * t) := by
  have hx : ∀ t, 0 ≤ t → HasDerivAt (fun t => ρ t - plainRest κ I lam)
      (-(κ * I + lam) * (ρ t - plainRest κ I lam)) t := fun t ht => by
    rw [← plainRate_eq κ I lam _ hpos]; exact (hρ t ht).sub_const _
  intro t ht
  have := linear_closed_form hx t ht
  linarith

/-- **H3, first part: one globally stable rest.** When `κI + λ > 0`, every run tends to
`κI / (κI + λ)`, whatever its start. -/
theorem plain_globally_stable {κ I lam : ℝ} (hpos : 0 < κ * I + lam) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (plainRate κ I lam (ρ t)) t) :
    Tendsto ρ atTop (𝓝 (plainRest κ I lam)) := by
  refine tendsto_of_exp_bound hpos fun t ht => ?_
  rw [plain_closed_form hpos hρ t ht, add_sub_cancel_left, abs_mul,
    abs_of_pos (exp_pos _)]

/-! ## 2. H8: more-lit patches end harder; one rest under hardening

Plain words. The store `s` beneath a patch grows from what the patch takes in, `k (1 - r(s)) I`,
where `r(s)` is the share sent back, and is lost at the rate `λ s`. If `r` never falls as the store
grows (hardening), then before: two patches under the same light, any two starts; after: both end
at the same store, and their difference shrinks at least like `e^{-λ t}`. Under brighter light the
resting store is at least as large, and strictly larger when the patch still takes something in.
A patch can have two separated resting stores only if somewhere `r` falls with the store steeply
enough: `k I (-r') > λ` (softening). The surviving shape: one resting hardness per light level,
rising with the light. -/

/-- ADDED candidate encoding, adopts nothing. **The store law of one patch** (D5 with L1, p13
R2-c): `k (1 - r s) I - λ s`, `r` the share sent back as a function of the store. Hypothesis: what
is taken in, `(1 - r) I` scaled by `k`, builds the store, which is lost at the constant rate `λ`.
Test: under steady light, runs from different stores converge to one value (`store_contract`);
under brighter steady light the resting store is larger (`storeRest_mono_light`). -/
def storeRate (k I lam : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ := k * (1 - r s) * I - lam * s

/-- Under hardening (`r` non-decreasing), `kI ≥ 0` and `λ > 0`, the rate is strictly decreasing in
the store. -/
theorem storeRate_strictAnti {k I lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r) (hkI : 0 ≤ k * I)
    (hl : 0 < lam) : StrictAnti (storeRate k I lam r) := by
  intro a b hab
  unfold storeRate
  have h1 : r a ≤ r b := hr hab.le
  have h2 : k * I * r a ≤ k * I * r b := mul_le_mul_of_nonneg_left h1 hkI
  nlinarith

/-- **A rest state exists** in `[0, kI/λ]` when `r` is continuous with values in `[0, 1]`
(continuity is the hypothesis p13's check added). -/
theorem storeRest_exists {k I lam : ℝ} {r : ℝ → ℝ} (hc : Continuous r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hkI : 0 ≤ k * I) (hl : 0 < lam) :
    ∃ s, 0 ≤ s ∧ s ≤ k * I / lam ∧ storeRate k I lam r s = 0 := by
  have hb : 0 ≤ k * I / lam := div_nonneg hkI hl.le
  have hcont : ContinuousOn (storeRate k I lam r) (Icc 0 (k * I / lam)) := by
    unfold storeRate; fun_prop
  have hf0 : 0 ≤ storeRate k I lam r 0 := by
    unfold storeRate
    have := (h01 0).2
    have : 0 ≤ k * I * (1 - r 0) := mul_nonneg hkI (by linarith)
    nlinarith
  have hfb : storeRate k I lam r (k * I / lam) ≤ 0 := by
    unfold storeRate
    have h := (h01 (k * I / lam)).1
    have e : lam * (k * I / lam) = k * I := by field_simp
    rw [e]
    nlinarith [mul_nonneg hkI h]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hb hcont ⟨hfb, hf0⟩
  exact ⟨s, hs.1, hs.2, hs0⟩

/-- **H8, general form: exactly one rest state** under hardening, for `r` continuous,
non-decreasing, with values in `[0, 1]`, `kI ≥ 0`, `λ > 0`. -/
theorem storeRest_unique {k I lam : ℝ} {r : ℝ → ℝ} (hc : Continuous r) (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hkI : 0 ≤ k * I) (hl : 0 < lam) :
    ∃! s, storeRate k I lam r s = 0 := by
  obtain ⟨s, -, -, hs⟩ := storeRest_exists hc h01 hkI hl
  exact ⟨s, hs, fun s' hs' => (storeRate_strictAnti hr hkI hl).injective (hs'.trans hs.symm)⟩

/-- The rest state is non-negative (whatever store it is). -/
theorem storeRest_nonneg {k I lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hkI : 0 ≤ k * I) (hl : 0 < lam) {s : ℝ}
    (hs : storeRate k I lam r s = 0) : 0 ≤ s := by
  by_contra hneg
  push Not at hneg
  have hf0 : 0 ≤ storeRate k I lam r 0 := by
    unfold storeRate
    nlinarith [mul_nonneg hkI (sub_nonneg.2 (h01 0).2)]
  have := storeRate_strictAnti hr hkI hl hneg
  linarith

/-- **Contraction.** Under hardening with `kI ≥ 0`, any two runs of the store law approach each
other: `(s₁ t - s₂ t)² ≤ (s₁ 0 - s₂ 0)² e^{-2λ t}`. No continuity of `r` is needed here. -/
theorem store_contract {k I lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r) (hkI : 0 ≤ k * I)
    {s₁ s₂ : ℝ → ℝ} (h₁ : ∀ t, 0 ≤ t → HasDerivAt s₁ (storeRate k I lam r (s₁ t)) t)
    (h₂ : ∀ t, 0 ≤ t → HasDerivAt s₂ (storeRate k I lam r (s₂ t)) t) :
    ∀ t, 0 ≤ t → (s₁ t - s₂ t) ^ 2 ≤ (s₁ 0 - s₂ 0) ^ 2 * exp (-2 * lam * t) := by
  refine sq_decay (x := fun t => s₁ t - s₂ t)
    (x' := fun t => storeRate k I lam r (s₁ t) - storeRate k I lam r (s₂ t))
    (fun t ht => (h₁ t ht).sub (h₂ t ht)) fun t _ => ?_
  simp only [storeRate]
  have key : (s₁ t - s₂ t) * (r (s₂ t) - r (s₁ t)) ≤ 0 := by
    rcases le_total (s₁ t) (s₂ t) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr h])
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hr h])
  have := mul_nonpos_of_nonneg_of_nonpos hkI key
  nlinarith

/-- **H8, general form: the rest is globally attracting.** Under hardening with `kI ≥ 0`,
`λ > 0`, every run tends to any rest state `s*`, with `|s t - s*| ≤ |s 0 - s*| e^{-λ t}`. -/
theorem store_globally_attracting {k I lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r) (hkI : 0 ≤ k * I)
    (hl : 0 < lam) {sstar : ℝ} (hstar : storeRate k I lam r sstar = 0) {s : ℝ → ℝ}
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (storeRate k I lam r (s t)) t) :
    (∀ t, 0 ≤ t → |s t - sstar| ≤ |s 0 - sstar| * exp (-lam * t)) ∧
      Tendsto s atTop (𝓝 sstar) := by
  have hc : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ => sstar) (storeRate k I lam r sstar) t :=
    fun t _ => by rw [hstar]; exact hasDerivAt_const t sstar
  have hb : ∀ t, 0 ≤ t → |s t - sstar| ≤ |s 0 - sstar| * exp (-lam * t) := fun t ht =>
    abs_le_of_sq_decay (store_contract hr hkI hs hc t ht)
  exact ⟨hb, tendsto_of_exp_bound hl hb⟩

/-- **More light, larger resting store.** Under hardening, with `k ≥ 0`, `0 ≤ I ≤ I'` and
`λ > 0`, the rest under `I'` is at least the rest under `I`. -/
theorem storeRest_mono_light {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 ≤ k) (hI : 0 ≤ I) (hII : I ≤ I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0) : s ≤ s' := by
  by_contra hlt
  push Not at hlt
  have hkI' : 0 ≤ k * I' := mul_nonneg hk (hI.trans hII)
  have h1 := storeRate_strictAnti hr hkI' hl hlt
  rw [hs'] at h1
  have h2 : storeRate k I' lam r s = storeRate k I lam r s + k * (1 - r s) * (I' - I) := by
    unfold storeRate; ring
  have h3 : 0 ≤ k * (1 - r s) * (I' - I) :=
    mul_nonneg (mul_nonneg hk (by linarith [(h01 s).2])) (by linarith)
  linarith

/-- **Strictly larger** when `k > 0`, `I < I'` and the patch still takes in at its rest
(`r s < 1`). -/
theorem storeRest_strictMono_light {k I I' lam : ℝ} {r : ℝ → ℝ} (hr : Monotone r)
    (h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hk : 0 < k) (hI : 0 ≤ I) (hII : I < I') (hl : 0 < lam)
    {s s' : ℝ} (hs : storeRate k I lam r s = 0) (hs' : storeRate k I' lam r s' = 0)
    (hsoft : r s < 1) : s < s' := by
  rcases (storeRest_mono_light hr h01 hk.le hI hII.le hl hs hs').lt_or_eq with h | h
  · exact h
  · subst h
    have h2 : storeRate k I' lam r s = storeRate k I lam r s + k * (1 - r s) * (I' - I) := by
      unfold storeRate; ring
    have h3 : 0 < k * (1 - r s) * (I' - I) :=
      mul_pos (mul_pos hk (by linarith)) (by linarith)
    linarith

/-- **A second separated rest needs softening.** For any differentiable `r` (monotone or not): if
the store law has rest states at `a < b` and some store `c` between them is not at rest, then
somewhere `k I (-r') > λ`. (Correction of wording: "a second stable state" is read as a second rest
state separated from the first by a store that is not at rest; with `k I (-r') ≤ λ` everywhere the
rest states form an interval.) -/
theorem second_rest_needs_softening {k I lam : ℝ} {r r' : ℝ → ℝ}
    (hr : ∀ s, HasDerivAt r (r' s) s) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (ha : storeRate k I lam r a = 0) (hb : storeRate k I lam r b = 0)
    (hc : storeRate k I lam r c ≠ 0) : ∃ s, lam < k * I * (-r' s) := by
  by_contra hno
  push Not at hno
  have hd : ∀ s, HasDerivAt (storeRate k I lam r) (k * (-r' s) * I - lam) s := fun s => by
    have := ((((hasDerivAt_const s (1 : ℝ)).sub (hr s)).const_mul k).mul_const I).sub
      ((hasDerivAt_id' s).const_mul lam)
    convert this using 1 <;> [rfl; ring]
  have hanti : Antitone (storeRate k I lam r) :=
    antitone_of_hasDerivAt_nonpos hd fun s => by
      have := hno s; simp only [Pi.zero_apply]; nlinarith
  have h1 := hanti hac.le
  have h2 := hanti hcb.le
  exact hc (le_antisymm (by linarith) (by linarith))

/-- With `k I (-r') < λ` everywhere there is at most one rest state. -/
theorem rest_unique_of_mild_softening {k I lam : ℝ} {r r' : ℝ → ℝ}
    (hr : ∀ s, HasDerivAt r (r' s) s) (hmild : ∀ s, k * I * (-r' s) < lam) {a b : ℝ}
    (ha : storeRate k I lam r a = 0) (hb : storeRate k I lam r b = 0) : a = b := by
  have hd : ∀ s, HasDerivAt (storeRate k I lam r) (k * (-r' s) * I - lam) s := fun s => by
    have := ((((hasDerivAt_const s (1 : ℝ)).sub (hr s)).const_mul k).mul_const I).sub
      ((hasDerivAt_id' s).const_mul lam)
    convert this using 1 <;> [rfl; ring]
  have hsa : StrictAnti (storeRate k I lam r) :=
    strictAnti_of_hasDerivAt_neg hd fun s => by have := hmild s; nlinarith
  exact hsa.injective (ha.trans hb.symm)

/-! ### The instance named in H8: `ρ = σ / (σ + σ_h)` -/

/-- ADDED candidate encoding, adopts nothing. **Hyperbolic hardness** (p01 R2-check): the share
sent back by a patch with store `σ ≥ 0` is `σ / (σ + σ_h)`, `σ_h > 0` the half-hardness store;
extended to `σ < 0` by its value at `0` (the extension is a tool only, so that the law is defined
on all of `ℝ`; on `σ ≥ 0` it is the stated law, `hypHard_of_nonneg`). Hypothesis: a patch is half
hard when its store is `σ_h`. Test: as for `storeRate`. -/
def hypHard (σh σ : ℝ) : ℝ := max σ 0 / (max σ 0 + σh)

theorem hypHard_of_nonneg {σh σ : ℝ} (hσ : 0 ≤ σ) : hypHard σh σ = σ / (σ + σh) := by
  simp [hypHard, max_eq_left hσ]

theorem hypHard_continuous {σh : ℝ} (hh : 0 < σh) : Continuous (hypHard σh) := by
  unfold hypHard
  refine Continuous.div (continuous_id.max continuous_const)
    ((continuous_id.max continuous_const).add continuous_const) fun σ => ?_
  have := le_max_right σ 0
  exact (by linarith : 0 < max σ 0 + σh).ne'

theorem hypHard_mem {σh : ℝ} (hh : 0 < σh) (σ : ℝ) : 0 ≤ hypHard σh σ ∧ hypHard σh σ < 1 := by
  unfold hypHard
  have := le_max_right σ 0
  have hp : 0 < max σ 0 + σh := by linarith
  exact ⟨div_nonneg this hp.le, (div_lt_one hp).2 (by linarith)⟩

theorem hypHard_monotone {σh : ℝ} (hh : 0 < σh) : Monotone (hypHard σh) := by
  intro a b hab
  unfold hypHard
  have ha := le_max_right a 0
  have hb := le_max_right b 0
  have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- On `σ ≥ 0` the store law with hyperbolic hardness, `k = 1` and loss `φ` is the law of H8,
`σ_h I / (σ + σ_h) - φ σ`. -/
theorem hyp_rate_eq {σh I φ σ : ℝ} (hh : 0 < σh) (hσ : 0 ≤ σ) :
    storeRate 1 I φ (hypHard σh) σ = σh * I / (σ + σh) - φ * σ := by
  unfold storeRate
  rw [hypHard_of_nonneg hσ]
  have : σ + σh ≠ 0 := by linarith
  field_simp
  ring

/-- **H8, the instance: one rest, globally attracting, strictly increasing in the light.** With
`ρ = σ / (σ + σ_h)`, output `φ σ`, constant light `I ≥ 0`, `σ_h, φ > 0`: there is exactly one
resting store `σ*` (and it is `≥ 0`); every run of the (extended) law tends to it; and under
strictly brighter light `I' > I` the resting store is strictly larger. -/
theorem hyp_more_lit_harder {σh φ I : ℝ} (hh : 0 < σh) (hφ : 0 < φ) (hI : 0 ≤ I) :
    ∃ σstar, 0 ≤ σstar ∧ storeRate 1 I φ (hypHard σh) σstar = 0 ∧
      (∀ σ, storeRate 1 I φ (hypHard σh) σ = 0 → σ = σstar) ∧
      (∀ σ : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt σ (storeRate 1 I φ (hypHard σh) (σ t)) t) →
        Tendsto σ atTop (𝓝 σstar)) ∧
      (∀ I' σ', I < I' → storeRate 1 I' φ (hypHard σh) σ' = 0 → σstar < σ') := by
  have h01 : ∀ s, 0 ≤ hypHard σh s ∧ hypHard σh s ≤ 1 := fun s =>
    ⟨(hypHard_mem hh s).1, (hypHard_mem hh s).2.le⟩
  have hkI : 0 ≤ 1 * I := by linarith
  obtain ⟨σstar, hrest, huniq⟩ :=
    storeRest_unique (hypHard_continuous hh) (hypHard_monotone hh) h01 hkI hφ
  refine ⟨σstar, storeRest_nonneg (hypHard_monotone hh) h01 hkI hφ hrest, hrest, huniq,
    fun σ hσ => (store_globally_attracting (hypHard_monotone hh) hkI hφ hrest hσ).2,
    fun I' σ' hII hσ' => ?_⟩
  exact storeRest_strictMono_light (hypHard_monotone hh) h01 one_pos hI hII hφ hrest hσ'
    (hypHard_mem hh σstar).2

/-! ## 3. B8: preheating under the latch barrier

Plain words. The interior's mobile part `u` is stirred at a steady rate `s` and lost at the rate
`λ u`; under the latch, stored structure is released once `u` reaches `u*`. Before: with no
stirring, a push must carry `u` from `0` all the way to `u*`. After: steady stirring holds `u` at
`s/λ`, so a push need only cover `u* - s/λ`; stirring alone never reaches `u*` when `s < λ u*`
(it only lowers the step that is left). The release-over-push number `Λ = Qσ₀/u*` becomes
`Λ' = Λ / (1 - u₀/u*)` with `u₀ = s/λ`, and a medium in which no front runs from cold becomes one
in which a front runs once `u₀/u* ≥ 1 - Λ / (1 + √(2ℓ))²`, granted the front criterion of B1. -/

/-- ADDED candidate encoding, adopts nothing. **Stirring with loss** (L6 latch member, p10): the
rate of change of the mobile part, `s - λ u`. Hypothesis: steady stirring adds mobile energy at a
constant rate and it is lost in proportion to itself. Test: the resting level `s/λ` and the
lowered push threshold `u* - s/λ` (`push_crosses_iff`). -/
def stirRate (s lam u : ℝ) : ℝ := s - lam * u

theorem stirRate_eq {s lam u : ℝ} (hl : lam ≠ 0) : stirRate s lam u = -lam * (u - s / lam) := by
  unfold stirRate; field_simp; ring

/-- Exact relaxation to the resting level `s/λ`. -/
theorem stir_closed_form {s lam : ℝ} (hl : lam ≠ 0) {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (stirRate s lam (u t)) t) :
    ∀ t, 0 ≤ t → u t = s / lam + (u 0 - s / lam) * exp (-lam * t) := by
  have hx : ∀ t, 0 ≤ t → HasDerivAt (fun t => u t - s / lam) (-lam * (u t - s / lam)) t :=
    fun t ht => by rw [← stirRate_eq hl]; exact (hu t ht).sub_const _
  intro t ht
  have := linear_closed_form hx t ht
  linarith

/-- Every run stays at or below the larger of its start and the resting level. -/
theorem stir_le_max {s lam : ℝ} (hl : 0 < lam) {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (stirRate s lam (u t)) t) :
    ∀ t, 0 ≤ t → u t ≤ max (u 0) (s / lam) := by
  intro t ht
  rw [stir_closed_form hl.ne' hu t ht]
  have he1 : exp (-lam * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have he0 : 0 ≤ exp (-lam * t) := (exp_pos _).le
  have h1 := le_max_left (u 0) (s / lam)
  have h2 := le_max_right (u 0) (s / lam)
  nlinarith

/-- **B8 (a), the resting level is below the latch** exactly when `s < λ u*`. -/
theorem stir_rest_below_iff {s lam ustar : ℝ} (hl : 0 < lam) :
    s / lam < ustar ↔ s < lam * ustar := by
  rw [div_lt_iff₀ hl, mul_comm]

/-- **B8 (b), stirring alone never crosses.** If `s < λ u*` and a run starts below `u*`, it stays
below `u*` at every later time. -/
theorem stir_never_crosses {s lam ustar : ℝ} (hl : 0 < lam) (hs : s < lam * ustar) {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (stirRate s lam (u t)) t) (h0 : u 0 < ustar) :
    ∀ t, 0 ≤ t → u t < ustar := fun t ht =>
  lt_of_le_of_lt (stir_le_max hl hu t ht) (max_lt h0 ((stir_rest_below_iff hl).2 hs))

/-- **B8 (a), stirring is exactly a lowering of the gap.** A run that starts at the resting level
plus a push `Δ ≥ 0` reaches the latch `u*` at some time `t ≥ 0` iff `Δ ≥ u* - s/λ`. With no
stirring (`s = 0`) the needed push is `u*`; steady stirring lowers it to `u* - s/λ`, and to
nothing more. -/
theorem push_crosses_iff {s lam ustar Δ : ℝ} (hl : 0 < lam) (hΔ : 0 ≤ Δ) {u : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (stirRate s lam (u t)) t) (h0 : u 0 = s / lam + Δ) :
    (∃ t, 0 ≤ t ∧ ustar ≤ u t) ↔ ustar - s / lam ≤ Δ := by
  constructor
  · rintro ⟨t, ht, hle⟩
    have := stir_le_max hl hu t ht
    rw [h0, max_eq_left (by linarith)] at this
    linarith
  · intro h
    exact ⟨0, le_rfl, by rw [h0]; linarith⟩

/-- ADDED candidate encoding, adopts nothing. **Release over push** (B1, p09): `Λ = Q σ₀ / g`, the
energy a unit of store releases (`Q σ₀`) over the push that is needed (`g`). Hypothesis: the ratio
governs whether a burn can run (B1). Test: B1's front criterion. -/
def releaseOverPush (Q σ0 g : ℝ) : ℝ := Q * σ0 / g

/-- **B8 (c), the critical push and the release ratio scale.** The push still needed is
`u* - u₀ = u* (1 - u₀/u*)`, and `Λ' = Qσ₀/(u* - u₀) = Λ / (1 - u₀/u*)` with `Λ = Qσ₀/u*`. -/
theorem preheat_scaling {Q σ0 ustar u0 : ℝ} (hu : 0 < ustar) (hlt : u0 < ustar) :
    ustar - u0 = ustar * (1 - u0 / ustar) ∧
      releaseOverPush Q σ0 (ustar - u0) = releaseOverPush Q σ0 ustar / (1 - u0 / ustar) := by
  have h1 : ustar - u0 ≠ 0 := by linarith
  have h2 : 1 - u0 / ustar ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hu.ne']; exact hlt.ne
  refine ⟨by field_simp, ?_⟩
  unfold releaseOverPush
  field_simp

/-- **B8 (d), when a quenching medium becomes burnable**, granted B1's front criterion
"a front runs iff `√Λ ≥ 1 + √(2ℓ)`" (`ℓ = λ/k`; B1 is not proved here) applied to the preheated
ratio `Λ' = Λ/(1 - u₀/u*)`: for `Λ ≥ 0` (any `ℓ`) and `0 ≤ u₀ < u*`, the criterion holds for `Λ'` iff
`u₀/u* ≥ 1 - Λ / (1 + √(2ℓ))²`. -/
theorem preheat_front_iff {Λ ℓ u0 ustar : ℝ} (hΛ : 0 ≤ Λ) (hu0 : 0 ≤ u0)
    (hlt : u0 < ustar) :
    1 + √(2 * ℓ) ≤ √(Λ / (1 - u0 / ustar)) ↔ 1 - Λ / (1 + √(2 * ℓ)) ^ 2 ≤ u0 / ustar := by
  have hu : 0 < ustar := lt_of_le_of_lt hu0 hlt
  have hx : u0 / ustar < 1 := (div_lt_one hu).2 hlt
  have hpos : 0 < 1 - u0 / ustar := by linarith
  have ha : 0 < 1 + √(2 * ℓ) := by positivity
  have ha2 : 0 < (1 + √(2 * ℓ)) ^ 2 := by positivity
  rw [Real.le_sqrt ha.le (div_nonneg hΛ hpos.le), le_div_iff₀ hpos, sub_le_comm,
    le_div_iff₀ ha2, mul_comm]

/-! ## 4. B12: gradient flows cannot pulse

Plain words. If the interior always moves straight downhill on some landscape `F` (a gradient
flow), then the height `F` falls along every run, and strictly wherever the run moves. Before: a
run that comes back to where it was after a time `P` ("a pulse"). After: it cannot have moved at
all; a run that repeats itself is a rest state. Charge and discharge (B10) therefore needs a law
that is not downhill on any landscape. Also: if the height is bounded below along a run, the slope
under the run comes arbitrarily close to flat at arbitrarily late times. What is not shown: that a
bounded run settles at one rest point (that can fail for smooth landscapes), and anything about
"unbounded runs diverge". -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- ADDED candidate encoding, adopts nothing. **A gradient-flow run**: `u' = -∇F(u)` at every
time, where `g x` is the gradient of `F` at `x` (`HasGradientAt`). Hypothesis (p14): the
interior's state moves downhill on a landscape `F`. Test: a pulse (a non-constant repeating run)
refutes it for every landscape (`gradient_no_pulse`). -/
def IsGradientRun (F : E → ℝ) (g : E → E) (u : ℝ → E) : Prop :=
  (∀ x, HasGradientAt F (g x) x) ∧ ∀ t, HasDerivAt u (-(g (u t))) t

/-- Along a gradient-flow run, `d/dt F(u t) = -‖∇F(u t)‖²`. -/
theorem gradient_energy_deriv {F : E → ℝ} {g : E → E} {u : ℝ → E} (h : IsGradientRun F g u)
    (t : ℝ) : HasDerivAt (fun t => F (u t)) (-(‖g (u t)‖ ^ 2)) t := by
  have h1 := (h.1 (u t)).hasFDerivAt.comp_hasDerivAt t (h.2 t)
  convert h1 using 1
  all_goals first
    | rfl
    | rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- **The height falls along every run.** -/
theorem gradient_energy_antitone {F : E → ℝ} {g : E → E} {u : ℝ → E} (h : IsGradientRun F g u) :
    Antitone fun t => F (u t) :=
  antitone_of_hasDerivAt_nonpos (gradient_energy_deriv h) fun t => by
    simp only [Pi.zero_apply]; exact neg_nonpos.2 (sq_nonneg _)

/-- **B12: a gradient flow cannot pulse.** A gradient-flow run that repeats itself with some
period `P > 0` is constant. (No uniqueness of solutions and no Lipschitz condition is needed; the
landscape need only have a gradient everywhere, no continuity of the gradient is assumed.) -/
theorem gradient_no_pulse {F : E → ℝ} {g : E → E} {u : ℝ → E} (h : IsGradientRun F g u)
    {P : ℝ} (hP : 0 < P) (hper : ∀ t, u (t + P) = u t) : ∀ t, u t = u 0 := by
  set φ : ℝ → ℝ := fun t => F (u t) with hφdef
  have hanti : Antitone φ := gradient_energy_antitone h
  have hg0 : ∀ t, g (u t) = 0 := by
    intro t
    set a := t - P / 2
    have hab : φ (t + P / 2) = φ a := by
      show F (u (t + P / 2)) = F (u a)
      rw [show t + P / 2 = a + P by simp only [a]; ring, hper]
    have hconst : ∀ y ∈ Icc a (t + P / 2), φ y = φ a := fun y hy =>
      le_antisymm (hanti hy.1) (hab ▸ hanti hy.2)
    have hev : φ =ᶠ[𝓝 t] fun _ => φ a :=
      Filter.eventually_of_mem (Icc_mem_nhds (by simp only [a]; linarith) (by linarith))
        hconst
    have hd0 : HasDerivAt φ 0 t := (hasDerivAt_const t (φ a)).congr_of_eventuallyEq hev
    have := (gradient_energy_deriv h t).unique hd0
    have hn : ‖g (u t)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hn)
  have hd : ∀ t, HasDerivAt u 0 t := fun t => by
    have := h.2 t; rwa [hg0 t, neg_zero] at this
  intro t
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- **Bounded below, the slope comes arbitrarily close to flat, arbitrarily late.** If the height
`F (u t)` is bounded below on `[0, ∞)` along a gradient-flow run, then for every `ε > 0` and every
time `T` there is a later time `t ≥ T` with `‖∇F(u t)‖ < ε`. (A corrected and weaker form of
"bounded runs approach rest"; convergence of the run itself is not shown.) -/
theorem gradient_small_often {F : E → ℝ} {g : E → E} {u : ℝ → E} (h : IsGradientRun F g u)
    {m : ℝ} (hm : ∀ t, 0 ≤ t → m ≤ F (u t)) :
    ∀ ε, 0 < ε → ∀ T, ∃ t, T ≤ t ∧ ‖g (u t)‖ < ε := by
  intro ε hε T
  by_contra hno
  push Not at hno
  set T' := max T 0
  have hW : ∀ t, T' ≤ t → HasDerivAt (fun t => F (u t) + ε ^ 2 * t)
      (-(‖g (u t)‖ ^ 2) + ε ^ 2) t := fun t _ =>
    (gradient_energy_deriv h t).add ((hasDerivAt_id' t).const_mul _ |>.congr_deriv (by ring))
  have hanti := antitoneOn_Ici_of_hasDerivAt hW fun t ht => by
    have h1 := hno t (le_trans (le_max_left T 0) ht)
    have : ε ^ 2 ≤ ‖g (u t)‖ ^ 2 := pow_le_pow_left₀ hε.le h1 2
    linarith
  set t := T' + (F (u T') - m + 1) / ε ^ 2
  have hT0 : 0 ≤ T' := le_max_right T 0
  have hFT : m ≤ F (u T') := hm T' hT0
  have hε2 : 0 < ε ^ 2 := by positivity
  have htT : T' ≤ t := by
    simp only [t]; have : 0 ≤ (F (u T') - m + 1) / ε ^ 2 := by positivity
    linarith
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 htT) htT
  simp only at h1
  have h2 : ε ^ 2 * t = ε ^ 2 * T' + (F (u T') - m + 1) := by
    simp only [t]; field_simp
  have h3 := hm t (le_trans hT0 htT)
  linarith

/-- **For a bounded run in a space of finitely many directions** (a proper space), the height is
bounded below along it, so `gradient_small_often` applies. -/
theorem gradient_small_often_of_bounded [ProperSpace E] {F : E → ℝ} {g : E → E} {u : ℝ → E}
    (h : IsGradientRun F g u) (hb : Bornology.IsBounded (u '' Ici 0)) :
    ∀ ε, 0 < ε → ∀ T, ∃ t, T ≤ t ∧ ‖g (u t)‖ < ε := by
  have hK : IsCompact (closure (u '' Ici 0)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hFc : ContinuousOn F (closure (u '' Ici 0)) :=
    fun x _ => (h.1 x).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨m, hm⟩ := hK.bddBelow_image hFc
  exact gradient_small_often h (m := m) fun t ht =>
    hm ⟨u t, subset_closure ⟨t, ht, rfl⟩, rfl⟩

end Gradient

end

end ObeliskV1.InteriorStore
