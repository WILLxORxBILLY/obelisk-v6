import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CheckLoopSwitch.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing. Taken into the proof tree on 2026-11-12 by the Claude Code
session `e13cf057` (tracker #171) from the research session's file `T1_LoopSwitch.lean`
(tracker #163; pinned copy and SHA-256 in `records/runs/20261112-theorist-check-intake/input/`).
Nothing in the definitions, statements or proofs is changed. The only edits are this note and the
removal of the file's 34 `#print axioms` lines; the axiom report is `check/CheckLoopSwitchAxioms.lean`.
This module is in the build root since 2026-11-13 (imported by `Obelisk.lean` as a module the trunk
uses, tracker #211; outside it before): `lake build` builds it, as does
`lake build ObeliskV1.CheckLoopSwitch`.

# T1, the loop's switch: candidate checks (tracker #163)

Agent-written 2026-11-11 (alpha-trion, theorist check, tracker #163). Outside the theory tree;
nothing here is theory text and nothing here adopts anything. It states results on the record's
own encoding `Obelisk.SurfaceLoop.Response` and `Obelisk.SurfaceLoop.loopMap` (C-044). Every
definition introduced here is marked "ADDED candidate encoding, adopts nothing".

Read against `claude/session-e13cf057-20261111` at `5b543b94` (SurfaceLoop unchanged since
`c2a9ea2e`). Overlap with C-051 (`Obelisk/RecordSharpenings.lean`, not imported here): the
one-place states for `γy/(1+y)` and `γy/(1+√y+y)` (`rat_state`, `root_state_bounds`, membership
`response_rat`, `response_root`) and the one-place ceiling are independent re-proofs and cross-checks
of C-051 items 1 and 2, not new results. New relative to C-051: the tanh instance and its
square-root law (`response_tanh`, `tanh_state_bounds`, `tanh_rate_lit`); the place-by-place ceiling
(`below_switch_bound`, `lin_exists`, `lin_unique`) and its exact one-place looseness (`rat_ratio`);
the many-place order law along a positive leading pattern (`lit_between`, `lit_order_one`,
`lit_order_two`); rates under an ADDED law (section 4); continuity at the switch
(`onset_continuous`); and `at_most_one_lit`.
-/

namespace ObeliskV1.TheoristCheck.T1

open Real Filter Topology Set ObeliskV1.SurfaceLoop

noncomputable section

/-! ## 0. The derivative of tanh (not in this Mathlib) -/

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : (Real.sinh / Real.cosh) = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert h using 1
  have := Real.cosh_sq_sub_sinh_sq x
  rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by nlinarith]

theorem deriv_tanh : deriv Real.tanh = fun x => 1 / Real.cosh x ^ 2 := by
  funext x; exact (hasDerivAt_tanh x).deriv

theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x => (hasDerivAt_tanh x).differentiableAt

theorem tanh_monotone : Monotone Real.tanh :=
  monotone_of_deriv_nonneg differentiable_tanh (fun x => by rw [deriv_tanh]; positivity)

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  have := tanh_monotone hx; rwa [Real.tanh_zero] at this

theorem tanh_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) Real.tanh := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    differentiable_tanh.continuous.continuousOn ?_
  rw [interior_Ici, deriv_tanh]
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have h1 : Real.cosh a < Real.cosh b := by
    rw [Real.cosh_lt_cosh, abs_of_pos ha, abs_of_pos hb]; exact hab
  have h2 : Real.cosh a ^ 2 < Real.cosh b ^ 2 :=
    pow_lt_pow_left₀ h1 (Real.cosh_pos a).le (by norm_num)
  exact one_div_lt_one_div_of_lt (by positivity) h2

/-- `tanh x / x` is strictly decreasing on `x > 0` (strict concavity with `tanh 0 = 0`). -/
theorem tanh_div_strictAntiOn : StrictAntiOn (fun x => Real.tanh x / x) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  simp only
  have hb0 : b ≠ 0 := hb.ne'
  set t := a / b with ht
  have ht0 : 0 < t := div_pos ha hb
  have ht1 : t < 1 := by rw [ht, div_lt_one hb]; exact hab
  have hc := tanh_strictConcaveOn.2 (mem_Ici.2 hb.le) (mem_Ici.2 (le_refl (0:ℝ)))
    hb0 ht0 (by linarith : (0:ℝ) < 1 - t) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.tanh_zero] at hc
  have htb : t * b = a := by rw [ht]; field_simp
  rw [htb] at hc
  rw [div_lt_div_iff₀ hb ha]
  have : t * Real.tanh b * b = a * Real.tanh b := by rw [ht]; field_simp
  nlinarith

/-! ## 1. Candidate 1: two responses in the record's class -/

/-- **Candidate 1, tanh.** For `γ > 0`, `y ↦ tanh (γ y)` satisfies every clause of `Response` with
slope `γ`. No extension off the non-negative reals is needed. -/
theorem response_tanh {γ : ℝ} (hγ : 0 < γ) : Response (fun y => Real.tanh (γ * y)) γ where
  mono := fun a b h => tanh_monotone (mul_le_mul_of_nonneg_left h hγ.le)
  zero := by simp
  bdd := ⟨1, by rintro _ ⟨y, rfl⟩; exact (Real.tanh_lt_one _).le⟩
  sub := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only
    have e1 : Real.tanh (γ * a) / a = γ * (Real.tanh (γ * a) / (γ * a)) := by
      field_simp
    have e2 : Real.tanh (γ * b) / b = γ * (Real.tanh (γ * b) / (γ * b)) := by
      field_simp
    rw [e1, e2]
    have := tanh_div_strictAntiOn (mem_Ioi.2 (mul_pos hγ ha)) (mem_Ioi.2 (mul_pos hγ hb))
      (mul_lt_mul_of_pos_left hab hγ)
    exact mul_lt_mul_of_pos_left this hγ
  slope := by
    have hd : HasDerivAt (fun y => Real.tanh (γ * y)) (1 / Real.cosh (γ * 0) ^ 2 * γ) 0 := by
      have h1 : HasDerivAt (fun y => γ * y) γ 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_mul γ
      exact (hasDerivAt_tanh (γ * 0)).comp 0 h1
    have h := hd.tendsto_slope_zero_right
    simp only [mul_zero, Real.cosh_zero, one_pow, div_one, one_mul, zero_add,
      Real.tanh_zero, sub_zero, smul_eq_mul] at h
    refine h.congr' ?_
    filter_upwards with t
    rw [div_eq_inv_mul]

/-- ADDED candidate encoding, adopts nothing. The saturating response `γ y / (1 + y)`, extended by
`0` for `y < 0` (through `max y 0`). -/
def ratResp (γ : ℝ) (y : ℝ) : ℝ := γ * max y 0 / (1 + max y 0)

theorem ratResp_of_nonneg {γ y : ℝ} (hy : 0 ≤ y) : ratResp γ y = γ * y / (1 + y) := by
  simp [ratResp, max_eq_left hy]

/-- **Candidate 1, the saturating response.** For `γ > 0`, `ratResp γ` is in the class with slope
`γ`. -/
theorem response_rat {γ : ℝ} (hγ : 0 < γ) : Response (ratResp γ) γ where
  mono := by
    intro a b hab
    have h0a : 0 ≤ max a 0 := le_max_right _ _
    have hab' : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    simp only [ratResp]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  zero := by simp [ratResp]
  bdd := by
    refine ⟨γ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h0 : 0 ≤ max y 0 := le_max_right _ _
    simp only [ratResp]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  sub := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only [ratResp, max_eq_left ha.le, max_eq_left hb.le]
    rw [div_lt_div_iff₀ hb ha, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (mul_pos hγ ha) hb]
  slope := by
    have hc : Tendsto (fun y : ℝ => γ / (1 + y)) (𝓝[>] 0) (𝓝 γ) := by
      have : ContinuousAt (fun y : ℝ => γ / (1 + y)) 0 :=
        (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by show (1:ℝ) + id 0 ≠ 0; norm_num))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [mem_Ioi] at hy
    rw [ratResp_of_nonneg hy.le]
    field_simp

/-- ADDED candidate encoding, adopts nothing. The reviewer's response `γ y / (1 + √y + y)`,
extended by `0` for `y < 0`. -/
def rootResp (γ : ℝ) (y : ℝ) : ℝ := γ * max y 0 / (1 + Real.sqrt (max y 0) + max y 0)

theorem rootResp_of_nonneg {γ y : ℝ} (hy : 0 ≤ y) :
    rootResp γ y = γ * y / (1 + Real.sqrt y + y) := by
  simp [rootResp, max_eq_left hy]

/-- **Candidate 2(c), first half.** The reviewer's response is in the class with slope `γ`. -/
theorem response_root {γ : ℝ} (hγ : 0 < γ) : Response (rootResp γ) γ where
  mono := by
    intro a b hab
    set s := max a 0
    set t := max b 0
    have hs : 0 ≤ s := le_max_right _ _
    have hst : s ≤ t := max_le_max hab le_rfl
    have hss : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
    have hsq : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
    have h1 := Real.sq_sqrt hs
    have h2 := Real.sq_sqrt (hs.trans hst)
    simp only [rootResp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- s (1 + √t + t) ≤ t (1 + √s + s)
    have key : s * Real.sqrt t ≤ t * Real.sqrt s := by
      have : Real.sqrt s * Real.sqrt s * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t * Real.sqrt s := by
        have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hss (Real.sqrt_nonneg t))
        nlinarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hγ.le]
  zero := by simp [rootResp]
  bdd := by
    refine ⟨γ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h0 : 0 ≤ max y 0 := le_max_right _ _
    have := Real.sqrt_nonneg (max y 0)
    simp only [rootResp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  sub := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only [rootResp, max_eq_left ha.le, max_eq_left hb.le]
    have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab.le
    have := Real.sqrt_nonneg a
    rw [div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hγ ha) hb, mul_pos (mul_pos hγ ha) (mul_pos ha hb)]
  slope := by
    have hc : Tendsto (fun y : ℝ => γ / (1 + Real.sqrt y + y)) (𝓝[>] 0) (𝓝 γ) := by
      have : ContinuousAt (fun y : ℝ => γ / (1 + Real.sqrt y + y)) 0 :=
        continuousAt_const.div ((continuousAt_const.add Real.continuous_sqrt.continuousAt).add
          continuousAt_id) (by show (1:ℝ) + Real.sqrt 0 + id 0 ≠ 0; simp)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [mem_Ioi] at hy
    rw [rootResp_of_nonneg hy.le]
    have := Real.sqrt_nonneg y
    field_simp

/-! ## 2. Candidate 2: the size just above the switch, one place -/

/-- One place, saturating response: the non-zero states of `e = g(λ e)` are exactly
`e = (γ λ − 1) / λ`. -/
theorem rat_state {γ lam e : ℝ} (hl : 0 < lam) (he : 0 < e) :
    e = ratResp γ (lam * e) ↔ e = (γ * lam - 1) / lam := by
  rw [ratResp_of_nonneg (by positivity)]
  have h1 : (0:ℝ) < 1 + lam * e := by positivity
  rw [eq_div_iff h1.ne', eq_div_iff hl.ne']
  constructor
  · intro h
    have : e * (1 + lam * e - γ * lam) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · nlinarith
  · intro h
    have : 1 + lam * e = γ * lam := by linarith
    rw [this]; ring

/-- One place, the reviewer's response: a positive `e` is a state exactly when, with
`s = √(λ e)` and `ε = γ λ − 1`, `s + s² = ε`. -/
theorem root_state_iff {γ lam e : ℝ} (hl : 0 < lam) (he : 0 < e) :
    e = rootResp γ (lam * e) ↔ Real.sqrt (lam * e) + lam * e = γ * lam - 1 := by
  have hy : 0 < lam * e := by positivity
  rw [rootResp_of_nonneg hy.le]
  have hs := Real.sqrt_nonneg (lam * e)
  have h1 : (0:ℝ) < 1 + Real.sqrt (lam * e) + lam * e := by positivity
  rw [eq_div_iff h1.ne']
  constructor
  · intro h
    have : e * (1 + Real.sqrt (lam * e) + lam * e - γ * lam) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  · intro h
    have : 1 + Real.sqrt (lam * e) + lam * e = γ * lam := by linarith
    rw [this]; ring

/-- **Candidate 2(c), second half: the power two.** For the reviewer's response, with
`ε = γ λ − 1 ∈ (0, 1]`, the state satisfies `(ε − ε²)² ≤ λ e ≤ ε²`, and exactly
`√(λ e) = (√(1 + 4 ε) − 1) / 2`. So `λ e / ε² → 1`: the state grows as the square of the distance
past the switch. -/
theorem root_state_bounds {γ lam e : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = rootResp γ (lam * e)) (hε1 : γ * lam - 1 ≤ 1) :
    (γ * lam - 1 - (γ * lam - 1) ^ 2) ^ 2 ≤ lam * e ∧ lam * e ≤ (γ * lam - 1) ^ 2 ∧
      Real.sqrt (lam * e) = (Real.sqrt (1 + 4 * (γ * lam - 1)) - 1) / 2 := by
  have h := (root_state_iff hl he).1 hfix
  set ε := γ * lam - 1 with hε
  set s := Real.sqrt (lam * e) with hsdef
  have hy : 0 < lam * e := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 hy
  have hss : s ^ 2 = lam * e := Real.sq_sqrt hy.le
  have hq : s + s ^ 2 = ε := by rw [hss]; exact h
  have hsle : s ≤ ε := by nlinarith
  have hsge : ε - ε ^ 2 ≤ s := by nlinarith
  have hεe : 0 ≤ ε - ε ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← hss]; exact pow_le_pow_left₀ hεe hsge 2
  · rw [← hss]; exact pow_le_pow_left₀ hs0.le hsle 2
  · have h4 : 1 + 4 * ε = (2 * s + 1) ^ 2 := by nlinarith
    rw [h4, Real.sqrt_sq (by linarith)]; ring

/-! ### tanh bounds and the square-root law -/

/-- A function with non-negative derivative on `x > 0` (and differentiable everywhere) does not
decrease from `0`. -/
theorem nondecr_from_zero (φ φ' : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hnn : ∀ x, 0 < x → 0 ≤ φ' x) {x : ℝ} (hx : 0 ≤ x) : φ 0 ≤ φ x := by
  have hm : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]; exact hnn y hy
  exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

theorem one_div_cosh_sq (x : ℝ) : 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  have hc := (Real.cosh_pos x).ne'
  have h := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp
  linarith

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have := nondecr_from_zero (fun x => x - Real.tanh x) (fun x => 1 - 1 / Real.cosh x ^ 2)
    (fun x => (hasDerivAt_id x).sub (hasDerivAt_tanh x))
    (fun x _ => by
      have h1 : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
      have : 1 / Real.cosh x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
      linarith) hx
  simp only [Real.tanh_zero, sub_zero] at this
  linarith

/-- `x − x³/3 ≤ tanh x` for `x ≥ 0`. -/
theorem tanh_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.tanh x := by
  have hd : ∀ y, HasDerivAt (fun y => Real.tanh y - y + y ^ 3 / 3)
      (1 / Real.cosh y ^ 2 - 1 + y ^ 2) y := by
    intro y
    have := ((hasDerivAt_tanh y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 3)
    convert this using 1
    · funext z; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num
  have := nondecr_from_zero _ _ hd (fun y hy => by
    rw [one_div_cosh_sq]
    have h1 := tanh_le_self hy.le
    have h2 := tanh_nonneg hy.le
    nlinarith) hx
  simp only [Real.tanh_zero, sub_zero] at this
  linarith

/-- `tanh x ≤ x − x³/3 + 2x⁵/15` for `x ≥ 0`. -/
theorem tanh_upper {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
  have hd : ∀ y, HasDerivAt (fun y => y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y)
      (1 - y ^ 2 + 2 * y ^ 4 / 3 - 1 / Real.cosh y ^ 2) y := by
    intro y
    have := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
      (((hasDerivAt_pow 5 y).const_mul 2).div_const 15)).sub (hasDerivAt_tanh y)
    convert this using 1
    · funext z; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num; ring
  have := nondecr_from_zero _ _ hd (fun y hy => by
    rw [one_div_cosh_sq]
    have h2 := tanh_lower hy.le
    by_cases hy3 : y ^ 2 ≤ 3
    · have h3 : 0 ≤ y - y ^ 3 / 3 := by nlinarith
      have h4 : (y - y ^ 3 / 3) ^ 2 ≤ Real.tanh y ^ 2 := pow_le_pow_left₀ h3 h2 2
      nlinarith [sq_nonneg (y ^ 3)]
    · push Not at hy3
      have := sq_nonneg (Real.tanh y)
      nlinarith) hx
  simp only [Real.tanh_zero, sub_zero] at this
  norm_num at this
  linarith

/-- **Candidate 2(b) for tanh: the square-root law, two-sided.** One place, `m = tanh(K m)` with
`K = γ λ` and `1 < K < 5/4`, `m > 0`. Then
`3 (K − 1) / K³ ≤ m² ≤ 3 (K − 1) / (K² (2 − K))`; both bounds are `3 ε (1 + O(ε))`, so
`m / √(3 ε) → 1` as `ε = K − 1 → 0⁺`. -/
theorem tanh_state_bounds {K m : ℝ} (hK1 : 1 < K) (hK2 : K < 5 / 4) (hm : 0 < m)
    (hfix : m = Real.tanh (K * m)) :
    3 * (K - 1) / K ^ 3 ≤ m ^ 2 ∧ m ^ 2 ≤ 3 * (K - 1) / (K ^ 2 * (2 - K)) := by
  have hK0 : 0 < K := by linarith
  set x := K * m with hx
  have hx0 : 0 < x := by positivity
  have hlow := tanh_lower hx0.le
  have hup := tanh_upper hx0.le
  rw [← hfix] at hlow hup
  -- a priori: x < 1
  have hx1 : x < 1 := by
    by_contra hc
    push Not at hc
    have hr : Real.tanh x / x = 1 / K := by
      rw [← hfix, hx]; field_simp
    have h1 : Real.tanh 1 ≤ 4 / 5 := by
      have := tanh_upper (x := 1) (by norm_num); norm_num at this; linarith
    have h2 : Real.tanh x / x ≤ Real.tanh 1 / 1 := by
      rcases hc.lt_or_eq with h | h
      · exact (tanh_div_strictAntiOn (mem_Ioi.2 one_pos) (mem_Ioi.2 hx0) h).le
      · rw [← h]
    have h3 : 4 / 5 < 1 / K := by
      rw [lt_div_iff₀ hK0]; linarith
    rw [hr] at h2
    linarith
  have hmx : m * K = x := by rw [hx]; ring
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    -- from m ≥ x − x³/3 with x = K m
    have : m * (K ^ 3 * m ^ 2 / 3 - (K - 1)) ≥ 0 := by
      have e : x ^ 3 = K ^ 3 * m ^ 3 := by rw [hx]; ring
      nlinarith
    have := (mul_nonneg_iff_of_pos_left hm).1 this
    nlinarith
  · rw [le_div_iff₀ (by nlinarith)]
    -- s = x² : s/3 − 2 s²/15 ≤ (K − 1)/K, with s < 1
    set s := x ^ 2 with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by nlinarith
    have hm2 : m ^ 2 * K ^ 2 = s := by rw [hs, ← hmx]; ring
    have key : K * (s / 3 - 2 * s ^ 2 / 15) ≤ K - 1 := by
      -- m ≤ x − x³/3 + 2x⁵/15, divide by m
      have e3 : x ^ 3 = x * s := by rw [hs]; ring
      have e5 : x ^ 5 = x * s ^ 2 := by rw [hs]; ring
      rw [e3, e5] at hup
      have : x * (K * (s / 3 - 2 * s ^ 2 / 15) - (K - 1)) ≤ 0 := by
        have : m * K = x := hmx
        nlinarith
      have := (mul_nonpos_iff_pos_imp_nonpos.1 this).1 hx0
      linarith
    have hs5 : s ≤ 5 * (K - 1) / K := by
      rw [le_div_iff₀ hK0]; nlinarith
    have hs5' : K * s ≤ 5 * (K - 1) := by
      rw [le_div_iff₀ hK0] at hs5; linarith
    -- s (2 − K) ≤ 3 (K − 1)
    nlinarith

/-! ## 3. Candidate 3: an upper limit below the switch -/

section Below

variable {X : Type*} [Fintype X] {g : ℝ → ℝ} {γ : ℝ}

theorem swap_sum (T : X → X → ℝ) (w a : X → ℝ) (c : ℝ) :
    ∑ x, w x * (c * ∑ y, T x y * a y) = c * ∑ y, (∑ x, w x * T x y) * a y := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The comparison step. If `d ≤ γ T d` entrywise, `γ ≥ 0`, and a positive weighting `w` has
`w T ≤ λ w` with `γ λ < 1`, then `d ≤ 0`. -/
theorem le_zero_of_le_gain (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hγ : 0 ≤ γ)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) (lam : ℝ) (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y)
    (hgl : γ * lam < 1) (d : X → ℝ) (hd : ∀ x, d x ≤ γ * ∑ y, T x y * d y) : ∀ x, d x ≤ 0 := by
  set p : X → ℝ := fun x => max (d x) 0 with hp
  have hp0 : ∀ x, 0 ≤ p x := fun x => le_max_right _ _
  have hdp : ∀ x, d x ≤ p x := fun x => le_max_left _ _
  have hpp : ∀ x, p x ≤ γ * ∑ y, T x y * p y := by
    intro x
    have hR : 0 ≤ γ * ∑ y, T x y * p y :=
      mul_nonneg hγ (Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (hp0 y))
    have h2 : γ * ∑ y, T x y * d y ≤ γ * ∑ y, T x y * p y :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hdp y) (hT x y)) hγ
    exact max_le ((hd x).trans h2) hR
  set W := ∑ x, w x * p x with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (hp0 x)
  have hWle : W ≤ γ * lam * W := by
    calc W ≤ ∑ x, w x * (γ * ∑ y, T x y * p y) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpp x) (hw x).le
      _ = γ * ∑ y, (∑ x, w x * T x y) * p y := swap_sum T w p γ
      _ ≤ γ * ∑ y, (lam * w y) * p y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hleft y) (hp0 y)) hγ
      _ = γ * lam * W := by
          rw [hW, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hWz : W = 0 := by nlinarith
  intro x
  have hx : w x * p x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hw y).le (hp0 y)).1 hWz x
      (Finset.mem_univ x)
  have : p x = 0 := by
    rcases mul_eq_zero.1 hx with h | h
    · exact absurd h (hw x).ne'
    · exact h
  linarith [hdp x]

/-- **Candidate 3, the bound.** Under `Response`, with a positive weighting `w T ≤ λ w` and
`γ λ < 1`, every non-negative state of the driven loop `e = g(T e + f)` lies at or below every
solution `u` of the straightened loop `u = γ (T u + f)`. -/
theorem below_switch_bound (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : Response g γ) (w : X → ℝ) (hw : ∀ x, 0 < w x) (lam : ℝ)
    (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y) (hgl : γ * lam < 1) (e : X → ℝ)
    (he : ∀ x, 0 ≤ e x) (hfix : loopMap T f g e = e) (u : X → ℝ)
    (hu : ∀ x, u x = γ * (∑ y, T x y * u y + f x)) : ∀ x, e x ≤ u x := by
  have hγ := hg.slope_nonneg
  have key := le_zero_of_le_gain T hT hγ w hw lam hleft hgl (fun x => e x - u x) (fun x => by
    have hA : 0 ≤ ∑ y, T x y * e y + f x := by
      have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => mul_nonneg (hT x y) (he y)
      linarith [hf x]
    have h1 : e x ≤ γ * (∑ y, T x y * e y + f x) := by
      rw [fixed_apply hfix x]; exact hg.le_slope hA
    have h2 : ∑ y, T x y * (e y - u y) = ∑ y, T x y * e y - ∑ y, T x y * u y := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [h2, hu x]
    nlinarith)
  intro x; linarith [key x]

/-- The straightened loop has at most one solution under the same weighting. -/
theorem lin_unique (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hγ : 0 ≤ γ)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) (lam : ℝ) (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y)
    (hgl : γ * lam < 1) (u u' : X → ℝ) (hu : ∀ x, u x = γ * (∑ y, T x y * u y + f x))
    (hu' : ∀ x, u' x = γ * (∑ y, T x y * u' y + f x)) : u = u' := by
  have lin : ∀ a b : X → ℝ, (∀ x, a x = γ * (∑ y, T x y * a y + f x)) →
      (∀ x, b x = γ * (∑ y, T x y * b y + f x)) → ∀ x, a x - b x ≤ 0 := by
    intro a b ha hb
    refine le_zero_of_le_gain T hT hγ w hw lam hleft hgl (fun x => a x - b x) fun x => ?_
    have h2 : ∑ y, T x y * (a y - b y) = ∑ y, T x y * a y - ∑ y, T x y * b y := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [h2]; nth_rewrite 1 [ha x]; nth_rewrite 1 [hb x]; exact le_of_eq (by ring)
  funext x
  linarith [lin u u' hu hu' x, lin u' u hu' hu x]

/-- The straightened loop has a non-negative solution (the sum of the series
`Σ (γT)ᵏ γ f`, obtained here as a least-upper-bound fixed point). -/
theorem lin_exists (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hγ : 0 ≤ γ) (w : X → ℝ) (hw : ∀ x, 0 < w x) (lam : ℝ)
    (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y) (hgl : γ * lam < 1) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ ∀ x, u x = γ * (∑ y, T x y * u y + f x) := by
  set Ψ : (X → ℝ) → (X → ℝ) := fun u x => γ * (∑ y, T x y * u y + f x) with hΨ
  have hΨm : Monotone Ψ := by
    intro a b hab x
    simp only [hΨ]
    exact mul_le_mul_of_nonneg_left (by
      linarith [Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hab y) (hT x y)]) hγ
  set P := {u : X → ℝ | 0 ≤ u ∧ u ≤ Ψ u} with hP
  have h0 : (0 : X → ℝ) ∈ P := ⟨le_rfl, fun x => by
    simp only [hΨ, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact mul_nonneg hγ (hf x)⟩
  set F := ∑ x, w x * f x with hF
  have hbound : ∀ u ∈ P, ∀ i, w i * u i ≤ γ * F / (1 - γ * lam) := by
    intro u hu i
    have hu0 : ∀ x, 0 ≤ u x := fun x => hu.1 x
    set W := ∑ x, w x * u x
    have hWle : W ≤ γ * lam * W + γ * F := by
      calc W ≤ ∑ x, w x * (γ * (∑ y, T x y * u y + f x)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hu.2 x) (hw x).le
        _ = γ * ∑ y, (∑ x, w x * T x y) * u y + γ * F := by
            have hsplit : ∀ x, w x * (γ * (∑ y, T x y * u y + f x)) =
                w x * (γ * ∑ y, T x y * u y) + γ * (w x * f x) := fun x => by ring
            rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, swap_sum,
              hF, ← Finset.mul_sum]
        _ ≤ γ * ∑ y, (lam * w y) * u y + γ * F := by
            have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
              mul_le_mul_of_nonneg_right (hleft y) (hu0 y)) hγ
            linarith
        _ = γ * lam * W + γ * F := by
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
    have hi : w i * u i ≤ W :=
      Finset.single_le_sum (f := fun x => w x * u x) (fun x _ => mul_nonneg (hw x).le (hu0 x))
        (Finset.mem_univ i)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hbdd : BddAbove P := ⟨fun i => γ * F / (1 - γ * lam) / w i, fun u hu i => by
    rw [le_div_iff₀ (hw i)]; linarith [hbound u hu i, mul_comm (u i) (w i)]⟩
  have hne : P.Nonempty := ⟨0, h0⟩
  have hle_s : ∀ u ∈ P, u ≤ sSup P := fun u hu => le_csSup hbdd hu
  have h1 : sSup P ≤ Ψ (sSup P) := csSup_le hne fun u hu => hu.2.trans (hΨm (hle_s u hu))
  have hs0 : 0 ≤ sSup P := hle_s 0 h0
  have hΨs : Ψ (sSup P) ∈ P := ⟨hs0.trans h1, hΨm h1⟩
  have h2 : Ψ (sSup P) ≤ sSup P := hle_s _ hΨs
  exact ⟨sSup P, fun x => hs0 x, fun x => (congrFun (le_antisymm h2 h1) x).symm⟩

end Below

/-- **Candidate 3, the looseness, exactly, at one place.** Saturating response `γ y / (1 + y)`,
`T = λ`, drive `f > 0`, `K = γ λ < 1`, `ε = 1 − K`. The bound is `u = γ f / ε`. The state `e`
satisfies `λ e² + (ε + f) e = γ f`, and the ratio `r = e / u = e ε / (γ f)` is exactly
`ε / (ε + f + λ e)`, with `ε² / (ε² + (ε + K) f) ≤ r ≤ ε / (ε + f)`. -/
theorem rat_ratio {γ lam f e : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (hf : 0 < f) (he : 0 ≤ e)
    (hK : γ * lam < 1) (hfix : e = ratResp γ (lam * e + f)) :
    lam * e ^ 2 + ((1 - γ * lam) + f) * e = γ * f ∧
      e * (1 - γ * lam) / (γ * f) = (1 - γ * lam) / ((1 - γ * lam) + f + lam * e) ∧
      e * (1 - γ * lam) / (γ * f) ≤ (1 - γ * lam) / ((1 - γ * lam) + f) ∧
      (1 - γ * lam) ^ 2 / ((1 - γ * lam) ^ 2 + ((1 - γ * lam) + γ * lam) * f) ≤
        e * (1 - γ * lam) / (γ * f) := by
  set ε := 1 - γ * lam with hε
  have hε0 : 0 < ε := by linarith
  have hA : 0 ≤ lam * e + f := by positivity
  rw [ratResp_of_nonneg hA] at hfix
  have hq : lam * e ^ 2 + (ε + f) * e = γ * f := by
    have h1 : (0:ℝ) < 1 + (lam * e + f) := by linarith
    rw [eq_div_iff h1.ne'] at hfix
    rw [hε]; nlinarith
  have hγf : 0 < γ * f := mul_pos hγ hf
  have he0 : 0 < e := by
    rcases he.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hq; nlinarith
  have hD : 0 < ε + f + lam * e := by positivity
  have hr : e * ε / (γ * f) = ε / (ε + f + lam * e) := by
    rw [div_eq_div_iff hγf.ne' hD.ne', ← hq]; ring
  refine ⟨hq, hr, ?_, ?_⟩
  · rw [hr]
    exact div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith)
  · rw [hr]
    -- λ e ≤ K f / ε, from e ≤ γ f / ε (the bound)
    have hlam_e : lam * e * ε ≤ γ * lam * f := by
      have : e * ε ≤ γ * f := by nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hD]
    nlinarith

/-! ## 4. Candidate 4: rates, under an ADDED law of change

The records have no law of change. Everything in this section is of the form "if the law
`de/dt = −e + g(T e + f)` is added, then". At one place the right-hand side is
`F(e) = −e + g(λ e + f)`; its derivative at a state is `−1 + λ g'(λ e + f)`, and the rate of
return of a small disturbance is `1 − λ g'(λ e + f)`. -/

section Rates

variable {g : ℝ → ℝ} {γ : ℝ}

/-- The linearisation of the added law at one place. -/
theorem added_law_deriv {g' lam f e : ℝ} (hd : HasDerivAt g g' (lam * e + f)) :
    HasDerivAt (fun e => -e + g (lam * e + f)) (-1 + g' * lam) e := by
  have h1 : HasDerivAt (fun e => lam * e + f) lam e := by
    simpa using ((hasDerivAt_id e).const_mul lam).add_const f
  exact (hasDerivAt_id e).neg.add (hd.comp e h1) |>.congr_deriv (by simp)

/-- Under `Response`, a derivative of `g` at `y > 0` is at most `g y / y`. -/
theorem deriv_le_ratio (hg : Response g γ) {y g' : ℝ} (hy : 0 < y) (hd : HasDerivAt g g' y) :
    g' ≤ g y / y := by
  have ht := hd.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  simp only [mem_Ioi] at ht0
  have h1 : g (y + t) / (y + t) < g y / y := hg.sub (mem_Ioi.2 hy) (mem_Ioi.2 (by linarith))
    (by linarith)
  rw [div_lt_iff₀ (by linarith)] at h1
  rw [smul_eq_mul, inv_mul_le_iff₀ ht0]
  have : g y / y * (y + t) = g y + t * (g y / y) := by field_simp
  linarith

/-- At silence, a derivative of a response is its slope `γ`. -/
theorem deriv_zero_eq (hg : Response g γ) {g' : ℝ} (hd : HasDerivAt g g' 0) : g' = γ := by
  have ht := hd.tendsto_slope_zero_right
  simp only [zero_add, hg.zero, sub_zero, smul_eq_mul] at ht
  have : Tendsto (fun t => g t / t) (𝓝[>] 0) (𝓝 g') :=
    ht.congr' (Eventually.of_forall fun t => by show t⁻¹ * g t = g t / t; rw [div_eq_inv_mul])
  exact tendsto_nhds_unique this hg.slope

/-- **Candidate 4, below the switch (one place, f = 0):** if `g` is differentiable at `0`, the
linearisation of the added law at silence is `−1 + γ λ`, so the rate of return is exactly
`1 − γ λ`. -/
theorem rate_at_silence (hg : Response g γ) {g' lam : ℝ} (hd : HasDerivAt g g' 0) :
    HasDerivAt (fun e => -e + g (lam * e + 0)) (-(1 - γ * lam)) 0 := by
  have hd' : HasDerivAt g g' (lam * 0 + 0) := by simpa using hd
  have := added_law_deriv hd'
  rw [deriv_zero_eq hg hd] at this
  exact this.congr_deriv (by ring)

/-- **Candidate 4, the lit state is never linearly unstable (one place, f = 0):** at a positive
state of `e = g(λ e)` where `g` is differentiable, the rate `1 − λ g'` is `≥ 0`. -/
theorem rate_lit_nonneg (hg : Response g γ) {g' lam e : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = g (lam * e)) (hd : HasDerivAt g g' (lam * e)) : 0 ≤ 1 - lam * g' := by
  have h := deriv_le_ratio hg (by positivity) hd
  rw [← hfix] at h
  have : e / (lam * e) = 1 / lam := by field_simp
  rw [this, le_div_iff₀ hl] at h
  linarith

/-- **Candidate 4, a drive caps the slowing (one place):** at a state of `e = g(λ e + f)` with
`f > 0`, `e ≥ 0`, `λ > 0`, where `g` is differentiable, the rate of return is at least
`f / (λ e + f) > 0`, whatever the gain. -/
theorem rate_driven_ge (hg : Response g γ) {g' lam e f : ℝ} (hl : 0 < lam) (he : 0 ≤ e)
    (hf : 0 < f) (hfix : e = g (lam * e + f)) (hd : HasDerivAt g g' (lam * e + f)) :
    f / (lam * e + f) ≤ 1 - lam * g' ∧ 0 < f / (lam * e + f) := by
  have hy : 0 < lam * e + f := by positivity
  have h := deriv_le_ratio hg hy hd
  rw [← hfix] at h
  refine ⟨?_, by positivity⟩
  have h2 : lam * g' ≤ lam * (e / (lam * e + f)) := mul_le_mul_of_nonneg_left h hl.le
  have h3 : lam * (e / (lam * e + f)) = 1 - f / (lam * e + f) := by field_simp; ring
  linarith

/-- **Candidate 4, exact rate for the saturating response (one place, f = 0).** At the lit state
`e⋆ = (K − 1)/λ`, `K = γ λ > 1`, the linearisation of the added law is `−(1 − 1/K)`, so the rate
is `1 − 1/K = ε / (1 + ε)` with `ε = K − 1`: to first order, exactly `ε` (multiple 1). -/
theorem rat_rate_lit {γ lam : ℝ} (hl : 0 < lam) (hK : 1 < γ * lam) :
    HasDerivAt (fun e => -e + ratResp γ (lam * e + 0)) (-(1 - 1 / (γ * lam)))
      ((γ * lam - 1) / lam) := by
  set e0 := (γ * lam - 1) / lam with he0
  have he0p : 0 < e0 := div_pos (by linarith) hl
  have hy : lam * e0 + 0 = γ * lam - 1 := by rw [he0]; field_simp; ring
  -- the smooth formula near y⋆ = K − 1 > 0
  have hsm : HasDerivAt (fun y => γ * y / (1 + y)) (γ / (1 + (lam * e0 + 0)) ^ 2)
      (lam * e0 + 0) := by
    have h1 : (1 + (lam * e0 + 0)) ≠ 0 := by rw [hy]; linarith
    have := ((hasDerivAt_id (lam * e0 + 0)).const_mul γ).div
      ((hasDerivAt_id (lam * e0 + 0)).const_add 1) h1
    convert this using 1
    · funext y; simp
    · simp only [id, mul_one]; field_simp; ring
  have hev : ratResp γ =ᶠ[𝓝 (lam * e0 + 0)] fun y => γ * y / (1 + y) := by
    have : Ioi (0:ℝ) ∈ 𝓝 (lam * e0 + 0) := Ioi_mem_nhds (by rw [hy]; linarith)
    filter_upwards [this] with y hy0
    exact ratResp_of_nonneg (le_of_lt hy0)
  have hd : HasDerivAt (ratResp γ) (γ / (1 + (lam * e0 + 0)) ^ 2) (lam * e0 + 0) :=
    hsm.congr_of_eventuallyEq hev
  have := added_law_deriv hd
  refine this.congr_deriv ?_
  rw [hy]
  have hK0 : γ * lam ≠ 0 := by linarith
  have hl0 : lam ≠ 0 := hl.ne'
  have hγ0 : γ ≠ 0 := by intro h; rw [h, zero_mul] at hK0; exact hK0 rfl
  field_simp
  ring

/-- **Candidate 4, exact rate for tanh (one place, f = 0).** At a positive state of
`m = tanh(K m)` the rate of the added law is exactly `1 − K (1 − m²)`; with
`tanh_state_bounds` it lies between `(K − 1)(3/K² − 1)` and `(K − 1)(3/(K (2 − K)) − 1)`,
both `2 ε (1 + O(ε))`: multiple 2. -/
theorem tanh_rate_lit {K m : ℝ} (hK1 : 1 < K) (hK2 : K < 5 / 4) (hm : 0 < m)
    (hfix : m = Real.tanh (K * m)) :
    HasDerivAt (fun e => -e + Real.tanh (K * e)) (-(1 - K * (1 - m ^ 2))) m ∧
      (K - 1) * (3 / K ^ 2 - 1) ≤ 1 - K * (1 - m ^ 2) ∧
      1 - K * (1 - m ^ 2) ≤ (K - 1) * (3 / (K * (2 - K)) - 1) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hlo, hhi⟩ := tanh_state_bounds hK1 hK2 hm hfix
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun e => K * e) K m := by
      simpa using (hasDerivAt_id m).const_mul K
    have := (hasDerivAt_id m).neg.add ((hasDerivAt_tanh (K * m)).comp m h1)
    refine this.congr_deriv ?_
    rw [one_div_cosh_sq, ← hfix]; simp; ring
  · have : K * (3 * (K - 1) / K ^ 3) ≤ K * m ^ 2 := mul_le_mul_of_nonneg_left hlo hK0.le
    have e : K * (3 * (K - 1) / K ^ 3) = (K - 1) * (3 / K ^ 2) := by field_simp
    nlinarith
  · have h2K : 0 < 2 - K := by linarith
    have : K * m ^ 2 ≤ K * (3 * (K - 1) / (K ^ 2 * (2 - K))) :=
      mul_le_mul_of_nonneg_left hhi hK0.le
    have e : K * (3 * (K - 1) / (K ^ 2 * (2 - K))) = (K - 1) * (3 / (K * (2 - K))) := by
      field_simp
    nlinarith

end Rates

/-! ## 5. Candidate 5 and the hysteresis check: sharpness, continuity, uniqueness -/

section Sharp

variable {X : Type*} [Fintype X] {g : ℝ → ℝ} {γ : ℝ}

/-- With at least two places, irreducibility (the record's `Irreducible`) lights every row. -/
theorem rows_lit_of_irreducible (T : X → X → ℝ) (hirr : SurfaceLoop.Irreducible T)
    (h2 : ∀ x : X, ∃ y, y ≠ x) : ∀ x, ∃ y, 0 < T x y := by
  classical
  intro x
  obtain ⟨y0, hy0⟩ := h2 x
  have hne : (Finset.univ.erase x).Nonempty := ⟨y0, by simp [hy0]⟩
  have hnu : Finset.univ.erase x ≠ Finset.univ := by
    intro h; have := Finset.mem_univ x; rw [← h] at this; simp at this
  obtain ⟨x', hx', y, -, hT⟩ := hirr _ hne hnu
  have : x' = x := by simpa using hx'
  exact ⟨y, this ▸ hT⟩

/-- **The sandwich.** For `T ≥ 0` with a positive characteristic vector `T v = λ v`, `λ > 0`: if
`s v` is pushed up and `S v` pushed down by the undriven loop (`s ≤ S`), there is a state between
them, and **every** positive state lies between them. -/
theorem lit_between (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ) (v : X → ℝ)
    (hv : ∀ x, 0 < v x) (lam : ℝ) (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (hl : 0 < lam)
    (s S : ℝ) (hs : 0 < s) (hsS : s ≤ S) (hlo : ∀ x, s * v x ≤ g (lam * (s * v x)))
    (hhi : ∀ x, g (lam * (S * v x)) ≤ S * v x) :
    (∃ e : X → ℝ, (∀ x, 0 < e x) ∧ loopMap T 0 g e = e) ∧
      ∀ e : X → ℝ, (∀ x, 0 < e x) → loopMap T 0 g e = e → ∀ x, s * v x ≤ e x ∧ e x ≤ S * v x := by
  have hTs : ∀ (c : ℝ) x, ∑ y, T x y * (c * v y) = lam * (c * v x) := fun c x => by
    have : ∑ y, T x y * (c * v y) = c * ∑ y, T x y * v y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, heig x]; ring
  have hΦ := loopMap_mono hT 0 hg.mono
  have hloΦ : (fun x => s * v x) ≤ loopMap T 0 g (fun x => s * v x) := fun x => by
    show s * v x ≤ g (∑ y, T x y * (s * v y) + 0)
    rw [hTs, add_zero]; exact hlo x
  have hhiΦ : loopMap T 0 g (fun x => S * v x) ≤ (fun x => S * v x) := fun x => by
    show g (∑ y, T x y * (S * v y) + 0) ≤ S * v x
    rw [hTs, add_zero]; exact hhi x
  have hle : (fun x => s * v x) ≤ (fun x => S * v x) := fun x =>
    mul_le_mul_of_nonneg_right hsS (hv x).le
  obtain ⟨e', he'lo, he'hi, he'fix⟩ := exists_fixed_between _ hΦ _ _ hloΦ hhiΦ hle
  have he'pos : ∀ x, 0 < e' x := fun x => lt_of_lt_of_le (mul_pos hs (hv x)) (he'lo x)
  have hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < (0 : X → ℝ) x := by
    intro x; left
    by_contra hc
    push Not at hc
    have h0 : ∑ y, T x y * v y = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [le_antisymm (hc y) (hT x y), zero_mul]
    have := heig x
    rw [h0] at this
    nlinarith [mul_pos hl (hv x)]
  refine ⟨⟨e', he'pos, he'fix⟩, fun e he hfix x => ?_⟩
  have := fixed_unique T hT 0 (fun _ => le_rfl) hg hrow e e' he he'pos hfix he'fix
  rw [this]
  exact ⟨he'lo x, he'hi x⟩

/-- **Candidate 2(a), many places, the order law, rigorously.** Suppose the response bends at
first order near zero: `γ − c₂ y ≤ g(y)/y ≤ γ − c₁ y` on `0 < y < δ` (`0 < c₁ ≤ c₂`); `T v = λ v`
with `v > 0`, `vmin ≤ v ≤ vmax`; `ε = γ λ − 1`. Then for any `0 < s`, `S` with
`c₂ λ² vmax s ≤ ε ≤ c₁ λ² vmin S` and `λ S vmax < δ`, every positive state lies between `s v` and
`S v` (and one exists). Taking `s = ε / (c₂ λ² vmax)`, `S = ε / (c₁ λ² vmin)`: the lit pattern is of
order `ε`. -/
theorem lit_order_one (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ)
    (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ) (heig : ∀ x, ∑ y, T x y * v y = lam * v x)
    (hl : 0 < lam) (c₁ c₂ δ : ℝ) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hbend : ∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y)
    (vmin vmax : ℝ) (hvmin0 : 0 < vmin) (hvmin : ∀ x, vmin ≤ v x) (hvmax : ∀ x, v x ≤ vmax)
    (s S : ℝ) (hs : 0 < s) (hslo : c₂ * lam ^ 2 * vmax * s ≤ γ * lam - 1)
    (hShi : γ * lam - 1 ≤ c₁ * lam ^ 2 * vmin * S) (hSδ : lam * S * vmax < δ) :
    (∃ e : X → ℝ, (∀ x, 0 < e x) ∧ loopMap T 0 g e = e) ∧
      ∀ e : X → ℝ, (∀ x, 0 < e x) → loopMap T 0 g e = e → ∀ x, s * v x ≤ e x ∧ e x ≤ S * v x := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨⟨fun _ => 0, fun x => (IsEmpty.false x).elim, funext fun x => (IsEmpty.false x).elim⟩,
      fun _ _ _ x => (IsEmpty.false x).elim⟩
  have hvv : vmin ≤ vmax := (hvmin x0).trans (hvmax x0)
  have hvmax0 : 0 < vmax := lt_of_lt_of_le hvmin0 hvv
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hl2 : 0 < lam ^ 2 := by positivity
  have hsS : s ≤ S := by
    have h1 : c₁ * vmin ≤ c₂ * vmax := mul_le_mul hc12 hvv hvmin0.le hc2.le
    have h2 : c₂ * lam ^ 2 * vmax * s ≤ c₁ * lam ^ 2 * vmin * S := hslo.trans hShi
    by_contra hc; push Not at hc
    have : c₁ * lam ^ 2 * vmin * S < c₂ * lam ^ 2 * vmax * s := by
      have a1 : c₁ * lam ^ 2 * vmin * S < c₁ * lam ^ 2 * vmin * s :=
        mul_lt_mul_of_pos_left hc (by positivity)
      have a2 : c₁ * lam ^ 2 * vmin * s ≤ c₂ * lam ^ 2 * vmax * s := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hl2.le hs.le)
        nlinarith
      linarith
    linarith
  have hS0 : 0 < S := lt_of_lt_of_le hs hsS
  refine lit_between T hT hg v hv lam heig hl s S hs hsS (fun x => ?_) (fun x => ?_)
  · -- lower: y = λ s v x
    set y := lam * (s * v x) with hy
    have hy0 : 0 < y := by have := hv x; positivity
    have hyδ : y < δ := by
      have : y ≤ lam * S * vmax := by
        rw [hy]
        have := mul_le_mul hsS (hvmax x) (hv x).le hS0.le
        nlinarith
      linarith
    have hb := (hbend y hy0 hyδ).1
    rw [le_div_iff₀ hy0] at hb
    have hcy : c₂ * y * lam ≤ γ * lam - 1 := by
      have : c₂ * y * lam = c₂ * lam ^ 2 * s * v x := by rw [hy]; ring
      rw [this]
      have : c₂ * lam ^ 2 * s * v x ≤ c₂ * lam ^ 2 * s * vmax :=
        mul_le_mul_of_nonneg_left (hvmax x) (by positivity)
      nlinarith
    have : s * v x = y / lam := by rw [hy]; field_simp
    rw [this, div_le_iff₀ hl]
    nlinarith
  · -- upper: y = λ S v x
    set y := lam * (S * v x) with hy
    have hy0 : 0 < y := by have := hv x; positivity
    have hyδ : y < δ := by
      have : y ≤ lam * S * vmax := by
        rw [hy]; have := mul_le_mul_of_nonneg_left (hvmax x) (mul_nonneg hl.le hS0.le)
        nlinarith
      linarith
    have hb := (hbend y hy0 hyδ).2
    rw [div_le_iff₀ hy0] at hb
    have hcy : γ * lam - 1 ≤ c₁ * y * lam := by
      have : c₁ * y * lam = c₁ * lam ^ 2 * S * v x := by rw [hy]; ring
      rw [this]
      have : c₁ * lam ^ 2 * S * vmin ≤ c₁ * lam ^ 2 * S * v x :=
        mul_le_mul_of_nonneg_left (hvmin x) (by positivity)
      nlinarith
    have : S * v x = y / lam := by rw [hy]; field_simp
    rw [this, le_div_iff₀ hl]
    nlinarith

/-- **Candidate 2(b), many places, the order law.** The same with a response flat to second order
and bending at third: `γ − c₂ y² ≤ g(y)/y ≤ γ − c₁ y²` on `0 < y < δ`. For `0 < s ≤ S` with
`c₂ λ³ vmax² s² ≤ ε ≤ c₁ λ³ vmin² S²` and `λ S vmax < δ`, every positive state lies between `s v`
and `S v`. Taking `s = √(ε / (c₂ λ³ vmax²))`, `S = √(ε / (c₁ λ³ vmin²))`: order `√ε`. -/
theorem lit_order_two (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ)
    (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ) (heig : ∀ x, ∑ y, T x y * v y = lam * v x)
    (hl : 0 < lam) (c₁ c₂ δ : ℝ) (hc1 : 0 < c₁)
    (hbend : ∀ y, 0 < y → y < δ → γ - c₂ * y ^ 2 ≤ g y / y ∧ g y / y ≤ γ - c₁ * y ^ 2)
    (vmin vmax : ℝ) (hvmin0 : 0 < vmin) (hvmin : ∀ x, vmin ≤ v x) (hvmax : ∀ x, v x ≤ vmax)
    (s S : ℝ) (hs : 0 < s) (hsS : s ≤ S) (hslo : c₂ * lam ^ 3 * vmax ^ 2 * s ^ 2 ≤ γ * lam - 1)
    (hShi : γ * lam - 1 ≤ c₁ * lam ^ 3 * vmin ^ 2 * S ^ 2) (hSδ : lam * S * vmax < δ) :
    (∃ e : X → ℝ, (∀ x, 0 < e x) ∧ loopMap T 0 g e = e) ∧
      ∀ e : X → ℝ, (∀ x, 0 < e x) → loopMap T 0 g e = e → ∀ x, s * v x ≤ e x ∧ e x ≤ S * v x := by
  have hS0 : 0 < S := lt_of_lt_of_le hs hsS
  refine lit_between T hT hg v hv lam heig hl s S hs hsS (fun x => ?_) (fun x => ?_)
  · set y := lam * (s * v x) with hy
    have hvx := hv x
    have hy0 : 0 < y := by positivity
    have hyS : y ≤ lam * S * vmax := by
      rw [hy]; have := mul_le_mul hsS (hvmax x) hvx.le hS0.le; nlinarith
    have hb := (hbend y hy0 (lt_of_le_of_lt hyS hSδ)).1
    rw [le_div_iff₀ hy0] at hb
    have hc2 : 0 ≤ c₂ := by
      by_contra hc; push Not at hc
      -- then the lower bound exceeds γ, contradicting g y / y < γ
      have h1 := hg.lt_slope hy0
      nlinarith [mul_pos (mul_pos hy0 hy0) hy0]
    have hcy : c₂ * y ^ 2 * lam ≤ γ * lam - 1 := by
      have : c₂ * y ^ 2 * lam = c₂ * lam ^ 3 * s ^ 2 * v x ^ 2 := by rw [hy]; ring
      rw [this]
      have hv2 : v x ^ 2 ≤ vmax ^ 2 := pow_le_pow_left₀ hvx.le (hvmax x) 2
      have : c₂ * lam ^ 3 * s ^ 2 * v x ^ 2 ≤ c₂ * lam ^ 3 * s ^ 2 * vmax ^ 2 :=
        mul_le_mul_of_nonneg_left hv2 (by positivity)
      nlinarith
    have : s * v x = y / lam := by rw [hy]; field_simp
    rw [this, div_le_iff₀ hl]
    nlinarith
  · set y := lam * (S * v x) with hy
    have hvx := hv x
    have hy0 : 0 < y := by positivity
    have hyS : y ≤ lam * S * vmax := by
      rw [hy]; have := mul_le_mul_of_nonneg_left (hvmax x) (mul_nonneg hl.le hS0.le); nlinarith
    have hb := (hbend y hy0 (lt_of_le_of_lt hyS hSδ)).2
    rw [div_le_iff₀ hy0] at hb
    have hcy : γ * lam - 1 ≤ c₁ * y ^ 2 * lam := by
      have : c₁ * y ^ 2 * lam = c₁ * lam ^ 3 * S ^ 2 * v x ^ 2 := by rw [hy]; ring
      rw [this]
      have hv2 : vmin ^ 2 ≤ v x ^ 2 := pow_le_pow_left₀ hvmin0.le (hvmin x) 2
      have : c₁ * lam ^ 3 * S ^ 2 * vmin ^ 2 ≤ c₁ * lam ^ 3 * S ^ 2 * v x ^ 2 :=
        mul_le_mul_of_nonneg_left hv2 (by positivity)
      nlinarith
    have : S * v x = y / lam := by rw [hy]; field_simp
    rw [this, le_div_iff₀ hl]
    nlinarith

/-- **Candidate 5: the size is continuous at the switch, for every response in the class (one
place).** For every `δ > 0` there is `η > 0` such that whenever `1 < γ λ < 1 + η`, every positive
state of `e = g(λ e)` has `λ e < δ`. No jump at the switch. -/
theorem onset_continuous (hg : Response g γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ lam e : ℝ, 1 < γ * lam → γ * lam < 1 + η → 0 < e → e = g (lam * e) →
      lam * e < δ := by
  have hγ := hg.slope_nonneg
  have hhδ : g δ / δ < γ := by rw [div_lt_iff₀ hδ]; linarith [hg.lt_slope hδ, mul_comm γ δ]
  have hpos : 0 < g δ / δ := div_pos (hg.pos hδ) hδ
  have hη : 1 < γ / (g δ / δ) := by rw [lt_div_iff₀ hpos]; linarith
  refine ⟨γ / (g δ / δ) - 1, by linarith, ?_⟩
  intro lam e hK1 hK2 he hfix
  have hl : 0 < lam := by
    by_contra hc; push Not at hc; nlinarith
  by_contra hc
  push Not at hc
  have hy : 0 < lam * e := by positivity
  have h1 : g (lam * e) / (lam * e) ≤ g δ / δ := by
    rcases hc.lt_or_eq with h | h
    · exact (hg.sub (mem_Ioi.2 hδ) (mem_Ioi.2 hy) h).le
    · rw [← h]
  rw [← hfix] at h1
  have h2 : e / (lam * e) = 1 / lam := by field_simp
  rw [h2] at h1
  -- 1/λ ≤ g δ / δ  ⇒  γ / (g δ / δ) ≤ γ λ
  have h3 : γ / (g δ / δ) ≤ γ * lam := by
    rw [div_le_iff₀ hpos]
    have : 1 ≤ lam * (g δ / δ) := by rw [div_le_iff₀ hl] at h1; linarith
    nlinarith
  linarith

/-- **The hysteresis check.** With at least two places and `T` irreducible, for any drive
`f ≥ 0` the loop has at most one non-zero non-negative state (from the record's `state_unique`,
with the rows lit by irreducibility). So two distinct lit states never coexist. -/
theorem at_most_one_lit (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : Response g γ) (hirr : SurfaceLoop.Irreducible T)
    (h2 : ∀ x : X, ∃ y, y ≠ x) (e e' : X → ℝ) (he : ∀ x, 0 ≤ e x) (he' : ∀ x, 0 ≤ e' x)
    (hne : e ≠ 0) (hne' : e' ≠ 0) (hfe : loopMap T f g e = e) (hfe' : loopMap T f g e' = e') :
    e = e' :=
  state_unique T hT f hf hg hirr (fun x => Or.inl (rows_lit_of_irreducible T hirr h2 x))
    e e' he he' hne hne' hfe hfe'

end Sharp

end

end ObeliskV1.TheoristCheck.T1

-- the record's own theorems this check cites (C-044, `Obelisk/SurfaceLoop.lean`)
