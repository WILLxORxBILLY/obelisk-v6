import ObeliskV6.Analysis.V1.InteriorStore

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CoupledMemory.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A hardening patch coupled to one answering place: three resting states
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code session e13cf057, alpha-trion, 2026-11-11), **tracker #160**.
Results: `records/runs/20261111-formal-edition/CoupledMemory-RESULTS.md`. In the build root since
2026-11-13 (`Obelisk.lean` imports it as a module the trunk uses, tracker #211; outside it before):
`lake build` builds it, as does `lake build ObeliskV1.CoupledMemory`; axioms in
`check/CoupledMemoryAxioms.lean`.

Source of the statements: the worked example of the research session on branch
`claude/activation-l2-answer-0de6a4`, `records/runs/20261111-surface-questions/` (`FINDINGS.md`
section 2, `interactions.md` point 1, `coupled_example.py`, `coupled_example.out`), read only.
It answers `theory/conjectures/C-045-the-interiors-store.md` item 3
(`InteriorStore.second_rest_needs_softening`), which is about one patch under a fixed light.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. None of the laws is
approved by Will. The patch law is `InteriorStore.plainRate` (C-045 item 1, itself unapproved);
the place's answer `γ b / (1 + b)` (extended by its value at `0` for `b < 0`, through
`InteriorStore.hypHard`) is the research session's choice of a response [the owner's words; kept in the source repository]
(C-044's places answering what comes back); the rule `e' = τ (answer - e)` for how the place
moves in time is the research session's addition (C-044 gives only the resting equation). The
assumptions that the light on the patch is all the place sends, that everything sent back returns
to it, and that the place is supplied from outside with exactly what the patch takes in, are the
example's, not the theory's. Every theorem is a research consequence with proof status only. No
definition is motivated by Canonicle or any other application. Activation (L2) is not used.

## Before and after, in plain words

Before (C-045 item 3): one patch under a light that does not answer it. If the share it sends
back never falls as it fills, it has exactly one resting state, reached from everywhere; history
is forgotten. After: let the light be what one place sends, and let the place send more when more
comes back. The same patch, still only hardening, now has three resting states: silent (nothing
sent, nothing stored), a divide (`ρ = 2/5, e = 1/2`), and lit (`ρ = 2/3, e = 3/2`). Silent and lit
each hold every run that starts close enough; the divide does not: arbitrarily close to it there
are starts that fall to silence and starts that climb to the lit state. The surviving shape is no
longer one point per light level but two basins separated at the divide. The general reason: the
amount taken in, `(1 - ρ) e`, rises with the store when the light rises with it, which is what a
softening share would do under a fixed light.

Solutions are encoded as functions with a derivative at every time `t ≥ 0`; existence of
solutions is not proved, every statement is about whatever run is given.
-/

namespace ObeliskV1.CoupledMemory

open Real Set Filter Topology
open ObeliskV1.InteriorStore

noncomputable section

/-! ## 1. The example and its three resting states -/

/-- ADDED candidate encoding, adopts nothing. **The place's answer** to what comes back, `b`:
`γ b / (1 + b)` for `b ≥ 0`, and `0` for `b < 0` (the extension of `hypHard`). Hypothesis: the
place's sending saturates in what comes back, with slope `γ` at zero. Test: the sending against
what comes back is a saturating curve through the origin. -/
def answer (γ b : ℝ) : ℝ := γ * hypHard 1 b

theorem answer_of_pos {γ b : ℝ} (hb : 0 ≤ b) : answer γ b = γ * b / (b + 1) := by
  unfold answer; rw [hypHard_of_nonneg hb]; ring

theorem answer_of_nonpos {γ b : ℝ} (hb : b ≤ 0) : answer γ b = 0 := by
  unfold answer hypHard; rw [max_eq_right hb]; simp

theorem answer_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (b : ℝ) : 0 ≤ answer γ b :=
  mul_nonneg hγ (hypHard_mem one_pos b).1

theorem answer_lt {γ : ℝ} (hγ : 0 < γ) (b : ℝ) : answer γ b < γ := by
  have := (hypHard_mem one_pos b).2
  unfold answer; nlinarith

theorem answer_le_mul {γ : ℝ} (hγ : 0 ≤ γ) (b : ℝ) : answer γ b ≤ γ * |b| := by
  rcases le_total b 0 with hb | hb
  · rw [answer_of_nonpos hb]; positivity
  · rw [answer_of_pos hb, abs_of_nonneg hb, div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (mul_nonneg hγ hb) hb]

theorem answer_continuous (γ : ℝ) : Continuous (answer γ) :=
  continuous_const.mul (hypHard_continuous one_pos)

/-- ADDED candidate encoding, adopts nothing. **How the place moves** (the research session's
addition): it relaxes toward its answer to what comes back, `b = ρ e`, at rate `τ > 0`.
Hypothesis: the place's sending follows its answer with a lag. Test: at fixed return the sending
relaxes exponentially to the answer. -/
def placeRate (τ γ ρ e : ℝ) : ℝ := τ * (answer γ (ρ * e) - e)

/-- ADDED candidate encoding, adopts nothing. **The example's patch**: `InteriorStore.plainRate`
with `κ = 1`, `λ = 3/4`, light `e` (what the place sends). -/
def patchE (ρ e : ℝ) : ℝ := plainRate 1 e (3 / 4) ρ

/-- ADDED candidate encoding, adopts nothing. **The example's place**, `γ = 3`, divided by `τ`. -/
def placeE (ρ e : ℝ) : ℝ := answer 3 (ρ * e) - e

theorem patchE_eq (ρ e : ℝ) : patchE ρ e = (1 - ρ) * e - 3 / 4 * ρ := by
  unfold patchE plainRate; ring

/-- **Result 1: exactly three resting states, with their exact values.** Over the whole plane
(any `ρ`, any `e`), the patch and the place are both at rest exactly at silent `(0, 0)`, the
divide `(2/5, 1/2)` and lit `(2/3, 3/2)`. -/
theorem example_rest_iff (ρ e : ℝ) :
    (patchE ρ e = 0 ∧ placeE ρ e = 0) ↔
      (ρ = 0 ∧ e = 0) ∨ (ρ = 2 / 5 ∧ e = 1 / 2) ∨ (ρ = 2 / 3 ∧ e = 3 / 2) := by
  rw [patchE_eq]
  unfold placeE
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (ρ * e) 0 with hb | hb
    · rw [answer_of_nonpos hb] at h2
      have he : e = 0 := by linarith
      subst he
      left; constructor <;> linarith
    · rw [answer_of_pos hb.le] at h2
      have hd : ρ * e + 1 ≠ 0 := by linarith
      have h3 : 3 * (ρ * e) = e * (ρ * e + 1) := by
        field_simp at h2; linarith
      have he : e ≠ 0 := by rintro rfl; simp at hb
      have h4 : 3 * ρ = ρ * e + 1 := by
        apply mul_left_cancel₀ he; linarith
      have h5 : e = 15 / 4 * ρ - 1 := by nlinarith
      subst h5
      have h6 : (ρ - 2 / 5) * (ρ - 2 / 3) = 0 := by nlinarith
      rcases mul_eq_zero.1 h6 with h | h
      · right; left; constructor <;> linarith
      · right; right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [answer_of_nonpos]
    · rw [answer_of_pos (by norm_num)]; norm_num
    · rw [answer_of_pos (by norm_num)]; norm_num


/-- The same with the place's rate itself, for any `τ ≠ 0`. -/
theorem example_rest_iff' {τ : ℝ} (hτ : τ ≠ 0) (ρ e : ℝ) :
    (patchE ρ e = 0 ∧ placeRate τ 3 ρ e = 0) ↔
      (ρ = 0 ∧ e = 0) ∨ (ρ = 2 / 5 ∧ e = 1 / 2) ∨ (ρ = 2 / 3 ∧ e = 3 / 2) := by
  rw [← example_rest_iff]
  unfold placeRate placeE
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (mul_eq_zero.1 h2).resolve_left hτ⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, mul_zero]⟩

/-- **The general family (`κ, λ > 0`, `γ ≥ 1`).** Every resting state of the patch `plainRate κ`
under the light `e`, with the place answering `γ b / (1 + b)`, is either silent or has `e > 0`
on the quadratic `κ e² - κ (γ - 1) e + λ = 0` with `ρ (κ e + λ) = κ e`; and every such point is a
resting state. -/
theorem general_rest_iff {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ) (ρ e : ℝ) :
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e) ↔
      (ρ = 0 ∧ e = 0) ∨
        (0 < e ∧ κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 ∧ ρ * (κ * e + lam) = κ * e) := by
  unfold plainRate
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (ρ * e) 0 with hb | hb
    · rw [answer_of_nonpos hb] at h2
      subst h2
      left; refine ⟨?_, rfl⟩
      have : lam * ρ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hl.ne'
    · rw [answer_of_pos hb.le] at h2
      have hd : ρ * e + 1 ≠ 0 := by linarith
      have he : e ≠ 0 := by rintro rfl; simp at hb
      have h3 : γ * (ρ * e) = e * (ρ * e + 1) := by rw [div_eq_iff hd] at h2; linarith
      have h4 : ρ * (γ - e) = 1 := by
        apply mul_left_cancel₀ he; linarith
      have h5 : ρ * (κ * e + lam) = κ * e := by linarith
      have hq : κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 := by
        have : κ * e * (γ - e) = κ * e + lam := by
          calc κ * e * (γ - e) = ρ * (κ * e + lam) * (γ - e) := by rw [h5]
            _ = (κ * e + lam) * (ρ * (γ - e)) := by ring
            _ = κ * e + lam := by rw [h4, mul_one]
        linarith
      right
      refine ⟨?_, hq, h5⟩
      by_contra hneg; push Not at hneg
      have hlt : e < 0 := lt_of_le_of_ne hneg he
      nlinarith [mul_nonneg hκ.le (sq_nonneg e), mul_nonneg (mul_nonneg hκ.le (by linarith : 0 ≤ γ - 1)) (by linarith : 0 ≤ -e)]
  · rintro (⟨rfl, rfl⟩ | ⟨he, hq, hρ⟩)
    · simp [answer_of_nonpos]
    · have hρ' : ρ = κ * e / (κ * e + lam) := by
        rw [eq_div_iff (by positivity)]; exact hρ
      have hρpos : 0 < ρ := by rw [hρ']; positivity
      have hb : 0 < ρ * e := mul_pos hρpos he
      refine ⟨by linarith, ?_⟩
      rw [answer_of_pos hb.le, div_eq_iff (by linarith)]
      have h4 : ρ * (γ - e) = 1 := by
        have : (κ * e + lam) * (ρ * (γ - e)) = (κ * e + lam) * 1 := by
          have : κ * e * (γ - e) = κ * e + lam := by linarith
          calc (κ * e + lam) * (ρ * (γ - e)) = ρ * (κ * e + lam) * (γ - e) := by ring
            _ = κ * e * (γ - e) := by rw [hρ]
            _ = (κ * e + lam) * 1 := by rw [this, mul_one]
        exact mul_left_cancel₀ (by positivity) this
      nlinarith

/-- **Two non-silent resting states exactly when the gain exceeds `1` by enough.** For `κ, λ > 0`
and `γ > 1` with `(γ - 1)² > 4 λ / κ`, the quadratic has the two roots
`((γ - 1) ± √((γ - 1)² - 4λ/κ)) / 2`, both positive and distinct. -/
theorem general_two_roots {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 < γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) :
    let q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    0 < ((γ - 1) - q) / 2 ∧ ((γ - 1) - q) / 2 < ((γ - 1) + q) / 2 ∧
      κ * (((γ - 1) - q) / 2) ^ 2 - κ * (γ - 1) * (((γ - 1) - q) / 2) + lam = 0 ∧
      κ * (((γ - 1) + q) / 2) ^ 2 - κ * (γ - 1) * (((γ - 1) + q) / 2) + lam = 0 := by
  intro q
  have hD0 : 0 < (γ - 1) ^ 2 - 4 * lam / κ := by linarith
  have hq2 : q ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt hD0.le
  have hq0 : 0 < q := Real.sqrt_pos.2 hD0
  have hlk : 0 < 4 * lam / κ := by positivity
  have hqlt : q < γ - 1 := by
    have : q ^ 2 < (γ - 1) ^ 2 := by linarith
    nlinarith
  have hk : κ * (4 * lam / κ) = 4 * lam := by field_simp
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith [hq2, hk]

/-! ## 2. Which are stable -/


theorem answer_hasDerivAt {γ b : ℝ} (hb : 0 < b) :
    HasDerivAt (answer γ) (γ / (b + 1) ^ 2) b := by
  have h : HasDerivAt (fun x => γ * x / (x + 1)) (γ / (b + 1) ^ 2) b := by
    have hd : b + 1 ≠ 0 := by linarith
    have := ((hasDerivAt_id' b).const_mul γ).div ((hasDerivAt_id' b).add_const 1) hd
    convert this using 1; field_simp; ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hb] with x hx
  exact answer_of_pos hx.le

/-- Jacobian entries of the example at a point with `ρ e > 0`: row one is the patch, row two the
place (its rate, including the factor `τ`). Tools only. -/
def j11 (_ρ e : ℝ) : ℝ := -e - 3 / 4
def j12 (ρ _e : ℝ) : ℝ := 1 - ρ
def j21 (τ ρ e : ℝ) : ℝ := τ * (3 * e / (ρ * e + 1) ^ 2)
def j22 (τ ρ e : ℝ) : ℝ := τ * (3 * ρ / (ρ * e + 1) ^ 2 - 1)

theorem patchE_hasDerivAt_ρ (ρ e : ℝ) : HasDerivAt (fun x => patchE x e) (j11 ρ e) ρ := by
  have := (((hasDerivAt_id' ρ).const_sub 1).mul_const e).sub ((hasDerivAt_id' ρ).const_mul (3/4 : ℝ))
  simp only [patchE_eq, j11]; convert this using 1; ring

theorem patchE_hasDerivAt_e (ρ e : ℝ) : HasDerivAt (fun y => patchE ρ y) (j12 ρ e) e := by
  have := ((hasDerivAt_id' e).const_mul (1 - ρ)).sub_const (3 / 4 * ρ)
  simp only [patchE_eq, j12]; convert this using 1; ring

theorem placeRate_hasDerivAt_ρ {τ ρ e : ℝ} (hb : 0 < ρ * e) :
    HasDerivAt (fun x => placeRate τ 3 x e) (j21 τ ρ e) ρ := by
  have h1 : HasDerivAt (fun x => x * e) e ρ := by simpa using (hasDerivAt_id' ρ).mul_const e
  have := (((answer_hasDerivAt (γ := 3) hb).comp ρ h1).sub_const e).const_mul τ
  unfold placeRate j21; convert this using 1
  · funext x; simp [mul_comm]
  · ring

theorem placeRate_hasDerivAt_e {τ ρ e : ℝ} (hb : 0 < ρ * e) :
    HasDerivAt (fun y => placeRate τ 3 ρ y) (j22 τ ρ e) e := by
  have h1 : HasDerivAt (fun y => ρ * y) ρ e := by simpa using (hasDerivAt_id' e).const_mul ρ
  have := (((answer_hasDerivAt (γ := 3) hb).comp e h1).sub (hasDerivAt_id' e)).const_mul τ
  unfold placeRate j22; convert this using 1
  · funext y; simp [Function.comp_def]
  · ring

/-- At the silent state the place's rate has partial derivatives `0` (in `ρ`) and `-τ` (in `e`):
along each axis `ρ e = 0`, so the answer vanishes. -/
theorem silent_partials (τ : ℝ) :
    HasDerivAt (fun x => placeRate τ 3 x 0) 0 0 ∧ HasDerivAt (fun y => placeRate τ 3 0 y) (-τ) 0 := by
  constructor
  · have : (fun x => placeRate τ 3 x 0) = fun _ => 0 := by
      funext x; simp [placeRate, answer_of_nonpos]
    rw [this]; exact hasDerivAt_const _ _
  · have : (fun y => placeRate τ 3 0 y) = fun y => -τ * y := by
      funext y; simp [placeRate, answer_of_nonpos]
    rw [this]; simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-τ)

/-- **Linearisation signs, all three states, every `τ > 0`.** Silent: the Jacobian is upper
triangular with eigenvalues `-3/4` and `-τ`. Lit: trace `< 0`, determinant `3τ/4 > 0`, both
eigenvalues have negative real part. Divide: determinant `-5τ/12 < 0`, one positive and one
negative real eigenvalue (a saddle). -/
theorem lit_trace_det {τ : ℝ} (hτ : 0 < τ) :
    j11 (2/3) (3/2) + j22 τ (2/3) (3/2) < 0 ∧
      j11 (2/3) (3/2) * j22 τ (2/3) (3/2) - j12 (2/3) (3/2) * j21 τ (2/3) (3/2) = 3 * τ / 4 := by
  unfold j11 j12 j21 j22; constructor <;> norm_num <;> nlinarith

theorem divide_det (τ : ℝ) :
    j11 (2/5) (1/2) * j22 τ (2/5) (1/2) - j12 (2/5) (1/2) * j21 τ (2/5) (1/2) = -(5 * τ / 12) := by
  unfold j11 j12 j21 j22; norm_num; ring

/-- At the divide the Jacobian has a positive eigenvalue: `μ = (tr + √(tr² - 4 det))/2 > 0`. -/
theorem divide_saddle {τ : ℝ} (hτ : 0 < τ) :
    ∃ μ > 0, ∃ ν < 0, ∀ z : ℝ,
      (z - μ) * (z - ν) = z ^ 2 - (j11 (2/5) (1/2) + j22 τ (2/5) (1/2)) * z +
        (j11 (2/5) (1/2) * j22 τ (2/5) (1/2) - j12 (2/5) (1/2) * j21 τ (2/5) (1/2)) := by
  rw [divide_det]
  set T := j11 (2/5) (1/2) + j22 τ (2/5) (1/2)
  have hD : 0 ≤ T ^ 2 + 4 * (5 * τ / 12) := by positivity
  set q := Real.sqrt (T ^ 2 + 4 * (5 * τ / 12))
  have hq : q ^ 2 = T ^ 2 + 4 * (5 * τ / 12) := Real.sq_sqrt hD
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hTq : |T| < q := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(T + q) / 2, by linarith [neg_abs_le T], (T - q) / 2, by linarith [le_abs_self T],
    fun z => ?_⟩
  nlinarith [hq]

/-! ### Attracting neighbourhoods (silent and lit)

Plain words. Start the pair close enough to silence (or to the lit state): it returns, and a
weighted squared distance shrinks at least exponentially. "Close enough" is explicit:
`ρ² + e²/τ < min(1/400, 1/(400τ))` at silence, the same with `1/10000` around the lit state. -/

/-- ADDED candidate encoding, adopts nothing. **A run of the example**: the patch follows
`patchE`, the place `placeRate τ 3`, at every time `t ≥ 0`. Hypothesis: as for the two laws.
Existence of runs is not proved. -/
def IsRun (τ : ℝ) (ρ e : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt ρ (patchE (ρ t) (e t)) t ∧ HasDerivAt e (placeRate τ 3 (ρ t) (e t)) t

/-- Barrier form of a Lyapunov decay. -/
theorem lyap_decay {V V' : ℝ → ℝ} {r c : ℝ} (hc : 0 < c)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hloc : ∀ t, 0 ≤ t → V t < r → V' t ≤ -(2 * c) * V t) (h0 : V 0 < r) :
    ∀ t, 0 ≤ t → V t ≤ V 0 * exp (-c * t) := by
  intro T hT
  have hV0 := hnn 0 le_rfl
  apply le_of_forall_pos_le_add
  intro ε hε
  set ε' := min ε ((r - V 0) / 2) with hε'
  have hε'p : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'r : ε' ≤ (r - V 0) / 2 := min_le_right _ _
  have key : ∀ x ∈ Icc 0 T, V x ≤ (V 0 + ε') * exp (-c * x) := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := V')
      (B' := fun x => (V 0 + ε') * (exp (-c * x) * (-c)))
      (fun x hx => (hV x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hV x hx.1).hasDerivWithinAt) (by simp; linarith)
      (fun x => by
        have := ((hasDerivAt_id' x).const_mul (-c)).exp.const_mul (V 0 + ε')
        convert this using 1; ring)
      (fun x hx hEq => ?_)
    have he1 : exp (-c * x) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx.1])
    have hepos : 0 < exp (-c * x) := exp_pos _
    have hB : 0 < (V 0 + ε') * exp (-c * x) := mul_pos (by linarith) hepos
    have hlt : V x < r := by
      rw [hEq]; nlinarith
    have := hloc x hx.1 hlt
    rw [hEq] at this
    nlinarith
  have h := key T ⟨hT, le_rfl⟩
  have he1 : exp (-c * T) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hepos : 0 < exp (-c * T) := exp_pos _
  nlinarith

theorem tendsto_zero_of_sq_le {x V : ℝ → ℝ} (hV : Tendsto V atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, x t ^ 2 ≤ V t) : Tendsto x atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => x t ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) h hV
  have h3 : Tendsto (fun t => Real.sqrt (x t ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using this
  simp only [Real.sqrt_sq_eq_abs] at h3
  exact (tendsto_zero_iff_abs_tendsto_zero x).2 h3

theorem exp_decay_tendsto {a c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => a * exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => exp (-(c * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have := h1.const_mul a
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  ring_nf

/-- Weighted squared distance to the silent state (a tool). -/
def silentV (τ ρ e : ℝ) : ℝ := ρ ^ 2 + e ^ 2 / τ

theorem silent_pointwise {ρ e A : ℝ} (hρ : |ρ| ≤ 1 / 20) (he : |e| ≤ 1 / 20)
    (hA0 : 0 ≤ A) (hA : A ≤ 3 * |ρ * e|) :
    2 * ρ * ((1 - ρ) * e - 3 / 4 * ρ) + 2 * e * (A - e) ≤ -(1 / 2) * (ρ ^ 2 + e ^ 2) := by
  have h1 : 2 * e * A ≤ 3 / 10 * e ^ 2 := by
    have : e * A ≤ |e| * A := mul_le_mul_of_nonneg_right (le_abs_self e) hA0
    have h2 : |e| * A ≤ |e| * (3 * |ρ * e|) := mul_le_mul_of_nonneg_left hA (abs_nonneg e)
    rw [abs_mul] at h2
    have h3 : |e| * (3 * (|ρ| * |e|)) ≤ 3 / 20 * e ^ 2 := by
      have := sq_abs e
      nlinarith [abs_nonneg e, abs_nonneg ρ]
    linarith
  have h4 : -(2 * ρ ^ 2 * e) ≤ 1 / 10 * ρ ^ 2 := by
    have : -e ≤ 1 / 20 := by linarith [neg_abs_le e]
    nlinarith [sq_nonneg ρ]
  nlinarith [sq_nonneg (ρ - e), sq_nonneg (3 * ρ - 4 * e)]

/-- **Result 2: silence is attracting.** For every `τ > 0`, a run that starts within the
explicit neighbourhood stays in it and tends to `(0, 0)`, with an exponential bound. -/
theorem silent_attracting {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (h0 : silentV τ (ρ 0) (e 0) < min (1 / 400) (1 / (400 * τ))) :
    ∃ c > 0, (∀ t, 0 ≤ t → silentV τ (ρ t) (e t) ≤ silentV τ (ρ 0) (e 0) * exp (-c * t)) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) := by
  set m := min 1 τ with hm
  have hm0 : 0 < m := lt_min one_pos hτ
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmτ : m ≤ τ := min_le_right _ _
  refine ⟨m / 4, by positivity, ?_⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => silentV τ (ρ t) (e t))
      (2 * ρ t * patchE (ρ t) (e t) + 2 * e t * placeRate τ 3 (ρ t) (e t) / τ) t := by
    intro t ht
    have h1 := ((hrun t ht).1.pow 2).add (((hrun t ht).2.pow 2).div_const τ)
    unfold silentV; convert h1 using 1; simp
  have hnn : ∀ t, 0 ≤ t → 0 ≤ silentV τ (ρ t) (e t) := fun t _ => by
    unfold silentV; positivity
  have hdec := lyap_decay (c := m / 4) (r := min (1 / 400) (1 / (400 * τ))) (by positivity) hV hnn
    (fun t ht hlt => by
      have hr1 : silentV τ (ρ t) (e t) < 1 / 400 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hr2 : silentV τ (ρ t) (e t) < 1 / (400 * τ) := lt_of_lt_of_le hlt (min_le_right _ _)
      unfold silentV at hr1 hr2
      have he2 : e t ^ 2 / τ ≥ 0 := by positivity
      have hρ2 : ρ t ^ 2 < 1 / 400 := by linarith
      have he2' : e t ^ 2 < 1 / 400 := by
        have : e t ^ 2 / τ < 1 / (400 * τ) := by linarith [sq_nonneg (ρ t)]
        rw [div_lt_div_iff₀ hτ (by positivity)] at this
        nlinarith
      have hρa : |ρ t| ≤ 1 / 20 := by
        have := abs_lt_of_sq_lt_sq' (by linarith : ρ t ^ 2 < (1/20) ^ 2) (by norm_num)
        exact abs_le.2 ⟨this.1.le, this.2.le⟩
      have hea : |e t| ≤ 1 / 20 := by
        have := abs_lt_of_sq_lt_sq' (by linarith : e t ^ 2 < (1/20) ^ 2) (by norm_num)
        exact abs_le.2 ⟨this.1.le, this.2.le⟩
      have hp := silent_pointwise hρa hea (answer_nonneg (by norm_num) (ρ t * e t))
        (answer_le_mul (by norm_num) _)
      have hpl : 2 * e t * placeRate τ 3 (ρ t) (e t) / τ =
          2 * e t * (answer 3 (ρ t * e t) - e t) := by
        unfold placeRate; field_simp
      rw [hpl, patchE_eq]
      unfold silentV
      have hq : m * (ρ t ^ 2 + e t ^ 2 / τ) ≤ ρ t ^ 2 + e t ^ 2 := by
        have : m * (e t ^ 2 / τ) ≤ e t ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ hτ]; nlinarith [sq_nonneg (e t)]
        nlinarith [sq_nonneg (ρ t)]
      nlinarith) h0
  refine ⟨hdec, ?_, ?_⟩
  · refine tendsto_zero_of_sq_le (exp_decay_tendsto (a := silentV τ (ρ 0) (e 0))
      (by positivity : (0:ℝ) < m / 4)) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hdec t ht; unfold silentV at this ⊢
    have : 0 ≤ e t ^ 2 / τ := by positivity
    unfold silentV at *; linarith
  · refine tendsto_zero_of_sq_le (V := fun t => τ * (silentV τ (ρ 0) (e 0) * exp (-(m/4) * t)))
      (by simpa using (exp_decay_tendsto (a := silentV τ (ρ 0) (e 0))
        (by positivity : (0:ℝ) < m / 4)).const_mul τ) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := hdec t ht; unfold silentV at h
    have h2 : e t ^ 2 / τ ≤ silentV τ (ρ 0) (e 0) * exp (-(m / 4) * t) := by
      unfold silentV; nlinarith [sq_nonneg (ρ t)]
    rw [div_le_iff₀ hτ] at h2; linarith

/-- Weighted squared distance to the lit state (a tool). -/
def litV (τ ρ e : ℝ) : ℝ := (ρ - 2 / 3) ^ 2 + (e - 3 / 2) ^ 2 / τ

theorem lit_pointwise {x y : ℝ} (hx : |x| ≤ 1 / 100) (hy : |y| ≤ 1 / 100) :
    2 * x * patchE (x + 2 / 3) (y + 3 / 2) + 2 * y * placeE (x + 2 / 3) (y + 3 / 2) ≤
      -(3 / 10) * (x ^ 2 + y ^ 2) := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  set β := 3 / 2 * x + 2 / 3 * y + x * y with hβ
  have hb : (x + 2 / 3) * (y + 3 / 2) = 1 + β := by rw [hβ]; ring
  have hβ1 : -1 < β := by nlinarith
  have h2β : 1 ≤ 2 + β := by nlinarith
  set q := β ^ 2 / (2 + β) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ β ^ 2 := div_le_self (sq_nonneg _) h2β
  have hplace : placeE (x + 2 / 3) (y + 3 / 2) = 9 / 8 * x - y / 2 + 3 / 4 * x * y - 3 / 4 * q := by
    unfold placeE
    rw [hb, answer_of_pos (by linarith), hq]
    have : 1 + β + 1 ≠ 0 := by linarith
    have : 2 + β ≠ 0 := by linarith
    field_simp
    rw [hβ]; ring
  have hpatch : patchE (x + 2 / 3) (y + 3 / 2) = -(9 / 4) * x + y / 3 - x * y := by
    rw [patchE_eq]; ring
  rw [hplace, hpatch]
  have hβ2 : β ^ 2 ≤ 5 * x ^ 2 + y ^ 2 := by
    have h1 : β = x * (3 / 2 + y) + 2 / 3 * y := by rw [hβ]; ring
    rw [h1]
    nlinarith [sq_nonneg (x * (3 / 2 + y) - 2 / 3 * y), sq_nonneg x, sq_nonneg y]
  have hyq : -(3 / 2) * y * q ≤ 3 / 200 * (5 * x ^ 2 + y ^ 2) := by nlinarith
  have hx2y : -(2 * x ^ 2 * y) ≤ 1 / 50 * x ^ 2 := by nlinarith [sq_nonneg x]
  have hxy2 : 3 / 2 * x * y ^ 2 ≤ 3 / 200 * y ^ 2 := by nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (x - y / 3), sq_nonneg (2 * x - y)]

/-- **Result 2: the lit state is attracting.** For every `τ > 0`, a run that starts within the
explicit neighbourhood tends to `(2/3, 3/2)`, with an exponential bound. -/
theorem lit_attracting {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (h0 : litV τ (ρ 0) (e 0) < min (1 / 10000) (1 / (10000 * τ))) :
    ∃ c > 0, (∀ t, 0 ≤ t → litV τ (ρ t) (e t) ≤ litV τ (ρ 0) (e 0) * exp (-c * t)) ∧
      Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) := by
  set m := min 1 τ with hm
  have hm0 : 0 < m := lt_min one_pos hτ
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmτ : m ≤ τ := min_le_right _ _
  refine ⟨3 * m / 20, by positivity, ?_⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => litV τ (ρ t) (e t))
      (2 * (ρ t - 2 / 3) * patchE (ρ t) (e t) +
        2 * (e t - 3 / 2) * placeRate τ 3 (ρ t) (e t) / τ) t := by
    intro t ht
    have h1 := (((hrun t ht).1.sub_const (2 / 3 : ℝ)).pow 2).add
      ((((hrun t ht).2.sub_const (3 / 2 : ℝ)).pow 2).div_const τ)
    unfold litV; convert h1 using 1; simp
  have hnn : ∀ t, 0 ≤ t → 0 ≤ litV τ (ρ t) (e t) := fun t _ => by
    unfold litV; positivity
  have hdec := lyap_decay (c := 3 * m / 20) (r := min (1 / 10000) (1 / (10000 * τ)))
    (by positivity) hV hnn
    (fun t ht hlt => by
      have hr1 : litV τ (ρ t) (e t) < 1 / 10000 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hr2 : litV τ (ρ t) (e t) < 1 / (10000 * τ) := lt_of_lt_of_le hlt (min_le_right _ _)
      unfold litV at hr1 hr2
      have he2 : (e t - 3 / 2) ^ 2 / τ ≥ 0 := by positivity
      have hρ2 : (ρ t - 2 / 3) ^ 2 < 1 / 10000 := by linarith
      have he2' : (e t - 3 / 2) ^ 2 < 1 / 10000 := by
        have : (e t - 3 / 2) ^ 2 / τ < 1 / (10000 * τ) := by
          linarith [sq_nonneg (ρ t - 2 / 3)]
        rw [div_lt_div_iff₀ hτ (by positivity)] at this
        nlinarith
      have hρa : |ρ t - 2 / 3| ≤ 1 / 100 := by
        have := abs_lt_of_sq_lt_sq' (by linarith : (ρ t - 2 / 3) ^ 2 < (1/100) ^ 2) (by norm_num)
        exact abs_le.2 ⟨this.1.le, this.2.le⟩
      have hea : |e t - 3 / 2| ≤ 1 / 100 := by
        have := abs_lt_of_sq_lt_sq' (by linarith : (e t - 3 / 2) ^ 2 < (1/100) ^ 2) (by norm_num)
        exact abs_le.2 ⟨this.1.le, this.2.le⟩
      have hp := lit_pointwise hρa hea
      simp only [sub_add_cancel] at hp
      have hpl : 2 * (e t - 3 / 2) * placeRate τ 3 (ρ t) (e t) / τ =
          2 * (e t - 3 / 2) * placeE (ρ t) (e t) := by
        unfold placeRate placeE; field_simp
      rw [hpl]
      unfold litV
      have hq : m * ((ρ t - 2 / 3) ^ 2 + (e t - 3 / 2) ^ 2 / τ) ≤
          (ρ t - 2 / 3) ^ 2 + (e t - 3 / 2) ^ 2 := by
        have : m * ((e t - 3 / 2) ^ 2 / τ) ≤ (e t - 3 / 2) ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ hτ]; nlinarith [sq_nonneg (e t - 3 / 2)]
        nlinarith [sq_nonneg (ρ t - 2 / 3)]
      nlinarith) h0
  refine ⟨hdec, ?_, ?_⟩
  · have : Tendsto (fun t => ρ t - 2 / 3) atTop (𝓝 0) := by
      refine tendsto_zero_of_sq_le (exp_decay_tendsto (a := litV τ (ρ 0) (e 0))
        (by positivity : (0:ℝ) < 3 * m / 20)) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hdec t ht
      have : 0 ≤ (e t - 3 / 2) ^ 2 / τ := by positivity
      unfold litV at *; linarith
    simpa using this.add_const (2 / 3 : ℝ)
  · have : Tendsto (fun t => e t - 3 / 2) atTop (𝓝 0) := by
      refine tendsto_zero_of_sq_le
        (V := fun t => τ * (litV τ (ρ 0) (e 0) * exp (-(3 * m / 20) * t)))
        (by simpa using (exp_decay_tendsto (a := litV τ (ρ 0) (e 0))
          (by positivity : (0:ℝ) < 3 * m / 20)).const_mul τ) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h := hdec t ht; unfold litV at h
      have h2 : (e t - 3 / 2) ^ 2 / τ ≤ litV τ (ρ 0) (e 0) * exp (-(3 * m / 20) * t) := by
        unfold litV; nlinarith [sq_nonneg (ρ t - 2 / 3)]
      rw [div_le_iff₀ hτ] at h2; linarith
    simpa using this.add_const (3 / 2 : ℝ)

/-! ### Separation at the divide

Plain words. Where the patch and the place would both fall at once (the lower lens), they keep
falling together until silence; where both would rise (the upper lens), they keep rising together
until the lit state. Both lenses reach up to the divide itself, so arbitrarily close to the divide
there are starts on either side that end in different states, whatever `τ`. (This uses that the
pair is cooperative: more sending hardens the patch, a harder patch draws more sending.) -/

theorem hasDerivAt_minSq (x : ℝ) : HasDerivAt (fun y => min y 0 ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    rw [min_eq_left hx.le]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [min_eq_left hy.le]
  · subst hx
    simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero]
    have h1 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h => h := by
      simpa using Asymptotics.isLittleO_pow_id (n := 2) (by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h1
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    simp only [norm_pow, Real.norm_eq_abs, one_mul]
    have : |min h 0| ≤ |h| := by
      rcases le_total h 0 with hh | hh
      · rw [min_eq_left hh]
      · rw [min_eq_right hh]; simp
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · rw [min_eq_right hx.le]
    have : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x := hasDerivAt_const _ _
    convert this.congr_of_eventuallyEq ?_ using 1
    · ring
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [min_eq_right hy.le]; ring

/-- **Positivity for a two-variable linear system with non-negative cross terms** on `[0, T]`. -/
theorem metzler_nonneg {T M : ℝ} {u₁ u₂ a b c d : ℝ → ℝ}
    (h1 : ∀ t ∈ Icc 0 T, HasDerivAt u₁ (a t * u₁ t + b t * u₂ t) t)
    (h2 : ∀ t ∈ Icc 0 T, HasDerivAt u₂ (c t * u₁ t + d t * u₂ t) t)
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ b t) (hc : ∀ t ∈ Icc 0 T, 0 ≤ c t)
    (hM : ∀ t ∈ Icc 0 T, |a t| ≤ M ∧ b t ≤ M ∧ c t ≤ M ∧ |d t| ≤ M)
    (h01 : 0 ≤ u₁ 0) (h02 : 0 ≤ u₂ 0) : ∀ t ∈ Icc 0 T, 0 ≤ u₁ t ∧ 0 ≤ u₂ t := by
  set φ : ℝ → ℝ := fun t => min (u₁ t) 0 ^ 2 + min (u₂ t) 0 ^ 2 with hφ
  set C := 4 * M
  have hφd : ∀ t ∈ Icc 0 T, HasDerivAt φ (2 * min (u₁ t) 0 * (a t * u₁ t + b t * u₂ t) +
      2 * min (u₂ t) 0 * (c t * u₁ t + d t * u₂ t)) t := fun t ht => by
    have := ((hasDerivAt_minSq (u₁ t)).comp t (h1 t ht)).add
      ((hasDerivAt_minSq (u₂ t)).comp t (h2 t ht))
    convert this using 1
    funext x; simp [hφ]
  have nsq : ∀ x : ℝ, min x 0 * x = min x 0 ^ 2 := fun x => by
    rcases le_total x 0 with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have hineq : ∀ t ∈ Icc 0 T, 2 * min (u₁ t) 0 * (a t * u₁ t + b t * u₂ t) +
      2 * min (u₂ t) 0 * (c t * u₁ t + d t * u₂ t) ≤ C * φ t := fun t ht => by
    obtain ⟨ha, hbM, hcM, hd⟩ := hM t ht
    set n₁ := min (u₁ t) 0
    set n₂ := min (u₂ t) 0
    have hn₁ : n₁ ≤ 0 := min_le_right _ _
    have hn₂ : n₂ ≤ 0 := min_le_right _ _
    have hu₁ : n₁ ≤ u₁ t := min_le_left _ _
    have hu₂ : n₂ ≤ u₂ t := min_le_left _ _
    have e1 : n₁ * u₁ t = n₁ ^ 2 := nsq _
    have e2 : n₂ * u₂ t = n₂ ^ 2 := nsq _
    have c1 : n₁ * u₂ t ≤ n₁ * n₂ := mul_le_mul_of_nonpos_left hu₂ hn₁
    have c2 : n₂ * u₁ t ≤ n₂ * n₁ := mul_le_mul_of_nonpos_left hu₁ hn₂
    have hbt := hb t ht
    have hct := hc t ht
    have t1 : 2 * n₁ * (a t * u₁ t) ≤ 2 * M * n₁ ^ 2 := by
      have : 2 * n₁ * (a t * u₁ t) = 2 * a t * n₁ ^ 2 := by rw [← e1]; ring
      rw [this]
      have := le_abs_self (a t)
      nlinarith [sq_nonneg n₁]
    have t4 : 2 * n₂ * (d t * u₂ t) ≤ 2 * M * n₂ ^ 2 := by
      have : 2 * n₂ * (d t * u₂ t) = 2 * d t * n₂ ^ 2 := by rw [← e2]; ring
      rw [this]
      have := le_abs_self (d t)
      nlinarith [sq_nonneg n₂]
    have t2 : 2 * n₁ * (b t * u₂ t) ≤ M * (n₁ ^ 2 + n₂ ^ 2) := by
      have : 2 * n₁ * (b t * u₂ t) ≤ 2 * b t * (n₁ * n₂) := by nlinarith
      have h3 : 2 * (n₁ * n₂) ≤ n₁ ^ 2 + n₂ ^ 2 := by nlinarith [sq_nonneg (n₁ - n₂)]
      nlinarith [sq_nonneg n₁, sq_nonneg n₂]
    have t3 : 2 * n₂ * (c t * u₁ t) ≤ M * (n₁ ^ 2 + n₂ ^ 2) := by
      have : 2 * n₂ * (c t * u₁ t) ≤ 2 * c t * (n₂ * n₁) := by nlinarith
      have h3 : 2 * (n₂ * n₁) ≤ n₁ ^ 2 + n₂ ^ 2 := by nlinarith [sq_nonneg (n₁ - n₂)]
      nlinarith [sq_nonneg n₁, sq_nonneg n₂]
    simp only [hφ, C]
    nlinarith
  have hψ : AntitoneOn (fun t => φ t * exp (-C * t)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => exp (-C * t) * (2 * min (u₁ t) 0 * (a t * u₁ t + b t * u₂ t) +
        2 * min (u₂ t) 0 * (c t * u₁ t + d t * u₂ t) - C * φ t)) ?_ ?_ ?_
    · intro t ht
      exact ((hφd t ht).mul ((hasDerivAt_id' t).const_mul (-C)).exp).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := (hφd t (Ioo_subset_Icc_self ht)).mul ((hasDerivAt_id' t).const_mul (-C)).exp
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have := hineq t (Ioo_subset_Icc_self ht)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  intro t ht
  have h0mem : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hψ h0mem ht ht.1
  have hφ0 : φ 0 = 0 := by simp [hφ, min_eq_right h01, min_eq_right h02]
  simp only [hφ0, zero_mul] at hle
  have hφt : φ t ≤ 0 := by
    have hpos := exp_pos (-C * t)
    by_contra hcon; push Not at hcon
    have := mul_pos hcon hpos
    linarith
  have hn₁ : min (u₁ t) 0 = 0 := by
    have : min (u₁ t) 0 ^ 2 = 0 := by
      have := sq_nonneg (min (u₂ t) 0); simp only [hφ] at hφt; nlinarith [sq_nonneg (min (u₁ t) 0)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hn₂ : min (u₂ t) 0 = 0 := by
    have : min (u₂ t) 0 ^ 2 = 0 := by
      have := sq_nonneg (min (u₁ t) 0); simp only [hφ] at hφt; nlinarith [sq_nonneg (min (u₂ t) 0)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  exact ⟨min_eq_right_iff.1 hn₁, min_eq_right_iff.1 hn₂⟩

/-- The place stays positive: `e t ≥ e 0 · e^{-(τ+1) t} > 0`. -/
theorem run_e_pos {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (he0 : 0 < e 0) :
    ∀ t, 0 ≤ t → 0 < e t := by
  intro T hT
  have key : ∀ x ∈ Icc 0 T, e 0 * exp (-(τ + 1) * x) ≤ e x := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => e 0 * (exp (-(τ + 1) * x) * (-(τ + 1))))
      (B' := fun x => placeRate τ 3 (ρ x) (e x)) (by fun_prop)
      (fun x _ => by
        have := ((hasDerivAt_id' x).const_mul (-(τ + 1))).exp.const_mul (e 0)
        convert this.hasDerivWithinAt using 1; ring)
      (by simp)
      (fun x hx => (hrun x hx.1).2.continuousAt.continuousWithinAt)
      (fun x hx => (hrun x hx.1).2.hasDerivWithinAt) (fun x hx hEq => ?_)
    have hA := answer_nonneg (γ := 3) (by norm_num) (ρ x * e x)
    have hp : 0 < e 0 * exp (-(τ + 1) * x) := mul_pos he0 (exp_pos _)
    unfold placeRate
    nlinarith [mul_nonneg hτ.le hA]
  exact lt_of_lt_of_le (mul_pos he0 (exp_pos _)) (key T ⟨hT, le_rfl⟩)

/-- The patch never exceeds full hardness: `ρ 0 ≤ 1` gives `ρ t ≤ 1`. -/
theorem run_ρ_le_one {τ : ℝ} {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (h0 : ρ 0 ≤ 1) :
    ∀ t, 0 ≤ t → ρ t ≤ 1 := by
  intro T hT
  have key : ∀ x ∈ Icc 0 T, ρ x ≤ 1 := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := fun x => patchE (ρ x) (e x))
      (B := fun _ => 1) (B' := fun _ => 0)
      (fun x hx => (hrun x hx.1).1.continuousAt.continuousWithinAt)
      (fun x hx => (hrun x hx.1).1.hasDerivWithinAt) h0 (fun x => hasDerivAt_const _ _)
      (fun x _ hEq => ?_)
    rw [patchE_eq, hEq]; norm_num
  exact key T ⟨hT, le_rfl⟩

theorem bound_on_Icc {x : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn x (Icc 0 T)) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, |x t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

/-- The patch stays positive once the place is positive. -/
theorem run_ρ_pos {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (he0 : 0 < e 0)
    (hρ0 : 0 < ρ 0) : ∀ t, 0 ≤ t → 0 < ρ t := by
  intro T hT
  obtain ⟨M, hM0, hM⟩ := bound_on_Icc (x := e) (T := T)
    (fun x hx => (hrun x hx.1).2.continuousAt.continuousWithinAt)
  have hepos := run_e_pos hτ hrun he0
  have key : ∀ x ∈ Icc 0 T, ρ 0 * exp (-(M + 1) * x) ≤ ρ x := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => ρ 0 * (exp (-(M + 1) * x) * (-(M + 1))))
      (B' := fun x => patchE (ρ x) (e x)) (by fun_prop)
      (fun x _ => by
        have := ((hasDerivAt_id' x).const_mul (-(M + 1))).exp.const_mul (ρ 0)
        convert this.hasDerivWithinAt using 1; ring)
      (by simp)
      (fun x hx => (hrun x hx.1).1.continuousAt.continuousWithinAt)
      (fun x hx => (hrun x hx.1).1.hasDerivWithinAt) (fun x hx hEq => ?_)
    have hex := hepos x hx.1
    have heM : e x ≤ M := (le_abs_self _).trans (hM x (Ico_subset_Icc_self hx))
    have hp : 0 < ρ 0 * exp (-(M + 1) * x) := mul_pos hρ0 (exp_pos _)
    rw [patchE_eq, ← hEq]
    nlinarith
  exact lt_of_lt_of_le (mul_pos hρ0 (exp_pos _)) (key T ⟨hT, le_rfl⟩)

/-- The rates along a run obey their own linear law. -/
theorem rates_hasDerivAt {τ : ℝ} {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) {t : ℝ} (ht : 0 ≤ t)
    (hb : 0 < ρ t * e t) :
    HasDerivAt (fun t => patchE (ρ t) (e t))
        ((-e t - 3 / 4) * patchE (ρ t) (e t) + τ * (1 - ρ t) * placeE (ρ t) (e t)) t ∧
      HasDerivAt (fun t => placeE (ρ t) (e t))
        (3 * e t / (ρ t * e t + 1) ^ 2 * patchE (ρ t) (e t) +
          τ * (3 * ρ t / (ρ t * e t + 1) ^ 2 - 1) * placeE (ρ t) (e t)) t := by
  obtain ⟨hρ, he⟩ := hrun t ht
  constructor
  · have := ((hρ.const_sub 1).mul he).sub (hρ.const_mul (3 / 4 : ℝ))
    simp only [patchE_eq]
    convert this using 1
    unfold placeRate placeE; simp only [patchE_eq]; ring
  · have h0 := ((answer_hasDerivAt (γ := 3) hb).comp t (hρ.mul he)).sub he
    have h1 : HasDerivAt (fun t => answer 3 (ρ t * e t) - e t)
        (3 / (ρ t * e t + 1) ^ 2 * (patchE (ρ t) (e t) * e t + ρ t * placeRate τ 3 (ρ t) (e t)) -
          placeRate τ 3 (ρ t) (e t)) t := h0
    unfold placeE
    convert h1 using 1
    unfold placeRate; simp only [patchE_eq]
    have : ρ t * e t + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- **Sign persistence (both lenses).** If the patch and the place start both rising
(`σ = 1`) or both falling (`σ = -1`), they stay so for all time. -/
theorem rates_sign_persist {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (he0 : 0 < e 0) (hρ0 : 0 < ρ 0) (hρ1 : ρ 0 ≤ 1) (σ : ℝ)
    (h1 : 0 ≤ σ * patchE (ρ 0) (e 0)) (h2 : 0 ≤ σ * placeE (ρ 0) (e 0)) :
    ∀ t, 0 ≤ t → 0 ≤ σ * patchE (ρ t) (e t) ∧ 0 ≤ σ * placeE (ρ t) (e t) := by
  intro T hT
  have hep := run_e_pos hτ hrun he0
  have hρp := run_ρ_pos hτ hrun he0 hρ0
  have hρl := run_ρ_le_one hrun hρ1
  obtain ⟨Mρ, hMρ0, hMρ⟩ := bound_on_Icc (x := ρ) (T := T)
    (fun x hx => (hrun x hx.1).1.continuousAt.continuousWithinAt)
  obtain ⟨Me, hMe0, hMe⟩ := bound_on_Icc (x := e) (T := T)
    (fun x hx => (hrun x hx.1).2.continuousAt.continuousWithinAt)
  set M := (τ + 1) * (3 * (Mρ + Me) + 2)
  have hb : ∀ t, 0 ≤ t → 0 < ρ t * e t := fun t ht => mul_pos (hρp t ht) (hep t ht)
  refine metzler_nonneg (T := T) (M := M) (u₁ := fun t => σ * patchE (ρ t) (e t))
    (u₂ := fun t => σ * placeE (ρ t) (e t)) (a := fun t => -e t - 3 / 4)
    (b := fun t => τ * (1 - ρ t)) (c := fun t => 3 * e t / (ρ t * e t + 1) ^ 2)
    (d := fun t => τ * (3 * ρ t / (ρ t * e t + 1) ^ 2 - 1))
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    h1 h2 T ⟨hT, le_rfl⟩
  · have := ((rates_hasDerivAt hrun ht.1 (hb t ht.1)).1).const_mul σ
    convert this using 1; ring
  · have := ((rates_hasDerivAt hrun ht.1 (hb t ht.1)).2).const_mul σ
    convert this using 1; ring
  · exact mul_nonneg hτ.le (by linarith [hρl t ht.1])
  · have := hep t ht.1
    positivity
  · have hρa := hMρ t ht
    have hea := hMe t ht
    have hρt := hρp t ht.1
    have het := hep t ht.1
    have hρ1t := hρl t ht.1
    have hbt := hb t ht.1
    have hD : 1 ≤ (ρ t * e t + 1) ^ 2 := by nlinarith
    have hDp : 0 < (ρ t * e t + 1) ^ 2 := by positivity
    have hρM : ρ t ≤ Mρ := (le_abs_self _).trans hρa
    have heM : e t ≤ Me := (le_abs_self _).trans hea
    have hc1 : 3 * e t / (ρ t * e t + 1) ^ 2 ≤ 3 * e t := div_le_self (by linarith) hD
    have hc2 : 3 * ρ t / (ρ t * e t + 1) ^ 2 ≤ 3 * ρ t := div_le_self (by linarith) hD
    have hc3 : 0 ≤ 3 * ρ t / (ρ t * e t + 1) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith
    · nlinarith
    · nlinarith
    · rw [abs_le]; constructor <;> nlinarith

theorem tendsto_of_antitoneOn_Ici {x : ℝ → ℝ} {L : ℝ} (h : AntitoneOn x (Ici 0))
    (hL : ∀ t, 0 ≤ t → L ≤ x t) : ∃ l, Tendsto x atTop (𝓝 l) ∧ ∀ t, 0 ≤ t → l ≤ x t := by
  set y : ℝ → ℝ := fun t => x (max t 0)
  have hy : Antitone y := fun a b hab =>
    h (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range y) := ⟨L, by rintro _ ⟨t, rfl⟩; exact hL _ (le_max_right _ _)⟩
  have ht := tendsto_atTop_ciInf hy hbdd
  refine ⟨⨅ t, y t, ht.congr' ?_, fun t ht0 => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht0
    simp [y, max_eq_left ht0]
  · have := ciInf_le hbdd t
    simpa [y, max_eq_left ht0] using this

theorem tendsto_of_monotoneOn_Ici {x : ℝ → ℝ} {U : ℝ} (h : MonotoneOn x (Ici 0))
    (hU : ∀ t, 0 ≤ t → x t ≤ U) : ∃ l, Tendsto x atTop (𝓝 l) ∧ ∀ t, 0 ≤ t → x t ≤ l := by
  obtain ⟨l, hl, hle⟩ := tendsto_of_antitoneOn_Ici (x := fun t => -x t) (L := -U)
    (fun a ha b hb hab => neg_le_neg (h ha hb hab)) (fun t ht => neg_le_neg (hU t ht))
  refine ⟨-l, by simpa using hl.neg, fun t ht => ?_⟩
  have := hle t ht; linarith

theorem deriv_limit_pos_false {x x' : ℝ → ℝ} {v l : ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t)
    (hl : Tendsto x atTop (𝓝 l)) (hv : Tendsto x' atTop (𝓝 v)) (hv0 : 0 < v) : False := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hv.eventually (lt_mem_nhds (half_lt_self hv0)))
  set t₁ := max t₀ 0
  have hW : AntitoneOn (fun t => v / 2 * t - x t) (Ici t₁) :=
    antitoneOn_Ici_of_hasDerivAt (W' := fun t => v / 2 - x' t)
      (fun t ht => by
        have := ((hasDerivAt_id' t).const_mul (v / 2)).sub (hx t ((le_max_right _ _).trans ht))
        rw [mul_one] at this; exact this)
      (fun t ht => by have := ht₀ t ((le_max_left _ _).trans ht); linarith)
  have hlow : ∀ t, t₁ ≤ t → x t₁ + v / 2 * (t - t₁) ≤ x t := fun t ht => by
    have := hW (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only at this; linarith
  have hlin : Tendsto (fun t => x t₁ + v / 2 * (t - t₁)) atTop atTop := by
    apply tendsto_atTop_add_const_left
    apply Tendsto.const_mul_atTop (half_pos hv0)
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have htop : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop t₁] with t ht
    exact hlow t ht
  exact not_tendsto_nhds_of_tendsto_atTop htop l hl

/-- If a convergent run's derivative converges, the derivative's limit is `0`. -/
theorem deriv_limit_zero {x x' : ℝ → ℝ} {v l : ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t)
    (hl : Tendsto x atTop (𝓝 l)) (hv : Tendsto x' atTop (𝓝 v)) : v = 0 := by
  rcases lt_trichotomy v 0 with h | h | h
  · exact (deriv_limit_pos_false (x := fun t => -x t) (x' := fun t => -x' t) (l := -l)
      (fun t ht => (hx t ht).neg) hl.neg hv.neg (by linarith)).elim
  · exact h
  · exact (deriv_limit_pos_false hx hl hv h).elim

theorem patchE_continuous : Continuous (fun p : ℝ × ℝ => patchE p.1 p.2) := by
  simp only [patchE_eq]; fun_prop

theorem placeE_continuous : Continuous (fun p : ℝ × ℝ => placeE p.1 p.2) := by
  unfold placeE
  exact ((answer_continuous 3).comp (by fun_prop)).sub (by fun_prop)

/-- ADDED candidate encoding, adopts nothing (a region of the example's plane). **Both falling**
(the lower lens): the patch would shed hardness and the place would send
less, at the same time. -/
def LowerLens (ρ e : ℝ) : Prop := 0 < e ∧ e < 1 / 2 ∧ patchE ρ e ≤ 0 ∧ placeE ρ e ≤ 0

/-- ADDED candidate encoding, adopts nothing (a region). **Both rising** (the upper lens). -/
def UpperLens (ρ e : ℝ) : Prop := 1 / 2 < e ∧ 0 ≤ patchE ρ e ∧ 0 ≤ placeE ρ e

theorem lowerLens_props {ρ e : ℝ} (h : LowerLens ρ e) : 0 < ρ ∧ ρ < 2 / 5 := by
  obtain ⟨he, he2, h1, h2⟩ := h
  rw [patchE_eq] at h1
  have hρ : 0 < ρ := by nlinarith
  refine ⟨hρ, ?_⟩
  have hb : 0 < ρ * e := mul_pos hρ he
  unfold placeE at h2
  rw [answer_of_pos hb.le, div_sub' (by linarith), div_nonpos_iff] at h2
  rcases h2 with ⟨_, h3⟩ | ⟨h3, _⟩
  · linarith
  · nlinarith

theorem upperLens_props {ρ e : ℝ} (h : UpperLens ρ e) : 0 < ρ ∧ ρ < 1 := by
  obtain ⟨he, h1, h2⟩ := h
  rw [patchE_eq] at h1
  unfold placeE at h2
  have hb : 0 < ρ * e := by
    by_contra hc; push Not at hc
    rw [answer_of_nonpos hc] at h2; linarith
  have hρ : 0 < ρ := by
    by_contra hc; push Not at hc; nlinarith
  exact ⟨hρ, by nlinarith⟩

theorem lens_limit_rest {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) {lρ le : ℝ}
    (hρ : Tendsto ρ atTop (𝓝 lρ)) (he : Tendsto e atTop (𝓝 le)) :
    patchE lρ le = 0 ∧ placeE lρ le = 0 := by
  have hpair : Tendsto (fun t => (ρ t, e t)) atTop (𝓝 (lρ, le)) := hρ.prodMk_nhds he
  have h1 : Tendsto (fun t => patchE (ρ t) (e t)) atTop (𝓝 (patchE lρ le)) := by
    simpa only [Function.comp_def] using (patchE_continuous.tendsto (lρ, le)).comp hpair
  have h2 : Tendsto (fun t => placeRate τ 3 (ρ t) (e t)) atTop (𝓝 (τ * placeE lρ le)) := by
    simpa only [Function.comp_def, placeRate, placeE] using
      ((placeE_continuous.tendsto (lρ, le)).comp hpair).const_mul τ
  have z1 := deriv_limit_zero (fun t ht => (hrun t ht).1) hρ h1
  have z2 := deriv_limit_zero (fun t ht => (hrun t ht).2) he h2
  refine ⟨z1, ?_⟩
  rcases mul_eq_zero.1 z2 with h | h
  · linarith
  · exact h

/-- **Below the divide, to silence.** A run that starts in the lower lens (patch and place both
falling, the place below `1/2`) never rises in either coordinate and tends to the silent state,
for every relaxation rate `τ > 0`. -/
theorem lowerLens_to_silent {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (h0 : LowerLens (ρ 0) (e 0)) :
    AntitoneOn ρ (Ici 0) ∧ AntitoneOn e (Ici 0) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) := by
  obtain ⟨hρ0, hρ25⟩ := lowerLens_props h0
  obtain ⟨he0, he12, h1, h2⟩ := h0
  have hper := rates_sign_persist hτ hrun he0 hρ0 (by linarith) (-1) (by linarith) (by linarith)
  have hρa : AntitoneOn ρ (Ici 0) := antitoneOn_Ici_of_hasDerivAt (fun t ht => (hrun t ht).1)
    (fun t ht => by have := (hper t ht).1; linarith)
  have hea : AntitoneOn e (Ici 0) := antitoneOn_Ici_of_hasDerivAt (fun t ht => (hrun t ht).2)
    (fun t ht => by
      have := (hper t ht).2; unfold placeRate; unfold placeE at this; nlinarith)
  obtain ⟨lρ, hlρ, -⟩ := tendsto_of_antitoneOn_Ici hρa (L := 0)
    (fun t ht => (run_ρ_pos hτ hrun he0 hρ0 t ht).le)
  obtain ⟨le, hle, -⟩ := tendsto_of_antitoneOn_Ici hea (L := 0)
    (fun t ht => (run_e_pos hτ hrun he0 t ht).le)
  have hle_le : le ≤ e 0 := le_of_tendsto hle (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hea (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
  obtain ⟨r1, r2⟩ := lens_limit_rest hτ hrun hlρ hle
  rcases (example_rest_iff lρ le).1 ⟨r1, r2⟩ with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨hρa, hea, hlρ, hle⟩
  · linarith
  · linarith

/-- **Above the divide, to the lit state.** A run that starts in the upper lens (patch and place
both rising, the place above `1/2`) never falls in either coordinate and tends to the lit state,
for every `τ > 0`. -/
theorem upperLens_to_lit {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (h0 : UpperLens (ρ 0) (e 0)) :
    MonotoneOn ρ (Ici 0) ∧ MonotoneOn e (Ici 0) ∧
      Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) := by
  obtain ⟨hρ0, hρ1⟩ := upperLens_props h0
  obtain ⟨he12, h1, h2⟩ := h0
  have he0 : 0 < e 0 := by linarith
  have hper := rates_sign_persist hτ hrun he0 hρ0 hρ1.le 1 (by linarith) (by linarith)
  have hρm : MonotoneOn ρ (Ici 0) := by
    have := antitoneOn_Ici_of_hasDerivAt (W := fun t => -ρ t) (W' := fun t => -patchE (ρ t) (e t))
      (fun t ht => (hrun t ht).1.neg) (fun t ht => by have := (hper t ht).1; linarith)
    exact fun a ha b hb hab => by have := this ha hb hab; simp only at this; linarith
  have hem : MonotoneOn e (Ici 0) := by
    have := antitoneOn_Ici_of_hasDerivAt (W := fun t => -e t)
      (W' := fun t => -placeRate τ 3 (ρ t) (e t))
      (fun t ht => (hrun t ht).2.neg)
      (fun t ht => by
        have := (hper t ht).2; unfold placeRate; unfold placeE at this; nlinarith)
    exact fun a ha b hb hab => by have := this ha hb hab; simp only at this; linarith
  obtain ⟨lρ, hlρ, -⟩ := tendsto_of_monotoneOn_Ici hρm (U := 1)
    (fun t ht => run_ρ_le_one hrun hρ1.le t ht)
  obtain ⟨le, hle, -⟩ := tendsto_of_monotoneOn_Ici hem (U := 3) (fun t ht => by
    have := (hper t ht).2
    unfold placeE at this
    have := answer_lt (γ := 3) (by norm_num) (ρ t * e t)
    linarith)
  have hle_ge : e 0 ≤ le := ge_of_tendsto hle (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hem (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
  obtain ⟨r1, r2⟩ := lens_limit_rest hτ hrun hlρ hle
  rcases (example_rest_iff lρ le).1 ⟨r1, r2⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · linarith
  · linarith
  · exact ⟨hρm, hem, hlρ, hle⟩

/-- **The lenses touch the divide.** For every `0 < s < 1/2`, the point on the patch's resting
curve with the place at `1/2 - s` is in the lower lens, the one with the place at `1/2 + s` is in
the upper lens, and both lie within `s` of the divide in each coordinate. -/
theorem lenses_touch_divide {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) :
    LowerLens ((1 / 2 - s) / (1 / 2 - s + 3 / 4)) (1 / 2 - s) ∧
      |(1 / 2 - s) / (1 / 2 - s + 3 / 4) - 2 / 5| ≤ s ∧
      UpperLens ((1 / 2 + s) / (1 / 2 + s + 3 / 4)) (1 / 2 + s) ∧
      |(1 / 2 + s) / (1 / 2 + s + 3 / 4) - 2 / 5| ≤ s := by
  have key : ∀ e : ℝ, 0 < e → patchE (e / (e + 3 / 4)) e = 0 ∧
      placeE (e / (e + 3 / 4)) e = -(e * (e - 1 / 2) * (e - 3 / 2)) /
        ((e + 3 / 4) * (e / (e + 3 / 4) * e + 1)) ∧
      e / (e + 3 / 4) - 2 / 5 = 3 * (e - 1 / 2) / (5 * (e + 3 / 4)) := by
    intro e he
    have hd : e + 3 / 4 ≠ 0 := by linarith
    have hb : 0 ≤ e / (e + 3 / 4) * e := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [patchE_eq]; field_simp; ring
    · unfold placeE; rw [answer_of_pos hb]
      have : e / (e + 3 / 4) * e + 1 ≠ 0 := by linarith
      field_simp; ring
    · field_simp; ring
  obtain ⟨a1, a2, a3⟩ := key (1 / 2 - s) (by linarith)
  obtain ⟨b1, b2, b3⟩ := key (1 / 2 + s) (by linarith)
  have hpa : 0 < (1 / 2 - s + 3 / 4) * ((1 / 2 - s) / (1 / 2 - s + 3 / 4) * (1 / 2 - s) + 1) := by
    have : 0 ≤ (1 / 2 - s) / (1 / 2 - s + 3 / 4) * (1 / 2 - s) := by
      apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hpb : 0 < (1 / 2 + s + 3 / 4) * ((1 / 2 + s) / (1 / 2 + s + 3 / 4) * (1 / 2 + s) + 1) := by
    have : 0 ≤ (1 / 2 + s) / (1 / 2 + s + 3 / 4) * (1 / 2 + s) := by positivity
    nlinarith
  refine ⟨⟨by linarith, by linarith, a1.le, ?_⟩, ?_, ⟨by linarith, b1.ge, ?_⟩, ?_⟩
  · rw [a2]; apply div_nonpos_of_nonpos_of_nonneg _ hpa.le
    have : 0 < (1 / 2 - s) * (1 / 2 - s - 1 / 2) * (1 / 2 - s - 3 / 2) := by
      have h1 : 0 < 1 / 2 - s := by linarith
      have h2 : 1 / 2 - s - 1 / 2 < 0 := by linarith
      have h3 : 1 / 2 - s - 3 / 2 < 0 := by linarith
      have := mul_pos_of_neg_of_neg h2 h3
      nlinarith
    linarith
  · rw [a3, abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · rw [b2]; apply div_nonneg _ hpb.le
    have : (1 / 2 + s) * (1 / 2 + s - 1 / 2) * (1 / 2 + s - 3 / 2) < 0 := by
      have h1 : 0 < (1 / 2 + s) * (1 / 2 + s - 1 / 2) := by nlinarith
      have h3 : 1 / 2 + s - 3 / 2 < 0 := by linarith
      exact mul_neg_of_pos_of_neg h1 h3
    linarith
  · rw [b3, abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Result 2, separation: the divide splits the runs.** For every `τ > 0` and every
`0 < s < 1/2` there is a start within `s` of the divide (in each coordinate) whose run tends to
silence, and another within `s` whose run tends to the lit state; along each run neither
coordinate turns back. -/
theorem divide_separates {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∃ ρl el ρu eu : ℝ, |ρl - 2 / 5| ≤ s ∧ |el - 1 / 2| ≤ s ∧ |ρu - 2 / 5| ≤ s ∧ |eu - 1 / 2| ≤ s ∧
      (∀ ρ e : ℝ → ℝ, IsRun τ ρ e → ρ 0 = ρl → e 0 = el →
        Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0)) ∧
      (∀ ρ e : ℝ → ℝ, IsRun τ ρ e → ρ 0 = ρu → e 0 = eu →
        Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2))) := by
  obtain ⟨hL, hLd, hU, hUd⟩ := lenses_touch_divide hs hs2
  refine ⟨(1 / 2 - s) / (1 / 2 - s + 3 / 4), 1 / 2 - s, (1 / 2 + s) / (1 / 2 + s + 3 / 4),
    1 / 2 + s, hLd, by rw [abs_le]; constructor <;> linarith, hUd,
    by rw [abs_le]; constructor <;> linarith, fun ρ e hrun h1 h2 => ?_, fun ρ e hrun h1 h2 => ?_⟩
  · have := lowerLens_to_silent hτ hrun (by rw [h1, h2]; exact hL)
    exact ⟨this.2.2.1, this.2.2.2⟩
  · have := upperLens_to_lit hτ hrun (by rw [h1, h2]; exact hU)
    exact ⟨this.2.2.1, this.2.2.2⟩

/-! ## 3. The general statement

Plain words. Keep the patch's store law of C-045 item 2, `k (1 - r(s)) L - λ s`, but let the
light `L` depend on the store. Two resting stores with a non-resting store between them need, at
some store, the intake `k (1 - r) L` to rise faster than the loss: `k ((1 - r) L' - r' L) > λ`.
With the light fixed (`L' = 0`) that is exactly C-045 item 3's softening condition. Under hardening
(`r' ≥ 0`) the light must rise with the store somewhere. When the light is the place's resting
answer `E(s) = G(r(s) E(s))`, on a branch where the place alone is not self-reinforcing
(`G' r < 1`), the condition becomes one on the two slopes, the place's `q = G'` and the patch's
hardening `r'`: `k r' E (q - 1) > λ (1 - q r)`. It is also exactly the condition for the coupled
pair to be a saddle there, and it forces both `q > 1` and `r' > 0`: a hardening patch is not the
obstacle to memory here but an ingredient. Conversely, a resting store where it holds, with
`k (1 - r(0)) E(0) ≥ 0` and the rate negative at some larger store, has two further resting
stores, one on each side. -/

/-- ADDED candidate encoding, adopts nothing. **The store law under a light that depends on the
store**, `k (1 - r(s)) L(s) - λ s`. Hypothesis: as for `InteriorStore.storeRate`, with the light
a function of the store. Test: with constant light it is `storeRate` (`loopRate_const`). -/
def loopRate (k lam : ℝ) (r L : ℝ → ℝ) (s : ℝ) : ℝ := k * (1 - r s) * L s - lam * s

theorem loopRate_const (k I lam : ℝ) (r : ℝ → ℝ) (s : ℝ) :
    loopRate k lam r (fun _ => I) s = storeRate k I lam r s := rfl

/-- **A second separated rest needs the intake to rise faster than the loss.** -/
theorem second_rest_needs_rising_intake {k lam : ℝ} {r r' L L' : ℝ → ℝ}
    (hr : ∀ s, HasDerivAt r (r' s) s) (hL : ∀ s, HasDerivAt L (L' s) s) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (ha : loopRate k lam r L a = 0) (hb : loopRate k lam r L b = 0)
    (hc : loopRate k lam r L c ≠ 0) : ∃ s, lam < k * ((1 - r s) * L' s - r' s * L s) := by
  by_contra hno
  push Not at hno
  have hd : ∀ s, HasDerivAt (loopRate k lam r L) (k * ((1 - r s) * L' s - r' s * L s) - lam) s :=
    fun s => by
      have h1 : HasDerivAt (fun x => 1 - r x) (0 - r' s) s := (hasDerivAt_const s (1 : ℝ)).sub (hr s)
      have := ((h1.const_mul k).mul (hL s)).sub ((hasDerivAt_id' s).const_mul lam)
      unfold loopRate; convert this using 1; ring
  have hanti : Antitone (loopRate k lam r L) :=
    antitone_of_hasDerivAt_nonpos hd fun s => by
      have := hno s; simp only [Pi.zero_apply]; linarith
  have h1 := hanti hac.le
  have h2 := hanti hcb.le
  exact hc (le_antisymm (by linarith) (by linarith))

/-- **Under hardening the light must rise with the store.** -/
theorem hardening_needs_rising_light {k lam : ℝ} {r r' L L' : ℝ → ℝ}
    (hr : ∀ s, HasDerivAt r (r' s) s) (hL : ∀ s, HasDerivAt L (L' s) s)
    (hhard : ∀ s, 0 ≤ r' s) (hL0 : ∀ s, 0 ≤ L s) (hk : 0 ≤ k) (hr1 : ∀ s, r s ≤ 1)
    (hl : 0 ≤ lam) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (ha : loopRate k lam r L a = 0) (hb : loopRate k lam r L b = 0)
    (hc : loopRate k lam r L c ≠ 0) : ∃ s, 0 < L' s ∧ lam < k * (1 - r s) * L' s := by
  obtain ⟨s, hs⟩ := second_rest_needs_rising_intake hr hL hac hcb ha hb hc
  have h1 : 0 ≤ k * (r' s * L s) := mul_nonneg hk (mul_nonneg (hhard s) (hL0 s))
  have h2 : lam < k * (1 - r s) * L' s := by nlinarith
  refine ⟨s, ?_, h2⟩
  by_contra hn; push Not at hn
  have : k * (1 - r s) * L' s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk (by linarith [hr1 s])) hn
  linarith

/-- **Fixed light: the softening case.** With a constant light the condition is exactly the one
of `InteriorStore.second_rest_needs_softening`. -/
theorem fixed_light_is_softening_case {k I lam : ℝ} {r r' : ℝ → ℝ}
    (hr : ∀ s, HasDerivAt r (r' s) s) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (ha : storeRate k I lam r a = 0) (hb : storeRate k I lam r b = 0)
    (hc : storeRate k I lam r c ≠ 0) : ∃ s, lam < k * I * (-r' s) := by
  obtain ⟨s, hs⟩ := second_rest_needs_rising_intake (L := fun _ => I) (L' := fun _ => 0) hr
    (fun s => hasDerivAt_const s I) hac hcb ha hb hc
  exact ⟨s, by linarith⟩

/-- **Contrast.** The example's patch, under any fixed light `I ≥ 0`, has exactly one resting
hardness and no second separated one (`InteriorStore`); coupled to the place, it has three. -/
theorem contrast_fixed_vs_coupled :
    (∀ I : ℝ, 0 ≤ I → ∀ ρ₁ ρ₂, plainRate 1 I (3 / 4) ρ₁ = 0 → plainRate 1 I (3 / 4) ρ₂ = 0 →
        ρ₁ = ρ₂) ∧
      (∀ I : ℝ, 0 ≤ I → ¬ ∃ a b c : ℝ, a < c ∧ c < b ∧ storeRate 1 I (3 / 4) id a = 0 ∧
        storeRate 1 I (3 / 4) id b = 0 ∧ storeRate 1 I (3 / 4) id c ≠ 0) ∧
      (patchE 0 0 = 0 ∧ placeE 0 0 = 0) ∧ (patchE (2 / 5) (1 / 2) = 0 ∧ placeE (2 / 5) (1 / 2) = 0) ∧
      (patchE (2 / 3) (3 / 2) = 0 ∧ placeE (2 / 3) (3 / 2) = 0) := by
  refine ⟨fun I hI ρ₁ ρ₂ h1 h2 => ?_, fun I hI ⟨a, b, c, hac, hcb, ha, hb, hc⟩ => ?_,
    (example_rest_iff 0 0).2 (Or.inl ⟨rfl, rfl⟩),
    (example_rest_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (example_rest_iff _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · have hpos : 0 < 1 * I + 3 / 4 := by linarith
    rw [plain_rest_iff hpos] at h1 h2
    rw [h1, h2]
  · obtain ⟨s, hs⟩ := second_rest_needs_softening (r' := fun _ => 1)
      (fun s => hasDerivAt_id s) hac hcb ha hb hc
    linarith

/-- **The place's resting answer and its slope.** If `E s = G (r s · E s)` for every store `s`,
then `E' (1 - G' r) = G' r' E` at each store. -/
theorem resting_answer_slope {r E G : ℝ → ℝ} {s r' E' q : ℝ}
    (hrest : ∀ x, E x = G (r x * E x)) (hG : HasDerivAt G q (r s * E s))
    (hr : HasDerivAt r r' s) (hE : HasDerivAt E E' s) : E' * (1 - q * r s) = q * r' * E s := by
  have hfun : E = fun x => G (r x * E x) := funext hrest
  have h2 : HasDerivAt (fun x => G (r x * E x)) (q * (r' * E s + r s * E')) s :=
    hG.comp s (hr.mul hE)
  rw [← hfun] at h2
  have := hE.unique h2
  linear_combination this

/-- **The exact condition on the two slopes.** With the place's slope `q = G'` and the patch's
hardening slope `r'`, on a branch where `q r < 1`: the intake rises faster than the loss exactly
when `k r' E (q - 1) > λ (1 - q r)`. -/
theorem two_slope_condition {k lam r r' E E' q : ℝ} (hq : q * r < 1)
    (hslope : E' * (1 - q * r) = q * r' * E) :
    lam < k * ((1 - r) * E' - r' * E) ↔ lam * (1 - q * r) < k * r' * E * (q - 1) := by
  have hD : 0 < 1 - q * r := by linarith
  have key : k * ((1 - r) * E' - r' * E) * (1 - q * r) = k * r' * E * (q - 1) := by
    have : (1 - r) * E' * (1 - q * r) = (1 - r) * (q * r' * E) := by rw [← hslope]; ring
    linear_combination k * this
  rw [← key]
  exact (mul_lt_mul_iff_of_pos_right hD).symm

/-- **Memory needs both a place that amplifies and a patch that hardens.** -/
theorem memory_needs_gain_and_hardening {k lam r r' E q : ℝ} (hk : 0 ≤ k) (hr' : 0 ≤ r')
    (hE : 0 ≤ E) (hl : 0 ≤ lam) (hq : q * r < 1)
    (h : lam * (1 - q * r) < k * r' * E * (q - 1)) : 1 < q ∧ 0 < r' := by
  have h0 : 0 < k * r' * E * (q - 1) := lt_of_le_of_lt (mul_nonneg hl (by linarith)) h
  have hkrE : 0 ≤ k * r' * E := mul_nonneg (mul_nonneg hk hr') hE
  refine ⟨?_, ?_⟩
  · by_contra hn; push Not at hn
    have := mul_nonpos_of_nonneg_of_nonpos hkrE (by linarith : q - 1 ≤ 0)
    linarith
  · rcases hr'.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h0; simp at h0

/-- **The same condition is the saddle condition of the coupled pair.** For patch
`s' = k (1 - r(s)) e - λ s` and place `e' = τ (G(r(s) e) - e)`, the Jacobian determinant is
`τ (k r' e (1 - q) + λ (1 - q r))`. -/
theorem jac_det_identity (τ k lam r r' e q : ℝ) :
    (-k * r' * e - lam) * (τ * (q * r - 1)) - (k * (1 - r)) * (τ * (q * r' * e)) =
      τ * (k * r' * e * (1 - q) + lam * (1 - q * r)) := by ring

theorem saddle_iff_two_slope {τ k lam r r' e q : ℝ} (hτ : 0 < τ) :
    (-k * r' * e - lam) * (τ * (q * r - 1)) - (k * (1 - r)) * (τ * (q * r' * e)) < 0 ↔
      lam * (1 - q * r) < k * r' * e * (q - 1) := by
  rw [jac_det_identity]
  constructor
  · intro h
    have := (mul_neg_iff.1 h)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · intro h; exact mul_neg_of_pos_of_neg hτ (by linarith)

/-- **Rising intake at a rest forces two more rests.** -/
theorem three_rests_of_rising {Φ : ℝ → ℝ} {s₀ S D : ℝ} (hc : Continuous Φ) (h0 : 0 ≤ Φ 0)
    (hs₀ : 0 < s₀) (hrest : Φ s₀ = 0) (hd : HasDerivAt Φ D s₀) (hD : 0 < D) (hS : s₀ < S)
    (hneg : Φ S < 0) :
    ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ < s₀ ∧ s₀ < s₂ ∧ s₂ < S ∧ Φ s₁ = 0 ∧ Φ s₂ = 0 := by
  have hsl := hasDerivAt_iff_tendsto_slope.1 hd
  have hev : ∀ᶠ x in 𝓝[≠] s₀, 0 < slope Φ s₀ x := hsl.eventually (lt_mem_nhds hD)
  have hR : ∀ᶠ x in 𝓝[>] s₀, 0 < slope Φ s₀ x ∧ x < S :=
    (hev.filter_mono (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).and
      (nhdsWithin_le_nhds (gt_mem_nhds hS))
  have hL : ∀ᶠ x in 𝓝[<] s₀, 0 < slope Φ s₀ x ∧ 0 < x :=
    (hev.filter_mono (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))).and
      (nhdsWithin_le_nhds (lt_mem_nhds hs₀))
  obtain ⟨b, ⟨hbs, hbS⟩, hb⟩ := (hR.and self_mem_nhdsWithin).exists
  obtain ⟨a, ⟨has, ha0⟩, ha⟩ := (hL.and self_mem_nhdsWithin).exists
  rw [slope_def_field, hrest] at hbs has
  have hΦb : 0 < Φ b := by
    have hb' : 0 < b - s₀ := by linarith [show s₀ < b from hb]
    have := (div_pos_iff.1 hbs); rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hΦa : Φ a < 0 := by
    have ha' : a - s₀ < 0 := by linarith [show a < s₀ from ha]
    have := (div_pos_iff.1 has); rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  have ha_lt : a < s₀ := ha
  have hb_gt : s₀ < b := hb
  obtain ⟨s₁, hs₁, hz₁⟩ := intermediate_value_Icc' ha0.le hc.continuousOn ⟨hΦa.le, h0⟩
  obtain ⟨s₂, hs₂, hz₂⟩ := intermediate_value_Icc' hbS.le hc.continuousOn ⟨hneg.le, hΦb.le⟩
  refine ⟨s₁, s₂, hs₁.1, ?_, ?_, ?_, hz₁, hz₂⟩
  · have : s₁ ≠ a := by rintro rfl; linarith
    have := lt_of_le_of_ne hs₁.2 this
    linarith
  · linarith [hs₂.1]
  · have : s₂ ≠ S := by rintro rfl; linarith
    exact lt_of_le_of_ne hs₂.2 this

/-- **The general sufficient condition, on a branch of the place's resting answer.** -/
theorem coupled_three_rests {k lam : ℝ} {r E G : ℝ → ℝ} {s₀ S r' E' q : ℝ}
    (hrc : Continuous r) (hEc : Continuous E) (hrest : ∀ x, E x = G (r x * E x))
    (hr : HasDerivAt r r' s₀) (hE : HasDerivAt E E' s₀) (hG : HasDerivAt G q (r s₀ * E s₀))
    (h0 : 0 ≤ k * (1 - r 0) * E 0) (hs₀ : 0 < s₀) (hrest₀ : loopRate k lam r E s₀ = 0)
    (hq : q * r s₀ < 1) (hcond : lam * (1 - q * r s₀) < k * r' * E s₀ * (q - 1))
    (hS : s₀ < S) (hneg : loopRate k lam r E S < 0) :
    ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ < s₀ ∧ s₀ < s₂ ∧ s₂ < S ∧
      loopRate k lam r E s₁ = 0 ∧ E s₁ = G (r s₁ * E s₁) ∧
      loopRate k lam r E s₂ = 0 ∧ E s₂ = G (r s₂ * E s₂) := by
  have hslope := resting_answer_slope hrest hG hr hE
  have hD := (two_slope_condition hq hslope).2 hcond
  have hd : HasDerivAt (loopRate k lam r E) (k * ((1 - r s₀) * E' - r' * E s₀) - lam) s₀ := by
    have h1 : HasDerivAt (fun x => 1 - r x) (0 - r') s₀ := (hasDerivAt_const s₀ (1 : ℝ)).sub hr
    have := ((h1.const_mul k).mul hE).sub ((hasDerivAt_id' s₀).const_mul lam)
    unfold loopRate; convert this using 1; ring
  have hcont : Continuous (loopRate k lam r E) := by unfold loopRate; fun_prop
  obtain ⟨s₁, s₂, h1, h2, h3, h4, z1, z2⟩ :=
    three_rests_of_rising hcont (by unfold loopRate; simpa using h0) hs₀ hrest₀ hd
      (by linarith) hS hneg
  exact ⟨s₁, s₂, h1, h2, h3, h4, z1, hrest s₁, z2, hrest s₂⟩

/-- **The example, read through the two slopes.** At the divide the place's slope is `25/12` and
the condition holds; at the lit state the slope is `3/4` and it fails. -/
theorem example_two_slopes :
    HasDerivAt (answer 3) (25 / 12) ((2 / 5) * (1 / 2)) ∧
      (25 / 12 : ℝ) * (2 / 5) < 1 ∧
      (3 / 4 : ℝ) * (1 - 25 / 12 * (2 / 5)) < 1 * 1 * (1 / 2) * (25 / 12 - 1) ∧
      HasDerivAt (answer 3) (3 / 4) ((2 / 3) * (3 / 2)) ∧
      (3 / 4 : ℝ) * (2 / 3) < 1 ∧
      ¬ ((3 / 4 : ℝ) * (1 - 3 / 4 * (2 / 3)) < 1 * 1 * (3 / 2) * (3 / 4 - 1)) := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  · have := answer_hasDerivAt (γ := 3) (b := (2 / 5) * (1 / 2)) (by norm_num)
    convert this using 1; norm_num
  · have := answer_hasDerivAt (γ := 3) (b := (2 / 3) * (3 / 2)) (by norm_num)
    convert this using 1; norm_num

end

end ObeliskV1.CoupledMemory
