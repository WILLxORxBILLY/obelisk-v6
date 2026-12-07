import Mathlib
import ObeliskV6.Analysis.V1.InteriorStore
import ObeliskV6.Analysis.V1.CoupledMemory
import ObeliskV6.Analysis.V1.MediumWalk

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CheckStoreMemoryMedium.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing. Taken into the proof tree on 2026-11-12 by the Claude Code
session `e13cf057` (tracker #171) from the research session's file `T3_StoreMemoryMedium.lean`
(tracker #163; pinned copy and SHA-256 in `records/runs/20261112-theorist-check-intake/input/`).
Nothing in the definitions, statements or proofs is changed. The only edits are this note and the
removal of the file's 70 `#print axioms` lines; the axiom report is `check/CheckStoreMemoryMediumAxioms.lean`.
This module is outside the build root: build it with `lake build ObeliskV1.CheckStoreMemoryMedium`.

# T3: the inside's store, the memory example, the medium (theorist check)

Agent-written (alpha-trion, 2026-11-11), **tracker #163**. A candidate check kept outside the
theory tree; it adopts nothing. Report: `records/runs/20261111-theorist-check/T3-store-memory-medium.md`.
Statements are on the record's own definitions (`InteriorStore.plainRate`, `plainRest`,
`CoupledMemory.answer`, `placeRate`, `MediumWalk.step`, `walk`, `downTot`, `acrossTot`,
`walkRem`) read from branch `claude/session-e13cf057-20261111` (commit
`c2a9ea2e92ae182f13f659b474896ab0d7a53133`), whose sources match the built library.
Every definition added here is marked `ADDED candidate encoding, adopts nothing`.
No law of change is chosen: each added law is stated as "if this law is added".
Nothing here is read as activation or as its measure.
-/

namespace ObeliskV1.TheoristCheck.T3

open Real Set Filter Topology Finset
open ObeliskV1.InteriorStore

noncomputable section

/-! ## 1. A test needing no knowledge of the uptake constant -/

/-- **The identity, continuous law.** `(1 - ρ*)(κI + λ) = λ`, whatever `κ` and `I`
(only `κI + λ ≠ 0` is used). -/
theorem room_times_speed (κ I lam : ℝ) (hpos : κ * I + lam ≠ 0) :
    (1 - plainRest κ I lam) * (κ * I + lam) = lam := by
  unfold plainRest
  field_simp
  ring

/-- **Two patches, same loss, any uptake constants and any steady lights: the same product.** -/
theorem room_times_speed_same {κ₁ I₁ κ₂ I₂ lam : ℝ} (h₁ : κ₁ * I₁ + lam ≠ 0)
    (h₂ : κ₂ * I₂ + lam ≠ 0) :
    (1 - plainRest κ₁ I₁ lam) * (κ₁ * I₁ + lam) = (1 - plainRest κ₂ I₂ lam) * (κ₂ * I₂ + lam) := by
  rw [room_times_speed _ _ _ h₁, room_times_speed _ _ _ h₂]

/-- **The deviation from rest decays exactly as `exp(-(κI+λ) t)`** (a restatement of
`plain_closed_form`, with the rate named). -/
theorem deviation_decay {κ I lam : ℝ} (hpos : 0 < κ * I + lam) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (plainRate κ I lam (ρ t)) t) (t : ℝ) (ht : 0 ≤ t) :
    ρ t - plainRest κ I lam = (ρ 0 - plainRest κ I lam) * exp (-(κ * I + lam) * t) := by
  rw [plain_closed_form hpos hρ t ht]; ring

/-- The hypothesis of the continuous statement follows from `κ > 0`, `λ > 0`, `I ≥ 0`. -/
theorem pos_of_params {κ I lam : ℝ} (hκ : 0 < κ) (hI : 0 ≤ I) (hl : 0 < lam) :
    0 < κ * I + lam := by positivity

/-- ADDED candidate encoding, adopts nothing. **The explicit Euler step** of `plainRate`
with step `τ`: `ρ ↦ ρ + τ · plainRate`. Hypothesis: the record's law, read at step `τ`.
The records have no stepped form of item 1; this is the stepped form the brief names. -/
def plainStep (τ κ I lam ρ : ℝ) : ℝ := ρ + τ * plainRate κ I lam ρ

/-- ADDED candidate encoding, adopts nothing. `n` steps of `plainStep`. -/
def plainIter (τ κ I lam ρ₀ : ℝ) : ℕ → ℝ
  | 0 => ρ₀
  | n + 1 => plainStep τ κ I lam (plainIter τ κ I lam ρ₀ n)

/-- One step multiplies the deviation from the same rest `ρ*` by `1 - τ(κI + λ)`. -/
theorem plainStep_dev (τ κ I lam ρ : ℝ) (hpos : 0 < κ * I + lam) :
    plainStep τ κ I lam ρ - plainRest κ I lam =
      (1 - τ * (κ * I + lam)) * (ρ - plainRest κ I lam) := by
  unfold plainStep; rw [plainRate_eq κ I lam ρ hpos]; ring

/-- **Closed form of the stepped law.** -/
theorem plainIter_closed (τ κ I lam ρ₀ : ℝ) (hpos : 0 < κ * I + lam) (n : ℕ) :
    plainIter τ κ I lam ρ₀ n - plainRest κ I lam =
      (1 - τ * (κ * I + lam)) ^ n * (ρ₀ - plainRest κ I lam) := by
  induction n with
  | zero => simp [plainIter]
  | succ n ih =>
    show plainStep τ κ I lam (plainIter τ κ I lam ρ₀ n) - _ = _
    rw [plainStep_dev _ _ _ _ _ hpos, ih]; ring

/-- **The stepped identity.** With per-step factor `f = 1 - τ(κI+λ)`, the observable product
is `(1 - ρ*)(1 - f) = τ λ`: the share lost per step, again free of `κ` and `I`. -/
theorem stepped_identity (τ κ I lam : ℝ) (hpos : 0 < κ * I + lam) :
    (1 - plainRest κ I lam) * (1 - (1 - τ * (κ * I + lam))) = τ * lam := by
  have := room_times_speed κ I lam hpos.ne'
  linear_combination τ * this

/-- For `0 ≤ τ(κI+λ) ≤ 1` the step is a weighted average of the current value and the rest, so
it keeps `[0,1]` (given `κI ≥ 0`, `λ ≥ 0`). -/
theorem plainStep_mem {τ κ I lam ρ : ℝ} (hκI : 0 ≤ κ * I) (hl : 0 ≤ lam) (hpos : 0 < κ * I + lam)
    (h0 : 0 ≤ τ * (κ * I + lam)) (h1 : τ * (κ * I + lam) ≤ 1) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ plainStep τ κ I lam ρ ∧ plainStep τ κ I lam ρ ≤ 1 := by
  have hd := plainStep_dev τ κ I lam ρ hpos
  obtain ⟨m0, m1⟩ := plainRest_mem hκI hl hpos
  set p := plainRest κ I lam
  set f := 1 - τ * (κ * I + lam)
  have hf0 : 0 ≤ f := by simp only [f]; linarith
  have hf1 : f ≤ 1 := by simp only [f]; linarith
  have e : plainStep τ κ I lam ρ = f * ρ + (1 - f) * p := by linarith
  rw [e]; constructor <;> nlinarith

/-- **Convergence of the stepped law exactly when the factor is inside `(-1, 1)`**, i.e. for
`0 < τ(κI+λ) < 2` (sufficiency). -/
theorem plainIter_tendsto {τ κ I lam ρ₀ : ℝ} (hpos : 0 < κ * I + lam)
    (h0 : 0 < τ * (κ * I + lam)) (h2 : τ * (κ * I + lam) < 2) :
    Tendsto (plainIter τ κ I lam ρ₀) atTop (𝓝 (plainRest κ I lam)) := by
  have hf : |1 - τ * (κ * I + lam)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf).mul_const (ρ₀ - plainRest κ I lam)
  rw [zero_mul] at h
  have h' := h.add_const (plainRest κ I lam)
  rw [zero_add] at h'
  refine h'.congr fun n => ?_
  have := plainIter_closed τ κ I lam ρ₀ hpos n
  linarith

/-- **No convergence for `τ(κI+λ) ≥ 2`** from any start other than the rest: the deviation
never shrinks. -/
theorem plainIter_no_decay {τ κ I lam ρ₀ : ℝ} (hpos : 0 < κ * I + lam)
    (h2 : 2 ≤ τ * (κ * I + lam)) (n : ℕ) :
    |ρ₀ - plainRest κ I lam| ≤ |plainIter τ κ I lam ρ₀ n - plainRest κ I lam| := by
  rw [plainIter_closed τ κ I lam ρ₀ hpos n, abs_mul, abs_pow]
  have : 1 ≤ |1 - τ * (κ * I + lam)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have := one_le_pow₀ (n := n) this
  nlinarith [abs_nonneg (ρ₀ - plainRest κ I lam)]

/-- **The stepped law can leave `[0,1]` once `τ(κI+λ) > 1`.** With `κ = I = 1`, `λ = 3`, start
`ρ₀ = 1`: `τ = 3/7` (`τ(κI+λ) = 12/7`, still convergent) gives `-2/7` after one step;
`τ = 1/2` (`τ(κI+λ) = 2`, the boundary) gives `-1/2`. -/
theorem plainStep_leaves :
    plainStep (1 / 2) 1 1 3 1 = -1 / 2 ∧ plainStep (3 / 7) 1 1 3 1 = -2 / 7 := by
  unfold plainStep plainRate; constructor <;> norm_num

/-! ## 2. When the clock matters -/

/-- **(a) Continuous law, light varying in time, no loss: the closed form solves the law.**
If `J` has derivative `I t` (any antiderivative), then `ρ t = 1 - (1 - ρ₀) e^{-κ (J t - J 0)}`
satisfies `ρ' = κ I (1 - ρ)`. -/
theorem noLoss_formula_solves {κ ρ₀ : ℝ} {I J : ℝ → ℝ} (hJ : ∀ t, HasDerivAt J (I t) t) (t : ℝ) :
    HasDerivAt (fun s => 1 - (1 - ρ₀) * exp (-κ * (J s - J 0)))
      (κ * I t * (1 - (1 - (1 - ρ₀) * exp (-κ * (J t - J 0))))) t := by
  have h1 : HasDerivAt (fun s => -κ * (J s - J 0)) (-κ * I t) t :=
    ((hJ t).sub_const (J 0)).const_mul (-κ)
  have h2 := (h1.exp.const_mul (1 - ρ₀)).const_sub 1
  convert h2 using 1; ring

/-- **(a), with `J` the integral of a continuous light.** -/
theorem noLoss_formula_solves_integral {κ ρ₀ : ℝ} {I : ℝ → ℝ} (hI : Continuous I) (t : ℝ) :
    HasDerivAt (fun s => 1 - (1 - ρ₀) * exp (-κ * ∫ u in (0:ℝ)..s, I u))
      (κ * I t * (1 - (1 - (1 - ρ₀) * exp (-κ * ∫ u in (0:ℝ)..t, I u)))) t := by
  have hJ : ∀ s, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, I u) (I s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hI.intervalIntegrable _ _)
      (hI.stronglyMeasurableAtFilter _ _) hI.continuousAt
  have := noLoss_formula_solves (κ := κ) (ρ₀ := ρ₀) hJ t
  simpa using this

/-- **(a), uniqueness: every run is the closed form.** Any `ρ` with `ρ' = κ I (1 - ρ)` on
`[0, ∞)` satisfies `1 - ρ t = (1 - ρ 0) e^{-κ (J t - J 0)}`. -/
theorem noLoss_closed_form {κ : ℝ} {I J ρ : ℝ → ℝ} (hJ : ∀ t, HasDerivAt J (I t) t)
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (κ * I t * (1 - ρ t)) t) :
    ∀ t, 0 ≤ t → 1 - ρ t = (1 - ρ 0) * exp (-κ * (J t - J 0)) := by
  have hW : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1 - ρ s) * exp (κ * (J s - J 0))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s => κ * (J s - J 0)) (κ * I t) t :=
      ((hJ t).sub_const (J 0)).const_mul κ
    have h2 := ((hρ t ht).const_sub 1).mul h1.exp
    convert h2 using 1; ring
  intro t ht
  have h := const_of_hasDerivAt_zero_Ici hW t ht
  simp only [sub_self, mul_zero, exp_zero, mul_one] at h
  have he : exp (κ * (J t - J 0)) * exp (-κ * (J t - J 0)) = 1 := by rw [← exp_add]; simp
  calc 1 - ρ t = (1 - ρ t) * exp (κ * (J t - J 0)) * exp (-κ * (J t - J 0)) := by
        rw [mul_assoc, he, mul_one]
    _ = (1 - ρ 0) * exp (-κ * (J t - J 0)) := by rw [h]

/-- **(a), the consequence: only the total received matters.** Two lights with the same total
over `[0, T]` and the same start give the same hardness at `T`. -/
theorem noLoss_only_total {κ T : ℝ} (hT : 0 ≤ T) {I₁ I₂ J₁ J₂ ρ₁ ρ₂ : ℝ → ℝ}
    (hJ₁ : ∀ t, HasDerivAt J₁ (I₁ t) t) (hJ₂ : ∀ t, HasDerivAt J₂ (I₂ t) t)
    (hρ₁ : ∀ t, 0 ≤ t → HasDerivAt ρ₁ (κ * I₁ t * (1 - ρ₁ t)) t)
    (hρ₂ : ∀ t, 0 ≤ t → HasDerivAt ρ₂ (κ * I₂ t * (1 - ρ₂ t)) t)
    (h0 : ρ₁ 0 = ρ₂ 0) (htot : J₁ T - J₁ 0 = J₂ T - J₂ 0) : ρ₁ T = ρ₂ T := by
  have e1 := noLoss_closed_form hJ₁ hρ₁ T hT
  have e2 := noLoss_closed_form hJ₂ hρ₂ T hT
  rw [htot, h0] at e1
  linarith

/-- ADDED candidate encoding, adopts nothing. **The stepped law with no loss**: one step with
arrival `x` takes `ρ` to `ρ + κ x (1 - ρ)`; a list of arrivals is applied in order. -/
def steppedNoLoss (κ ρ₀ : ℝ) (l : List ℝ) : ℝ := l.foldl (fun ρ x => ρ + κ * x * (1 - ρ)) ρ₀

/-- **(b) The product form.** `1 - ρ_N = (1 - ρ₀) Π (1 - κ aₙ)`. -/
theorem steppedNoLoss_prod (κ : ℝ) (l : List ℝ) :
    ∀ ρ₀, 1 - steppedNoLoss κ ρ₀ l = (1 - ρ₀) * (l.map (fun x => 1 - κ * x)).prod := by
  induction l with
  | nil => intro ρ₀; simp [steppedNoLoss]
  | cons x l ih =>
    intro ρ₀
    have := ih (ρ₀ + κ * x * (1 - ρ₀))
    simp only [steppedNoLoss, List.foldl_cons, List.map_cons, List.prod_cons] at this ⊢
    rw [this]; ring

/-- **(b) Order does not matter.** -/
theorem steppedNoLoss_perm (κ ρ₀ : ℝ) {l l' : List ℝ} (h : l.Perm l') :
    steppedNoLoss κ ρ₀ l = steppedNoLoss κ ρ₀ l' := by
  have e1 := steppedNoLoss_prod κ l ρ₀
  have e2 := steppedNoLoss_prod κ l' ρ₀
  rw [(h.map _).prod_eq] at e1
  linarith

/-- **(b) The reviewer's example.** `κ = 1/2`, `ρ₀ = 0`: arrivals `(1, 1)` give `3/4`,
`(2, 0)` give `1`; same total `2`. -/
theorem steppedNoLoss_example :
    steppedNoLoss (1 / 2) 0 [1, 1] = 3 / 4 ∧ steppedNoLoss (1 / 2) 0 [2, 0] = 1 := by
  unfold steppedNoLoss; constructor <;> norm_num

/-- **(b) In general the total does not determine the result.** For every `κ ≠ 0`, every start
`ρ₀ ≠ 1` and every total `S ≠ 0`, the splits `(S/2, S/2)` and `(S, 0)` of the same total give
different final hardness: the one-step split is harder by exactly `(1 - ρ₀) κ² S² / 4`. -/
theorem steppedNoLoss_split_matters {κ ρ₀ S : ℝ} (hκ : κ ≠ 0) (hρ : ρ₀ ≠ 1) (hS : S ≠ 0) :
    steppedNoLoss κ ρ₀ [S, 0] - steppedNoLoss κ ρ₀ [S / 2, S / 2] = (1 - ρ₀) * κ ^ 2 * S ^ 2 / 4 ∧
      steppedNoLoss κ ρ₀ [S / 2, S / 2] ≠ steppedNoLoss κ ρ₀ [S, 0] := by
  have hd : steppedNoLoss κ ρ₀ [S, 0] - steppedNoLoss κ ρ₀ [S / 2, S / 2] =
      (1 - ρ₀) * κ ^ 2 * S ^ 2 / 4 := by
    unfold steppedNoLoss; simp; ring
  refine ⟨hd, fun h => ?_⟩
  rw [h, sub_self] at hd
  have h1 : 1 - ρ₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have : (1 - ρ₀) * κ ^ 2 * S ^ 2 / 4 ≠ 0 := by positivity
  exact this hd.symm

/-- ADDED candidate encoding, adopts nothing. **The stepped law with loss**: per step, arrival
`x` hardens by `κ x (1 - ρ)` and a share `μ` of the hardness is lost (`μ = λτ`). -/
def steppedLoss (κ μ ρ₀ : ℝ) (l : List ℝ) : ℝ :=
  l.foldl (fun ρ x => ρ + κ * x * (1 - ρ) - μ * ρ) ρ₀

/-- **(c) With loss, swapping two arrivals changes the result.** `κ = μ = 1/2`, `ρ₀ = 0`:
arrivals `(1, 0)` give `1/4`, `(0, 1)` give `1/2`. -/
theorem steppedLoss_order_matters :
    steppedLoss (1 / 2) (1 / 2) 0 [1, 0] = 1 / 4 ∧ steppedLoss (1 / 2) (1 / 2) 0 [0, 1] = 1 / 2 := by
  unfold steppedLoss; constructor <;> norm_num

/-! ## 3. The memory example is a fold (general `γ, κ, λ`) -/

open ObeliskV1.CoupledMemory

/-- The patch with uptake `κ`, loss `λ`, under the place's sending `e` is `plainRate κ e λ ρ`. -/
theorem rest_iff_nonneg_gain {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) (ρ e : ℝ) :
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e) ↔
      (ρ = 0 ∧ e = 0) ∨
        (0 < e ∧ κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 ∧ ρ * (κ * e + lam) = κ * e) := by
  rcases le_or_gt 1 γ with h1 | h1
  · exact general_rest_iff hκ hl h1 ρ e
  constructor
  · rintro ⟨h1', h2⟩
    unfold plainRate at h1'
    rcases le_or_gt (ρ * e) 0 with hb | hb
    · rw [answer_of_nonpos hb] at h2
      subst h2
      left; refine ⟨?_, rfl⟩
      have : lam * ρ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hl.ne'
    · exfalso
      rw [answer_of_pos hb.le] at h2
      have hd : ρ * e + 1 ≠ 0 := by linarith
      have he : e ≠ 0 := by rintro rfl; simp at hb
      have h3 : γ * (ρ * e) = e * (ρ * e + 1) := by rw [div_eq_iff hd] at h2; linarith
      have h4 : ρ * γ = ρ * e + 1 := by
        apply mul_left_cancel₀ he; linarith
      -- ρ * γ < ρ * e + 1 whatever the sign of ρ, for 0 ≤ γ < 1
      rcases le_or_gt ρ 0 with hρ | hρ
      · nlinarith
      · -- ρ > 0, so e > 0, and ρ < 1 from the patch's rest
        have hepos : 0 < e := by
          by_contra hn; push Not at hn; nlinarith
        have hρ1 : ρ < 1 := by
          have : ρ * (κ * e + lam) = κ * e := by linarith
          by_contra hn; push Not at hn
          nlinarith [mul_pos hκ hepos]
        nlinarith
  · rintro (h | h)
    · exact (general_rest_iff hκ hl le_rfl ρ e).2 (Or.inl h) |>.imp (by
        rintro -; obtain ⟨rfl, rfl⟩ := h; simp [plainRate]) (by
        rintro -; obtain ⟨rfl, rfl⟩ := h; simp [answer_of_nonpos])
    · exfalso
      obtain ⟨he, hq, -⟩ := h
      nlinarith [mul_pos hκ he, mul_pos (mul_pos hκ he) he]

/-- **The hypothesis `γ ≥ 0` is needed.** With a negative gain `γ = -3` (`κ = 1`, `λ = 4`) there
is a non-silent resting state `(ρ, e) = (-1, -2)` off the meaningful region, although `γ < 1`. -/
theorem negative_gain_rest :
    plainRate 1 (-2) 4 (-1) = 0 ∧ answer (-3) ((-1) * (-2)) = -2 := by
  refine ⟨by unfold plainRate; norm_num, ?_⟩
  rw [answer_of_pos (by norm_num)]; norm_num

/-- **Silence is a resting state for every gain.** -/
theorem silence_rest (κ lam γ : ℝ) : plainRate κ 0 lam 0 = 0 ∧ answer γ (0 * 0) = 0 := by
  simp [plainRate, answer_of_nonpos]

/-- **Existence of a non-silent resting state exactly when `γ > 1` and `(γ - 1)² ≥ 4λ/κ`**
(for `κ, λ > 0`, `γ ≥ 0`). -/
theorem nonsilent_exists_iff {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) :
    (∃ ρ e, plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e ∧ ¬ (ρ = 0 ∧ e = 0)) ↔
      1 < γ ∧ 4 * lam / κ ≤ (γ - 1) ^ 2 := by
  have hk4 : κ * (4 * lam / κ) = 4 * lam := by field_simp
  constructor
  · rintro ⟨ρ, e, h1, h2, hne⟩
    rcases (rest_iff_nonneg_gain hκ hl hγ ρ e).1 ⟨h1, h2⟩ with h | ⟨he, hq, -⟩
    · exact absurd h hne
    · -- e > 0 root: sum of roots γ - 1 > 0 and discriminant ≥ 0
      have hg : 1 < γ := by
        by_contra hn; push Not at hn
        nlinarith [mul_pos hκ he, mul_pos (mul_pos hκ he) he]
      refine ⟨hg, ?_⟩
      -- κ (2e - (γ - 1))² = κ (γ - 1)² - 4λ ≥ 0
      have : κ * (2 * e - (γ - 1)) ^ 2 = κ * (γ - 1) ^ 2 - 4 * lam := by nlinarith
      have h0 : 0 ≤ κ * (2 * e - (γ - 1)) ^ 2 := by positivity
      have : 4 * lam ≤ κ * (γ - 1) ^ 2 := by linarith
      rw [div_le_iff₀ hκ]; linarith
  · rintro ⟨hg, hD⟩
    set q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    have hD0 : 0 ≤ (γ - 1) ^ 2 - 4 * lam / κ := by linarith
    have hq2 : q ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt hD0
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    set e := ((γ - 1) + q) / 2
    have he : 0 < e := by simp only [e]; linarith
    have hquad : κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 := by simp only [e]; nlinarith
    set ρ := κ * e / (κ * e + lam)
    have hρ : ρ * (κ * e + lam) = κ * e := by
      simp only [ρ]; field_simp
    refine ⟨ρ, e, ?_⟩
    have := (rest_iff_nonneg_gain hκ hl hγ ρ e).2 (Or.inr ⟨he, hquad, hρ⟩)
    exact ⟨this.1, this.2, fun h => by linarith [h.2]⟩

/-- **The fold: at equality the non-silent resting states coincide** at
`e = (γ - 1)/2 > 0` (a state of finite size), with `ρ = κ e/(κ e + λ)`; it is the only one. -/
theorem fold_unique {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 < γ)
    (hD : (γ - 1) ^ 2 = 4 * lam / κ) (ρ e : ℝ) :
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e ∧ ¬ (ρ = 0 ∧ e = 0)) ↔
      (e = (γ - 1) / 2 ∧ ρ = κ * e / (κ * e + lam)) := by
  have hk4 : κ * (4 * lam / κ) = 4 * lam := by field_simp
  constructor
  · rintro ⟨h1, h2, hne⟩
    rcases (rest_iff_nonneg_gain hκ hl (by linarith) ρ e).1 ⟨h1, h2⟩ with h | ⟨he, hq, hρ⟩
    · exact absurd h hne
    · have hsq : κ * (2 * e - (γ - 1)) ^ 2 = 0 := by nlinarith
      have : (2 * e - (γ - 1)) ^ 2 = 0 := by
        rcases mul_eq_zero.1 hsq with h | h
        · exact absurd h hκ.ne'
        · exact h
      have he' : e = (γ - 1) / 2 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
      refine ⟨he', ?_⟩
      rw [eq_div_iff (by positivity)]; exact hρ
  · rintro ⟨he, hρ⟩
    have hepos : 0 < e := by rw [he]; linarith
    have hquad : κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 := by rw [he]; nlinarith
    have hρ' : ρ * (κ * e + lam) = κ * e := by rw [hρ]; field_simp
    have := (rest_iff_nonneg_gain hκ hl (by linarith) ρ e).2 (Or.inr ⟨hepos, hquad, hρ'⟩)
    exact ⟨this.1, this.2, fun h => by linarith [h.2]⟩

/-- At the fold, `e = (γ-1)/2 = √(λ/κ)`. -/
theorem fold_value {κ lam γ : ℝ} (hγ : 1 < γ) (hD : (γ - 1) ^ 2 = 4 * lam / κ) :
    (γ - 1) / 2 = Real.sqrt (lam / κ) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
  have : lam / κ = (4 * lam / κ) / 4 := by ring
  rw [this, ← hD]; ring

/-- **Beyond the fold: exactly two non-silent resting states**, with the closed forms
`e± = ((γ-1) ± √((γ-1)² - 4λ/κ))/2`, `ρ± = κ e±/(κ e± + λ)`. -/
theorem two_rests_exactly {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 < γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) (ρ e : ℝ) :
    let q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e ∧ ¬ (ρ = 0 ∧ e = 0)) ↔
      ((e = ((γ - 1) + q) / 2 ∨ e = ((γ - 1) - q) / 2) ∧ ρ = κ * e / (κ * e + lam)) := by
  intro q
  obtain ⟨hlo, hlt, hr1, hr2⟩ := general_two_roots hκ hl hγ hD
  have hD0 : 0 < (γ - 1) ^ 2 - 4 * lam / κ := by linarith
  have hq2 : q ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt hD0.le
  have hk4 : κ * (4 * lam / κ) = 4 * lam := by field_simp
  -- factorisation of the quadratic
  have hfac : ∀ x, κ * x ^ 2 - κ * (γ - 1) * x + lam =
      κ * ((x - ((γ - 1) + q) / 2) * (x - ((γ - 1) - q) / 2)) := by
    intro x; nlinarith [hq2, hk4]
  constructor
  · rintro ⟨h1, h2, hne⟩
    rcases (rest_iff_nonneg_gain hκ hl (by linarith) ρ e).1 ⟨h1, h2⟩ with h | ⟨he, hq, hρ⟩
    · exact absurd h hne
    · rw [hfac] at hq
      have hprod := (mul_eq_zero.1 hq).resolve_left hκ.ne'
      refine ⟨?_, by rw [eq_div_iff (by positivity)]; exact hρ⟩
      rcases mul_eq_zero.1 hprod with h | h
      · left; linarith
      · right; linarith
  · rintro ⟨hroot, hρ⟩
    have hepos : 0 < e := by rcases hroot with h | h <;> rw [h] <;> linarith
    have hquad : κ * e ^ 2 - κ * (γ - 1) * e + lam = 0 := by
      rcases hroot with h | h <;> rw [h]
      · exact hr2
      · exact hr1
    have hρ' : ρ * (κ * e + lam) = κ * e := by rw [hρ]; field_simp
    have := (rest_iff_nonneg_gain hκ hl (by linarith) ρ e).2 (Or.inr ⟨hepos, hquad, hρ'⟩)
    exact ⟨this.1, this.2, fun h => by linarith [h.2]⟩

/-- The two roots multiply to `λ/κ`, so the lower is below `√(λ/κ)` and the upper above:
`κ e₋² < λ < κ e₊²`. -/
theorem roots_straddle {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 < γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) :
    let q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    κ * (((γ - 1) - q) / 2) ^ 2 < lam ∧ lam < κ * (((γ - 1) + q) / 2) ^ 2 := by
  intro q
  obtain ⟨hlo, hlt, hr1, hr2⟩ := general_two_roots hκ hl hγ hD
  have hD0 : 0 < (γ - 1) ^ 2 - 4 * lam / κ := by linarith
  have hq2 : q ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt hD0.le
  have hk4 : κ * (4 * lam / κ) = 4 * lam := by field_simp
  have hprod : κ * ((((γ - 1) - q) / 2) * (((γ - 1) + q) / 2)) = lam := by nlinarith
  constructor <;> nlinarith [mul_pos hκ hlo, mul_pos hκ (show 0 < ((γ - 1) + q) / 2 by linarith)]

/-! ### Stability under the ADDED two-speed law

The records have no law of change for the place. `CoupledMemory.placeRate τ γ ρ e =
τ (answer γ (ρ e) - e)` is the research session's addition (`coupled_example.py`, `fast = τ`),
and the patch moves by `plainRate κ e λ ρ`. Everything below is "if this law is added". -/

theorem patch_hasDerivAt_ρ (κ lam ρ e : ℝ) :
    HasDerivAt (fun x => plainRate κ e lam x) (-κ * e - lam) ρ := by
  have := (((hasDerivAt_id' ρ).const_sub 1).const_mul κ |>.mul_const e).sub
    ((hasDerivAt_id' ρ).const_mul lam)
  unfold plainRate; convert this using 1; ring

theorem patch_hasDerivAt_e (κ lam ρ e : ℝ) :
    HasDerivAt (fun y => plainRate κ y lam ρ) (κ * (1 - ρ)) e := by
  have := ((hasDerivAt_id' e).const_mul (κ * (1 - ρ))).sub_const (lam * ρ)
  unfold plainRate; convert this using 1; ring

theorem place_hasDerivAt_ρ {τ γ ρ e : ℝ} (hb : 0 < ρ * e) :
    HasDerivAt (fun x => placeRate τ γ x e) (τ * (γ / (ρ * e + 1) ^ 2 * e)) ρ := by
  have h1 : HasDerivAt (fun x => x * e) e ρ := by simpa using (hasDerivAt_id' ρ).mul_const e
  have := (((answer_hasDerivAt (γ := γ) hb).comp ρ h1).sub_const e).const_mul τ
  unfold placeRate; convert this using 1
  funext x; simp

theorem place_hasDerivAt_e {τ γ ρ e : ℝ} (hb : 0 < ρ * e) :
    HasDerivAt (fun y => placeRate τ γ ρ y) (τ * (γ / (ρ * e + 1) ^ 2 * ρ - 1)) e := by
  have h1 : HasDerivAt (fun y => ρ * y) ρ e := by simpa using (hasDerivAt_id' e).const_mul ρ
  have := (((answer_hasDerivAt (γ := γ) hb).comp e h1).sub (hasDerivAt_id' e)).const_mul τ
  unfold placeRate; convert this using 1
  funext y; simp [Function.comp_def]

/-- At silence the partials are `-λ`, `κ` (patch) and `0`, `-τ` (place), for every `γ`. -/
theorem silence_partials (κ lam τ γ : ℝ) :
    HasDerivAt (fun x => plainRate κ 0 lam x) (-lam) 0 ∧
    HasDerivAt (fun y => plainRate κ y lam 0) κ 0 ∧
    HasDerivAt (fun x => placeRate τ γ x 0) 0 0 ∧
    HasDerivAt (fun y => placeRate τ γ 0 y) (-τ) 0 := by
  refine ⟨by simpa using patch_hasDerivAt_ρ κ lam 0 0, by simpa using patch_hasDerivAt_e κ lam 0 0,
    ?_, ?_⟩
  · have : (fun x => placeRate τ γ x 0) = fun _ => 0 := by
      funext x; simp [placeRate, answer_of_nonpos]
    rw [this]; exact hasDerivAt_const _ _
  · have : (fun y => placeRate τ γ 0 y) = fun y => -τ * y := by
      funext y; simp [placeRate, answer_of_nonpos]
    rw [this]; simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-τ)

/-- **Silence: determinant `λτ > 0`, trace `-(λ+τ) < 0`, for every `γ` and every `τ > 0`.**
(The matrix `[[-λ, κ], [0, -τ]]` is triangular: eigenvalues `-λ`, `-τ`, independent of `γ`.) -/
theorem silence_det_trace {lam τ : ℝ} (hl : 0 < lam) (hτ : 0 < τ) (κ : ℝ) :
    (-lam) * (-τ) - κ * 0 = lam * τ ∧ 0 < lam * τ ∧ -lam + -τ < 0 := by
  refine ⟨by ring, by positivity, by linarith⟩

/-- At a non-silent rest the place's slope `q = γ/(1+ρe)²` satisfies `q ρ = 1/(1+ρe) < 1`
(the branch condition of C-049 item 6 holds automatically). -/
theorem branch_condition {κ lam γ ρ e : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (h1 : plainRate κ e lam ρ = 0) (h2 : answer γ (ρ * e) = e) (hne : ¬ (ρ = 0 ∧ e = 0)) :
    0 < ρ * e ∧ γ / (ρ * e + 1) ^ 2 * ρ * (ρ * e + 1) = 1 ∧ γ / (ρ * e + 1) ^ 2 * ρ < 1 := by
  rcases (rest_iff_nonneg_gain hκ hl hγ ρ e).1 ⟨h1, h2⟩ with h | ⟨he, hq, hρ⟩
  · exact absurd h hne
  have hρpos : 0 < ρ := by
    have : ρ = κ * e / (κ * e + lam) := by rw [eq_div_iff (by positivity)]; exact hρ
    rw [this]; positivity
  have hb : 0 < ρ * e := mul_pos hρpos he
  rw [answer_of_pos hb.le, div_eq_iff (by linarith)] at h2
  -- γ ρ e = e (ρ e + 1), so γ ρ = ρ e + 1
  have hg : γ * ρ = ρ * e + 1 := by
    apply mul_left_cancel₀ he.ne'; linarith
  have hd : 0 < ρ * e + 1 := by linarith
  have key : γ / (ρ * e + 1) ^ 2 * ρ * (ρ * e + 1) = 1 := by
    field_simp; nlinarith
  refine ⟨hb, key, ?_⟩
  have : γ / (ρ * e + 1) ^ 2 * ρ = 1 / (ρ * e + 1) := by
    field_simp; field_simp at key; linarith
  rw [this, div_lt_one hd]; linarith

/-- **Determinant and trace at a non-silent rest, every `γ ≥ 0`, every `τ > 0`.** With
`J = [[-κe-λ, κ(1-ρ)], [τ q e, τ(qρ - 1)]]`, `q = γ/(1+ρe)²`:
`det · (κe + κe² + λ) = τ (κe + λ)(κe² - λ)` and `trace < 0`. -/
theorem nonsilent_det_trace {κ lam γ τ ρ e : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (hτ : 0 < τ) (h1 : plainRate κ e lam ρ = 0) (h2 : answer γ (ρ * e) = e)
    (hne : ¬ (ρ = 0 ∧ e = 0)) :
    let q := γ / (ρ * e + 1) ^ 2
    ((-κ * e - lam) * (τ * (q * ρ - 1)) - κ * (1 - ρ) * (τ * (q * e))) *
        (κ * e + κ * e ^ 2 + lam) = τ * (κ * e + lam) * (κ * e ^ 2 - lam) ∧
      (-κ * e - lam) + τ * (q * ρ - 1) < 0 := by
  intro q
  obtain ⟨hb, key, hlt⟩ := branch_condition hκ hl hγ h1 h2 hne
  rcases (rest_iff_nonneg_gain hκ hl hγ ρ e).1 ⟨h1, h2⟩ with h | ⟨he, hquad, hρ⟩
  · exact absurd h hne
  refine ⟨?_, ?_⟩
  · -- q ρ (ρe+1) = 1 and ρ(κe+λ) = κe; eliminate q and ρ
    have hd : 0 < ρ * e + 1 := by linarith
    have hD : 0 < κ * e + lam := by positivity
    have hρ' : ρ = κ * e / (κ * e + lam) := by rw [eq_div_iff hD.ne']; exact hρ
    have hqρ : q * ρ = 1 / (ρ * e + 1) := by
      rw [eq_div_iff hd.ne']; simpa [q, mul_assoc] using key
    have hq : q = 1 / ((ρ * e + 1) * ρ) := by
      have hρ0 : ρ ≠ 0 := by intro h0; rw [h0] at hb; simp at hb
      field_simp; field_simp at hqρ; linarith
    rw [hq]
    have hρ0 : ρ ≠ 0 := by intro h0; rw [h0] at hb; simp at hb
    have hρe : ρ * e + 1 = (κ * e + κ * e ^ 2 + lam) / (κ * e + lam) := by
      rw [hρ']; field_simp; ring
    rw [hρ'] at hρe ⊢
    field_simp
    ring
  · have : q * ρ - 1 < 0 := by simp only [q]; linarith
    nlinarith [mul_pos hκ (show 0 < e by nlinarith [hb])]

/-- **The sign of the determinant is the sign of `κe² - λ`** at a non-silent rest. -/
theorem nonsilent_det_sign {κ lam γ τ ρ e : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (hτ : 0 < τ) (h1 : plainRate κ e lam ρ = 0) (h2 : answer γ (ρ * e) = e)
    (hne : ¬ (ρ = 0 ∧ e = 0)) :
    let q := γ / (ρ * e + 1) ^ 2
    let det := (-κ * e - lam) * (τ * (q * ρ - 1)) - κ * (1 - ρ) * (τ * (q * e))
    (0 < det ↔ lam < κ * e ^ 2) ∧ (det < 0 ↔ κ * e ^ 2 < lam) := by
  intro q det
  obtain ⟨hid, -⟩ := nonsilent_det_trace hκ hl hγ hτ h1 h2 hne
  rcases (rest_iff_nonneg_gain hκ hl hγ ρ e).1 ⟨h1, h2⟩ with h | ⟨he, -, -⟩
  · exact absurd h hne
  have hM : 0 < κ * e + κ * e ^ 2 + lam := by positivity
  have hP : 0 < τ * (κ * e + lam) := by positivity
  have hdet : det = τ * (κ * e + lam) * (κ * e ^ 2 - lam) / (κ * e + κ * e ^ 2 + lam) := by
    rw [eq_div_iff hM.ne']; exact hid
  rw [hdet]
  constructor
  · rw [div_pos_iff_of_pos_right hM]
    constructor
    · intro h; by_contra hn; push Not at hn; nlinarith
    · intro h; exact mul_pos hP (by linarith)
  · rw [div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · by_contra hn; push Not at hn; nlinarith
    · intro h; exact Or.inr ⟨mul_neg_of_pos_of_neg hP (by linarith), hM⟩

/-- **Beyond the fold, for every speed ratio `τ > 0`: the upper state has `det > 0` and
`trace < 0` (both eigenvalues in the left half-plane); the lower state has `det < 0` (a saddle).** -/
theorem upper_stable_lower_saddle {κ lam γ τ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 < γ)
    (hτ : 0 < τ) (hD : 4 * lam / κ < (γ - 1) ^ 2) :
    let q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    let eU := ((γ - 1) + q) / 2
    let eL := ((γ - 1) - q) / 2
    let ρU := κ * eU / (κ * eU + lam)
    let ρL := κ * eL / (κ * eL + lam)
    let qU := γ / (ρU * eU + 1) ^ 2
    let qL := γ / (ρL * eL + 1) ^ 2
    (0 < (-κ * eU - lam) * (τ * (qU * ρU - 1)) - κ * (1 - ρU) * (τ * (qU * eU)) ∧
      (-κ * eU - lam) + τ * (qU * ρU - 1) < 0) ∧
    ((-κ * eL - lam) * (τ * (qL * ρL - 1)) - κ * (1 - ρL) * (τ * (qL * eL)) < 0) := by
  intro q eU eL ρU ρL qU qL
  obtain ⟨hsL, hsU⟩ := roots_straddle hκ hl hγ hD
  have hU := (two_rests_exactly hκ hl hγ hD ρU eU).2 ⟨Or.inl rfl, rfl⟩
  have hL := (two_rests_exactly hκ hl hγ hD ρL eL).2 ⟨Or.inr rfl, rfl⟩
  have hγ0 : (0:ℝ) ≤ γ := by linarith
  refine ⟨⟨(nonsilent_det_sign hκ hl hγ0 hτ hU.1 hU.2.1 hU.2.2).1.2 hsU,
    (nonsilent_det_trace hκ hl hγ0 hτ hU.1 hU.2.1 hU.2.2).2⟩,
    (nonsilent_det_sign hκ hl hγ0 hτ hL.1 hL.2.1 hL.2.2).2.2 hsL⟩

/-- **C-049's two-slope condition, checked on the general family.** With `k = κ`, the share
`r = ρ` (so `r' = 1`), `E = e` and `q = γ/(1+ρe)²`, the condition
`k r' E (q - 1) > λ (1 - q r)` holds at a non-silent rest exactly when `κe² < λ`, i.e. exactly on
the lower state; and it is C-049's saddle condition (`saddle_iff_two_slope`). -/
theorem two_slope_on_family {κ lam γ τ ρ e : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (hτ : 0 < τ) (h1 : plainRate κ e lam ρ = 0) (h2 : answer γ (ρ * e) = e)
    (hne : ¬ (ρ = 0 ∧ e = 0)) :
    let q := γ / (ρ * e + 1) ^ 2
    (lam * (1 - q * ρ) < κ * 1 * e * (q - 1) ↔ κ * e ^ 2 < lam) := by
  intro q
  rw [← saddle_iff_two_slope (τ := τ) hτ]
  have := (nonsilent_det_sign hκ hl hγ hτ h1 h2 hne).2
  simp only [mul_one] at this ⊢
  convert this using 2

/-! ## 4. A leaking store and the simplest excitation kernel -/

/-- ADDED candidate encoding, adopts nothing. **The leaking store, stepped**:
`s_{n+1} = (1 - λτ) s_n + τ a_n`. -/
def leakIter (lam τ s₀ : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₀
  | n + 1 => (1 - lam * τ) * leakIter lam τ s₀ a n + τ * a n

/-- **The discrete convolution with the kernel `(1 - λτ)^m`.** -/
theorem leakIter_conv (lam τ s₀ : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    leakIter lam τ s₀ a N =
      ∑ n ∈ range N, (1 - lam * τ) ^ (N - 1 - n) * (τ * a n) + (1 - lam * τ) ^ N * s₀ := by
  induction N with
  | zero => simp [leakIter]
  | succ N ih =>
    rw [leakIter, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have : ∀ n ∈ range N, (1 - lam * τ) * ((1 - lam * τ) ^ (N - 1 - n) * (τ * a n)) =
        (1 - lam * τ) ^ (N + 1 - 1 - n) * (τ * a n) := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      rw [← mul_assoc, ← pow_succ']
      congr 2; omega
    rw [Finset.sum_congr rfl this]
    simp only [show N + 1 - 1 - N = 0 by omega, pow_zero, one_mul, pow_succ]
    ring

/-- **The leaking store is additive in its arrivals** (superposition): from an empty store, the
response to `a + b` is the sum of the responses. -/
theorem leakIter_additive (lam τ : ℝ) (a b : ℕ → ℝ) (N : ℕ) :
    leakIter lam τ 0 (a + b) N = leakIter lam τ 0 a N + leakIter lam τ 0 b N := by
  rw [leakIter_conv, leakIter_conv, leakIter_conv]
  simp only [mul_zero, add_zero, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- **The continuous leaking store is the convolution with `e^{-λt}`.** If `s' = -λ s + a(t)` on
`[0, ∞)` with `a` continuous, then `s t = e^{-λt} s 0 + ∫₀ᵗ e^{-λ(t-u)} a u du`. -/
theorem leak_conv {lam : ℝ} {a s : ℝ → ℝ} (ha : Continuous a)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-lam * s t + a t) t) :
    ∀ t, 0 ≤ t → s t = exp (-lam * t) * s 0 + ∫ u in (0:ℝ)..t, exp (-lam * (t - u)) * a u := by
  -- W t = e^{λt} s t - ∫₀ᵗ e^{λu} a u has derivative zero
  have hc : Continuous fun u => exp (lam * u) * a u := by fun_prop
  have hint : ∀ t, HasDerivAt (fun t => ∫ u in (0:ℝ)..t, exp (lam * u) * a u)
      (exp (lam * t) * a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hW : ∀ t, 0 ≤ t → HasDerivAt
      (fun t => exp (lam * t) * s t - ∫ u in (0:ℝ)..t, exp (lam * u) * a u) 0 t := by
    intro t ht
    have h1 := (((hasDerivAt_id' t).const_mul lam).exp.mul (hs t ht)).sub (hint t)
    convert h1 using 1; ring
  intro t ht
  have h := const_of_hasDerivAt_zero_Ici hW t ht
  simp only [mul_zero, exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at h
  have hsplit : ∫ u in (0:ℝ)..t, exp (-lam * (t - u)) * a u =
      exp (-lam * t) * ∫ u in (0:ℝ)..t, exp (lam * u) * a u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show exp (-lam * (t - u)) * a u = exp (-lam * t) * (exp (lam * u) * a u)
    rw [← mul_assoc, ← exp_add]; ring_nf
  rw [hsplit]
  have he : exp (-lam * t) * exp (lam * t) = 1 := by rw [← exp_add]; simp
  have : s t = exp (-lam * t) * (exp (lam * t) * s t) := by rw [← mul_assoc, he, one_mul]
  rw [this]
  have h' : exp (lam * t) * s t = s 0 + ∫ u in (0:ℝ)..t, exp (lam * u) * a u := by linarith
  rw [h']; ring

/-- **The hardening store is not additive** (first difference from the kernel): stepped, with no
loss, from `ρ = 0`, arrivals `x` then `y` give `κx + κy - κ²xy`, less than the sum `κx + κy` of
the single responses whenever `κ²xy > 0`. -/
theorem hardening_subadditive (κ x y : ℝ) :
    steppedNoLoss κ 0 [x, y] = steppedNoLoss κ 0 [x] + steppedNoLoss κ 0 [y] - κ ^ 2 * x * y := by
  unfold steppedNoLoss; simp; ring

/-- **The two differences, as exact formulas from `InteriorStore`.** (i) The intake carries the
factor for the room left: `plainRate κ I λ ρ = -λρ + κ I · (1 - ρ)`, against the leak's
`-λ s + a`. (ii) The store is the share sent back, which multiplies what arrives: in the memory
example what comes back to the place is `ρ · e` (`CoupledMemory.placeRate` reads
`answer γ (ρ * e)`), whereas the kernel's store adds to a rate. -/
theorem hardening_vs_leak (κ I lam ρ : ℝ) :
    plainRate κ I lam ρ = -lam * ρ + (1 - ρ) * (κ * I) ∧
      (∀ τ γ e, placeRate τ γ ρ e = τ * (answer γ (ρ * e) - e)) := by
  refine ⟨by unfold plainRate; ring, fun _ _ _ => rfl⟩

/-! ## 5. The medium's two-heading walk -/

open ObeliskV1.MediumWalk

/-- **(a) The heading totals evolve by `[[1-a, a], [a, 1-a]]`.** -/
theorem headingTot_step (a pD pX : ℝ) (t : ℕ) :
    downTot a pD pX (t + 1) = (1 - a) * downTot a pD pX t + a * acrossTot a pD pX t ∧
      acrossTot a pD pX (t + 1) = a * downTot a pD pX t + (1 - a) * acrossTot a pD pX t := by
  have hout := walk_succ_out a pD pX t
  constructor
  · show ∑ k ∈ range (t + 1 + 2), (step a (walk a pD pX t) k).1 = _
    rw [sum_step_fst (fun x => x) a _ (t + 1)]
    unfold downTot acrossTot
    rw [zero_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  · show ∑ k ∈ range (t + 1 + 2), (step a (walk a pD pX t) k).2 = _
    rw [sum_step_snd (fun x => x) a _ (t + 1) hout]
    unfold downTot acrossTot
    rw [add_zero, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    ring

/-- **(a) Its values are `1` (on `(1,1)`) and `1 - 2a` (on `(1,-1)`).** -/
theorem heading_matrix_eigen (a : ℝ) :
    ((1 - a) * 1 + a * 1 = 1 * 1 ∧ a * 1 + (1 - a) * 1 = 1 * 1) ∧
      ((1 - a) * 1 + a * (-1) = (1 - 2 * a) * 1 ∧ a * 1 + (1 - a) * (-1) = (1 - 2 * a) * (-1)) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **(a) It is a chance matrix (non-negative entries, rows summing to one) exactly when
`0 ≤ a ≤ 1`.** -/
theorem heading_matrix_stochastic (a : ℝ) :
    (0 ≤ 1 - a ∧ 0 ≤ a) ↔ (0 ≤ a ∧ a ≤ 1) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩

/-- ADDED candidate encoding, adopts nothing. **The discrete signed (Lévy) area** of the
polygonal path through `P m, P (m+1), …, P N` in the plane, relative to its start:
`½ Σ_{m ≤ n < N} [(x_n - x_m)(y_{n+1} - y_n) - (y_n - y_m)(x_{n+1} - x_n)]`. For a polygonal
path this equals the antisymmetric part of the second level of its signature exactly (the
`½ Δx Δy` terms of each straight piece cancel). A tool only. -/
def levyArea (P : ℕ → ℝ × ℝ) (m N : ℕ) : ℝ :=
  (1 / 2) * ∑ n ∈ Ico m N, (((P n).1 - (P m).1) * ((P (n + 1)).2 - (P n).2) -
    ((P n).2 - (P m).2) * ((P (n + 1)).1 - (P n).1))

/-- **A path on a line `x + y = c` has zero signed area between any two times.** -/
theorem levyArea_line {P : ℕ → ℝ × ℝ} {c : ℝ} (hP : ∀ n, (P n).1 + (P n).2 = c) (m N : ℕ) :
    levyArea P m N = 0 := by
  unfold levyArea
  rw [Finset.sum_eq_zero, mul_zero]
  intro n _
  have h1 := hP n; have h2 := hP (n + 1); have h3 := hP m
  have e1 : (P (n + 1)).2 - (P n).2 = -((P (n + 1)).1 - (P n).1) := by linarith
  have e2 : (P n).2 - (P m).2 = -((P n).1 - (P m).1) := by linarith
  rw [e1, e2]; ring

/-- ADDED candidate encoding, adopts nothing. The path of the two heading totals. -/
def headingPath (a pD pX : ℝ) : ℕ → ℝ × ℝ := fun t => (downTot a pD pX t, acrossTot a pD pX t)

/-- **(b) The heading totals lie on `D + X = pD + pX`, so their signed area is zero between any
two times.** -/
theorem headingPath_area_zero (a pD pX : ℝ) (m N : ℕ) : levyArea (headingPath a pD pX) m N = 0 := by
  refine levyArea_line (c := pD + pX) (fun n => ?_) m N
  simp only [headingPath, downTot_eq, acrossTot_eq]; ring

/-- **(b) More: the whole path is a function of `(1 - 2a)^t` alone** (with the split). -/
theorem headingPath_closed (a pD pX : ℝ) (t : ℕ) :
    headingPath a pD pX t = (((pD + pX) + (1 - 2 * a) ^ t * (pD - pX)) / 2,
      ((pD + pX) - (1 - 2 * a) ^ t * (pD - pX)) / 2) := by
  simp [headingPath, downTot_eq, acrossTot_eq]

/-- **(c) The imbalance carries no information on `a` when the split is even.** -/
theorem imbalance_even_split (a p : ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 2), ((walk a p p t k).1 - (walk a p p t k).2) = 0 := by
  rw [imbalance]; ring

/-- **(c) The two exact identities from which `a` can be read, together**: the imbalance
`(1 - 2a)^t (pD - pX)` (`imbalance`) and the cast-point share `(pD + pX)(1 - a)^t`
(`cast_point_share`), at cast length `d = t + 1`; and the one-step fall of the sum of squares
`2a(1 - a) Σ (down - across)²` (`sq_step`), which gives `a(1 - a)` only. -/
theorem three_identities (a pD pX : ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 2), ((walk a pD pX t k).1 - (walk a pD pX t k).2) = (1 - 2 * a) ^ t * (pD - pX) ∧
      tot (walk a pD pX t) 0 + tot (walk a pD pX t) (t + 1) = (pD + pX) * (1 - a) ^ t ∧
      jointSum (fun x => x ^ 2) (walk a pD pX (t + 1)) (t + 3) =
        jointSum (fun x => x ^ 2) (walk a pD pX t) (t + 2) -
          2 * a * (1 - a) * ∑ j ∈ range (t + 2), ((walk a pD pX t j).1 - (walk a pD pX t j).2) ^ 2 :=
  ⟨imbalance a pD pX t, cast_point_share a pD pX t,
    sq_step a (walk a pD pX t) (t + 1) (walk_succ_out a pD pX t)⟩

/-- **(c) The sum of squares does not tell `a` from `1 - a`.** -/
theorem sq_fall_symmetric (a : ℝ) : 2 * a * (1 - a) = 2 * (1 - a) * (1 - (1 - a)) := by ring

/-! ## 6. Removal and the kernel's total -/

/-- **Removal multiplies the total arriving by `e^{-γd}`** (`d = t + 1`), from
`removal_factorises` and `walk_mass`. -/
theorem removal_total (a γ pD pX : ℝ) (t : ℕ) :
    ∑ k ∈ range (t + 2), tot (walkRem a (Real.exp (-γ)) pD pX t) k =
      Real.exp (-γ * (t + 1 : ℕ)) * (pD + pX) := by
  rw [← walk_mass a pD pX t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tot
  rw [removal_factorises]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **For `γ > 0` and a positive emission, removal strictly lowers the total.** -/
theorem removal_lowers {a γ pD pX : ℝ} (hγ : 0 < γ) (hp : 0 < pD + pX) (t : ℕ) :
    ∑ k ∈ range (t + 2), tot (walkRem a (Real.exp (-γ)) pD pX t) k < pD + pX := by
  rw [removal_total]
  have : Real.exp (-γ * (t + 1 : ℕ)) < 1 := by
    rw [Real.exp_lt_one_iff]; have : (0:ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  nlinarith

end

end ObeliskV1.TheoristCheck.T3

/-! ## Axiom report -/
