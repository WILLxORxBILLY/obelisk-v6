import ObeliskV6.Analysis.V1.DriftDiffusion

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/DriftDiffusionConvergence.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Every run of a balanced law on a connected set of places settles

Agent-written (Claude Code session `e13cf057`, 2026-11-11), **tracker #146**
(`records/runs/20261111-lattice-and-law/`). In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.DriftDiffusionConvergence`. This module imports only `Obelisk.DriftDiffusion`,
which imports Mathlib only; so it rests on Mathlib alone. It is an ADDED candidate encoding that
adopts nothing: nothing here is Will's, nothing here is theory text, and the law it studies
(`flowStep` in `Obelisk.DriftDiffusion`) is itself a candidate.

## The statement in plain words

Expression sits at finitely many places and passes between linked places at rates `k`. The rates
balance pairwise against a positive profile `π` (what passes from `i` to `j` equals what passes
back when the state is `π`). Every place can be reached from every other along links. The step is
small enough that every place keeps a positive share of what it holds (`τ * ∑ j, k i j < 1`).
Then every run, from any start, converges place by place to the one settled state with the same
total: the total shared out in proportion to the profile.

The strict bound is what the proof uses (each place keeps a positive weight on itself). With
equality the conclusion can fail: two places that swap everything at each step never settle. It is
not always necessary (a place with a positive rate to itself keeps a positive weight at equality).

These are the standard facts about a finite chain with pairwise balance, formalised here: real
proofs, not discoveries. That the limit has the shape of the profile comes from assuming
`Balanced k π`.

## The route

1. In ratio coordinates `r = u / π` the step is an average with weights `stepWeight` (positive on
   the place itself and on every link). The fall in the weighted mean square `weightedSq` in one step
   is exactly the profile-weighted spread of these averages (`weightedSq_sub_flowStep`).
2. So a step that keeps `weightedSq` has the same ratio at the two ends of every link
   (`ratio_link_of_weightedSq_eq`), hence, on a connected set, the same ratio everywhere; with total
   zero that state is zero (`eq_zero_of_weightedSq_eq`).
3. Compactness of the unit sphere among states of total zero, and the fact that both the weightedSq
   and its fall scale with the square of the state, give a fixed fraction `ρ < 1` with
   `weightedSq (step e) ≤ ρ * weightedSq e` for every state `e` of total zero (`weightedSq_contract`).
4. The run minus its settled state is a run of total zero (`flowRun_sub_settled`), so its weightedSq
   falls geometrically, so it tends to zero place by place (`flowRun_tendsto`).
-/

namespace ObeliskV1.DriftDiffusion

open Finset Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Linearity -/

/-- The gain at a place is linear in the state (difference form). -/
theorem netFlow_sub (k : ι → ι → ℝ) (u v : ι → ℝ) (i : ι) :
    netFlow k (fun j => u j - v j) i = netFlow k u i - netFlow k v i := by
  simp only [netFlow, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The gain at a place is linear in the state (scaling form). -/
theorem netFlow_smul (k : ι → ι → ℝ) (a : ℝ) (u : ι → ℝ) (i : ι) :
    netFlow k (a • u) i = a * netFlow k u i := by
  simp only [netFlow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- One step commutes with taking away a settled state. -/
theorem flowStep_sub_settled (τ : ℝ) (k : ι → ι → ℝ) {v : ι → ℝ} (hv : Settled k v)
    (u : ι → ℝ) : flowStep τ k (fun j => u j - v j) = fun j => flowStep τ k u j - v j := by
  funext i
  simp only [flowStep, netFlow_sub, hv i, sub_zero]
  ring

/-- One step scales with the state. -/
theorem flowStep_smul (τ : ℝ) (k : ι → ι → ℝ) (a : ℝ) (u : ι → ℝ) :
    flowStep τ k (a • u) = a • flowStep τ k u := by
  funext i
  simp only [flowStep, netFlow_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- A run commutes with taking away a settled state. -/
theorem flowRun_sub_settled (τ : ℝ) (k : ι → ι → ℝ) {v : ι → ℝ} (hv : Settled k v)
    (u0 : ι → ℝ) (n : ℕ) :
    flowRun τ k (fun j => u0 j - v j) n = fun j => flowRun τ k u0 n j - v j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flowRun, ih, flowStep_sub_settled τ k hv]; rfl

/-- The weightedSq scales with the square of the state. -/
theorem weightedSq_smul (π : ι → ℝ) (a : ℝ) (u : ι → ℝ) : weightedSq π (a • u) = a ^ 2 * weightedSq π u := by
  simp only [weightedSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The weightedSq is non-negative for a positive profile. -/
theorem weightedSq_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (u : ι → ℝ) : 0 ≤ weightedSq π u :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hπ i).le

/-- The weightedSq depends continuously on the state. -/
theorem continuous_weightedSq (π : ι → ℝ) : Continuous (weightedSq π) := by
  unfold weightedSq
  fun_prop

/-- One step depends continuously on the state. -/
theorem continuous_flowStep (τ : ℝ) (k : ι → ι → ℝ) : Continuous (flowStep τ k) := by
  refine continuous_pi fun i => ?_
  unfold flowStep netFlow
  fun_prop

/-! ## The one-step weights and the exact fall of the weightedSq -/

/-- A tool only: the one-step weights. In ratio coordinates the step averages with them. -/
def stepWeight [DecidableEq ι] (τ : ℝ) (k : ι → ι → ℝ) (i j : ι) : ℝ :=
  τ * k i j + if i = j then 1 - τ * ∑ l, k i l else 0

/-- The weights are non-negative when no place sends out more than it holds. -/
theorem stepWeight_nonneg [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (i j : ι) :
    0 ≤ stepWeight τ k i j := by
  unfold stepWeight
  have h1 : 0 ≤ τ * k i j := mul_nonneg hτ (hk i j)
  split_ifs
  · linarith [sub_nonneg.mpr (hsmall i)]
  · linarith

/-- The weights from each place sum to one. -/
theorem stepWeight_sum [DecidableEq ι] (τ : ℝ) (k : ι → ι → ℝ) (i : ι) :
    ∑ j, stepWeight τ k i j = 1 := by
  simp only [stepWeight, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- In ratio coordinates the step is the weighted average of the ratios. -/
theorem flowStep_ratio [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (u : ι → ℝ) (i : ι) :
    flowStep τ k u i / π i = ∑ j, stepWeight τ k i j * (u j / π j) := by
  have hi := (hπ i).ne'
  have h1 : ∑ j, stepWeight τ k i j * (u j / π j)
      = τ * ∑ j, k i j * (u j / π j) + (1 - τ * ∑ l, k i l) * (u i / π i) := by
    simp only [stepWeight, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  have h2 : ∑ j, k j i * u j = π i * ∑ j, k i j * (u j / π j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (hπ j).ne'
    rw [← mul_assoc, mul_comm (π i), hb i j]
    field_simp
  rw [h1, flowStep_eq, h2]
  field_simp
  ring

/-- The weights keep the profile. -/
theorem stepWeight_stat [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hb : Balanced k π)
    (j : ι) : ∑ i, π i * stepWeight τ k i j = π j := by
  simp only [stepWeight, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have : ∑ i, π i * (τ * k i j) = τ * π j * ∑ i, k j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination τ * hb i j
  rw [this]; ring

/-- **The exact fall.** In one step the weightedSq falls by the profile-weighted spread of the ratios
around each place's average. -/
theorem weightedSq_sub_flowStep [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (u : ι → ℝ) :
    weightedSq π u - weightedSq π (flowStep τ k u) =
      ∑ i, π i * ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2 := by
  have hvar : ∀ i, ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2
      = ∑ j, stepWeight τ k i j * (u j / π j) ^ 2 - (flowStep τ k u i / π i) ^ 2 := fun i => by
    have hm' : ∑ j, stepWeight τ k i j * (u j / π j) = flowStep τ k u i / π i :=
      (flowStep_ratio hπ hb u i).symm
    have e : ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2
        = ∑ j, stepWeight τ k i j * (u j / π j) ^ 2
          - 2 * (flowStep τ k u i / π i) * ∑ j, stepWeight τ k i j * (u j / π j)
          + (flowStep τ k u i / π i) ^ 2 * ∑ j, stepWeight τ k i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hm', stepWeight_sum]; ring
  have hE1 : ∑ i, π i * ∑ j, stepWeight τ k i j * (u j / π j) ^ 2 = weightedSq π u := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [weightedSq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (hπ j).ne'
    have : u j ^ 2 / π j = (∑ i, π i * stepWeight τ k i j) * (u j / π j) ^ 2 := by
      rw [stepWeight_stat hb j]; field_simp
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE2 : ∑ i, π i * (flowStep τ k u i / π i) ^ 2 = weightedSq π (flowStep τ k u) := by
    simp only [weightedSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (hπ i).ne'
    field_simp
  simp only [hvar, mul_sub, Finset.sum_sub_distrib, hE1, hE2]

/-! ## A step that keeps the weightedSq has one ratio everywhere -/

/-- If a step keeps the weightedSq, the ratio to the profile is the same at the two ends of a link. -/
theorem ratio_link_of_weightedSq_eq {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 < τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {u : ι → ℝ}
    (heq : weightedSq π (flowStep τ k u) = weightedSq π u) {i j : ι} (hij : Linked k i j) :
    u i / π i = u j / π j := by
  classical
  have hP := stepWeight_nonneg hτ.le hk (fun i => (hsmall i).le)
  have hD := weightedSq_sub_flowStep (τ := τ) (k := k) hπ hb u
  rw [heq, sub_self] at hD
  have hterm : ∀ i j, 0 ≤ stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2 :=
    fun i j => mul_nonneg (hP i j) (sq_nonneg _)
  have hrow : ∀ i, 0 ≤ π i * ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2 :=
    fun i => mul_nonneg (hπ i).le (Finset.sum_nonneg fun j _ => hterm i j)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow i).mp hD.symm i (Finset.mem_univ i)
  have h2 := (mul_eq_zero.mp h1).resolve_left (hπ i).ne'
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).mp h2
  have key : ∀ l, 0 < stepWeight τ k i l → u l / π l = flowStep τ k u i / π i := fun l hl => by
    rcases mul_eq_zero.mp (h3 l (Finset.mem_univ l)) with h | h
    · exact absurd h hl.ne'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
  have hii : 0 < stepWeight τ k i i := by
    unfold stepWeight
    have := mul_nonneg hτ.le (hk i i)
    simp only [ite_true]
    linarith [hsmall i]
  have hij' : 0 < stepWeight τ k i j := by
    unfold stepWeight
    have h := mul_pos hτ hij
    split_ifs
    · linarith [hsmall i]
    · linarith
  rw [key i hii, key j hij']

/-- If a step keeps the weightedSq on a connected set, the ratio to the profile is the same
everywhere. -/
theorem ratio_const_of_weightedSq_eq {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 < τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {u : ι → ℝ}
    (heq : weightedSq π (flowStep τ k u) = weightedSq π u) (i j : ι) :
    u i / π i = u j / π j := by
  have h := hc i j
  induction h with
  | refl => rfl
  | tail _ hlink ih => exact ih.trans (ratio_link_of_weightedSq_eq hτ hk hπ hb hsmall heq hlink)

/-- A state of total zero whose step keeps the weightedSq is the zero state. -/
theorem eq_zero_of_weightedSq_eq {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 < τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {e : ι → ℝ} (htot : total e = 0)
    (heq : weightedSq π (flowStep τ k e) = weightedSq π e) : e = 0 := by
  funext i
  have hpos : 0 < total π := by
    have : Nonempty ι := ⟨i⟩
    exact Finset.sum_pos (fun j _ => hπ j) Finset.univ_nonempty
  have hsum : total e = e i / π i * total π := by
    simp only [total]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ratio_const_of_weightedSq_eq hτ hk hπ hb hc hsmall heq i j]
    field_simp [(hπ j).ne']
  rw [htot] at hsum
  have h0 : e i / π i = 0 := by
    rcases mul_eq_zero.mp hsum.symm with h | h
    · exact h
    · exact absurd h hpos.ne'
  simpa [(hπ i).ne'] using h0

/-! ## A fixed fraction of the weightedSq is lost at each step -/

/-- **Contraction.** There is a fixed fraction `ρ < 1` such that, on states of total zero, one step
leaves at most `ρ` times the weightedSq. -/
theorem weightedSq_contract {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 < τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ e : ι → ℝ, total e = 0 → weightedSq π (flowStep τ k e) ≤ ρ * weightedSq π e := by
  have hle : ∀ e, weightedSq π (flowStep τ k e) ≤ weightedSq π e :=
    weightedSq_flowStep_le hτ.le hk hπ hb (fun i => (hsmall i).le)
  have hDcont : Continuous fun e => weightedSq π e - weightedSq π (flowStep τ k e) :=
    (continuous_weightedSq π).sub ((continuous_weightedSq π).comp (continuous_flowStep τ k))
  have hDsmul : ∀ (a : ℝ) (e : ι → ℝ),
      weightedSq π (a • e) - weightedSq π (flowStep τ k (a • e))
        = a ^ 2 * (weightedSq π e - weightedSq π (flowStep τ k e)) := fun a e => by
    rw [flowStep_smul, weightedSq_smul, weightedSq_smul]; ring
  have htot_smul : ∀ (a : ℝ) (e : ι → ℝ), total (a • e) = a * total e := fun a e => by
    simp only [total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hcont_total : Continuous (total : (ι → ℝ) → ℝ) := by
    unfold total; fun_prop
  set C : ℝ := (∑ i, 1 / π i) + 1 with hC_def
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, 1 / π i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hπ i)).le
    linarith
  have hEbound : ∀ e : ι → ℝ, weightedSq π e ≤ C * ‖e‖ ^ 2 := fun e => by
    have h1 : weightedSq π e ≤ (∑ i, 1 / π i) * ‖e‖ ^ 2 := by
      simp only [weightedSq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hπ i
      have hn : ‖e i‖ ≤ ‖e‖ := norm_le_pi_norm e i
      have hsq : e i ^ 2 ≤ ‖e‖ ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (one_div_pos.mpr hi).le
    have h2 : (∑ i, 1 / π i) * ‖e‖ ^ 2 ≤ C * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  set S : Set (ι → ℝ) := {e | total e = 0} ∩ Metric.sphere 0 1 with hS_def
  have hScpt : IsCompact S :=
    (isCompact_sphere (0 : ι → ℝ) 1).inter_left (isClosed_eq hcont_total continuous_const)
  have hmemS : ∀ e : ι → ℝ, total e = 0 → e ≠ 0 → (‖e‖⁻¹ : ℝ) • e ∈ S := fun e he hne => by
    refine ⟨?_, ?_⟩
    · show total _ = 0
      rw [htot_smul, he, mul_zero]
    · simp only [mem_sphere_iff_norm, sub_zero]
      exact norm_smul_inv_norm hne
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨0, le_rfl, one_pos, fun e he => ?_⟩
    have he0 : e = 0 := by
      by_contra hne
      have := hmemS e he hne
      rw [hS] at this
      exact this
    subst he0
    have := hle 0
    have h0 : weightedSq π (0 : ι → ℝ) = 0 := by simp [weightedSq]
    rw [h0] at this ⊢
    linarith
  · obtain ⟨e0, he0S, hmin⟩ := hScpt.exists_isMinOn hS hDcont.continuousOn
    set δ := weightedSq π e0 - weightedSq π (flowStep τ k e0) with hδ_def
    have hδ : 0 < δ := by
      refine lt_of_le_of_ne (sub_nonneg.mpr (hle e0)) fun h => ?_
      have hz := eq_zero_of_weightedSq_eq hτ hk hπ hb hc hsmall he0S.1 (by linarith)
      have hn : ‖e0‖ = 1 := by simpa using he0S.2
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    have hq : 0 < δ / C := div_pos hδ hC
    refine ⟨max (1 - δ / C) 0, le_max_right _ _, max_lt (by linarith) one_pos, fun e he => ?_⟩
    by_cases hne : e = 0
    · subst hne
      have := hle 0
      have h0 : weightedSq π (0 : ι → ℝ) = 0 := by simp [weightedSq]
      rw [h0] at this ⊢
      linarith
    · have hn : 0 < ‖e‖ := norm_pos_iff.mpr hne
      have h1 : δ ≤ weightedSq π ((‖e‖⁻¹ : ℝ) • e) - weightedSq π (flowStep τ k ((‖e‖⁻¹ : ℝ) • e)) :=
        hmin (hmemS e he hne)
      have h2 : weightedSq π e - weightedSq π (flowStep τ k e)
          = ‖e‖ ^ 2 * (weightedSq π ((‖e‖⁻¹ : ℝ) • e)
              - weightedSq π (flowStep τ k ((‖e‖⁻¹ : ℝ) • e))) := by
        rw [← hDsmul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have h4 : δ / C * weightedSq π e ≤ weightedSq π e - weightedSq π (flowStep τ k e) := by
        calc δ / C * weightedSq π e ≤ δ / C * (C * ‖e‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hEbound e) hq.le
          _ = ‖e‖ ^ 2 * δ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = _ := h2.symm
      calc weightedSq π (flowStep τ k e) ≤ (1 - δ / C) * weightedSq π e := by linarith
        _ ≤ max (1 - δ / C) 0 * weightedSq π e :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (weightedSq_nonneg hπ e)

/-! ## Every run settles -/

/-- **Convergence.** Under a pairwise-balanced law on a connected finite set of places, with a step
small enough that every place keeps a positive share of what it holds, every run converges, place
by place, to the settled state fixed by its total. -/
theorem flowRun_tendsto {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 < τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hc : Connected k)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) (u0 : ι → ℝ) (i : ι) :
    Filter.Tendsto (fun n => flowRun τ k u0 n i) Filter.atTop
      (nhds (total u0 / total π * π i)) := by
  have hne : Nonempty ι := ⟨i⟩
  have htp : 0 < total π := Finset.sum_pos (fun j _ => hπ j) Finset.univ_nonempty
  set c := total u0 / total π with hc_def
  set v : ι → ℝ := fun j => c * π j with hv_def
  have hv : Settled k v := hb.settled.smul c
  set e0 : ι → ℝ := fun j => u0 j - v j with he0_def
  have he0 : total e0 = 0 := by
    show ∑ j, (u0 j - c * π j) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change total u0 - c * total π = 0
    rw [hc_def, div_mul_cancel₀ _ htp.ne', sub_self]
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := weightedSq_contract hτ hk hπ hb hc hsmall
  have hrun : ∀ n, flowRun τ k e0 n = fun j => flowRun τ k u0 n j - v j :=
    flowRun_sub_settled τ k hv u0
  have hgeo : ∀ n, weightedSq π (flowRun τ k e0 n) ≤ ρ ^ n * weightedSq π e0 := fun n => by
    induction n with
    | zero => simp [flowRun]
    | succ n ih =>
      have htot : total (flowRun τ k e0 n) = 0 := by rw [total_flowRun, he0]
      calc weightedSq π (flowRun τ k e0 (n + 1)) ≤ ρ * weightedSq π (flowRun τ k e0 n) := hρ _ htot
        _ ≤ ρ * (ρ ^ n * weightedSq π e0) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (n + 1) * weightedSq π e0 := by ring
  have hbound : ∀ n, ‖flowRun τ k e0 n i‖ ≤ Real.sqrt (π i * weightedSq π e0 * ρ ^ n) := fun n => by
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have h1 : flowRun τ k e0 n i ^ 2 / π i ≤ weightedSq π (flowRun τ k e0 n) :=
      Finset.single_le_sum (f := fun j => flowRun τ k e0 n j ^ 2 / π j)
        (fun j _ => div_nonneg (sq_nonneg _) (hπ j).le) (Finset.mem_univ i)
    have h2 : flowRun τ k e0 n i ^ 2 ≤ π i * weightedSq π (flowRun τ k e0 n) := by
      rw [div_le_iff₀ (hπ i)] at h1; linarith
    calc flowRun τ k e0 n i ^ 2 ≤ π i * weightedSq π (flowRun τ k e0 n) := h2
      _ ≤ π i * (ρ ^ n * weightedSq π e0) := mul_le_mul_of_nonneg_left (hgeo n) (hπ i).le
      _ = π i * weightedSq π e0 * ρ ^ n := by ring
  have hlim : Tendsto (fun n => Real.sqrt (π i * weightedSq π e0 * ρ ^ n)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (π i * weightedSq π e0)
    rw [mul_zero] at h
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this
    exact this
  have hzero : Tendsto (fun n => flowRun τ k e0 n i) atTop (𝓝 0) := squeeze_zero_norm hbound hlim
  have hfun : (fun n => flowRun τ k u0 n i) = fun n => flowRun τ k e0 n i + v i := by
    funext n
    rw [hrun n]
    ring
  rw [hfun]
  have := hzero.add_const (v i)
  simpa [hv_def] using this

end

end ObeliskV1.DriftDiffusion
