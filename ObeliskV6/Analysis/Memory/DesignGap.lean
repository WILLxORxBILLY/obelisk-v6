import Mathlib
import ObeliskV6.Analysis.Memory.BoundaryMemory

/-!
# BM-010's design gap, from two named certificates

Mathlib, over `ℝ`. Continues `ObeliskV6.Analysis.Memory.BoundaryMemory` (the four preparations, two
gates `a S₀`, `b S₁`, the common-three-state models and `dist a b λ`). The design-gap inequality (1)
of BM-010 is proved here, with only two computer-assisted inputs taken as named hypotheses.

**Proved.**
* `err_contractU`, `err_contractV`, `dist_mono_a`, `dist_mono_b`: **monotonicity** (BM-006's gate
  contraction). Mixing a gate with a reset to the averaged preparation, with weight
  `θ = a/a'`, turns a model of strength `a'` into one of strength `a` with no more error: the reset's
  response is the averaged identity response, within the identity error of zero because the four
  targets `±e_c` cancel (`avg_response`). Competitors need not be centred or stationary.
* `slice_gap`: on the product boundary `b = c/a`, `c = 1/√3`,
  `ε* − dist(a, c/a, 1/2) ≥ (a − a*)²/50000`, from the central envelope near `a*` and the exterior
  bank elsewhere, with the comparison `ε*_lo − Bext > max{(a*_hi − 0.57735)², (1 − a*_lo)²}/50000`
  checked by `norm_num` (margin about `2.15 × 10⁻⁷`, as `engine/memory/check.py` also finds).
* `design_gap`: **inequality (1)** for every design in the restricted domain `ab ≤ 1/√3`,
  `0 < λ ≤ 1/2`: the boundary points `(L, c/L)` and `(U, c/U)`, `L = max(a, c)`, `U = min(1, c/b)`,
  dominate `(a, b)`; monotonicity and response scaling (`BoundaryMemory.dist_scale`) move the slice
  bound to `(a, b, λ)`. (Unrestricted optimisation over all `0 < a, b ≤ 1` is false: at
  `(a, b, λ) = (1, 1, 1/2)`, `d ≥ (5 − √19)/24 ≈ 0.0267 > ε* ≈ 0.00486`.)
* `designOptimum_of_certificates`: `BoundaryMemory.DesignOptimum` follows from the peak value
  `dist(a*, b*, 1/2) = ε*`, the two envelopes and the isolating intervals.

**Taken as named hypotheses** (computer-assisted in the BM-006 and BM-010 packages, replayed exactly
in `engine/memory/check.py`, not kernel-checked): `CentralEnvelope` (60 interval Krawczyk slabs and
the curvature bound `r'' < −431/500`), `ExteriorBank` (BM-006's exact construction bank, bound
`Bext`), and the peak value `dist(a*, b*, 1/2) = ε*` (BM-010's global cover, 228 rational
certificates, and the exact construction). The decimal intervals for `a*`, `b*`, `ε*` are the
package's isolating intervals, rounded outward.
-/

namespace ObeliskV6.Analysis.Memory.DesignGap

open Finset ObeliskV6.Analysis.Memory.BoundaryMemory

noncomputable section

/-! ## 1. The error, entry by entry -/

theorem err_le_iff (a b l e : ℝ) (M : Model) :
    err a b l M ≤ e ↔ ∀ i g c, |pred M i g c - target a b l i g c| ≤ e := by
  unfold err
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i g c; exact h (i, g, c) (mem_univ _)
  · intro h z _; exact h z.1 z.2.1 z.2.2

theorem le_err (a b l : ℝ) (M : Model) (i : Fin 4) (g : Fin 3) (c : Fin 2) :
    |pred M i g c - target a b l i g c| ≤ err a b l M :=
  (err_le_iff a b l _ M).1 le_rfl i g c

/-- The identity response `Σₖ P i k Q k c`. -/
theorem pred_I (M : Model) (i : Fin 4) (c : Fin 2) :
    pred M i 0 c = (1 + ∑ k, M.P i k * M.Q k c) / 2 := by
  simp only [pred, gate, Matrix.cons_val_zero, Fin.sum_univ_three]
  simp

theorem pred_A (M : Model) (i : Fin 4) (c : Fin 2) :
    pred M i 1 c = (1 + ∑ j, ∑ k, M.P i j * M.U j k * M.Q k c) / 2 := by
  simp only [pred, gate]; simp

theorem pred_B (M : Model) (i : Fin 4) (c : Fin 2) :
    pred M i 2 c = (1 + ∑ j, ∑ k, M.P i j * M.V j k * M.Q k c) / 2 := by
  simp only [pred, gate]; simp

/-- The averaged preparation. -/
def avgP (M : Model) (k : Fin 3) : ℝ := (1 / 4) * ∑ i, M.P i k

/-! ## 2. Monotonicity: weakening a gate by mixing it with a reset -/

/-- The gate `U` mixed with a reset to the averaged preparation, weight `θ`. -/
def contractU (θ : ℝ) (M : Model) : Model :=
  ⟨M.P, fun j k => θ * M.U j k + (1 - θ) * avgP M k, M.V, M.Q⟩

def contractV (θ : ℝ) (M : Model) : Model :=
  ⟨M.P, M.U, fun j k => θ * M.V j k + (1 - θ) * avgP M k, M.Q⟩

theorem avgP_row (M : Model) (hM : Admissible M) : ∑ k, avgP M k = 1 := by
  obtain ⟨⟨_, hP⟩, -⟩ := hM
  simp only [avgP, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp [hP]

theorem contract_row {θ : ℝ} (M : Model) (hM : Admissible M) (T : Fin 3 → Fin 3 → ℝ)
    (hT : RowStoch T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    RowStoch (fun j k => θ * T j k + (1 - θ) * avgP M k) := by
  have hrow := avgP_row M hM
  obtain ⟨⟨hP0, _⟩, -⟩ := hM
  refine ⟨fun j k => ?_, fun j => ?_⟩
  · have : 0 ≤ avgP M k := by
      unfold avgP; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hP0 i k)
    have := hT.1 j k
    nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT.2 j, hrow]; ring

/-- The averaged identity response is within the identity error of zero: the four targets
`± e_c` cancel. -/
theorem avg_response (a b l : ℝ) (M : Model) (c : Fin 2) :
    |∑ k, avgP M k * M.Q k c| ≤ 2 * err a b l M := by
  have h : ∀ i : Fin 4, |∑ k, M.P i k * M.Q k c - l * u i c| ≤ 2 * err a b l M := by
    intro i
    have := le_err a b l M i 0 c
    rw [pred_I] at this
    simp only [target, Ltarget, Matrix.cons_val_zero] at this
    have e : ∑ k, u i k * (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) k c = u i c := by
      fin_cases c <;> simp [Fin.sum_univ_two]
    rw [e] at this
    rw [show (1 + ∑ k, M.P i k * M.Q k c) / 2 - (1 + l * u i c) / 2 =
      (∑ k, M.P i k * M.Q k c - l * u i c) / 2 by ring, abs_div] at this
    norm_num at this
    linarith
  have e : ∑ k, avgP M k * M.Q k c =
      (1 / 4) * ∑ i : Fin 4, (∑ k, M.P i k * M.Q k c - l * u i c) := by
    have hu : ∑ i : Fin 4, u i c = 0 := by fin_cases c <;> simp [u, Fin.sum_univ_four]
    simp only [avgP, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_zero, sub_zero]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc 1 / 4 * |∑ i : Fin 4, (∑ k, M.P i k * M.Q k c - l * u i c)|
      ≤ 1 / 4 * ∑ i : Fin 4, |∑ k, M.P i k * M.Q k c - l * u i c| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 1 / 4 * ∑ _i : Fin 4, 2 * err a b l M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by norm_num)
    _ = 2 * err a b l M := by simp

/-- The `A`-response of the mixed gate: `θ` times the old one plus `1 − θ` times the averaged
identity response. -/
theorem pred_contractU (θ : ℝ) (M : Model) (hM : Admissible M) (i : Fin 4) (c : Fin 2) :
    pred (contractU θ M) i 1 c =
      θ * pred M i 1 c + (1 - θ) * ((1 + ∑ k, avgP M k * M.Q k c) / 2) := by
  have hr := hM.1.2 i
  rw [pred_A, pred_A]
  simp only [contractU, Fin.sum_univ_three] at hr ⊢
  linear_combination (1 - θ) * (avgP M 0 * M.Q 0 c + avgP M 1 * M.Q 1 c + avgP M 2 * M.Q 2 c) / 2 * hr

theorem pred_contractV (θ : ℝ) (M : Model) (hM : Admissible M) (i : Fin 4) (c : Fin 2) :
    pred (contractV θ M) i 2 c =
      θ * pred M i 2 c + (1 - θ) * ((1 + ∑ k, avgP M k * M.Q k c) / 2) := by
  have hr := hM.1.2 i
  rw [pred_B, pred_B]
  simp only [contractV, Fin.sum_univ_three] at hr ⊢
  linear_combination (1 - θ) * (avgP M 0 * M.Q 0 c + avgP M 1 * M.Q 1 c + avgP M 2 * M.Q 2 c) / 2 * hr

theorem target_scaleA (θ a b l : ℝ) (i : Fin 4) (c : Fin 2) :
    target (θ * a) b l i 1 c = θ * target a b l i 1 c + (1 - θ) / 2 := by
  fin_cases i <;> fin_cases c <;> simp [target, Ltarget, u, Fin.sum_univ_two] <;> ring

theorem target_scaleB (θ a b l : ℝ) (i : Fin 4) (c : Fin 2) :
    target a (θ * b) l i 2 c = θ * target a b l i 2 c + (1 - θ) / 2 := by
  fin_cases i <;> fin_cases c <;> simp [target, Ltarget, u, Fin.sum_univ_two] <;> ring

theorem pred_contractU_other (θ : ℝ) (M : Model) (i : Fin 4) (g : Fin 3) (hg : g ≠ 1)
    (c : Fin 2) : pred (contractU θ M) i g c = pred M i g c := by
  have hgate : gate (contractU θ M) g = gate M g := by
    fin_cases g <;> simp_all [gate, contractU]
  simp only [pred, hgate]; rfl

theorem pred_contractV_other (θ : ℝ) (M : Model) (i : Fin 4) (g : Fin 3) (hg : g ≠ 2)
    (c : Fin 2) : pred (contractV θ M) i g c = pred M i g c := by
  have hgate : gate (contractV θ M) g = gate M g := by
    fin_cases g <;> simp_all [gate, contractV]
  simp only [pred, hgate]; rfl

theorem target_otherA (θ a b l : ℝ) (i : Fin 4) (g : Fin 3) (hg : g ≠ 1) (c : Fin 2) :
    target (θ * a) b l i g c = target a b l i g c := by
  fin_cases g
  · simp [target, Ltarget]
  · exact absurd rfl hg
  · simp [target, Ltarget]

theorem target_otherB (θ a b l : ℝ) (i : Fin 4) (g : Fin 3) (hg : g ≠ 2) (c : Fin 2) :
    target a (θ * b) l i g c = target a b l i g c := by
  fin_cases g
  · simp [target, Ltarget]
  · simp [target, Ltarget]
  · exact absurd rfl hg

/-- **Weakening a gate never costs error.** -/
theorem err_contractU (θ a b l : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (M : Model) (hM : Admissible M) :
    err (θ * a) b l (contractU θ M) ≤ err a b l M := by
  rw [err_le_iff]
  intro i g c
  by_cases hg : g = 1
  · subst hg
    rw [pred_contractU θ M hM, target_scaleA]
    have hold := le_err a b l M i 1 c
    have havg := avg_response a b l M c
    rw [show θ * pred M i 1 c + (1 - θ) * ((1 + ∑ k, avgP M k * M.Q k c) / 2) -
        (θ * target a b l i 1 c + (1 - θ) / 2) =
        θ * (pred M i 1 c - target a b l i 1 c) + (1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2) by ring]
    calc |θ * (pred M i 1 c - target a b l i 1 c) + (1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2)|
        ≤ |θ * (pred M i 1 c - target a b l i 1 c)| + |(1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2)| :=
          abs_add_le _ _
      _ = θ * |pred M i 1 c - target a b l i 1 c| + (1 - θ) * (|∑ k, avgP M k * M.Q k c| / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ),
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ θ * err a b l M + (1 - θ) * (2 * err a b l M / 2) := by
          gcongr
      _ = err a b l M := by ring
  · rw [pred_contractU_other θ M i g hg c, target_otherA θ a b l i g hg c]
    exact le_err a b l M i g c

theorem err_contractV (θ a b l : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (M : Model) (hM : Admissible M) :
    err a (θ * b) l (contractV θ M) ≤ err a b l M := by
  rw [err_le_iff]
  intro i g c
  by_cases hg : g = 2
  · subst hg
    rw [pred_contractV θ M hM, target_scaleB]
    have hold := le_err a b l M i 2 c
    have havg := avg_response a b l M c
    rw [show θ * pred M i 2 c + (1 - θ) * ((1 + ∑ k, avgP M k * M.Q k c) / 2) -
        (θ * target a b l i 2 c + (1 - θ) / 2) =
        θ * (pred M i 2 c - target a b l i 2 c) + (1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2) by ring]
    calc |θ * (pred M i 2 c - target a b l i 2 c) + (1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2)|
        ≤ |θ * (pred M i 2 c - target a b l i 2 c)| + |(1 - θ) * ((∑ k, avgP M k * M.Q k c) / 2)| :=
          abs_add_le _ _
      _ = θ * |pred M i 2 c - target a b l i 2 c| + (1 - θ) * (|∑ k, avgP M k * M.Q k c| / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ),
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ θ * err a b l M + (1 - θ) * (2 * err a b l M / 2) := by
          gcongr
      _ = err a b l M := by ring
  · rw [pred_contractV_other θ M i g hg c, target_otherB θ a b l i g hg c]
    exact le_err a b l M i g c

/-- **Monotonicity in the first gate strength** (BM-006's gate contraction). -/
theorem dist_mono_a (a a' b l : ℝ) (h0 : 0 ≤ a) (h : a ≤ a') : dist a b l ≤ dist a' b l := by
  rcases (h0.trans h).lt_or_eq with ha' | ha'
  · apply le_csInf (nonempty a' b l)
    rintro _ ⟨M, hM, rfl⟩
    have hθ0 : 0 ≤ a / a' := div_nonneg h0 ha'.le
    have hθ1 : a / a' ≤ 1 := (div_le_one ha').2 h
    have e : a / a' * a' = a := div_mul_cancel₀ a ha'.ne'
    calc dist a b l ≤ err a b l (contractU (a / a') M) :=
          dist_le a b l _ ⟨hM.1, contract_row M hM M.U hM.2.1 hθ0 hθ1, hM.2.2.1, hM.2.2.2⟩
      _ = err (a / a' * a') b l (contractU (a / a') M) := by rw [e]
      _ ≤ err a' b l M := err_contractU _ a' b l hθ0 hθ1 M hM
  · have : a = a' := le_antisymm h (ha' ▸ h0)
    rw [this]

theorem dist_mono_b (a b b' l : ℝ) (h0 : 0 ≤ b) (h : b ≤ b') : dist a b l ≤ dist a b' l := by
  rcases (h0.trans h).lt_or_eq with hb' | hb'
  · apply le_csInf (nonempty a b' l)
    rintro _ ⟨M, hM, rfl⟩
    have hθ0 : 0 ≤ b / b' := div_nonneg h0 hb'.le
    have hθ1 : b / b' ≤ 1 := (div_le_one hb').2 h
    have e : b / b' * b' = b := div_mul_cancel₀ b hb'.ne'
    calc dist a b l ≤ err a b l (contractV (b / b') M) :=
          dist_le a b l _ ⟨hM.1, hM.2.1, contract_row M hM M.V hM.2.2.1 hθ0 hθ1, hM.2.2.2⟩
      _ = err a (b / b' * b') l (contractV (b / b') M) := by rw [e]
      _ ≤ err a b' l M := err_contractV _ a b' l hθ0 hθ1 M hM
  · have : b = b' := le_antisymm h (hb' ▸ h0)
    rw [this]

/-! ## 3. The design gap from the certified envelopes -/

/-- `0.57735 ≤ 1/√3 ≤ 0.57736`. -/
theorem c_bounds : (0.57735 : ℝ) ≤ 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 ≤ 0.57736 := by
  have h1 : (1.73205 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 3 ≤ 1.732051 := by
    rw [show (1.732051 : ℝ) = Real.sqrt (1.732051 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := by linarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- The exterior construction bound of BM-006. -/
def Bext : ℝ := 1165775747724296819970738526948388924237 / 240000000000000000000000000000000000000000

/-- **The certified central envelope** (BM-010, 60 interval Krawczyk slabs and the curvature bound
`r'' < −431/500`): along the product boundary `b = c/a` near the optimum. A named certificate, taken
as a hypothesis. -/
def CentralEnvelope (ε a' : ℝ) : Prop :=
  ∀ a : ℝ, 0.754 ≤ a → a ≤ 0.766 →
    431 / 4000 * (a - a') ^ 2 ≤ ε - dist a (1 / Real.sqrt 3 / a) (1 / 2)

/-- **The certified exterior bank** (BM-006, a continuous rectangle cover by exact constructions):
on the rest of the product boundary the distance is at most `Bext`. A named certificate. -/
def ExteriorBank : Prop :=
  ∀ a : ℝ, 1 / Real.sqrt 3 ≤ a → a ≤ 1 → (a ≤ 0.754 ∨ 0.766 ≤ a) →
    dist a (1 / Real.sqrt 3 / a) (1 / 2) ≤ Bext

/-- **The slice inequality (4)**: on the whole product boundary,
`ε* − dist(a, c/a, 1/2) ≥ (a − a*)²/50000`. -/
theorem slice_gap (ε a' : ℝ) (hε : 0.004858763021242055 ≤ ε)
    (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
    (hcen : CentralEnvelope ε a') (hext : ExteriorBank) (a : ℝ)
    (hlo : 1 / Real.sqrt 3 ≤ a) (hhi : a ≤ 1) :
    (a - a') ^ 2 / 50000 ≤ ε - dist a (1 / Real.sqrt 3 / a) (1 / 2) := by
  obtain ⟨c1, c2⟩ := c_bounds
  by_cases hmid : 0.754 ≤ a ∧ a ≤ 0.766
  · have := hcen a hmid.1 hmid.2
    nlinarith [sq_nonneg (a - a')]
  · have hd := hext a hlo hhi (by
      by_contra h; push Not at h; exact hmid ⟨by linarith [h.1], by linarith [h.2]⟩)
    -- `(a − a*)² ≤ max{(a* − c)², (1 − a*)²}` on `[c, 1]`, with `c ≥ 0.57735`
    have hsq : (a - a') ^ 2 ≤ max ((a' - 0.57735) ^ 2) ((1 - a') ^ 2) := by
      rcases le_total a a' with h | h
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    have hm : max ((a' - 0.57735) ^ 2) ((1 - a') ^ 2) ≤
        max ((0.760308581336484999 - 0.57735 : ℝ) ^ 2) ((1 - 0.760308581336484998 : ℝ) ^ 2) := by
      apply max_le_max <;> nlinarith
    have num : max ((0.760308581336484999 - 0.57735 : ℝ) ^ 2) ((1 - 0.760308581336484998 : ℝ) ^ 2)
        / 50000 < 0.004858763021242055 - Bext := by
      unfold Bext; rw [max_def]; split_ifs <;> norm_num
    have : (a - a') ^ 2 / 50000 ≤
        max ((0.760308581336484999 - 0.57735 : ℝ) ^ 2) ((1 - 0.760308581336484998 : ℝ) ^ 2) / 50000 := by
      apply div_le_div_of_nonneg_right (hsq.trans hm) (by norm_num)
    linarith

/-- **BM-010's design gap (1)**, from the two named certificates and the isolating intervals:
for every design in the domain,
`ε* − dist a b λ ≥ (1 − 2λ) ε* + (λ/25000) max{(L − a*)², (U − a*)²}`,
`L = max(a, 1/√3)`, `U = min(1, (1/√3)/b)`. Monotonicity and response scaling are proved here
(`dist_mono_a`, `dist_mono_b`, `dist_scale`); only the two envelopes are certificates. -/
theorem design_gap (ε a' : ℝ) (hε : 0.004858763021242055 ≤ ε)
    (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
    (hcen : CentralEnvelope ε a') (hext : ExteriorBank) (a b l : ℝ) (hD : Domain a b l) :
    (1 - 2 * l) * ε + l / 25000 *
        max ((max a (1 / Real.sqrt 3) - a') ^ 2) ((min 1 (1 / Real.sqrt 3 / b) - a') ^ 2)
      ≤ ε - dist a b l := by
  obtain ⟨ha0, ha1', hb0, hb1, hab, hl0, hl1⟩ := hD
  set c := 1 / Real.sqrt 3
  obtain ⟨c1, c2⟩ := c_bounds
  have cpos : 0 < c := by linarith
  -- one boundary point that dominates the design, and its bound
  have via : ∀ L : ℝ, c ≤ L → L ≤ 1 → a ≤ L → b ≤ c / L →
      (1 - 2 * l) * ε + l / 25000 * (L - a') ^ 2 ≤ ε - dist a b l := by
    intro L hL1 hL2 haL hbL
    have hL0 : 0 < L := by linarith
    have m1 : dist a b l ≤ dist L b l := dist_mono_a a L b l ha0.le haL
    have m2 : dist L b l ≤ dist L (c / L) l := dist_mono_b L b (c / L) l hb0.le hbL
    have m3 : dist L (c / L) l ≤ 2 * l * dist L (c / L) (1 / 2) := dist_scale L (c / L) l hl0.le hl1
    have sg := slice_gap ε a' hε ha1 ha2 hcen hext L hL1 hL2
    nlinarith
  have hbc : b ≤ c / a := by rw [le_div_iff₀ ha0]; linarith
  have bound1 := via (max a c) (le_max_right _ _) (max_le ha1' (by linarith)) (le_max_left _ _) (by
    rcases le_total a c with h | h
    · rw [max_eq_right h, div_self cpos.ne']; exact hb1
    · rw [max_eq_left h]; exact hbc)
  have bound2 := via (min 1 (c / b)) (le_min (by linarith) (by
      rw [le_div_iff₀ hb0]; nlinarith)) (min_le_left _ _)
    (le_min ha1' (by rw [le_div_iff₀ hb0]; linarith)) (by
    rcases le_total 1 (c / b) with h | h
    · rw [min_eq_left h, div_one]
      rw [le_div_iff₀ hb0] at h; linarith
    · rw [min_eq_right h, div_div_cancel₀ cpos.ne']; )
  rw [mul_max_of_nonneg _ _ (by positivity)]
  rcases le_total ((max a c - a') ^ 2) ((min 1 (c / b) - a') ^ 2) with h | h
  · rw [max_eq_right (mul_le_mul_of_nonneg_left h (by positivity))]; exact bound2
  · rw [max_eq_left (mul_le_mul_of_nonneg_left h (by positivity))]; exact bound1

/-- **`DesignOptimum` from named certificates.** With the peak value `dist(a*, b*, 1/2) = ε*` (BM-010's
global cover at the optimum), the two envelopes, and the isolating intervals, BM-010's theorem as
stated in `BoundaryMemory.DesignOptimum` follows. -/
theorem designOptimum_of_certificates (a' b' ε : ℝ)
    (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
    (hb1 : 0.759363084097707267 ≤ b') (hb2 : b' ≤ 0.759363084097707268)
    (hab : a' * b' = 1 / Real.sqrt 3)
    (hε1 : 0.004858763021242055 ≤ ε) (hε2 : ε ≤ 0.004858763021242056)
    (hpeak : dist a' b' (1 / 2) = ε) (hcen : CentralEnvelope ε a') (hext : ExteriorBank) :
    DesignOptimum :=
  ⟨a', b', ε, ha1, ha2, hb1, hb2, hab, hε1, hε2, hpeak,
    fun a b l hD => design_gap ε a' hε1 ha1 ha2 hcen hext a b l hD⟩

end

end ObeliskV6.Analysis.Memory.DesignGap
