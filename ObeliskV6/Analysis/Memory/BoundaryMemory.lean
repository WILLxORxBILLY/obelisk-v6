import Mathlib
import ObeliskV6.Analysis.Memory.CommonMemorySuff

/-!
# The common-three-state simulator of the four preparations under two gates

Mathlib, over `ℝ`. The finite experiment of the boundary-memory reports BM-007 to BM-010: four
preparations `+X, −X, +Z, −Z` with signed coordinate rows `u_i`, three gate words `I, A, B`, two
binary probes, so 24 plus-outcome probabilities. The target, at gate strengths `a, b` and contrast
`λ`, is `(1 + λ u_i L_g e_c)/2` with `L_I = I`, `L_A = a S₀`, `L_B = b S₁`,
`S₀ = [[1, 0], [0, −1]]`, `S₁ = [[0, 1], [1, 0]]` (`target`). A common three-state model has
nonnegative row-stochastic `P` (4 × 3) and gates `U, V` (3 × 3), and readout means `Q ∈ [−1, 1]`
(3 × 2) (`Model`, `Admissible`), and predicts `(1 + P T_g Q)/2` with `T_I = 1, T_A = U, T_B = V`
(`pred`). Its error is the largest of the 24 absolute differences (`err`), and the distance of
the design is the least error over all admissible models (`dist`). No centring, stationarity,
reversibility or transition pattern is imposed, and every retained state counts.

**Proved.**
* `err_nonneg`, `exists_admissible`: the distance is the infimum of a nonempty set bounded below.
* `err_scale`, `dist_scale`: **response scaling**. Multiplying the readout by `2λ` (`0 ≤ λ ≤ 1/2`)
  turns any model of the `λ = 1/2` table into a model of the `λ` table with exactly `2λ` times the
  error, so `dist a b λ ≤ 2λ · dist a b (1/2)`.
* `gap_from_half`: hence for any `ε`,
  `ε − dist a b λ ≥ (1 − 2λ) ε + 2λ (ε − dist a b (1/2))`: the `(1 − 2λ) ε` part of the design-gap
  inequality of BM-010 is this scaling, and what remains is a statement on the slice `λ = 1/2`.

**Stated, not proved in Lean** (`DesignOptimum`). `DesignOptimum` is a `Prop`: it states BM-010's
theorem and nothing in this repository proves it. Its proof in the BM-010 package rests on that
package's computer-assisted certificates and is not kernel-checked. The theorem says that the design
`(a*, b*, 1/2)` on `a b = 1/√3` maximises the distance, with value `ε*`, and the quantitative gap
`ε* − dist a b λ ≥ (1 − 2λ) ε* + (λ/25000) max{(L − a*)², (U − a*)²}`, with `L = max(a, 1/√3)` and
`U = min(1, (1/√3)/b)`. That proof is computer-assisted (BM-007 to BM-010: interval Krawczyk
root certificates and 228 rational linear-programming certificates), self-reviewed, and not in Lean;
`OPEN.md` records which parts.
-/

namespace ObeliskV6.Analysis.Memory.BoundaryMemory

open Finset

noncomputable section

/-- The signed coordinate rows of `+X, −X, +Z, −Z`. -/
def u : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- The target response maps `L_I = I`, `L_A = a S₀`, `L_B = b S₁`. -/
def Ltarget (a b : ℝ) : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![1, 0], ![0, 1]], ![![a, 0], ![0, -a]], ![![0, b], ![b, 0]]]

/-- The target plus-probability of preparation `i`, gate `g`, probe `c`. -/
def target (a b l : ℝ) (i : Fin 4) (g : Fin 3) (c : Fin 2) : ℝ :=
  (1 + l * ∑ k, u i k * Ltarget a b g k c) / 2

/-- A common three-state model. -/
structure Model where
  P : Fin 4 → Fin 3 → ℝ
  U : Fin 3 → Fin 3 → ℝ
  V : Fin 3 → Fin 3 → ℝ
  Q : Fin 3 → Fin 2 → ℝ

/-- Nonnegative rows summing to one. -/
def RowStoch {m n : ℕ} (M : Fin m → Fin n → ℝ) : Prop := (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

def Admissible (M : Model) : Prop :=
  RowStoch M.P ∧ RowStoch M.U ∧ RowStoch M.V ∧ ∀ j c, -1 ≤ M.Q j c ∧ M.Q j c ≤ 1

/-- The gate of word `g`: `I`, `U` or `V`. -/
def gate (M : Model) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![fun j k => if j = k then 1 else 0, M.U, M.V]

/-- The predicted plus-probability `(1 + (P T_g Q)_{ic})/2`. -/
def pred (M : Model) (i : Fin 4) (g : Fin 3) (c : Fin 2) : ℝ :=
  (1 + ∑ j, ∑ k, M.P i j * gate M g j k * M.Q k c) / 2

/-- The largest of the 24 absolute errors. -/
def err (a b l : ℝ) (M : Model) : ℝ :=
  (univ : Finset (Fin 4 × Fin 3 × Fin 2)).sup' univ_nonempty
    (fun z => |pred M z.1 z.2.1 z.2.2 - target a b l z.1 z.2.1 z.2.2|)

/-- **The distance of the design**: the least error of an admissible model. -/
def dist (a b l : ℝ) : ℝ := sInf (err a b l '' {M | Admissible M})

theorem err_nonneg (a b l : ℝ) (M : Model) : 0 ≤ err a b l M := by
  unfold err
  exact le_trans (abs_nonneg _) (Finset.le_sup'
    (f := fun z : Fin 4 × Fin 3 × Fin 2 => |pred M z.1 z.2.1 z.2.2 - target a b l z.1 z.2.1 z.2.2|)
    (mem_univ ((0 : Fin 4), (0 : Fin 3), (0 : Fin 2))))

/-- The uniform model: every row uniform, readout zero. -/
def uniformModel : Model := ⟨fun _ _ => 1 / 3, fun _ _ => 1 / 3, fun _ _ => 1 / 3, fun _ _ => 0⟩

theorem exists_admissible : Admissible uniformModel := by
  refine ⟨⟨fun _ _ => by norm_num [uniformModel], fun _ => ?_⟩, ⟨fun _ _ => by norm_num [uniformModel],
    fun _ => ?_⟩, ⟨fun _ _ => by norm_num [uniformModel], fun _ => ?_⟩, fun _ _ => ?_⟩ <;>
    simp [uniformModel]

theorem bdd (a b l : ℝ) : BddBelow (err a b l '' {M | Admissible M}) :=
  ⟨0, by rintro _ ⟨M, -, rfl⟩; exact err_nonneg a b l M⟩

theorem nonempty (a b l : ℝ) : (err a b l '' {M | Admissible M}).Nonempty :=
  ⟨_, ⟨uniformModel, exists_admissible, rfl⟩⟩

theorem dist_le (a b l : ℝ) (M : Model) (hM : Admissible M) : dist a b l ≤ err a b l M :=
  csInf_le (bdd a b l) ⟨M, hM, rfl⟩

theorem dist_nonneg (a b l : ℝ) : 0 ≤ dist a b l :=
  le_csInf (nonempty a b l) (by rintro _ ⟨M, -, rfl⟩; exact err_nonneg a b l M)

/-! ## Response scaling -/

/-- The readout multiplied by `t`. -/
def scale (t : ℝ) (M : Model) : Model := ⟨M.P, M.U, M.V, fun j c => t * M.Q j c⟩

theorem scale_admissible (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (M : Model) (hM : Admissible M) :
    Admissible (scale t M) := by
  obtain ⟨hP, hU, hV, hQ⟩ := hM
  refine ⟨hP, hU, hV, fun j c => ?_⟩
  obtain ⟨q0, q1⟩ := hQ j c
  show -1 ≤ t * M.Q j c ∧ t * M.Q j c ≤ 1
  constructor <;> nlinarith

theorem pred_scale_sub (l : ℝ) (a b : ℝ) (M : Model) (i : Fin 4) (g : Fin 3) (c : Fin 2) :
    pred (scale (2 * l) M) i g c - target a b l i g c =
      2 * l * (pred M i g c - target a b (1 / 2) i g c) := by
  simp only [pred, target, scale]
  have : ∑ j, ∑ k, M.P i j * gate (⟨M.P, M.U, M.V, fun j c => 2 * l * M.Q j c⟩ : Model) g j k *
      (2 * l * M.Q k c) = 2 * l * ∑ j, ∑ k, M.P i j * gate M g j k * M.Q k c := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [gate]; ring
  rw [this]; ring

/-- **Scaling the readout scales the error.** -/
theorem err_scale (a b l : ℝ) (hl : 0 ≤ l) (M : Model) :
    err a b l (scale (2 * l) M) = 2 * l * err a b (1 / 2) M := by
  unfold err
  have h2 : (0 : ℝ) ≤ 2 * l := by linarith
  simp_rw [pred_scale_sub, show ∀ x : ℝ, |2 * l * x| = 2 * l * |x| from fun x => by
    rw [abs_mul, abs_of_nonneg h2]]
  set f := fun z : Fin 4 × Fin 3 × Fin 2 =>
    |pred M z.1 z.2.1 z.2.2 - target a b (1 / 2) z.1 z.2.1 z.2.2| with hf
  apply le_antisymm
  · apply Finset.sup'_le; intro z hz
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hz) h2
  · obtain ⟨z, hz, hzm⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
    rw [hzm]
    exact Finset.le_sup' (f := fun z => 2 * l * f z) hz

/-- **`dist a b λ ≤ 2λ · dist a b (1/2)`** for `0 ≤ λ ≤ 1/2`. -/
theorem dist_scale (a b l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1 / 2) :
    dist a b l ≤ 2 * l * dist a b (1 / 2) := by
  rcases h0.lt_or_eq with hl | rfl
  · -- `dist a b λ / (2λ)` is a lower bound for the errors at `λ = 1/2`
    have hpos : 0 < 2 * l := by linarith
    have : dist a b l / (2 * l) ≤ dist a b (1 / 2) := by
      apply le_csInf (nonempty a b (1 / 2))
      rintro _ ⟨M, hM, rfl⟩
      rw [div_le_iff₀ hpos]
      calc dist a b l ≤ err a b l (scale (2 * l) M) :=
            dist_le a b l _ (scale_admissible _ hpos.le (by linarith) M hM)
        _ = 2 * l * err a b (1 / 2) M := err_scale a b l hl.le M
        _ = err a b (1 / 2) M * (2 * l) := by ring
    rw [div_le_iff₀ hpos] at this; linarith
  · have h := dist_le a b 0 (scale (2 * 0) uniformModel)
      (scale_admissible _ (by norm_num) (by norm_num) _ exists_admissible)
    rw [err_scale a b 0 le_rfl] at h
    simp only [mul_zero, zero_mul] at h ⊢
    exact h

/-- **The `(1 − 2λ) ε` part of the design gap is response scaling.** -/
theorem gap_from_half (a b l ε : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1 / 2) :
    (1 - 2 * l) * ε + 2 * l * (ε - dist a b (1 / 2)) ≤ ε - dist a b l := by
  have := dist_scale a b l h0 h1
  nlinarith

/-! ## The design optimum, as stated by BM-010 (computer-assisted; not proved here) -/

/-- The design domain `0 < a, b ≤ 1`, `a b ≤ 1/√3`, `0 < λ ≤ 1/2`. -/
def Domain (a b l : ℝ) : Prop :=
  0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b ≤ 1 / Real.sqrt 3 ∧ 0 < l ∧ l ≤ 1 / 2

/-- **BM-010's theorem, stated as a `Prop`; not proved in Lean.** Its proof is the BM-010 package's
computer-assisted certificates (replayed in `engine/memory/check.py`). There is a design `(a*, b*, 1/2)` with `a* b* = 1/√3`, inside
the certified enclosures, whose distance `ε*` bounds every design's distance with the quantitative
gap; the gap vanishes only there. -/
def DesignOptimum : Prop :=
  ∃ a' b' ε : ℝ,
    (0.760308581336484998 : ℝ) ≤ a' ∧ a' ≤ 0.760308581336484999 ∧
    (0.759363084097707267 : ℝ) ≤ b' ∧ b' ≤ 0.759363084097707268 ∧
    a' * b' = 1 / Real.sqrt 3 ∧
    (0.004858763021242055 : ℝ) ≤ ε ∧ ε ≤ 0.004858763021242056 ∧
    dist a' b' (1 / 2) = ε ∧
    ∀ a b l, Domain a b l →
      (1 - 2 * l) * ε + l / 25000 *
          max ((max a (1 / Real.sqrt 3) - a') ^ 2) ((min 1 (1 / Real.sqrt 3 / b) - a') ^ 2)
        ≤ ε - dist a b l

/-- **The quantitative gap, given the optimum, forces uniqueness**: under `DesignOptimum`, a
design in the domain reaches `ε*` only at `λ = 1/2`. -/
theorem optimum_needs_half (h : DesignOptimum) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b l, Domain a b l → dist a b l = ε → l = 1 / 2 := by
  obtain ⟨a', b', ε, -, -, -, -, -, hε, -, -, hgap⟩ := h
  refine ⟨ε, by linarith, fun a b l hD hd => ?_⟩
  have g := hgap a b l hD
  rw [hd, sub_self] at g
  have hm : 0 ≤ l / 25000 *
      max ((max a (1 / Real.sqrt 3) - a') ^ 2) ((min 1 (1 / Real.sqrt 3 / b) - a') ^ 2) :=
    mul_nonneg (by linarith [hD.2.2.2.2.2.1]) (le_max_of_le_left (sq_nonneg _))
  have : (1 - 2 * l) * ε ≤ 0 := by linarith
  have hl2 := hD.2.2.2.2.2.2
  nlinarith


/-- **Join to `CommonMemory` / `CommonMemorySuff`:** every exact three-state semigroup model
`CommonMemorySuff.CommonModel a b l` yields an admissible `BoundaryMemory.Model` (via transposed
row-stochastic gates and readout means `(W₁, W₂)`) with `err a b l M = 0`, so `dist a b l = 0`. -/
theorem dist_eq_zero_of_commonModel (a b l : ℝ)
    (hC : ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l) :
    (∃ M : Model, Admissible M ∧ err a b l M = 0) ∧ dist a b l = 0 := by
  obtain ⟨W, U, V, -, hU, hV, hU0, hV0, hU1, hV1, hW, hprep⟩ := hC
  have hprep_i : ∀ i : Fin 4, ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 + w 2 = 1 ∧
      w 0 * W 1 0 + w 1 * W 1 1 + w 2 * W 1 2 = l * u i 0 ∧
      w 0 * W 2 0 + w 1 * W 2 1 + w 2 * W 2 2 = l * u i 1 := by
    intro i
    apply hprep
    fin_cases i <;> simp [u]
  choose P hP0 hP1 hPx hPz using hprep_i
  let M : Model :=
    { P := P
      U := fun j k => U k j
      V := fun j k => V k j
      Q := fun k c => if c = 0 then W 1 k else W 2 k }
  have hAdm : Admissible M := by
    refine ⟨⟨fun i j => hP0 i j, fun i => ?_⟩, ⟨fun j k => hU0 k j, fun j => ?_⟩,
      ⟨fun j k => hV0 k j, fun j => ?_⟩, fun k c => ?_⟩
    · simpa [Fin.sum_univ_three] using hP1 i
    · simpa [M, Fin.sum_univ_three] using hU1 j
    · simpa [M, Fin.sum_univ_three] using hV1 j
    · fin_cases c <;> simp only [M, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
      · exact abs_le.mp (hW k).2.1
      · exact abs_le.mp (hW k).2.2
  have hUrow : ∀ i j, W i 0 * U 0 j + W i 1 * U 1 j + W i 2 * U 2 j =
      (ObeliskV6.Analysis.Memory.CommonMemory.gateU a * W) i j := by
    intro i j
    have := congr_fun (congr_fun hU i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hVrow : ∀ i j, W i 0 * V 0 j + W i 1 * V 1 j + W i 2 * V 2 j =
      (ObeliskV6.Analysis.Memory.CommonMemory.gateV b * W) i j := by
    intro i j
    have := congr_fun (congr_fun hV i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hpred : ∀ i g c, pred M i g c = target a b l i g c := by
    intro i g c
    simp only [pred, target]
    congr 1; congr 1
    have hpx := hPx i
    have hpz := hPz i
    fin_cases g <;> fin_cases c
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      linarith
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      linarith
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      have h0 := hUrow 1 0; have h1 := hUrow 1 1; have h2 := hUrow 1 2
      simp [ObeliskV6.Analysis.Memory.CommonMemory.gateU, Matrix.mul_apply,
        Fin.sum_univ_three] at h0 h1 h2
      linear_combination P i 0 * h0 + P i 1 * h1 + P i 2 * h2 + a * hpx
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      have h0 := hUrow 2 0; have h1 := hUrow 2 1; have h2 := hUrow 2 2
      simp [ObeliskV6.Analysis.Memory.CommonMemory.gateU, Matrix.mul_apply,
        Fin.sum_univ_three] at h0 h1 h2
      linear_combination P i 0 * h0 + P i 1 * h1 + P i 2 * h2 - a * hpz
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      have h0 := hVrow 1 0; have h1 := hVrow 1 1; have h2 := hVrow 1 2
      simp [ObeliskV6.Analysis.Memory.CommonMemory.gateV, Matrix.mul_apply,
        Fin.sum_univ_three] at h0 h1 h2
      linear_combination P i 0 * h0 + P i 1 * h1 + P i 2 * h2 + b * hpz
    · simp [M, gate, Ltarget, Fin.sum_univ_three, Fin.sum_univ_two]
      have h0 := hVrow 2 0; have h1 := hVrow 2 1; have h2 := hVrow 2 2
      simp [ObeliskV6.Analysis.Memory.CommonMemory.gateV, Matrix.mul_apply,
        Fin.sum_univ_three] at h0 h1 h2
      linear_combination P i 0 * h0 + P i 1 * h1 + P i 2 * h2 + b * hpx
  have herr : err a b l M = 0 := by
    apply le_antisymm _ (err_nonneg a b l M)
    unfold err
    apply Finset.sup'_le
    intro z _
    rw [hpred, sub_self, abs_zero]
  have hdist : dist a b l = 0 :=
    le_antisymm (herr ▸ dist_le a b l M hAdm) (dist_nonneg a b l)
  exact ⟨⟨M, hAdm, herr⟩, hdist⟩

/-- On the three-state region `a⁻² + b⁻² ≥ 4` (`0 < a, b ≤ 1`, `0 ≤ l ≤ 1/2`), the minimax design
distance `dist a b l` vanishes. -/
theorem dist_eq_zero_of_common_memory (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2)
    (h4 : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) : dist a b l = 0 :=
  (dist_eq_zero_of_commonModel a b l
    (ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff a b l ha ha1 hb hb1 hl hl1 h4)).2

end

end ObeliskV6.Analysis.Memory.BoundaryMemory
