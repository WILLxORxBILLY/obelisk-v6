import Mathlib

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

end

end ObeliskV6.Analysis.Memory.BoundaryMemory
