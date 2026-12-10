import Mathlib
import ObeliskV6.Analysis.Information.SeamCut

/-!
# The price of a cut is a relative entropy: `D(p ‖ q_m)` for the order-`m` Markov reduction

Mathlib. The chain-rule step of the cut identity.

For a law `P` on sequences `Fin n → α`, `n = m + N`, the **order-`m` Markov reduction** keeps the
first `m` coordinates' law and, from then on, each `ω_k` given the `m` before it:
`q_m(ω) = P_{[0,m)}(ω) · Π_{j<N} P_{[j, m+j+1)}(ω) / P_{[j, m+j)}(ω)`, where `P_{[a,b)}(ω)` is the mass
of the block `ω_a, …, ω_{b−1}` (`blockMass`).

Proved:
* `relEnt_markov`: `D(P ‖ q_m) = Σ_{j<N} (s j (m+j+1) − s j (m+j)) + s 0 m − s 0 (m+N)` with
  `s = blockEnt P`: the right side of `Obelisk.Readings.Information.SeamCells.cut_identity`, read with
  block entropies. With `cut_sum` (the same telescoping over `ℝ`) and `blockEnt_full`
  (`s 0 n = H(P)`): `relEnt_markov_eq_cells`: **`D(P ‖ q_m)` is the sum of the seam cells of
  span `> m`**, each a conditional mutual information `≥ 0` (`SeamShannon.cell_nonneg`), so
  `relEnt_markov_nonneg`.
-/

namespace ObeliskV6.Analysis.Information.MarkovCut

open Real Finset ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Information.SeamShannon

noncomputable section

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The mass of the block `[a, b)` of `ω`. -/
def blockMass (P : (Fin n → α) → ℝ) (a b : ℕ) (ω : Fin n → α) : ℝ :=
  pushMap (blockMap a b) P (blockMap a b ω)

/-- The order-`m` Markov reduction. -/
def markov (P : (Fin n → α) → ℝ) (m N : ℕ) (ω : Fin n → α) : ℝ :=
  blockMass P 0 m ω *
    ∏ j ∈ Finset.range N, (blockMass P j (m + j + 1) ω / blockMass P j (m + j) ω)

theorem blockMass_ge {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (a b : ℕ) (ω : Fin n → α) :
    P ω ≤ blockMass P a b ω :=
  Finset.single_le_sum (f := P) (fun _ _ => hP _) (by simp)

/-- `Σ_ω P(ω) log P_{[a,b)}(ω) = −H(block)`. -/
theorem sum_log_blockMass (P : (Fin n → α) → ℝ) (a b : ℕ) :
    ∑ ω, P ω * Real.log (blockMass P a b ω) = -blockEnt P a b := by
  unfold blockEnt blockMass
  rw [ent_push_eq]; ring

theorem log_markov {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (m N : ℕ) {ω : Fin n → α}
    (hω : 0 < P ω) :
    Real.log (markov P m N ω) = Real.log (blockMass P 0 m ω) +
      ∑ j ∈ Finset.range N,
        (Real.log (blockMass P j (m + j + 1) ω) - Real.log (blockMass P j (m + j) ω)) := by
  have hpos : ∀ a b, 0 < blockMass P a b ω := fun a b => lt_of_lt_of_le hω (blockMass_ge hP a b ω)
  unfold markov
  rw [Real.log_mul (hpos _ _).ne' (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (div_pos (hpos _ _) (hpos _ _)).ne'), Real.log_prod (fun j _ =>
    (div_pos (hpos _ _) (hpos _ _)).ne')]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Real.log_div (hpos _ _).ne' (hpos _ _).ne'

theorem markov_pos {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (m N : ℕ) {ω : Fin n → α}
    (hω : 0 < P ω) : 0 < markov P m N ω := by
  have hpos : ∀ a b, 0 < blockMass P a b ω := fun a b => lt_of_lt_of_le hω (blockMass_ge hP a b ω)
  unfold markov
  exact mul_pos (hpos _ _) (Finset.prod_pos fun j _ => div_pos (hpos _ _) (hpos _ _))

/-- **`D(P ‖ q_m)` in block entropies.** -/
theorem relEnt_markov {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (m N : ℕ) :
    relEnt P (markov P m N) =
      ∑ j ∈ Finset.range N, (blockEnt P j (m + j + 1) - blockEnt P j (m + j))
        + blockEnt P 0 m - ent P := by
  rw [relEnt_eq_sub hP (fun ω hω => markov_pos hP m N hω)]
  have h : ∑ ω, P ω * Real.log (markov P m N ω) =
      ∑ ω, P ω * (Real.log (blockMass P 0 m ω) + ∑ j ∈ Finset.range N,
        (Real.log (blockMass P j (m + j + 1) ω) - Real.log (blockMass P j (m + j) ω))) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (hP ω).lt_or_eq with h | h
    · rw [log_markov hP m N h]
    · rw [← h]; ring
  rw [h]
  have e : ∀ ω, P ω * (Real.log (blockMass P 0 m ω) + ∑ j ∈ Finset.range N,
      (Real.log (blockMass P j (m + j + 1) ω) - Real.log (blockMass P j (m + j) ω))) =
      P ω * Real.log (blockMass P 0 m ω) + ∑ j ∈ Finset.range N,
        (P ω * Real.log (blockMass P j (m + j + 1) ω) - P ω * Real.log (blockMass P j (m + j) ω)) := by
    intro ω; rw [mul_add, Finset.mul_sum]; simp only [mul_sub]
  rw [Finset.sum_congr rfl (fun ω _ => e ω), Finset.sum_add_distrib, sum_log_blockMass,
    Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  have : ∀ j ∈ Finset.range N, (∑ ω, (P ω * Real.log (blockMass P j (m + j + 1) ω) -
      P ω * Real.log (blockMass P j (m + j) ω))) =
      blockEnt P j (m + j) - blockEnt P j (m + j + 1) := by
    intro j _
    rw [Finset.sum_sub_distrib, sum_log_blockMass, sum_log_blockMass]; ring
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_sub_distrib]
  ring

/-- The whole block is the law itself: `s 0 n = H(P)` (the block map of `[0, n)` is injective). -/
theorem blockEnt_full (P : (Fin n → α) → ℝ) : blockEnt P 0 n = ent P := by
  have h : ent (pushMap (blockMap 0 n) P) = ent (pushMap (fun ω : Fin n → α => ω) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff]
    constructor
    · intro h; funext k; exact h k (Nat.zero_le _) k.2
    · intro h k _ _; rw [h]
  unfold blockEnt
  rw [h]
  congr 1
  funext ω
  simp [pushMap, Finset.filter_eq']

/-- The column telescoping over `ℝ` (as `SeamCells.column_far`). -/
theorem column_sum (t : ℕ → ℕ → ℝ) (L k : ℕ) :
    ∑ i ∈ Finset.range L, cell t i k = t L (k + 1) - t L k - t 0 (k + 1) + t 0 k := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; unfold cell; ring

/-- The cut telescoping over `ℝ` (as `SeamCells.cut_identity`). -/
theorem cut_sum (t : ℕ → ℕ → ℝ) (m N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, cell t i (m + j) =
      ∑ j ∈ Finset.range N, (t j (m + j + 1) - t j (m + j)) + t 0 m - t 0 (m + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, column_sum, Finset.sum_range_succ]
    rw [show m + (N + 1) = m + N + 1 by ring]
    ring

/-- **The price of the cut is `D(P ‖ q_m)`, the sum of the seam cells of span `> m`.** -/
theorem relEnt_markov_eq_cells {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (m N : ℕ)
    (hn : n = m + N) :
    relEnt P (markov P m N) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, cell (blockEnt P) i (m + j) := by
  rw [relEnt_markov hP m N, cut_sum, ← hn, blockEnt_full]

/-- So `D(P ‖ q_m) ≥ 0` term by term: every cell is a conditional mutual information. -/
theorem relEnt_markov_nonneg {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (m N : ℕ)
    (hn : n = m + N) : 0 ≤ relEnt P (markov P m N) := by
  rw [relEnt_markov_eq_cells hP m N hn]
  refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i hi => ?_
  simp only [Finset.mem_range] at hj hi
  exact cell_nonneg hP i (m + j) (by omega) (by omega)

end

end ObeliskV6.Analysis.Information.MarkovCut
