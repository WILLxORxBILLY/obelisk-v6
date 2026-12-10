import Mathlib
import ObeliskV6.Analysis.Information.Conditional

/-!
# Each seam cell, computed from a law, is a conditional mutual information

Mathlib. Natural logarithm. The Shannon half of `Obelisk.Readings.Information.SeamCells`.

A law `P` on sequences `ω : Fin n → α` (`α` finite). The block entropy `blockEnt P a b` is the
Shannon entropy of the marginal law of the block `ω_a, …, ω_{b−1}` (half-open, as in
`Obelisk.BandInversion`). The seam cell is the mixed second difference of the block entropies,
`cell s i j = s i j + s (i+1) (j+1) − s (i+1) j − s i (j+1)`, the formula of
`Obelisk.BandInversion.intervalCell` read over `ℝ`.

Proved:
* `ent_push_eq_of_same_classes`: the entropy of the image of `P` under a map depends only on which
  points the map identifies (two maps with the same level sets give the same entropy).
* `cmi_nonneg`: for any three readings `u`, `w`, `y` of `ω`,
  `I(u ; y | w) = H(u, w) + H(w, y) − H(w) − H(u, w, y) ≥ 0`, from
  `Conditional.condEnt_coarse_ge` (coarsening the condition never lowers conditional entropy).
* `cell_eq_cmi`: for `i < j < n`, `cell (blockEnt P) i j = I(ω_i ; ω_j | ω_{i+1}, …, ω_{j−1})`.
* `cell_nonneg`: **every seam cell computed from a law is `≥ 0`**: strong subadditivity on the
  boundary's own pairs.
-/

namespace ObeliskV6.Analysis.Information.SeamShannon

open Real Finset ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Information.Conditional

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The image of the law `P` under a reading `g`. -/
def pushMap {β : Type*} [DecidableEq β] (g : Ω → β) (P : Ω → ℝ) : β → ℝ :=
  fun b => ∑ ω ∈ univ.filter (fun ω => g ω = b), P ω

/-- Entropy of the image as a sum over `Ω`. -/
theorem ent_push_eq {β : Type*} [Fintype β] [DecidableEq β] (g : Ω → β) (P : Ω → ℝ) :
    ent (pushMap g P) = -∑ ω, P ω * Real.log (pushMap g P (g ω)) := by
  unfold ent
  have h : ∀ b, negMulLog (pushMap g P b) =
      -∑ ω ∈ univ.filter (fun ω => g ω = b), P ω * Real.log (pushMap g P (g ω)) := by
    intro b
    rw [negMulLog]
    have : ∑ ω ∈ univ.filter (fun ω => g ω = b), P ω * Real.log (pushMap g P (g ω)) =
        ∑ ω ∈ univ.filter (fun ω => g ω = b), P ω * Real.log (pushMap g P b) :=
      Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    rw [this, ← Finset.sum_mul]; unfold pushMap; ring
  simp_rw [h]
  rw [Finset.sum_neg_distrib, Finset.sum_fiberwise univ g (fun ω => P ω * Real.log (pushMap g P (g ω)))]

/-- Two readings with the same level sets have images of the same entropy. -/
theorem ent_push_eq_of_same_classes {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (g : Ω → β) (g' : Ω → γ) (h : ∀ ω ω', g ω = g ω' ↔ g' ω = g' ω')
    (P : Ω → ℝ) : ent (pushMap g P) = ent (pushMap g' P) := by
  rw [ent_push_eq, ent_push_eq]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 2
  unfold pushMap
  congr 1
  ext ω'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h ω' ω

theorem pushMap_nonneg {β : Type*} [DecidableEq β] (g : Ω → β) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (b : β) : 0 ≤ pushMap g P b :=
  Finset.sum_nonneg fun ω _ => hP ω

section Three

variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y] [DecidableEq X] [DecidableEq Z]
  [DecidableEq Y]

/-- The joint law of `((u, w), y)`. -/
def joint (u : Ω → X) (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) : (X × Z) × Y → ℝ :=
  pushMap (fun ω => ((u ω, w ω), y ω)) P

theorem rowTot_pushMap {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (a : Ω → A) (b : Ω → B) (P : Ω → ℝ) :
    rowTot (pushMap (fun ω => (a ω, b ω)) P) = pushMap a P := by
  funext x
  simp only [rowTot, pushMap]
  rw [← Finset.sum_fiberwise (univ.filter (fun ω => a ω = x)) b P]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]

omit [Fintype Y] in
theorem coarse_joint (u : Ω → X) (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) :
    coarse Prod.snd (joint u w y P) = pushMap (fun ω => (w ω, y ω)) P := by
  funext kk
  obtain ⟨k, yy⟩ := kk
  simp only [coarse, joint, pushMap]
  have inner : ∀ bb ∈ univ.filter (fun b : X × Z => b.2 = k),
      (∑ ω ∈ univ.filter (fun ω => ((u ω, w ω), y ω) = (bb, yy)), P ω) =
        ∑ ω ∈ (univ.filter (fun ω => (w ω, y ω) = (k, yy))).filter
          (fun ω => (u ω, w ω) = bb), P ω := by
    intro bb hb
    have hb2 : bb.2 = k := (Finset.mem_filter.mp hb).2
    congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      rw [← hb2, ← h1]
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl inner]
  apply Finset.sum_fiberwise_of_maps_to
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
  exact hω.1

/-- `I(u ; y | w)` as four entropies. -/
def cmi (u : Ω → X) (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) : ℝ :=
  ent (pushMap (fun ω => (u ω, w ω)) P) + ent (pushMap (fun ω => (w ω, y ω)) P)
    - ent (pushMap w P) - ent (pushMap (fun ω => ((u ω, w ω), y ω)) P)

/-- **Conditional mutual information is never negative.** -/
theorem cmi_nonneg (u : Ω → X) (w : Ω → Z) (y : Ω → Y) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) :
    0 ≤ cmi u w y P := by
  have h := condEnt_coarse_ge (Prod.snd : X × Z → Z) (P := joint u w y P)
    (fun z => pushMap_nonneg _ hP z)
  unfold condEnt at h
  rw [coarse_joint, rowTot_pushMap, joint, rowTot_pushMap] at h
  unfold cmi
  linarith

end Three

/-! ## Block entropies of a law on sequences -/

section Blocks

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The block `ω_a, …, ω_{b−1}` (other places blanked). -/
def blockMap (a b : ℕ) (ω : Fin n → α) : Fin n → Option α :=
  fun k => if a ≤ k.val ∧ k.val < b then some (ω k) else none

omit [Fintype α] [DecidableEq α] in
theorem blockMap_eq_iff (a b : ℕ) (ω ω' : Fin n → α) :
    blockMap a b ω = blockMap a b ω' ↔ ∀ k : Fin n, a ≤ k.val → k.val < b → ω k = ω' k := by
  constructor
  · intro h k h1 h2
    have := congrFun h k
    simp only [blockMap, h1, h2, and_self, Option.some.injEq, ite_true] at this
    exact this
  · intro h
    funext k
    simp only [blockMap]
    split_ifs with hk
    · rw [h k hk.1 hk.2]
    · rfl

/-- The block entropy `H(ω_a, …, ω_{b−1})`. -/
def blockEnt (P : (Fin n → α) → ℝ) (a b : ℕ) : ℝ := ent (pushMap (blockMap a b) P)

/-- The seam cell: `BandInversion.intervalCell`'s formula over `ℝ`. -/
def cell (s : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := s i j + s (i + 1) (j + 1) - s (i + 1) j - s i (j + 1)

/-- **Each seam cell is a conditional mutual information**:
`cell (blockEnt P) i j = I(ω_i ; ω_j | ω_{i+1}, …, ω_{j−1})`. -/
theorem cell_eq_cmi (P : (Fin n → α) → ℝ) (i j : ℕ) (hij : i < j) (hj : j < n) :
    cell (blockEnt P) i j =
      cmi (fun ω : Fin n → α => ω ⟨i, by omega⟩) (blockMap (i + 1) j)
        (fun ω => ω ⟨j, hj⟩) P := by
  have e1 : blockEnt P i j =
      ent (pushMap (fun ω : Fin n → α => (ω ⟨i, by omega⟩, blockMap (i + 1) j ω)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨h ⟨i, by omega⟩ le_rfl hij, fun k h1 h2 => h k (by omega) h2⟩
    · rintro ⟨h0, h⟩ k h1 h2
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · have : k = ⟨i, by omega⟩ := Fin.ext e.symm
        rw [this]; exact h0
      · exact h k e h2
  have e2 : blockEnt P (i + 1) (j + 1) =
      ent (pushMap (fun ω : Fin n → α => (blockMap (i + 1) j ω, ω ⟨j, hj⟩)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨fun k h1 h2 => h k h1 (by omega), h ⟨j, hj⟩ (by simp; omega) (by simp)⟩
    · rintro ⟨h, h0⟩ k h1 h2
      rcases Nat.lt_or_ge k.val j with e | e
      · exact h k h1 e
      · have : k = ⟨j, hj⟩ := Fin.ext (by simp; omega)
        rw [this]; exact h0
  have e3 : blockEnt P i (j + 1) =
      ent (pushMap (fun ω : Fin n → α =>
        ((ω ⟨i, by omega⟩, blockMap (i + 1) j ω), ω ⟨j, hj⟩)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, Prod.mk.injEq, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨⟨h ⟨i, by omega⟩ le_rfl (by simp; omega), fun k h1 h2 => h k (by omega) (by omega)⟩,
        h ⟨j, hj⟩ (by simp; omega) (by simp)⟩
    · rintro ⟨⟨h0, h⟩, h1'⟩ k h1 h2
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · have : k = ⟨i, by omega⟩ := Fin.ext e.symm
        rw [this]; exact h0
      · rcases Nat.lt_or_ge k.val j with e' | e'
        · exact h k e e'
        · have : k = ⟨j, hj⟩ := Fin.ext (by simp; omega)
          rw [this]; exact h1'
  unfold cell cmi
  rw [e1, e2, e3]
  rfl

/-- **Every seam cell computed from a law is `≥ 0`.** -/
theorem cell_nonneg {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (i j : ℕ) (hij : i < j)
    (hj : j < n) : 0 ≤ cell (blockEnt P) i j := by
  rw [cell_eq_cmi P i j hij hj]
  exact cmi_nonneg _ _ _ hP

end Blocks

end

end ObeliskV6.Analysis.Information.SeamShannon
