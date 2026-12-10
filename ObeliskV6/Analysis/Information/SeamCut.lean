import Mathlib
import ObeliskV6.Analysis.Information.SeamShannon

/-!
# The price of a cut, computed from a law, is a sum of conditional mutual informations

Mathlib. The Shannon side of `Obelisk.Readings.Information.SeamCells.column_far` and `cut_identity`.

For a law `P` on sequences `Fin n → α` and block entropies `s = blockEnt P`:
* `far_eq_cmi`: for `L ≤ k < n`, the far-past combination of `SeamCells.column_far`,
  `s L (k+1) − s L k − s 0 (k+1) + s 0 k`, is
  `I(ω_0 … ω_{L−1} ; ω_k | ω_L … ω_{k−1})`: what the past beyond the window `[L, k)` still tells about
  `ω_k`. So `far_nonneg`.
* With `SeamCells.cut_identity` (the cells of span `> m` add up to the sum of these combinations at
  `L = k − m`), the price of cutting the context at span `m` is
  `Σ_k I(ω_{<k−m} ; ω_k | ω_{[k−m, k)})`, a sum of conditional mutual informations: by the chain rule
  for relative entropy this is `D(p ‖ q_m)`, the relative entropy from the order-`m` Markov
  reduction `q_m` built from the `(m+1)`-windows of `p` (the chain rule step is standard and not
  formalised here). Every term is `≥ 0`, so the price is zero exactly when every term is zero:
  `ω_k` carries no information about the far past beyond what the window carries, for every `k`.
-/

namespace ObeliskV6.Analysis.Information.SeamCut

open ObeliskV6.Analysis.Information.SeamShannon

noncomputable section

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **The far-past combination is a conditional mutual information.** -/
theorem far_eq_cmi (P : (Fin n → α) → ℝ) (L k : ℕ) (hL : L ≤ k) (hk : k < n) :
    blockEnt P L (k + 1) - blockEnt P L k - blockEnt P 0 (k + 1) + blockEnt P 0 k =
      cmi (blockMap 0 L) (blockMap L k) (fun ω : Fin n → α => ω ⟨k, hk⟩) P := by
  have e1 : blockEnt P 0 k =
      ObeliskV6.Analysis.Information.Shannon.ent
        (pushMap (fun ω : Fin n → α => (blockMap 0 L ω, blockMap L k ω)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, blockMap_eq_iff, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨fun j _ h2 => h j (Nat.zero_le _) (by omega), fun j h1 h2 => h j (Nat.zero_le _) h2⟩
    · rintro ⟨h, h'⟩ j _ h2
      rcases Nat.lt_or_ge j.val L with e | e
      · exact h j (Nat.zero_le _) e
      · exact h' j e h2
  have e2 : blockEnt P L (k + 1) =
      ObeliskV6.Analysis.Information.Shannon.ent
        (pushMap (fun ω : Fin n → α => (blockMap L k ω, ω ⟨k, hk⟩)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨fun j h1 h2 => h j h1 (by omega), h ⟨k, hk⟩ (by simp; omega) (by simp)⟩
    · rintro ⟨h, h0⟩ j h1 h2
      rcases Nat.lt_or_ge j.val k with e | e
      · exact h j h1 e
      · have : j = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        rw [this]; exact h0
  have e3 : blockEnt P 0 (k + 1) =
      ObeliskV6.Analysis.Information.Shannon.ent
        (pushMap (fun ω : Fin n → α => ((blockMap 0 L ω, blockMap L k ω), ω ⟨k, hk⟩)) P) := by
    apply ent_push_eq_of_same_classes
    intro ω ω'
    rw [blockMap_eq_iff, Prod.mk.injEq, Prod.mk.injEq, blockMap_eq_iff, blockMap_eq_iff]
    constructor
    · intro h
      exact ⟨⟨fun j _ h2 => h j (Nat.zero_le _) (by omega),
        fun j _ h2 => h j (Nat.zero_le _) (by omega)⟩, h ⟨k, hk⟩ (Nat.zero_le _) (by simp)⟩
    · rintro ⟨⟨h, h'⟩, h0⟩ j _ h2
      rcases Nat.lt_or_ge j.val L with e | e
      · exact h j (Nat.zero_le _) e
      · rcases Nat.lt_or_ge j.val k with e' | e'
        · exact h' j e e'
        · have : j = ⟨k, hk⟩ := Fin.ext (by simp; omega)
          rw [this]; exact h0
  unfold cmi
  rw [e1, e2, e3]
  unfold blockEnt
  ring

theorem far_nonneg {P : (Fin n → α) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (L k : ℕ) (hL : L ≤ k) (hk : k < n) :
    0 ≤ blockEnt P L (k + 1) - blockEnt P L k - blockEnt P 0 (k + 1) + blockEnt P 0 k := by
  rw [far_eq_cmi P L k hL hk]
  exact cmi_nonneg _ _ _ hP

end

end ObeliskV6.Analysis.Information.SeamCut
