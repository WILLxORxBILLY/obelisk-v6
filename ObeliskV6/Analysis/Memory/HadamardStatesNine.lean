import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates

/-!
# Eleven classical states hold nine dualities at full contrast

Mathlib, over `ℝ`. Continues `HadamardStates` (`HoldsFull`).

**Proved.**
* `holdsFull_nine_eleven`: the eleven points `pts` of the cube `[−1, 1]⁹`, with entries in
  `{−1, 0, 1}`, prepare every `±eᵢ` (`i < 9`) as a mixture, so eleven states hold nine anticommuting
  dualities at full contrast (`HoldsFull`).
* `mix_int`: the integer certificate behind it. Each of the eighteen weight rows `wts r` is
  nonnegative, sums to `8`, and gives `8 · (±eᵢ)`; the mixing weights are `wts r / 8`.

**The construction.** Seven points are `(0, 0 | s)`, with `s` over seven of the eight rows of the
order-8 Sylvester Hadamard simplex in `{±1}⁷`. With `w` the row left out, the other four are
`(1, −1 | −w)`, `(−1, −1 | w)`, `(1, 1 | w)` and `(−1, 1 | −w)`.

**Not proved here.** That ten states do not suffice. That follows from `states_iff_hadamard` and the
non-existence of a Hadamard matrix of order `10`, which is `HadamardStatesZeroMod4.no_hadamard_two_mod_four`
at `r = 2`; this module does not state the combination.
-/

namespace ObeliskV6.Analysis.Memory.HadamardStatesNine

open Finset ObeliskV6.Analysis.Memory.HadamardStates

/-- The eleven states, as integer points of the cube. -/
def pts : Fin 11 → Fin 9 → ℤ :=
  ![![0, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, -1, 1, -1, 1, -1, 1, -1],
    ![0, 0, 1, -1, -1, 1, 1, -1, -1],
    ![0, 0, -1, -1, 1, 1, -1, -1, 1],
    ![0, 0, 1, 1, 1, -1, -1, -1, -1],
    ![0, 0, -1, 1, -1, -1, 1, -1, 1],
    ![0, 0, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, -1, -1, 1, -1, 1, 1, -1],
    ![-1, 1, 1, 1, -1, 1, -1, -1, 1]]

/-- Eighteen weight rows (times `8`). Row `2i` mixes to `+eᵢ`, row `2i + 1` to `−eᵢ`. -/
def wts : Fin 18 → Fin 11 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    ![0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0],
    ![2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0],
    ![0, 2, 0, 2, 0, 2, 0, 0, 1, 1, 0],
    ![2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0],
    ![0, 0, 2, 2, 0, 0, 2, 0, 1, 1, 0],
    ![2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0],
    ![0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 2, 2, 0, 1, 1, 0],
    ![2, 0, 2, 0, 0, 2, 0, 0, 1, 1, 0],
    ![0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 2, 0, 1, 1, 0],
    ![0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0],
    ![0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 0]]

/-- The target of row `r`: `+eᵢ` for `r = 2i`, `−eᵢ` for `r = 2i + 1`. -/
def target (r : Fin 18) (m : Fin 9) : ℤ :=
  if m.val = r.val / 2 then (if r.val % 2 = 0 then 1 else -1) else 0

theorem pts_bound : ∀ j m, -1 ≤ pts j m ∧ pts j m ≤ 1 := by decide

theorem wts_nonneg : ∀ r j, 0 ≤ wts r j := by decide

theorem wts_sum : ∀ r, ∑ j, wts r j = 8 := by decide

theorem mix_int : ∀ r m, ∑ j, wts r j * pts j m = 8 * target r m := by decide

/-- Eleven states hold nine anticommuting dualities at full contrast. -/
theorem holdsFull_nine_eleven : HoldsFull (fun j m => (pts j m : ℝ)) := by
  have key : ∀ r : Fin 18, ∀ m : Fin 9,
      ∑ j, ((wts r j : ℝ) / 8) * (pts j m : ℝ) = (target r m : ℝ) := by
    intro r m
    have h' : (∑ j, (wts r j : ℝ) * (pts j m : ℝ)) = 8 * (target r m : ℝ) := by
      exact_mod_cast mix_int r m
    calc ∑ j, (wts r j : ℝ) / 8 * (pts j m : ℝ)
        = (∑ j, (wts r j : ℝ) * (pts j m : ℝ)) / 8 := by
          rw [Finset.sum_div]; congr 1; ext j; ring
      _ = _ := by rw [h']; ring
  have wsum : ∀ r : Fin 18, ∑ j, (wts r j : ℝ) / 8 = 1 := by
    intro r
    have : (∑ j, (wts r j : ℝ)) = 8 := by exact_mod_cast wts_sum r
    rw [← Finset.sum_div, this]; norm_num
  refine ⟨fun j m => ?_, fun i s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := pts_bound j m
    have h1' : (-1 : ℝ) ≤ pts j m := by exact_mod_cast h1
    have h2' : (pts j m : ℝ) ≤ 1 := by exact_mod_cast h2
    exact abs_le.mpr ⟨h1', h2'⟩
  · rcases hs with rfl | rfl
    · obtain ⟨r, hr⟩ : ∃ r : Fin 18, r.val = 2 * i.val := ⟨⟨2 * i.val, by omega⟩, rfl⟩
      refine ⟨fun j => (wts r j : ℝ) / 8, fun j => ?_, wsum r, fun m => ?_⟩
      · have h0 : (0 : ℝ) ≤ wts r j := by exact_mod_cast wts_nonneg r j
        positivity
      · rw [key]
        have hdiv : r.val / 2 = i.val := by omega
        have hmod : r.val % 2 = 0 := by omega
        by_cases hm : m = i
        · subst hm; simp [target, hdiv, hmod]
        · have : m.val ≠ i.val := fun h => hm (Fin.ext h)
          simp [target, hdiv, this, hm]
    · obtain ⟨r, hr⟩ : ∃ r : Fin 18, r.val = 2 * i.val + 1 := ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩
      refine ⟨fun j => (wts r j : ℝ) / 8, fun j => ?_, wsum r, fun m => ?_⟩
      · have h0 : (0 : ℝ) ≤ wts r j := by exact_mod_cast wts_nonneg r j
        positivity
      · rw [key]
        have hdiv : r.val / 2 = i.val := by omega
        have hmod : r.val % 2 = 1 := by omega
        by_cases hm : m = i
        · subst hm; simp [target, hdiv, hmod]
        · have : m.val ≠ i.val := fun h => hm (Fin.ext h)
          simp [target, hdiv, this, hm]

end ObeliskV6.Analysis.Memory.HadamardStatesNine
