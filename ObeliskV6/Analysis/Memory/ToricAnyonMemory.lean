import ObeliskV6.Analysis.Memory.HadamardToric
import ObeliskV6.Bridges.ConeQuaternionMemory
import ObeliskV6.Bridges.ToricGenerators

/-!
# Join: the memory invariant `𝓘` of the toric code's bosonic anyons `e` and `m`

Mathlib, over `ℝ` and `ℚ`. Joins `Analysis.Memory.HadamardToric` (`anyon`, `braid`, `HoldsFull`,
`minimal_model_is_toric`) to `Bridges.Information.MemoryInvariant` (`inv`, `g`) and
`Bridges.ConeQuaternionMemory` (`tX`, `tZ`), closing area pair `6–10`.

**The stated choice:** the two bosonic anyons `e = anyon (some 0) = (1, 0)` and
`m = anyon (some 1) = (0, 1)` of `HadamardToric` carry the two exterior word dualities
`tX.matrix` and `tZ.matrix` (`bosonDuality`).

**Proved.**
* `em_braid_and_memory`: `braid (anyon (some 0)) (anyon (some 1)) = −1`, `g(tX, tZ) = 0`,
  `𝓘(tX, tZ) = 2`, and `(𝓘(tX, tZ) : ℝ) = 1 − braid (anyon (some 0)) (anyon (some 1))`
  (while self-braiding `braid (anyon (some a)) (anyon (some a)) = +1` gives `1 − braid = 0` and
  `g = 1`, where `𝓘` degenerates).
* `braid_columns_orthogonal`: summing the mutual-braiding table `braid (anyon x)` over all four
  anyons `x : Option (Fin 3)` (`1, e, m, f`) gives `0` for every distinct pair `a ≠ b : Fin 3`.
* `holds_columns_match_memory`: in **every** four-state full-contrast classical model
  `V : Fin 4 → Fin 3 → ℝ` (`HoldsFull V`), any two distinct toric-anyon columns `a ≠ b` are
  orthogonal (`∑ j, V j a * V j b = 0 = g(tX, tZ)`), so
  `2 * (1 + (∑ j, V j 0 * V j 1) / 4) = (𝓘(tX, tZ) : ℝ) = 2`.
-/

namespace ObeliskV6.Analysis.Memory.ToricAnyonMemory

open Finset
open ObeliskV6.Analysis.Memory.HadamardStates
open ObeliskV6.Analysis.Memory.HadamardToric
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.ConeQuaternionMemory

/-- The exterior word dualities carried by the two bosonic toric anyons `e` (`0`) and `m` (`1`). -/
def bosonDuality : Fin 2 → M2 Rat
  | 0 => tX.matrix
  | 1 => tZ.matrix

/-- **For `e = anyon (some 0)` and `m = anyon (some 1)`, `braid(e, m) = −1` and
`𝓘(tX, tZ) = 1 − braid(e, m) = 2`.** -/
theorem em_braid_and_memory :
    anyon (some 0) = (1, 0) ∧
      anyon (some 1) = (0, 1) ∧
      braid (anyon (some 0)) (anyon (some 1)) = -1 ∧
      inv (bosonDuality 0) (bosonDuality 1) = 2 ∧
      ((inv (bosonDuality 0) (bosonDuality 1) : Rat) : ℝ) =
        1 - braid (anyon (some 0)) (anyon (some 1)) := by
  have hbr : braid (anyon (some 0)) (anyon (some 1)) = -1 := by
    rw [braid_some]; simp
  have hinv : inv (bosonDuality 0) (bosonDuality 1) = 2 := q8_memory.2.1
  refine ⟨rfl, rfl, hbr, hinv, ?_⟩
  rw [hinv, hbr]
  norm_num

/-- Across the four anyons `1, e, m, f`, distinct nontrivial anyon columns of `braid` are orthogonal. -/
theorem braid_columns_orthogonal (a b : Fin 3) (hab : a ≠ b) :
    ∑ x : Option (Fin 3), braid (anyon x) (anyon (some a)) * braid (anyon x) (anyon (some b)) = 0 := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b
  all_goals try exact absurd rfl hab
  all_goals
    rw [braid_none, braid_none, braid_some, braid_some, braid_some, braid_some, braid_some, braid_some]
    norm_num

/-- **In every minimal four-state classical model `HoldsFull V` of three dualities, distinct anyon
columns have inner product `0 = g(tX, tZ)` and memory value `2 = 𝓘(tX, tZ)`.** -/
theorem holds_columns_match_memory {V : Fin 4 → Fin 3 → ℝ} (hV : HoldsFull V)
    {a b : Fin 3} (hab : a ≠ b) :
    ∑ j : Fin 4, V j a * V j b = ((g (bosonDuality 0) (bosonDuality 1) : Rat) : ℝ) ∧
      2 * (1 + (∑ j : Fin 4, V j a * V j b) / 4) =
        ((inv (bosonDuality 0) (bosonDuality 1) : Rat) : ℝ) := by
  obtain ⟨hpm, _, _⟩ := holds_structure (n := 3) (by norm_num) hV
  obtain ⟨ℓ, hbij, _, htab, _⟩ := minimal_model_is_toric hV
  have h0a : V 0 a * V 0 a = 1 := by rcases hpm 0 a with h | h <;> rw [h] <;> norm_num
  have h0b : V 0 b * V 0 b = 1 := by rcases hpm 0 b with h | h <;> rw [h] <;> norm_num
  have h0ne : V 0 a * V 0 b ≠ 0 := by
    rcases hpm 0 a with ha | ha <;> rcases hpm 0 b with hb | hb <;> rw [ha, hb] <;> norm_num
  have hscaled :
      (V 0 a * V 0 b) * ∑ j : Fin 4, V j a * V j b =
        ∑ j : Fin 4, braid (anyon (ℓ j)) (anyon (some a)) * braid (anyon (ℓ j)) (anyon (some b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← htab j a, ← htab j b]
    ring
  have hbij_sum :
      ∑ j : Fin 4, braid (anyon (ℓ j)) (anyon (some a)) * braid (anyon (ℓ j)) (anyon (some b)) =
        ∑ x : Option (Fin 3), braid (anyon x) (anyon (some a)) * braid (anyon x) (anyon (some b)) :=
    Fintype.sum_bijective ℓ hbij _ _ (fun _ => rfl)
  rw [hbij_sum, braid_columns_orthogonal a b hab] at hscaled
  have hcol : ∑ j : Fin 4, V j a * V j b = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left h0ne
  have hg0 : g (bosonDuality 0) (bosonDuality 1) = 0 := g_tX_tZ
  have hinv2 : inv (bosonDuality 0) (bosonDuality 1) = 2 := q8_memory.2.1
  refine ⟨?_, ?_⟩
  · rw [hcol, hg0]; norm_num
  · rw [hcol, hinv2]; norm_num

end ObeliskV6.Analysis.Memory.ToricAnyonMemory
