import Mathlib
import ObeliskV6.Bridges.Games.TwoPortGluing

/-!
# Games — the balanced point of two-port gluing is `√2 − 1`, the self-dual point of the duality

Mathlib. Over `ℝ`, where the point exists (`ObeliskV6.Bridges.Games.TwoPortGluing` works over `ℚ`,
which does not contain it).

With `c = c_X c_Y > −1` the product of the two constituents' correlations, gluing along two ports
splits one bit into the operational increment `log₂(2/(1 + c))` and the spectral increment
`log₂(1 + c)` (`TwoPortGluing.one_bit`), and `D(c) = (1 − c)/(1 + c)` exchanges series and parallel
composition.

* `selfdual_iff`: `D(c) = c ⟺ c = √2 − 1`.
* `balanced_iff`: the increments are equal, `2/(1 + c) = 1 + c`, exactly when `c = √2 − 1`.
* `half_bit`: there each increment is half a bit: `log₂(1 + c) = 1/2`.
-/

namespace ObeliskV6.Analysis.Games.TwoPortGluingReal

/-- `D(c) = (1 − c)/(1 + c)`. -/
noncomputable def dualR (c : ℝ) : ℝ := (1 - c) / (1 + c)

theorem sq_iff {c : ℝ} (h : -1 < c) : (1 + c) * (1 + c) = 2 ↔ c = Real.sqrt 2 - 1 := by
  constructor
  · intro e
    have hpos : 0 ≤ 1 + c := by linarith
    have : 1 + c = Real.sqrt 2 := by
      rw [← Real.sqrt_mul_self hpos, e]
    linarith
  · intro e
    rw [e, show 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 by ring, Real.mul_self_sqrt (by norm_num)]

/-- **The self-dual point**: `D(c) = c ⟺ c = √2 − 1`. -/
theorem selfdual_iff {c : ℝ} (h : -1 < c) : dualR c = c ↔ c = Real.sqrt 2 - 1 := by
  rw [← sq_iff h]
  unfold dualR
  have hne : 1 + c ≠ 0 := by intro e; linarith
  rw [div_eq_iff hne]
  constructor <;> intro e <;> nlinarith [e]

/-- **The balanced point**: `2/(1 + c) = 1 + c ⟺ c = √2 − 1`. -/
theorem balanced_iff {c : ℝ} (h : -1 < c) : 2 / (1 + c) = 1 + c ↔ c = Real.sqrt 2 - 1 := by
  rw [← sq_iff h]
  have hne : 1 + c ≠ 0 := by intro e; linarith
  rw [div_eq_iff hne]
  constructor <;> intro e <;> linarith

/-- **Half a bit each** at the balanced point. -/
theorem half_bit : Real.logb 2 (1 + (Real.sqrt 2 - 1)) = 1 / 2 ∧
    Real.logb 2 (2 / (1 + (Real.sqrt 2 - 1))) = 1 / 2 := by
  have hs : 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 := by ring
  have hl : Real.logb 2 (Real.sqrt 2) = 1 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨by rw [hs, hl], ?_⟩
  rw [hs, Real.logb_div (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num), hl]
  norm_num

/-- On rational correlations, `dualR` agrees with `Bridges.Games.TwoPortGluing.dual`. -/
theorem dualR_rat (c : ℚ) :
    dualR (c : ℝ) = ((ObeliskV6.Bridges.Games.TwoPortGluing.dual c : ℚ) : ℝ) := by
  simp [dualR, ObeliskV6.Bridges.Games.TwoPortGluing.dual]

end ObeliskV6.Analysis.Games.TwoPortGluingReal
