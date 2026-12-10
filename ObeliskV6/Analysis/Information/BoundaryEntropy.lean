import Mathlib
import ObeliskV6.Analysis.Information.FormEntropy
import ObeliskV6.Analysis.Information.EntropicOrder

/-!
# The fold, the entropic order parameter and the boundary on one scalar, `h_max = 1 − r`

Mathlib. Joins `Analysis.Information.FormEntropy` (spectra of `ρ = ½(I + xX + zZ)` as functions of
`det ρ`; the boundary as an equality of entropies) to this lane's `Shannon` (the fold's cost) and
`EntropicOrder` (the order parameter). `h_max = 1 − r` is the largest multiple of the invariant state
`ω = ½I` that can be removed from `ρ` (`Forms.BinaryForm.remainder_psd_iff`,
`Bridges.FormBoundary.vertical_is_hmax`).

Proved:
* `shannon_eq_ent`: `FormEntropy.shannon r` is `Shannon.ent` of the eigenvalue law
  `((1 + r)/2, (1 − r)/2)`: one entropy, not two.
* `foldCost h = log 2 − h₂(1 − h/2)`. `fold_cost_eq`: the fold's cost on the eigenvalue law of a
  state of magnitude `r` (`Shannon.fold_loss_two`: `log 2 − H(p)`, one bit minus the entropy) is
  `foldCost (1 − r)`: **a function of `h_max` alone.** `foldCost_eq_shannon`: it is
  `log 2 − FormEntropy.shannon r`.
* `foldCost_strictAnti`: strictly decreasing on `[0, 1]`; `foldCost_zero`: `log 2` at `h_max = 0`
  (a pure state), `foldCost_one`: `0` at `h_max = 1` (`ρ = ω`).
* `pure_cost_is_order_parameter`: at `h_max = 0` the cost is the entropic order parameter of the
  broken `ℤ/2` (`Fusion.vec2`, JHEP06(2026)083 eq. 4.4 taken as a hypothesis), and it is
  `FoldBit.loss 0 1`.
* `qubit_fold_cost`: the qubit fold of `Analysis.FoldBit`, from setpoints `(x, y)` to `(x, x)`,
  costs `foldCost (1 − y) − foldCost (1 − x)`: the difference of the costs at the two values of
  `h_max`.
* `boundary_iff_cost_eq`: a point lies on the lateral boundary `r = 1 − h` exactly when the fold
  costs its state what it costs at `h_max = h`: **the fold, the order parameter and the boundary sit
  on one scalar.** `exterior_iff_cost_gt`: outside, the state's fold costs more.

These are restatements of `r = 1 − h`, not characterisations by entropy: the fold's cost is a
strictly decreasing function of `h_max = 1 − r`, so equality of costs is equality of `h_max`. The
same holds for every spectral entropy (`FormEntropy.boundary_iff_equal`), and the comparison state
is itself the boundary state at that level.
-/

namespace ObeliskV6.Analysis.Information.BoundaryEntropy

open Real
open ObeliskV6.Analysis.Information.Shannon (ent loss forget fold_loss_two)

noncomputable section

/-- `FormEntropy.shannon` is the Shannon entropy of the eigenvalue law. -/
theorem shannon_eq_ent (r : ℝ) :
    FormEntropy.shannon r = ent ![(1 + r) / 2, (1 - r) / 2] := by
  simp only [FormEntropy.shannon, ent, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [add_comm]; congr 2; ring

/-- The fold's cost as a function of `h_max`. -/
def foldCost (h : ℝ) : ℝ := Real.log 2 - binEntropy (1 - h / 2)

theorem foldCost_eq_shannon (r : ℝ) : foldCost (1 - r) = Real.log 2 - FormEntropy.shannon r := by
  unfold foldCost FormEntropy.shannon
  rw [← binEntropy_one_sub ((1 - r) / 2)]

/-- **The fold's cost on the eigenvalue law depends only on `h_max = 1 − r`.** -/
theorem fold_cost_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    loss forget ![(1 + r) / 2, (1 - r) / 2] = foldCost (1 - r) := by
  rw [fold_loss_two (fun i => by fin_cases i <;> simp <;> linarith) (by simp; ring),
    ← shannon_eq_ent, foldCost_eq_shannon]

theorem foldCost_strictAnti : StrictAntiOn foldCost (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold foldCost
  have : binEntropy (1 - a / 2) < binEntropy (1 - b / 2) :=
    binEntropy_strictAntiOn (by constructor <;> linarith [hb.1, hb.2])
      (by constructor <;> linarith [ha.1, ha.2]) (by linarith)
  linarith

theorem foldCost_zero : foldCost 0 = Real.log 2 := by simp [foldCost]

theorem foldCost_one : foldCost 1 = 0 := by
  unfold foldCost
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, binEntropy_two_inv]; ring

/-- At `h_max = 0` the cost is the order parameter of the broken `ℤ/2` and the qubit fold's loss. -/
theorem pure_cost_is_order_parameter (e : ℕ → ℚ)
    (he : ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.vec2.size (fun _ => 1) e) :
    foldCost 0 = Real.log (e 0) ∧ foldCost 0 = ObeliskV6.Analysis.FoldBit.loss 0 1 := by
  obtain ⟨h0, _, _, hq⟩ := EntropicOrder.z2_is_fold e he
  exact ⟨by rw [foldCost_zero, h0], by rw [foldCost_zero, hq]⟩

/-- The qubit fold `(x, y) ↦ (x, x)` costs the difference of the costs at `h_max = 1 − y` and
`1 − x`. -/
theorem qubit_fold_cost (x y : ℝ) :
    ObeliskV6.Analysis.FoldBit.loss x y = foldCost (1 - y) - foldCost (1 - x) := by
  unfold ObeliskV6.Analysis.FoldBit.loss foldCost
  rw [show 1 - (1 - y) / 2 = (1 + y) / 2 by ring, show 1 - (1 - x) / 2 = (1 + x) / 2 by ring]
  ring

/-- **The boundary is where the fold costs the state what it costs at `h_max = h`.** -/
theorem boundary_iff_cost_eq {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1)
    (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
    Obelisk.OnLateralInterface p ↔ foldCost (1 - p.r) = foldCost p.h := by
  rw [FormEntropy.point_on_boundary_iff_entropy _ FormEntropy.shannon_strictAnti p h0 h1 hr hr1,
    foldCost_eq_shannon, show p.h = 1 - (1 - p.h) by ring, foldCost_eq_shannon,
    show 1 - (1 - p.h) = p.h by ring]
  constructor <;> intro e <;> linarith

/-- Outside the boundary the state's fold costs more. -/
theorem exterior_iff_cost_gt {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1)
    (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
    1 - p.h < p.r ↔ foldCost p.h < foldCost (1 - p.r) := by
  rw [FormEntropy.point_exterior_iff_entropy _ FormEntropy.shannon_strictAnti p h0 h1 hr hr1,
    foldCost_eq_shannon, show p.h = 1 - (1 - p.h) by ring, foldCost_eq_shannon,
    show 1 - (1 - p.h) = p.h by ring]
  constructor <;> intro e <;> linarith

end

end ObeliskV6.Analysis.Information.BoundaryEntropy
