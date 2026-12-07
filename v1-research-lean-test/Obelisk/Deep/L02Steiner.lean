import Obelisk.Research

/-!
# Deep pass, wave 1, lens L02 (measure): the departure-δ shell of the cone

PROPOSED research only. NOT Obelisk theory.

`shell δ` is every place in the slab whose departure is at most `δ` (A7 keeps it in
`0 ≤ h ≤ 1`). Its volume is a Steiner-type polynomial in `δ`:
`vol(shell δ) = π/3 + π δ + π δ²`, so a state space whose boundary sits at the same departure
`δ` on every ray has gap `π δ (1 + δ)`. The cylinder candidate (S45) is NOT such a shell:
on the cylinder the boundary departure at height `h` is `h`.
-/

namespace Obelisk.Deep.L02

open MeasureTheory Real Obelisk

noncomputable section

/-- Places in the slab at departure at most `δ` (horizontal offset of the cone by `δ`). -/
def shell (δ : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2 + δ}

theorem shell_zero : shell 0 = cone := by
  ext p; simp [shell, cone]

/-- **Steiner polynomial of the cone under departure.** -/
theorem volume_shell (δ : ℝ) (hδ : 0 ≤ δ) :
    volume (shell δ) = ENNReal.ofReal (π / 3 + π * δ + π * δ ^ 2) := by
  have hc : Continuous (fun z : ℝ => 1 - z + δ) := by fun_prop
  have := volume_slices (fun z => 1 - z + δ) hc (fun z hz => by linarith [hz.2])
  rw [show shell δ = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 - z + δ) p.2} from rfl,
    this]
  congr 1
  have e : (fun z : ℝ => (1 - z + δ) ^ 2 * π) =
      fun z => π * (1 + δ) ^ 2 - (2 * π * (1 + δ)) * z + π * z ^ 2 := by
    funext z; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · simp; ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _

/-- The shell's residual: a uniform boundary departure `δ` leaves the gap `π δ (1 + δ)`. -/
theorem shell_gap (δ : ℝ) (hδ : 0 ≤ δ) :
    (volume (shell δ)).toReal - π / 3 = π * δ * (1 + δ) := by
  rw [volume_shell δ hδ, ENNReal.toReal_ofReal (by positivity)]; ring

#print axioms volume_shell
#print axioms shell_gap

end

end Obelisk.Deep.L02
