import ObeliskV6.Bridges.LorentzCone

/-!
# The response `J₋` fixes its conformal class (diagonal metrics)

Lean core only, over `ℚ`. `Bridges.LorentzCone.hodge_of_det` proved that the Hodge star of the
metric of `det Q` (and of its negative) is the response `J₋` of `Bridges.DualityResponse`. The light
cone of the response is the null cone of that metric only if `J₋` fixes the metric's conformal
class. Here that converse is proved for diagonal metrics, and the general case is the cited
hypothesis `Cited.PremetricLightCone.StarDeterminesConformalClass` (Rubilar: the metric "can be
explicitly deduced from the constitutive tensor").

A diagonal metric `g = diag(g₀, g₁, g₂, g₃)` with inverse entries `aᵢ = 1/gᵢ` and volume factor
`μ = √|det g|` has, in the basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`, the star
`*(e⁰ⁱ) = μ a₀ aᵢ e^{jk}` and `*(e^{jk}) = μ aⱼ aₖ e⁰ⁱ` (`hodgeD`; for `μ = 1` and `aᵢ = ±1` this is
`LorentzCone.hodge`).
* `diag_star_unique`: if `hodgeD a μ = J₋`, then `a₁ = a₂ = a₃` and `a₀ = −a₁`: `g` is a multiple of
  `diag(−1, 1, 1, 1)`, and its null cone is `det Q = 0`.
* `diag_star_exists`: conversely every `a = c·(−1, 1, 1, 1)` with `μ c² = 1` gives `J₋`.
-/
namespace ObeliskV6.Bridges.StarConformal

open ObeliskV6.Bridges.DualityResponse (jMinus)

/-- The star of a diagonal metric with inverse entries `a` and volume factor `μ`. -/
def hodgeD (a : Nat → Rat) (μ : Rat) (r c : Nat) : Rat :=
  if c < 3 ∧ r = c + 3 then μ * a 0 * a (c + 1)
  else if r < 3 ∧ c = r + 3 then μ * a ((r + 1) % 3 + 1) * a ((r + 2) % 3 + 1)
  else 0

theorem diag_star_unique (a : Nat → Rat) (μ : Rat)
    (h : ∀ r c, r < 6 → c < 6 → hodgeD a μ r c = (jMinus r c : Rat)) :
    a 1 = a 2 ∧ a 2 = a 3 ∧ a 0 = -a 1 := by
  have e30 := h 3 0 (by decide) (by decide)
  have e41 := h 4 1 (by decide) (by decide)
  have e52 := h 5 2 (by decide) (by decide)
  have e03 := h 0 3 (by decide) (by decide)
  have e14 := h 1 4 (by decide) (by decide)
  have e25 := h 2 5 (by decide) (by decide)
  simp [hodgeD, jMinus] at e30 e41 e52 e03 e14 e25
  -- μ a₀ a₁ = μ a₀ a₂ = μ a₀ a₃ = −1 and μ a₂ a₃ = μ a₃ a₁ = μ a₁ a₂ = 1
  have n0 : a 0 ≠ 0 := by intro z; rw [z] at e30; grind
  have nμ : μ ≠ 0 := by intro z; rw [z] at e30; grind
  have n1 : a 1 ≠ 0 := by intro z; rw [z] at e30; grind
  have n2 : a 2 ≠ 0 := by intro z; rw [z] at e41; grind
  have n3 : a 3 ≠ 0 := by intro z; rw [z] at e52; grind
  have m0 : μ * a 0 ≠ 0 := by intro z; rw [z] at e30; grind
  have k12 : a 1 = a 2 := by
    have : μ * a 0 * (a 1 - a 2) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with z | z
    · exact absurd z m0
    · grind
  have k23 : a 2 = a 3 := by
    have : μ * a 0 * (a 2 - a 3) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with z | z
    · exact absurd z m0
    · grind
  refine ⟨k12, k23, ?_⟩
  -- μ a₀ a₁ = −1 = −μ a₂ a₃ = −μ a₁ a₁
  have : μ * a 1 * (a 0 + a 1) = 0 := by rw [← k12, ← k23] at e03; grind
  rcases Rat.mul_eq_zero.mp this with z | z
  · rcases Rat.mul_eq_zero.mp z with z | z
    · exact absurd z nμ
    · exact absurd z n1
  · grind

theorem diag_star_exists (c μ : Rat) (hc : μ * c * c = 1) :
    ∀ r c', r < 6 → c' < 6 →
      hodgeD (fun i => if i = 0 then -c else c) μ r c' = (jMinus r c' : Rat) := by
  intro r c' hr hc'
  have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  have hc6 : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 ∨ c' = 4 ∨ c' = 5 := by omega
  rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hodgeD, jMinus] <;> grind

end ObeliskV6.Bridges.StarConformal
