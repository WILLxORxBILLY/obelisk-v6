import Mathlib

/-!
# The largest equal pair in a centred triangle

Mathlib, over `ℝ`. A triangle with centroid zero and vertices in the closed unit disk has every
edge at distance at most `1/2` from the origin. Along one edge, a point at angle `φ` from a vertex
therefore has radius at most `1 / (2 cos(π/3 − φ))`.

A pair of equal length `r` at angle `θ` obeys

`r ≤ 1 / (2 cos δ)`, `δ = max(θ/2, π/3 − θ/2)`,

once it is known to lie on one edge or on the two edges of one vertex. One edge is the chord,
`r cos(θ/2) ≤ 1/2`. A vertex is no better than the symmetric placement `θ/2`. For holonomy angle
`θ = 2π/m` this constant is the three-state threshold `a₃(m)` of `MemoryPolygon`.

*Scope note:* the Lean theorems below prove the trigonometric/radial factor inequalities directly
from the angle parameters `α, φ, θ` and `δ ≤ min(1/2, cos α)`; the geometric reduction from an
actual centred triangle in the closed unit disk to those angle bounds is prose, not formalised in
this module.
-/

namespace ObeliskV6.Analysis.Memory.CentredPair

open Real

noncomputable section

/-- **The edge bound.** `δ ≤ min(1/2, cos α)` and the foot at angle `α` from the vertex force a
point at angle `φ` from that vertex to have radius at most `1 / (2 cos(π/3 − φ))`. -/
theorem radial_factor (α φ δ : ℝ) (hφ0 : 0 ≤ φ) (hφα : φ ≤ α) (hα : α ≤ π / 2)
    (hφ3 : φ ≤ π / 3) (_hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hδα : δ ≤ cos α)
    (hgap : α - φ < π / 2) :
    δ / cos (α - φ) ≤ 1 / (2 * cos (π / 3 - φ)) := by
  have hlo₁ : -(π / 2) < α - φ := by linarith [pi_pos]
  have hhi₁ : α - φ < π / 2 := hgap
  have hpos₁ : 0 < cos (α - φ) := cos_pos_of_mem_Ioo ⟨hlo₁, hhi₁⟩
  have hlo₂ : -(π / 2) < π / 3 - φ := by linarith [pi_pos]
  have hhi₂ : π / 3 - φ < π / 2 := by linarith [pi_pos]
  have hpos₂ : 0 < cos (π / 3 - φ) := cos_pos_of_mem_Ioo ⟨hlo₂, hhi₂⟩
  by_cases hα3 : α ≤ π / 3
  · have hle : α - φ ≤ π / 3 - φ := by linarith
    have hcos : cos (π / 3 - φ) ≤ cos (α - φ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) hle
    have hδ : δ / cos (α - φ) ≤ (1 / 2) / cos (α - φ) :=
      div_le_div_of_nonneg_right hδ2 hpos₁.le
    have hdiv : (1 / 2) / cos (α - φ) ≤ (1 / 2) / cos (π / 3 - φ) :=
      div_le_div_of_nonneg_left (by norm_num) hpos₂ hcos
    have hrewrite : (1 / 2) / cos (π / 3 - φ) = 1 / (2 * cos (π / 3 - φ)) := by
      field_simp
    linarith
  · have hαlt : π / 3 < α := not_le.mp hα3
    have hnum : cos (π / 3) * cos (α - φ) - cos α * cos (π / 3 - φ) =
        sin (α - π / 3) * sin φ := by
      have e1 : cos (π / 3 - φ) = 1 / 2 * cos φ + sqrt 3 / 2 * sin φ := by
        rw [cos_sub, cos_pi_div_three, sin_pi_div_three]
      have e2 : cos (α - φ) = cos α * cos φ + sin α * sin φ := cos_sub α φ
      have e3 : sin (α - π / 3) = 1 / 2 * sin α - sqrt 3 / 2 * cos α := by
        rw [sin_sub, cos_pi_div_three, sin_pi_div_three]; ring_nf
      rw [e1, e2, e3, cos_pi_div_three]
      ring
    have hsinφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos])
    have hsinα : 0 ≤ sin (α - π / 3) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    have hN : 0 ≤ cos (π / 3) * cos (α - φ) - cos α * cos (π / 3 - φ) := by
      rw [hnum]; exact mul_nonneg hsinα hsinφ
    have hfrac : cos α / cos (α - φ) ≤ (1 / 2) / cos (π / 3 - φ) := by
      have hprod : cos α * cos (π / 3 - φ) ≤ cos (π / 3) * cos (α - φ) := by linarith
      rw [cos_pi_div_three] at hprod
      exact (div_le_div_iff₀ hpos₁ hpos₂).mpr hprod
    have hcosα : δ / cos (α - φ) ≤ cos α / cos (α - φ) :=
      div_le_div_of_nonneg_right hδα hpos₁.le
    have hhalf : (1 / 2) / cos (π / 3 - φ) = 1 / (2 * cos (π / 3 - φ)) := by field_simp
    linarith

/-- **A vertex is no better than the symmetric placement.** Angles `φ` and `ψ` from one vertex,
with `φ + ψ = θ`, each obeying the edge bound `r cos(π/3 − ·) ≤ 1/2`, are at most the bound at
`θ/2`. The larger angle has the smaller cosine, so it is the tighter side. -/
theorem vertex_bound (r θ φ ψ : ℝ) (hr : 0 ≤ r) (hφ0 : 0 ≤ φ) (hψ0 : 0 ≤ ψ) (hφ3 : φ ≤ π / 3)
    (hψ3 : ψ ≤ π / 3) (hadd : φ + ψ = θ) (_hθ2 : θ / 2 ≤ π / 3)
    (hφb : r * cos (π / 3 - φ) ≤ 1 / 2) (hψb : r * cos (π / 3 - ψ) ≤ 1 / 2) :
    r * cos (π / 3 - θ / 2) ≤ 1 / 2 := by
  rcases le_or_gt φ (θ / 2) with hφ | hφ
  · have hψge : θ / 2 ≤ ψ := by linarith
    have harg : π / 3 - ψ ≤ π / 3 - θ / 2 := by linarith
    have hcos : cos (π / 3 - θ / 2) ≤ cos (π / 3 - ψ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) harg
    have hmul : r * cos (π / 3 - θ / 2) ≤ r * cos (π / 3 - ψ) :=
      mul_le_mul_of_nonneg_left hcos hr
    linarith
  · have harg : π / 3 - φ ≤ π / 3 - θ / 2 := by linarith
    have hcos : cos (π / 3 - θ / 2) ≤ cos (π / 3 - φ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) harg
    have hmul : r * cos (π / 3 - θ / 2) ≤ r * cos (π / 3 - φ) :=
      mul_le_mul_of_nonneg_left hcos hr
    linarith

/-- **One edge.** On a line at distance `δ ≤ 1/2` from the origin, two points of length `r` at
angle `θ` have their foot at the midpoint, so `r cos(θ/2) = δ ≤ 1/2`. -/
theorem chord_bound (r θ δ : ℝ) (hδ : δ ≤ 1 / 2) (hfoot : δ = r * cos (θ / 2)) :
    r * cos (θ / 2) ≤ 1 / 2 := hfoot ▸ hδ

/-- The sharp constant `1 / (2 cos δ)` with `δ = max(θ/2, π/3 − θ/2)`. -/
def threshold (θ : ℝ) : ℝ := 1 / (2 * cos (max (θ / 2) (π / 3 - θ / 2)))

theorem threshold_edge (θ : ℝ) (hθ : π / 3 ≤ θ) (_hθ2 : θ ≤ 2 * π / 3) :
    threshold θ = 1 / (2 * cos (θ / 2)) := by
  have hmax : max (θ / 2) (π / 3 - θ / 2) = θ / 2 := by
    apply max_eq_left; linarith
  simp [threshold, hmax]

theorem threshold_vertex (θ : ℝ) (_hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 3) :
    threshold θ = 1 / (2 * cos (π / 3 - θ / 2)) := by
  have hmax : max (θ / 2) (π / 3 - θ / 2) = π / 3 - θ / 2 := by
    apply max_eq_right; linarith
  simp [threshold, hmax]

end

end ObeliskV6.Analysis.Memory.CentredPair
