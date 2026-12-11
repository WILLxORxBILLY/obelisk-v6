import Mathlib

/-!
# The projective cross-ratio

On the projective line, the first nontrivial continuous invariant of four distinct points is the
cross-ratio. We work in one affine chart (finite real coordinates) and prove invariance under
Möbius transformations. This is a relational quantity available before any metric, origin, or unit
is chosen. It is **not** claimed here to be an entropy or a metric on configuration space.
-/

namespace Obelisk.Projective

/-- The cross-ratio of four finite points on the projective line, in one affine chart. -/
noncomputable def crossRatio (a b c d : ℝ) : ℝ :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

/-- A Möbius (projective) transformation `x ↦ (αx + β)/(γx + δ)`. -/
noncomputable def moebius (α β γ δ x : ℝ) : ℝ := (α * x + β) / (γ * x + δ)

/-- The difference `M(x) - M(y)` factors the determinant `αδ - βγ` times `x - y`. -/
lemma moebius_sub (α β γ δ x y : ℝ) (hx : γ * x + δ ≠ 0) (hy : γ * y + δ ≠ 0) :
    moebius α β γ δ x - moebius α β γ δ y =
      (α * δ - β * γ) * (x - y) / ((γ * x + δ) * (γ * y + δ)) := by
  unfold moebius
  field_simp [hx, hy]
  ring

/-- The cross-ratio is invariant under Möbius transformations (on the affine chart, with the
denominators nonzero). -/
lemma crossRatio_moebius (α β γ δ a b c d : ℝ)
    (hdet : α * δ - β * γ ≠ 0)
    (hden : ∀ x ∈ ({a, b, c, d} : Finset ℝ), γ * x + δ ≠ 0)
    (hcr : (a - d) * (b - c) ≠ 0) :
    crossRatio (moebius α β γ δ a) (moebius α β γ δ b)
      (moebius α β γ δ c) (moebius α β γ δ d) = crossRatio a b c d := by
  unfold crossRatio
  have hda : γ * a + δ ≠ 0 := hden a (by simp)
  have hdb : γ * b + δ ≠ 0 := hden b (by simp)
  have hdc : γ * c + δ ≠ 0 := hden c (by simp)
  have hdd : γ * d + δ ≠ 0 := hden d (by simp)
  rw [moebius_sub α β γ δ a c hda hdc, moebius_sub α β γ δ b d hdb hdd,
    moebius_sub α β γ δ a d hda hdd, moebius_sub α β γ δ b c hdb hdc]
  have hprod : (γ * a + δ) * (γ * b + δ) * (γ * c + δ) * (γ * d + δ) ≠ 0 := by
    positivity <;> exact hda <;> exact hdb <;> exact hdc <;> exact hdd
  have hden2 : ((γ * a + δ) * (γ * c + δ)) * ((γ * b + δ) * (γ * d + δ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hda hdc) (mul_ne_zero hdb hdd)
  field_simp [hda, hdb, hdc, hdd, hcr]
  ring

/-- The two-port (logarithmic) invariant: given two unordered pairs `{a,b}` and `{c,d}`, the
quantity `|log |χ(a,b;c,d)||`. It is a definition, not a metric or an entropy. -/
noncomputable def twoPortInvariant (a b c d : ℝ) : ℝ := |Real.log |crossRatio a b c d||

/-- Swapping the two points of the first pair inverts the cross-ratio (with the denominators
nonzero). -/
lemma crossRatio_swap_left (a b c d : ℝ)
    (h1 : (a - d) * (b - c) ≠ 0) (h2 : (b - d) * (a - c) ≠ 0) :
    crossRatio b a c d = (crossRatio a b c d)⁻¹ := by
  unfold crossRatio
  field_simp [h1, h2]
  ring

/-- The two-port invariant is symmetric under swapping the first pair (with denominators nonzero,
so the cross-ratio is nonzero and the log is defined). -/
lemma twoPortInvariant_swap_left (a b c d : ℝ)
    (h1 : (a - d) * (b - c) ≠ 0) (h2 : (b - d) * (a - c) ≠ 0) :
    twoPortInvariant b a c d = twoPortInvariant a b c d := by
  unfold twoPortInvariant
  rw [crossRatio_swap_left a b c d h1 h2]
  simp [abs_inv]

/-- The two-port invariant is invariant under Möbius transformations (with the same nondegeneracy
hypotheses). -/
lemma twoPortInvariant_moebius (α β γ δ a b c d : ℝ)
    (hdet : α * δ - β * γ ≠ 0)
    (hden : ∀ x ∈ ({a, b, c, d} : Finset ℝ), γ * x + δ ≠ 0)
    (hcr : (a - d) * (b - c) ≠ 0) :
    twoPortInvariant (moebius α β γ δ a) (moebius α β γ δ b)
      (moebius α β γ δ c) (moebius α β γ δ d) = twoPortInvariant a b c d := by
  unfold twoPortInvariant
  rw [crossRatio_moebius α β γ δ a b c d hdet hden hcr]

end Obelisk.Projective
