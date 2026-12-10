import Mathlib
import Obelisk.Primitives

/-!
# The boundary of the one form is an equality of entropies; the angle with cos² = 1/2 and curvature one half under
# equal Fisher normalisation

Mathlib. Real numbers. The states are those of `ObeliskV6.Forms.BinaryForm`:
`ρ = ½(I + xX + zZ)` with response magnitude `r = √(x² + z²) ≤ 1`, and the comparison magnitude
`t = 1 − h` of the invariant state's share `h`.

**1. Every spectral quantity of a two-state law is a function of its determinant.**
* `det_state`: `det ρ = (1 − r²)/4`; `eigen_roots`: `λ± = (1 ± r)/2` are the roots of
  `λ² − λ + det ρ = 0`; `magnitude_of_det`: `r = √(1 − 4 det ρ)`. So `spectral_function_of_det`:
  for every function `F` of the two eigenvalues, two states with the same determinant have the
  same `F`. `purity_det`, `collision_det`: purity `1 − 2 det ρ`, linear entropy `2 det ρ`.

**2. The boundary is the equality of entropies.** For any function `g` of the magnitude that is
strictly decreasing on `[0, 1]` (`boundary_iff_equal`, `exterior_iff_lower`, `interior_iff_higher`),
and so for
* Shannon: `shannon m = H((1 − m)/2)` (`shannon_strictAnti`, from `Real.binEntropy`),
* the collision (order-2 Rényi) entropy `−log((1 + m²)/2)` (`collision_strictAnti`),
* the order-2 Tsallis (linear) entropy `(1 − m²)/2` (`tsallis_strictAnti`):
`point_on_boundary_iff_entropy`: a point `(r, θ, h)` with `0 ≤ h < 1`, `0 ≤ r ≤ 1` is on `Γ₀`
(`Obelisk.OnLateralInterface`) exactly when the state's entropy equals the reference's,
`g(r) = g(1 − h)`; `point_exterior_iff_entropy`: it is a strict exterior site exactly when the
state's entropy is lower.

**3. The angle and the curvature under Fisher normalisation.**
* `fisher_binary`: the Fisher information of the law `((1 + m)/2, (1 − m)/2)` is `1/(1 − m²)`;
  `arcsin_normalises`: with `α = arcsin m`, `(dα/dm)² = 1/(1 − m²)`. So in the coordinates
  `α = arcsin r`, `β = arcsin t` both magnitudes carry unit Fisher weight, and the boundary
  `r = t` is `α = β`.
* `weighted_angle`: in a meridian with weights `c₁ dα² + c₂ dβ²`, the direction `(1, 1)` of
  `α = β` makes `cos² φ = c₂/(c₁ + c₂)` with the axis direction `(0, 1)`;
  `fortyfive_iff_equal_weights`: `cos² φ = 1/2` exactly when `c₁ = c₂`.
* `boundary_curvature`, `base_curvature`: for `dℓ² + f(ℓ)² dθ²`, `K = −f''/f`. The boundary
  `2 dα² + sin²α dθ²` is `f(ℓ) = sin(ℓ/√2)` (`ℓ = √2 α`), with `K = 1/2`; the base
  `dα² + sin²α dθ²` is `f = sin`, `K = 1`. `curvature_ratio`: the ratio is `1/2`.
-/

namespace ObeliskV6.Analysis.Information.FormEntropy

open Real

/-! ## 1. Spectra -/

/-- `4 det ρ` for `ρ = ½(I + xX + zZ)`. -/
theorem det_state (x z : ℝ) :
    ((1 + z) / 2) * ((1 - z) / 2) - (x / 2) * (x / 2) = (1 - (x ^ 2 + z ^ 2)) / 4 := by ring

theorem eigen_roots (r : ℝ) :
    ((1 + r) / 2) ^ 2 - (1 + r) / 2 + (1 - r ^ 2) / 4 = 0 ∧
      ((1 - r) / 2) ^ 2 - (1 - r) / 2 + (1 - r ^ 2) / 4 = 0 := by
  constructor <;> ring

theorem magnitude_of_det (r : ℝ) (hr : 0 ≤ r) : r = √(1 - 4 * ((1 - r ^ 2) / 4)) := by
  rw [show 1 - 4 * ((1 - r ^ 2) / 4) = r ^ 2 by ring, Real.sqrt_sq hr]

/-- **Spectral quantities are functions of the determinant.** -/
theorem spectral_function_of_det (F : ℝ → ℝ → ℝ) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : (1 - r ^ 2) / 4 = (1 - r' ^ 2) / 4) :
    F ((1 + r) / 2) ((1 - r) / 2) = F ((1 + r') / 2) ((1 - r') / 2) := by
  have : r = r' := by
    rw [magnitude_of_det r hr, magnitude_of_det r' hr', h]
  rw [this]

theorem purity_det (r : ℝ) :
    ((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2 = 1 - 2 * ((1 - r ^ 2) / 4) ∧
      1 - (((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2) = 2 * ((1 - r ^ 2) / 4) := by
  constructor <;> ring

/-! ## 2. Entropies -/

/-- Shannon entropy of the law `((1 + m)/2, (1 − m)/2)`. -/
noncomputable def shannon (m : ℝ) : ℝ := binEntropy ((1 - m) / 2)

theorem shannon_strictAnti : StrictAntiOn shannon (Set.Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  exact binEntropy_strictMonoOn ⟨by linarith, by norm_num; linarith⟩
    ⟨by linarith, by norm_num; linarith⟩ (by linarith)

noncomputable def collision (m : ℝ) : ℝ := -Real.log ((1 + m ^ 2) / 2)

theorem collision_strictAnti : StrictAntiOn collision (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold collision
  have h1 : 0 < (1 + a ^ 2) / 2 := by positivity
  have h2 : (1 + a ^ 2) / 2 < (1 + b ^ 2) / 2 := by nlinarith [ha.1]
  have := Real.log_lt_log h1 h2
  linarith

noncomputable def tsallis (m : ℝ) : ℝ := (1 - m ^ 2) / 2

theorem tsallis_strictAnti : StrictAntiOn tsallis (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold tsallis
  nlinarith [ha.1]

variable (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1))
include hg

theorem boundary_iff_equal (r t : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r = t ↔ g r = g t :=
  ⟨fun h => h ▸ rfl, fun h => hg.injOn hr ht h⟩

theorem exterior_iff_lower (r t : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t < r ↔ g r < g t :=
  (hg.lt_iff_gt hr ht).symm

theorem interior_iff_higher (r t : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r < t ↔ g t < g r :=
  (hg.lt_iff_gt ht hr).symm

/-- **`Γ₀` is the equality of entropies.** -/
theorem point_on_boundary_iff_entropy {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1)
    (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
    Obelisk.OnLateralInterface p ↔ g p.r = g (1 - p.h) := by
  rw [← boundary_iff_equal g hg p.r (1 - p.h) ⟨hr, hr1⟩ ⟨by linarith, by linarith⟩]
  simp only [Obelisk.OnLateralInterface]
  exact ⟨fun h => h.2.2, fun h => ⟨h0, h1, h⟩⟩

/-- **The strict exterior is where the state's entropy is lower.** -/
theorem point_exterior_iff_entropy {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1)
    (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
    1 - p.h < p.r ↔ g p.r < g (1 - p.h) :=
  exterior_iff_lower g hg p.r (1 - p.h) ⟨hr, hr1⟩ ⟨by linarith, by linarith⟩

omit hg

/-- The three entropies, as instances. -/
theorem entropies_mark_boundary {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1)
    (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
    (Obelisk.OnLateralInterface p ↔ shannon p.r = shannon (1 - p.h)) ∧
      (Obelisk.OnLateralInterface p ↔ collision p.r = collision (1 - p.h)) ∧
      (Obelisk.OnLateralInterface p ↔ tsallis p.r = tsallis (1 - p.h)) :=
  ⟨point_on_boundary_iff_entropy _ shannon_strictAnti p h0 h1 hr hr1,
    point_on_boundary_iff_entropy _ collision_strictAnti p h0 h1 hr hr1,
    point_on_boundary_iff_entropy _ tsallis_strictAnti p h0 h1 hr hr1⟩

/-! ## 3. Fisher normalisation, the angle, the curvature -/

/-- The Fisher information of `((1 + m)/2, (1 − m)/2)`: `Σ (dp/dm)²/p = 1/(1 − m²)`. -/
theorem fisher_binary (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
    (1 / 2) ^ 2 / ((1 + m) / 2) + (-(1 / 2)) ^ 2 / ((1 - m) / 2) = 1 / (1 - m ^ 2) := by
  have a : (1 + m) ≠ 0 := by linarith
  have b : (1 - m) ≠ 0 := by linarith
  have c : 1 - m ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem arcsin_normalises (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
    HasDerivAt arcsin (1 / √(1 - m ^ 2)) m ∧ (1 / √(1 - m ^ 2)) ^ 2 = 1 / (1 - m ^ 2) := by
  refine ⟨hasDerivAt_arcsin (by linarith) (by linarith), ?_⟩
  have : 0 ≤ 1 - m ^ 2 := by nlinarith
  rw [div_pow, Real.sq_sqrt this, one_pow]

/-- **The angle in a weighted meridian.** -/
theorem weighted_angle (c₁ c₂ : ℝ) (h1 : 0 < c₁) (h2 : 0 < c₂) :
    (c₁ * 1 * 0 + c₂ * 1 * 1) ^ 2 / ((c₁ * 1 * 1 + c₂ * 1 * 1) * (c₁ * 0 * 0 + c₂ * 1 * 1)) =
      c₂ / (c₁ + c₂) := by
  have : c₁ + c₂ ≠ 0 := by linarith
  field_simp
  ring

theorem fortyfive_iff_equal_weights (c₁ c₂ : ℝ) (h1 : 0 < c₁) (h2 : 0 < c₂) :
    c₂ / (c₁ + c₂) = 1 / 2 ↔ c₁ = c₂ := by
  have : c₁ + c₂ ≠ 0 := by linarith
  rw [div_eq_div_iff this two_ne_zero]
  constructor <;> intro h <;> linarith

theorem sqrt_two_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- `f(ℓ) = sin(ℓ/√2)` has `f'' = −f/2`. -/
theorem boundary_profile_deriv (ℓ : ℝ) :
    HasDerivAt (fun ℓ => sin (ℓ / √2)) (cos (ℓ / √2) * (1 / √2)) ℓ ∧
      HasDerivAt (fun ℓ => cos (ℓ / √2) * (1 / √2)) (-(sin (ℓ / √2)) / 2) ℓ := by
  have hd : ∀ ℓ : ℝ, HasDerivAt (fun ℓ => ℓ / √2) (1 / √2) ℓ := fun ℓ => by
    simpa using (hasDerivAt_id ℓ).div_const √2
  refine ⟨(hasDerivAt_sin _).comp ℓ (hd ℓ), ?_⟩
  have := ((hasDerivAt_cos _).comp ℓ (hd ℓ)).mul_const (1 / √2)
  have k : (1 / √2) * (1 / √2) = (1 : ℝ) / 2 := by rw [div_mul_div_comm, one_mul, sqrt_two_sq]
  exact this.congr_deriv (by rw [mul_assoc, k]; ring)

/-- **Curvature `1/2` on the boundary.** `−f''/f = 1/2` wherever `f ≠ 0`. -/
theorem boundary_curvature (ℓ : ℝ) (hf : sin (ℓ / √2) ≠ 0) :
    -(deriv (deriv fun ℓ => sin (ℓ / √2)) ℓ) / sin (ℓ / √2) = 1 / 2 := by
  have d1 : deriv (fun ℓ => sin (ℓ / √2)) = fun ℓ => cos (ℓ / √2) * (1 / √2) :=
    funext fun ℓ => (boundary_profile_deriv ℓ).1.deriv
  rw [d1, (boundary_profile_deriv ℓ).2.deriv]
  field_simp

/-- **Curvature `1` on the base.** -/
theorem base_curvature (ℓ : ℝ) (hf : sin ℓ ≠ 0) : -(deriv (deriv sin) ℓ) / sin ℓ = 1 := by
  rw [Real.deriv_sin, Real.deriv_cos]
  simp only [Pi.neg_apply, neg_neg]
  exact div_self hf

theorem curvature_ratio (ℓ ℓ' : ℝ) (hf : sin (ℓ / √2) ≠ 0) (hf' : sin ℓ' ≠ 0) :
    (-(deriv (deriv fun ℓ => sin (ℓ / √2)) ℓ) / sin (ℓ / √2)) =
      (1 / 2) * (-(deriv (deriv sin) ℓ') / sin ℓ') := by
  rw [boundary_curvature ℓ hf, base_curvature ℓ' hf']; ring

end ObeliskV6.Analysis.Information.FormEntropy
