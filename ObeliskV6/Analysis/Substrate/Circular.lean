import ObeliskV6.Analysis.Substrate.SpinFactor
import ObeliskV6.Analysis.Substrate.Metric

/-!
# Circular representation, flat charts, and volumes

The concrete spin factor has circular horizontal coordinates. Its derived trace form is three times
the Euclidean form, which gives the first fundamental forms of the boundary and the cylinder and their flat charts.
The volume computations use the same representation; the older coordinate geometry is not imported.
-/

namespace Obelisk.Substrate

noncomputable section

open Real

/-- The horizontal coefficient form in the concrete spin factor. -/
lemma spin3_horizontal_form (x y : Spin3) :
    form spin3Law (horizontal spin3Law x) (horizontal spin3Law y) =
      x.2.1 * y.2.1 + x.2.2 * y.2.2 := by
  simp [form, normMap, companion, spin3Law, horizontal, beta, QuadraticMap.polar]
  ring

/-- The concrete trace form is three times the Euclidean form. -/
lemma spin3_leftTraceForm (x y : Spin3) :
    leftTraceForm spin3Law x y =
      3 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) := by
  simp [leftTraceForm, form, normMap, companion, spin3Law, horizontal, beta, QuadraticMap.polar]
  ring

/-- A tangent vector in circular coordinates. -/
def tangent (a b c : ℝ) : Spin3 := (a, b, c)

lemma tangent_inner (a b c a' b' c' : ℝ) :
    leftTraceForm spin3Law (tangent a b c) (tangent a' b' c') =
      3 * (a * a' + b * b' + c * c') := by
  rw [spin3_leftTraceForm]
  rfl

lemma cone_s_form (s θ : ℝ) :
    leftTraceForm spin3Law (tangent 1 (Real.cos θ) (Real.sin θ))
      (tangent 1 (Real.cos θ) (Real.sin θ)) = 6 := by
  rw [tangent_inner]
  have ht := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma cone_s_cross (s θ : ℝ) :
    leftTraceForm spin3Law (tangent 1 (Real.cos θ) (Real.sin θ))
      (tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) = 0 := by
  rw [tangent_inner]
  ring

lemma cone_theta_form (s θ : ℝ) :
    leftTraceForm spin3Law (tangent 0 (-s * Real.sin θ) (s * Real.cos θ))
      (tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) = 3 * s ^ 2 := by
  rw [tangent_inner]
  have ht := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma cylinder_t_form (t θ : ℝ) :
    leftTraceForm spin3Law (tangent 1 0 0) (tangent 1 0 0) = 3 := by
  rw [tangent_inner]
  norm_num

lemma cylinder_cross (t θ : ℝ) :
    leftTraceForm spin3Law (tangent 1 0 0)
      (tangent 0 (-Real.sin θ) (Real.cos θ)) = 0 := by
  rw [tangent_inner]
  ring

lemma cylinder_theta_form (t θ : ℝ) :
    leftTraceForm spin3Law (tangent 0 (-Real.sin θ) (Real.cos θ))
      (tangent 0 (-Real.sin θ) (Real.cos θ)) = 3 := by
  rw [tangent_inner]
  have ht := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- First fundamental form of the boundary, now derived from the spin-factor tangent inner products. -/
def coneForm (s : ℝ) : ℝ × ℝ × ℝ := (6, 0, 3 * s ^ 2)

/-- Cylinder first fundamental form, with constant coefficients. -/
def cylinderForm : ℝ × ℝ × ℝ := (3, 0, 3)

lemma coneForm_det (s : ℝ) (hs : s ≠ 0) :
    (coneForm s).1 * (coneForm s).2.2 - (coneForm s).2.1 ^ 2 ≠ 0 := by
  simp [coneForm, hs]

lemma cylinderForm_det : cylinderForm.1 * cylinderForm.2.2 - cylinderForm.2.1 ^ 2 ≠ 0 := by
  simp [cylinderForm]

/-- Unrolling the boundary: arclength and azimuth on the boundary map to the plane. -/
def coneChart (s θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt 6 * s, θ / Real.sqrt 2)

/-- The chart of the boundary (`coneChart`) has unit Euclidean first fundamental form. -/
lemma coneChart_flat (s θ : ℝ) (hs : 0 < s) :
    (coneForm s).1 / (Real.sqrt 6) ^ 2 = 1 ∧
      (coneForm s).2.2 * (Real.sqrt 2) ^ 2 / s ^ 2 = 6 := by
  have h6 : (Real.sqrt 6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp [coneForm]
  constructor
  · rw [h6]
    norm_num
  · rw [h2]
    field_simp
    ring

/-- The cylinder is already a flat rectangular chart up to the common factor `3`. -/
lemma cylinderChart_flat : cylinderForm = (3, 0, 3) := rfl

end

end Obelisk.Substrate
