import ObeliskV6.Analysis.Substrate.Setpoints

/-!
# The closed region, the cylinder, and their common rim

The closed region and the cylinder are defined from the derived horizontal coefficient form. Their equal-scale
coordinates are `α = τ(x)` and `ρ = sqrt(form(u,u))`. The enclosing cylinder is the unit ball of
the norm dual to the closed region's norm; the common rim is the zero-trace unit horizontal circle.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- The Euclidean radial coordinate derived from the horizontal coefficient form. -/
def radius (x : E) : ℝ := Real.sqrt (form J (horizontal J x) (horizontal J x))

lemma radius_nonneg (x : E) : 0 ≤ radius J x := Real.sqrt_nonneg _

lemma radius_sq (h : FormallyReal J) (x : E) :
    radius J x ^ 2 = form J (horizontal J x) (horizontal J x) := by
  exact Real.sq_sqrt (form_nonneg_of_trace_zero J h (trace_horizontal J x))

/-- The equal-scale unit ball of the closed region: `|α| + ρ ≤ 1`. -/
def ConeBall : Set E := {x | |J.trace x| + radius J x ≤ 1}

/-- The dual cylinder unit ball: `max |α| ρ ≤ 1`. -/
def CylinderBall : Set E := {x | max (|J.trace x|) (radius J x) ≤ 1}

/-- The common base rim of the closed region and the cylinder. -/
def Rim : Set E := {x | J.trace x = 0 ∧ radius J x = 1}

lemma mem_cone_iff (x : E) : x ∈ ConeBall J ↔ |J.trace x| + radius J x ≤ 1 := Iff.rfl
lemma mem_cylinder_iff (x : E) : x ∈ CylinderBall J ↔ max (|J.trace x|) (radius J x) ≤ 1 := Iff.rfl
lemma mem_rim_iff (x : E) : x ∈ Rim J ↔ J.trace x = 0 ∧ radius J x = 1 := Iff.rfl

lemma cone_subset_cylinder (x : E) : x ∈ ConeBall J → x ∈ CylinderBall J := by
  intro hx
  rw [mem_cone_iff] at hx
  rw [mem_cylinder_iff]
  have hmax : max (|J.trace x|) (radius J x) ≤ |J.trace x| + radius J x := by
    rcases le_total (|J.trace x|) (radius J x) with hle | hle
    · rw [max_eq_right hle]
      linarith [abs_nonneg (J.trace x)]
    · rw [max_eq_left hle]
      linarith [radius_nonneg J x]
  exact hmax.trans hx

lemma rim_subset_cone (x : E) : x ∈ Rim J → x ∈ ConeBall J := by
  rintro ⟨ht, hr⟩
  rw [mem_cone_iff, ht, hr]
  norm_num

lemma rim_subset_cylinder (x : E) : x ∈ Rim J → x ∈ CylinderBall J := by
  rintro ⟨ht, hr⟩
  rw [mem_cylinder_iff, ht, hr]
  norm_num

lemma cone_boundary_subset_cylinder_boundary (x : E)
    (hx : |J.trace x| + radius J x = 1) : max (|J.trace x|) (radius J x) ≤ 1 := by
  exact cone_subset_cylinder J x (by rw [mem_cone_iff, hx])

lemma cylinder_boundary_subset_cone_boundary_of_rim (x : E) (hx : x ∈ Rim J) :
    |J.trace x| + radius J x = 1 := by
  rw [hx.1, hx.2]
  norm_num

/-- On the nonzero-radius part of the common boundary, the trace coordinate vanishes and the
radius is one: the boundary and the cylinder meet along their common rim. -/
lemma common_rim (x : E) (hr : radius J x ≠ 0)
    (hcone : |J.trace x| + radius J x = 1)
    (hcyl : max (|J.trace x|) (radius J x) = 1) : x ∈ Rim J := by
  have hrpos : 0 < radius J x := lt_of_le_of_ne (radius_nonneg J x) (Ne.symm hr)
  have hz : J.trace x = 0 := by
    by_contra hz
    have habs : 0 < |J.trace x| := abs_pos.mpr hz
    have hmax : max (|J.trace x|) (radius J x) = 1 := hcyl
    have hsum : |J.trace x| + radius J x = 1 := hcone
    rcases le_total (|J.trace x|) (radius J x) with hle | hle
    · rw [max_eq_right hle] at hmax
      linarith
    · rw [max_eq_left hle] at hmax
      linarith
  rw [hz, abs_zero, zero_add] at hcone
  exact ⟨hz, hcone⟩

lemma cone_radius_eq_one_of_rim (h : FormallyReal J) (x : E) (hx : x ∈ Rim J) :
    form J (horizontal J x) (horizontal J x) = 1 := by
  have hr := hx.2
  rw [radius] at hr
  have hs : Real.sqrt (form J (horizontal J x) (horizontal J x)) ^ 2 = 1 := by rw [hr]; norm_num
  rw [Real.sq_sqrt] at hs
  · exact hs
  · exact form_nonneg_of_trace_zero J h (trace_horizontal J x)

/-- Radial lateral setpoint on the boundary `|τ| + ρ = 1` at height `α`. -/
def lateralRadialSetpoint (α : ℝ) (u : E) : E := α • J.e + (1 - α) • u

/-- Axial lateral setpoint on the boundary `|τ| + ρ = 1` at radius `ρ`. -/
def lateralAxialSetpoint (ρ : ℝ) (u : E) : E := (1 - ρ) • J.e + ρ • u

lemma lateralRadialSetpoint_on_cone_boundary {α : ℝ} {u : E}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : J.trace u = 0) (hn : form J u u = 1) :
    |J.trace (lateralRadialSetpoint J α u)| + radius J (lateralRadialSetpoint J α u) = 1 := by
  have ht : J.trace (lateralRadialSetpoint J α u) = α := by
    simp [lateralRadialSetpoint, QuadraticLaw.trace_e, hu]
  have hh : horizontal J (lateralRadialSetpoint J α u) = (1 - α) • u := by
    simp only [lateralRadialSetpoint, horizontal_add, horizontal_smul, horizontal_e,
      horizontal_of_trace_zero J hu, smul_zero, zero_add]
  have hr : radius J (lateralRadialSetpoint J α u) = 1 - α := by
    rw [radius, hh, form_smul_left, form_smul_right, hn, mul_one, ← sq,
      Real.sqrt_sq (by linarith)]
  rw [ht, hr, abs_of_nonneg hα0]
  ring

lemma lateralAxialSetpoint_on_cone_boundary {ρ : ℝ} {u : E}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu : J.trace u = 0) (hn : form J u u = 1) :
    |J.trace (lateralAxialSetpoint J ρ u)| + radius J (lateralAxialSetpoint J ρ u) = 1 := by
  have ht : J.trace (lateralAxialSetpoint J ρ u) = 1 - ρ := by
    simp [lateralAxialSetpoint, QuadraticLaw.trace_e, hu]
  have hh : horizontal J (lateralAxialSetpoint J ρ u) = ρ • u := by
    simp only [lateralAxialSetpoint, horizontal_add, horizontal_smul, horizontal_e,
      horizontal_of_trace_zero J hu, smul_zero, zero_add]
  have hr : radius J (lateralAxialSetpoint J ρ u) = ρ := by
    rw [radius, hh, form_smul_left, form_smul_right, hn, mul_one, ← sq,
      Real.sqrt_sq hρ0]
  rw [ht, hr, abs_of_nonneg (by linarith)]
  ring

lemma lateral_setpoint_arms_equal_and_orthogonal (α ρ : ℝ) {u : E}
    (hu : J.trace u = 0) (hn : form J u u = 1) :
    let x := α • J.e + ρ • u
    let armR := x - lateralRadialSetpoint J α u
    let armV := x - lateralAxialSetpoint J ρ u
    leftTraceForm J armR armR = 3 * (α + ρ - 1) ^ 2 ∧
      leftTraceForm J armV armV = 3 * (α + ρ - 1) ^ 2 ∧
      leftTraceForm J armR armV = 0 := by
  dsimp only
  have hR : (α • J.e + ρ • u) - lateralRadialSetpoint J α u = (α + ρ - 1) • u := by
    simp only [lateralRadialSetpoint]
    module
  have hV : (α • J.e + ρ • u) - lateralAxialSetpoint J ρ u = (α + ρ - 1) • J.e := by
    simp only [lateralAxialSetpoint]
    module
  rw [hR, hV]
  have htU : J.trace ((α + ρ - 1) • u) = 0 := by simp [hu]
  have hhU : horizontal J ((α + ρ - 1) • u) = (α + ρ - 1) • u :=
    horizontal_of_trace_zero J htU
  have htE : J.trace ((α + ρ - 1) • J.e) = α + ρ - 1 := by
    simp [QuadraticLaw.trace_e]
  have hhE : horizontal J ((α + ρ - 1) • J.e) = 0 := by
    rw [horizontal_smul, horizontal_e, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [leftTraceForm, htU, hhU, form_smul_left, form_smul_right, hn]
    ring
  · simp only [leftTraceForm, htE, hhE, form_zero_left]
    ring
  · simp only [leftTraceForm, htU, htE, hhE, form_zero_right]
    ring

end

end Obelisk.Substrate
