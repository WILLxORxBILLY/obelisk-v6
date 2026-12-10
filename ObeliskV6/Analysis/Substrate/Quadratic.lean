import Mathlib

/-!
# Quadratic field laws

Declared structure (independent of `Obelisk/Primitives.lean`): an `ℝ`-module `E` equipped with
`QuadraticLaw E`—a unital commutative bilinear product `mul`, unit `e`, normalized linear trace
`trace` (`trace e = 1`), and scalar residual `norm` satisfying `x² = 2τ(x)x - q(x)e`.

No cone, metric, angle, dimension, or coordinate is postulated. On `ker trace`,
polarization of the square law yields a symmetric bilinear coefficient form (`Form.lean`), which
`FormallyReal` makes positive definite (`FormalReality.lean`), inducing an inner product
(`Metric.lean`), primitive idempotents with cosine-squared `1/2` to the unit (`Spectral.lean`), orthogonal equal-length
setpoint arms (`Setpoints.lean`, `Polarity.lean`), convex polarity between the closed-region and cylinder
balls (`Dual.lean`), and in the concrete 3D spin factor `Spin3` (`SpinFactor.lean`) the flat
first fundamental forms (`Circular.lean`) and `1 : 2 : 3` pushforward volumes (`Volumes.lean`).

Scope note: both the extraction of a canonical `QuadraticLaw` and normalized endomorphism trace
`τ(x) = Tr L(x) / dim E` from the pure subspace condition `x² ∈ ℝe + ℝx` (`e ≠ 0`), and the
special-automorphism theorem forcing `dim (ker τ) = 2` (hence `dim E = 3`) when `Aut₁(E)` is
abelian and nontrivial, are formalized in `AutDimension.lean`.
-/

namespace Obelisk.Substrate

noncomputable section

/-- A unital commutative real field law whose every square lies in the plane of the unit and
of the element. No associativity, positivity, inner product, dimension, or geometry is assumed. -/
structure QuadraticLaw (E : Type*) [AddCommGroup E] [Module ℝ E] where
  mul : E → E → E
  e : E
  mul_e : ∀ x, mul e x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul (x + y) z = mul x z + mul y z
  mul_smul : ∀ (c : ℝ) x y, mul (c • x) y = c • mul x y
  trace : E →ₗ[ℝ] ℝ
  trace_e : trace e = 1
  norm : E → ℝ
  square : ∀ x, mul x x = 2 • (trace x • x) - norm x • e

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

lemma mul_add_right (x y z : E) : J.mul x (y + z) = J.mul x y + J.mul x z := by
  rw [J.mul_comm, J.mul_add, J.mul_comm y, J.mul_comm z]

lemma mul_smul_right (c : ℝ) (x y : E) : J.mul x (c • y) = c • J.mul x y := by
  rw [J.mul_comm, J.mul_smul, J.mul_comm]

lemma mul_zero_left (x : E) : J.mul 0 x = 0 := by
  have h := J.mul_add 0 0 x
  rw [zero_add] at h
  have hz : J.mul 0 x + J.mul 0 x = J.mul 0 x + 0 := by rw [← h]; simp
  exact add_left_cancel hz

lemma mul_zero_right (x : E) : J.mul x 0 = 0 := by
  rw [J.mul_comm, mul_zero_left]

lemma mul_neg_right (x y : E) : J.mul x (-y) = -J.mul x y := by
  calc
    J.mul x (-y) = J.mul x ((-1 : ℝ) • y) := by rw [neg_one_smul]
    _ = (-1 : ℝ) • J.mul x y := mul_smul_right J (-1) x y
    _ = -J.mul x y := neg_one_smul _ _

lemma mul_neg_left (x y : E) : J.mul (-x) y = -J.mul x y := by
  rw [J.mul_comm, mul_neg_right, J.mul_comm]

lemma mul_sub_right (x y z : E) : J.mul x (y - z) = J.mul x y - J.mul x z := by
  rw [sub_eq_add_neg, mul_add_right, mul_neg_right, sub_eq_add_neg]

lemma mul_sub_left (x y z : E) : J.mul (x - y) z = J.mul x z - J.mul y z := by
  rw [J.mul_comm, mul_sub_right, J.mul_comm, J.mul_comm y]

lemma unit_ne_zero : J.e ≠ 0 := by
  intro he
  have ht := J.trace_e
  rw [he, map_zero] at ht
  exact zero_ne_one ht

/-- The norm coefficient is homogeneous of degree two. -/
lemma norm_smul (c : ℝ) (x : E) : J.norm (c • x) = c ^ 2 * J.norm x := by
  have hs := J.square (c • x)
  have hx := J.square x
  rw [J.mul_smul, mul_smul_right, hx] at hs
  simp only [LinearMap.map_smul, smul_smul] at hs
  have he : (J.norm (c • x) - c ^ 2 * J.norm x) • J.e = 0 := by
    have hz := hs
    rw [← sub_eq_zero] at hz
    have hcalc : (J.norm (c • x) - c ^ 2 * J.norm x) • J.e =
        (c * c) • (2 • J.trace x • x - J.norm x • J.e) -
          (2 • (c • J.trace x * c) • x - J.norm (c • x) • J.e) := by
      simp only [smul_sub, smul_smul]
      module
    rw [hcalc]
    exact hz
  have hzero : J.norm (c • x) - c ^ 2 * J.norm x = 0 := by
    rcases smul_eq_zero.mp he with hc | he0
    · exact hc
    · exact (unit_ne_zero J he0).elim
  exact sub_eq_zero.mp hzero

lemma norm_unit : J.norm J.e = 1 := by
  have hs := J.square J.e
  rw [J.mul_e, J.trace_e] at hs
  have heq : J.norm J.e • J.e = J.e := by
    have hs0 := hs
    simp only [one_smul] at hs0
    have heq0 : J.norm J.e • J.e = 2 • (1 : ℝ) • J.e - J.e := by
      linear_combination (norm := module) hs0
    calc
      J.norm J.e • J.e = 2 • (1 : ℝ) • J.e - J.e := heq0
      _ = J.e := by simp [two_smul]
  have hz : (J.norm J.e - 1) • J.e = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr heq
  have hz' : J.norm J.e - 1 = 0 := by
    rcases smul_eq_zero.mp hz with h | h
    · exact h
    · exact (unit_ne_zero J h).elim
  exact sub_eq_zero.mp hz'

/-- On a trace-zero vector, the square is a scalar multiple of the unit. -/
lemma square_of_trace_zero (u : E) (hu : J.trace u = 0) :
    J.mul u u = -J.norm u • J.e := by
  rw [J.square, hu]
  simp

/-- Polarization: two trace-zero vectors multiply to a scalar multiple of the unit. -/
lemma mul_of_trace_zero (u v : E) (hu : J.trace u = 0) (hv : J.trace v = 0) :
    J.mul u v = ((J.norm u + J.norm v - J.norm (u + v)) / 2) • J.e := by
  have hs := J.square (u + v)
  have hu' := square_of_trace_zero J u hu
  have hv' := square_of_trace_zero J v hv
  have ht : J.trace (u + v) = 0 := by rw [map_add, hu, hv, add_zero]
  rw [ht] at hs
  simp only [smul_zero, zero_smul, zero_sub] at hs
  rw [J.mul_add, mul_add_right, mul_add_right, hu', hv'] at hs
  have hcomm := J.mul_comm u v
  rw [hcomm]
  have hs0 := hs
  rw [hcomm] at hs0
  have heq : (J.norm u + J.norm v - J.norm (u + v)) • J.e =
      2 • J.mul v u := by
    linear_combination (norm := module) -hs0
  have heq' : ((J.norm u + J.norm v - J.norm (u + v)) / 2) • J.e = J.mul v u := by
    apply smul_right_injective E (show (2 : ℝ) ≠ 0 by norm_num)
    dsimp
    rw [smul_smul]
    have hc : (2 : ℝ) * ((J.norm u + J.norm v - J.norm (u + v)) / 2) =
        J.norm u + J.norm v - J.norm (u + v) := by ring
    rw [hc]
    simpa [two_smul] using heq
  exact heq'.symm

/-- The induced coefficient form on the trace kernel. It is a quadratic coefficient, not a
metric chosen independently of the product. -/
def beta (u v : E) : ℝ := (J.norm u + J.norm v - J.norm (u + v)) / 2

lemma beta_self (u : E) : beta J u u = -J.norm u := by
  simp only [beta]
  have htwo : J.norm (2 • u) = 4 * J.norm u := by
    have h := norm_smul J (2 : ℝ) u
    have heq : (2 : ℕ) • u = (2 : ℝ) • u := by simp [two_smul]
    rw [heq]
    norm_num at h ⊢
    exact h
  rw [show u + u = 2 • u by module, htwo]
  ring

lemma mul_eq_beta_of_trace_zero (u v : E) (hu : J.trace u = 0) (hv : J.trace v = 0) :
    J.mul u v = beta J u v • J.e := by
  exact mul_of_trace_zero J u v hu hv

end

end Obelisk.Substrate
