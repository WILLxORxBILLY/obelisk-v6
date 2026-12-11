import Mathlib

/-!
# Balanced Clifford state and effect carrier

Mathlib (`ObeliskV6.Analysis.Substrate`).

Given a finite balanced Hermitian Clifford family `BalancedData d ι` on `Contrast d = Fin d → ℝ`
(`(γ x)ᴴ = γ x`, `γ x * γ x = ⟨x, x⟩ • 1`, `trace (γ x) = 0`), defines the state encoding
`Phi (t, x) = D⁻¹ • (t • 1 + γ x)` (`D = Fintype.card ι`) and the real-trace reduction
`q A = (Re Tr A, (Re Tr (A * γ (axis i)))ᵢ)` on all complex carrier matrices `Mat ι`.

Proves `q (Phi z) = z` (`q_Phi`), `Phi_injective`, and preservation of affine observations
`carrierObserve e A = boundaryObserve e (q A)` (`observe_q`, `observe_Phi`). All normalization
uses ordinary unnormalized matrix trace; positivity is established in `CliffordCarrierPositive`.
-/

namespace Obelisk.Substrate.CliffordCarrier

open Matrix
open scoped BigOperators

noncomputable section

abbrev Contrast (d : Nat) := Fin d → ℝ
abbrev Boundary (d : Nat) := ℝ × Contrast d
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def dot {d : Nat} (x y : Contrast d) : ℝ := ∑ i, x i * y i

def axis {d : Nat} (i : Fin d) : Contrast d := Pi.single i 1

theorem dot_comm {d : Nat} (x y : Contrast d) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem dot_zero_left {d : Nat} (x : Contrast d) : dot 0 x = 0 := by
  simp [dot]

@[simp] theorem dot_zero_right {d : Nat} (x : Contrast d) : dot x 0 = 0 := by
  simp [dot]

theorem dot_add_left {d : Nat} (x y z : Contrast d) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {d : Nat} (x y z : Contrast d) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left {d : Nat} (s : ℝ) (x y : Contrast d) :
    dot (s • x) y = s * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_smul_right {d : Nat} (s : ℝ) (x y : Contrast d) :
    dot x (s • y) = s * dot x y := by
  rw [dot_comm x, dot_smul_left, dot_comm y]

@[simp] theorem dot_axis_right {d : Nat} (x : Contrast d) (i : Fin d) :
    dot x (axis i) = x i := by
  classical
  simp [dot, axis, Pi.single_apply, mul_ite]

@[simp] theorem dot_axis_left {d : Nat} (x : Contrast d) (i : Fin d) :
    dot (axis i) x = x i := by
  rw [dot_comm, dot_axis_right]

theorem sum_axes {d : Nat} (x : Contrast d) : (∑ i, x i • axis i) = x := by
  classical
  ext i
  simp [axis, Finset.sum_apply, Pi.single_apply, mul_ite]

theorem dot_self_nonneg {d : Nat} (x : Contrast d) : 0 ≤ dot x x := by
  unfold dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_self_eq_zero {d : Nat} {x : Contrast d} (h : dot x x = 0) : x = 0 := by
  unfold dot at h
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
  simpa using (mul_self_eq_zero.mp hi)

theorem dot_neg_neg {d : Nat} (x y : Contrast d) : dot (-x) (-y) = dot x y := by
  simp [dot]

variable {d : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite Clifford family whose existence is a separate constructor obligation. -/
structure BalancedData (d : Nat) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  gamma : Contrast d →ₗ[ℝ] Mat ι
  hermitian : ∀ x, (gamma x)ᴴ = gamma x
  square : ∀ x, gamma x * gamma x = dot x x • (1 : Mat ι)
  trace_zero : ∀ x, (gamma x).trace = 0

def tr (A : Mat ι) : ℝ := A.trace.re

@[simp] theorem tr_add (A B : Mat ι) : tr (A + B) = tr A + tr B := by
  simp [tr, Matrix.trace_add]

@[simp] theorem tr_sub (A B : Mat ι) : tr (A - B) = tr A - tr B := by
  simp [tr, Matrix.trace_sub]

@[simp] theorem tr_smul (a : ℝ) (A : Mat ι) : tr (a • A) = a * tr A := by
  simp [tr, Matrix.trace_smul, Complex.smul_re]

@[simp] theorem tr_one : tr (1 : Mat ι) = (Fintype.card ι : ℝ) := by
  simp [tr]

theorem tr_mul_comm (A B : Mat ι) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [Matrix.trace_mul_comm]

theorem tr_mul_cycle (A B C : Mat ι) : tr (A * B * C) = tr (C * A * B) := by
  unfold tr
  rw [Matrix.trace_mul_cycle]

namespace BalancedData

variable (D : BalancedData d ι)

@[simp] theorem tr_gamma (x : Contrast d) : tr (D.gamma x) = 0 := by
  simp [tr, D.trace_zero]

/-- Polarization, without any extra metric or representation assumption. -/
theorem anticomm (x y : Contrast d) :
    D.gamma x * D.gamma y + D.gamma y * D.gamma x =
      (2 * dot x y) • (1 : Mat ι) := by
  have h := D.square (x + y)
  rw [map_add, add_mul, mul_add, mul_add, D.square x, D.square y] at h
  have hd : dot (x + y) (x + y) = dot x x + 2 * dot x y + dot y y := by
    rw [dot_add_left, dot_add_right, dot_add_right, dot_comm y x]
    ring
  calc
    D.gamma x * D.gamma y + D.gamma y * D.gamma x =
        ((dot x x • (1 : Mat ι) + D.gamma x * D.gamma y) +
          (D.gamma y * D.gamma x + dot y y • (1 : Mat ι))) -
          dot x x • (1 : Mat ι) - dot y y • (1 : Mat ι) := by abel
    _ = (2 * dot x y) • (1 : Mat ι) := by rw [h, hd]; module

theorem trace_pair (x y : Contrast d) :
    tr (D.gamma x * D.gamma y) = (Fintype.card ι : ℝ) * dot x y := by
  have h := congrArg tr (D.anticomm x y)
  rw [tr_add, tr_mul_comm (D.gamma y) (D.gamma x), tr_smul, tr_one] at h
  nlinarith

def Phi (z : Boundary d) : Mat ι :=
  ((Fintype.card ι : ℝ)⁻¹) • (z.1 • (1 : Mat ι) + D.gamma z.2)

def moment (A : Mat ι) (v : Contrast d) : ℝ := tr (A * D.gamma v)

def q (A : Mat ι) : Boundary d := (tr A, fun i => D.moment A (axis i))

def momentLinear (A : Mat ι) : Contrast d →ₗ[ℝ] ℝ where
  toFun := D.moment A
  map_add' x y := by
    unfold moment
    rw [map_add, mul_add, tr_add]
  map_smul' c x := by
    unfold moment
    rw [map_smul, mul_smul_comm, tr_smul]
    rfl

theorem moment_eq_dot (A : Mat ι) (v : Contrast d) :
    D.moment A v = dot (D.q A).2 v := by
  classical
  calc
    D.moment A v = D.momentLinear A (∑ i, v i • axis i) := by
      rw [sum_axes]
      rfl
    _ = dot (D.q A).2 v := by
      simp [momentLinear, dot, q, mul_comm]

variable [Nonempty ι]

theorem card_pos : 0 < (Fintype.card ι : ℝ) := by
  exact_mod_cast Fintype.card_pos

@[simp] theorem tr_Phi (z : Boundary d) : tr (D.Phi z) = z.1 := by
  rw [Phi, tr_smul, tr_add, tr_smul, tr_one, D.tr_gamma, add_zero]
  field_simp [ne_of_gt (card_pos (ι := ι))]

theorem moment_Phi (z : Boundary d) (v : Contrast d) :
    D.moment (D.Phi z) v = dot z.2 v := by
  unfold moment Phi
  rw [smul_mul_assoc, add_mul, smul_mul_assoc, one_mul,
    tr_smul, tr_add, tr_smul, D.tr_gamma, D.trace_pair]
  field_simp [ne_of_gt (card_pos (ι := ι))]
  <;> ring

@[simp] theorem q_Phi (z : Boundary d) : D.q (D.Phi z) = z := by
  apply Prod.ext
  · exact D.tr_Phi z
  · funext i
    change D.moment (D.Phi z) (axis i) = z.2 i
    rw [D.moment_Phi, dot_axis_right]

theorem Phi_injective : Function.Injective D.Phi := by
  intro x y h
  have hh := congrArg D.q h
  simpa only [D.q_Phi] using hh

/-- Effects are homogeneous affine functions; positivity is dealt with separately. -/
def boundaryObserve (e z : Boundary d) : ℝ := e.1 * z.1 + dot z.2 e.2

def effectMatrix (e : Boundary d) : Mat ι := e.1 • (1 : Mat ι) + D.gamma e.2

def carrierObserve (e : Boundary d) (A : Mat ι) : ℝ := tr (A * D.effectMatrix e)

theorem observe_q (e : Boundary d) (A : Mat ι) :
    D.carrierObserve e A = boundaryObserve e (D.q A) := by
  unfold carrierObserve effectMatrix boundaryObserve
  rw [mul_add, mul_smul_comm, mul_one, tr_add, tr_smul]
  change e.1 * tr A + D.moment A e.2 = _
  rw [D.moment_eq_dot]
  rfl

theorem observe_Phi (e z : Boundary d) :
    D.carrierObserve e (D.Phi z) = boundaryObserve e z := by
  rw [D.observe_q, D.q_Phi]

end BalancedData
end
end Obelisk.Substrate.CliffordCarrier
