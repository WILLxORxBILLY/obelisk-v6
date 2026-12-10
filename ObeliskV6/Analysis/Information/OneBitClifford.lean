import Mathlib

/-!
# One bit of collision entropy forces the compression `½P`, and with both outcomes the
# anticommutation `UV + VU = 0`

Mathlib. Real symmetric matrices (the derivation's ports `X`, `Z` are real; the complex case is
the same with `ᴴ` for `ᵀ`). A port `V = 2Q − 1` has outcome projections `Q`, `Q' = 1 − Q`, and
its Lüders map is `N(ρ) = QρQ + Q'ρQ'`. A sector of another port `U` is a projection `P`; its
maximally mixed state is `ρ = P / r`, `r = tr P`.

**One bit forces the compression.**
* `collision_after`: `tr N(P)² = tr X² + tr (P − X)²` with `X = PQP`.
* `collision_split`: `tr X² + tr (P − X)² = ½ tr P + 2 tr (X − P/2)²`.
* `one_bit_iff`: hence `tr N(P)² ≥ ½ tr P`, with **equality exactly when `PQP = ½P`**. For
  `ρ = P/r` the equality is `tr N(ρ)² = ½ tr ρ²`: the collision entropy rises by exactly one bit.
  So one bit of Rényi-2 gain on the sector's maximally mixed state says the next port is fair and
  private on that sector.
* `compress_zero_iff`: `PQP = ½P` is `PVP = 0`.

**Both outcomes give the Clifford relation.**
* `anticomm_of_sectors`: if `P₊ V P₊ = 0` and `P₋ V P₋ = 0` for the two outcome projections of
  `U` (`P₊ + P₋ = 1`, `U = P₊ − P₋`), then `UV + VU = 0`.
So one bit on each sector of `U` forces `UV + VU = 0` (`one_bit_forces_anticomm`), and conversely
anticommuting ports compress each sector of `U` to zero (`compress_zero_of_anticomm`), hence give
one bit. With
`Forms.ResponseSufficiency.quadratic_law`, ports that pairwise satisfy this have
`(Σ xᵢUᵢ)² = |x|² I`: the round cone `t ≥ |x|`.

Not yet here: the von Neumann form with a general faithful state (`ΔS = H(B) − I(R; B)`), and the
version that needs only the `+` sectors plus one seed pair, with its dimension count.
-/

namespace ObeliskV6.Analysis.Information.OneBitClifford

open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Lüders map of a port with outcome projections `Q`, `1 − Q`. -/
def luders (Q ρ : Matrix d d ℝ) : Matrix d d ℝ := Q * ρ * Q + (1 - Q) * ρ * (1 - Q)

theorem trace_sq_sym {A : Matrix d d ℝ} (hA : Aᵀ = A) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : A j i = A i j := by rw [← Matrix.transpose_apply A i j, hA]
  rw [this, sq]

/-- `tr A² ≥ 0` for symmetric `A`. -/
theorem trace_sq_nonneg {A : Matrix d d ℝ} (hA : Aᵀ = A) : 0 ≤ (A * A).trace := by
  rw [trace_sq_sym hA]; positivity

/-- `tr A² = 0` exactly at `A = 0`, for symmetric `A`. -/
theorem trace_sq_eq_zero {A : Matrix d d ℝ} (hA : Aᵀ = A) : (A * A).trace = 0 ↔ A = 0 := by
  rw [trace_sq_sym hA]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).mp h i (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).mp hi j
      (Finset.mem_univ _)
    simpa using this
  · rintro rfl; simp

variable {P Q : Matrix d d ℝ}

/-- **`tr N(P)² = tr X² + tr (P − X)²`** with `X = PQP`. -/
theorem collision_after (hP : P * P = P) (hQ : Q * Q = Q) :
    (luders Q P * luders Q P).trace =
      ((P * Q * P) * (P * Q * P)).trace + ((P - P * Q * P) * (P - P * Q * P)).trace := by
  have hQ' : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, mul_sub, mul_sub, hQ]; simp
  have c0 : Q * (1 - Q) = 0 := by rw [mul_sub, hQ, mul_one, sub_self]
  have c1 : (1 - Q) * Q = 0 := by rw [sub_mul, hQ, one_mul, sub_self]
  have e : P - P * Q * P = P * (1 - Q) * P := by
    rw [mul_sub, sub_mul, mul_one, hP]
  rw [e]
  unfold luders
  have sq_trace : ∀ R : Matrix d d ℝ, R * R = R →
      (R * P * R * (R * P * R)).trace = (P * R * P * R).trace ∧
      (P * R * P * (P * R * P)).trace = (P * R * P * R).trace := by
    intro R hR
    have hR3 : ∀ X : Matrix d d ℝ, R * (R * X) = R * X := fun X => by rw [← Matrix.mul_assoc, hR]
    have hP3 : ∀ X : Matrix d d ℝ, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hP]
    constructor
    · have e1 : R * P * R * (R * P * R) = R * (P * R * P * R) := by
        simp only [Matrix.mul_assoc, hR3]
      have e2 : P * R * P * R * R = P * R * P * R := by simp only [Matrix.mul_assoc, hR]
      rw [e1, Matrix.trace_mul_comm, e2]
    · have e1 : P * R * P * (P * R * P) = P * R * P * R * P := by
        simp only [Matrix.mul_assoc, hP3]
      have e2 : P * (P * R * P * R) = P * R * P * R := by simp only [Matrix.mul_assoc, hP3]
      rw [e1, Matrix.trace_mul_comm, e2]
  have t1 : (Q * P * Q * (Q * P * Q)).trace = (P * Q * P * (P * Q * P)).trace := by
    rw [(sq_trace Q hQ).1, (sq_trace Q hQ).2]
  have t2 : ((1 - Q) * P * (1 - Q) * ((1 - Q) * P * (1 - Q))).trace =
      (P * (1 - Q) * P * (P * (1 - Q) * P)).trace := by
    rw [(sq_trace _ hQ').1, (sq_trace _ hQ').2]
  have x1 : (Q * P * Q * ((1 - Q) * P * (1 - Q))).trace = 0 := by
    rw [show Q * P * Q * ((1 - Q) * P * (1 - Q)) = Q * P * (Q * (1 - Q)) * P * (1 - Q) by
      simp only [Matrix.mul_assoc], c0]; simp
  have x2 : ((1 - Q) * P * (1 - Q) * (Q * P * Q)).trace = 0 := by
    rw [show (1 - Q) * P * (1 - Q) * (Q * P * Q) = (1 - Q) * P * ((1 - Q) * Q) * P * Q by
      simp only [Matrix.mul_assoc], c1]; simp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, x1, x2, t1, t2]
  ring

/-- **`tr X² + tr (P − X)² = ½ tr P + 2 tr (X − P/2)²`** for `X` absorbed by `P` on both sides. -/
theorem collision_split {X : Matrix d d ℝ} (hP : P * P = P) (hPX : P * X = X) (hXP : X * P = X) :
    (X * X).trace + ((P - X) * (P - X)).trace =
      (1 / 2 : ℝ) * P.trace + 2 * ((X - (1 / 2 : ℝ) • P) * (X - (1 / 2 : ℝ) • P)).trace := by
  have e1 : (P - X) * (P - X) = P - X - X + X * X := by
    rw [sub_mul, mul_sub, mul_sub, hP, hPX, hXP]; abel
  have e2 : (X - (1 / 2 : ℝ) • P) * (X - (1 / 2 : ℝ) • P) =
      X * X - X + (1 / 4 : ℝ) • P := by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      hPX, hXP, hP, smul_smul]
    module
  rw [e1, e2]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **One bit of collision entropy exactly when `PQP = ½P`**, for symmetric projections `P`, `Q`:
`tr N(P)² = ½ tr P ↔ PQP = ½P`, and always `tr N(P)² ≥ ½ tr P`. -/
theorem one_bit_iff (hP : P * P = P) (hQ : Q * Q = Q) (hPs : Pᵀ = P) (hQs : Qᵀ = Q) :
    (1 / 2 : ℝ) * P.trace ≤ (luders Q P * luders Q P).trace ∧
      ((luders Q P * luders Q P).trace = (1 / 2 : ℝ) * P.trace ↔ P * Q * P = (1 / 2 : ℝ) • P) := by
  set X := P * Q * P with hX
  have hPX : P * X = X := by rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  have hXP : X * P = X := by rw [hX, Matrix.mul_assoc, hP]
  have hXs : (X - (1 / 2 : ℝ) • P)ᵀ = X - (1 / 2 : ℝ) • P := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hPs, hX, Matrix.transpose_mul,
      Matrix.transpose_mul, hPs, hQs, Matrix.mul_assoc]
  have key := (collision_after hP hQ).trans (collision_split hP hPX hXP)
  have nn := trace_sq_nonneg hXs
  refine ⟨by rw [key]; linarith, ?_⟩
  rw [key]
  constructor
  · intro h
    have : ((X - (1 / 2 : ℝ) • P) * (X - (1 / 2 : ℝ) • P)).trace = 0 := by linarith
    exact sub_eq_zero.mp ((trace_sq_eq_zero hXs).mp this)
  · intro h
    have h' : P * Q * P - (1 / 2 : ℝ) • P = 0 := sub_eq_zero.mpr h
    simp only [h', Matrix.zero_mul, Matrix.trace_zero]; ring

/-- **`PQP = ½P` is `PVP = 0`** for `V = 2Q − 1`. -/
theorem compress_zero_iff (hP : P * P = P) :
    P * Q * P = (1 / 2 : ℝ) • P ↔ P * ((2 : ℝ) • Q - 1) * P = 0 := by
  have e : P * ((2 : ℝ) • Q - 1) * P = (2 : ℝ) • (P * Q * P) - P := by
    rw [mul_sub, sub_mul, mul_one, hP, mul_smul_comm, smul_mul_assoc]
  rw [e, sub_eq_zero]
  constructor
  · intro h; rw [h, smul_smul]; norm_num
  · intro h
    have : (1 / 2 : ℝ) • ((2 : ℝ) • (P * Q * P)) = (1 / 2 : ℝ) • P := by rw [h]
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

/-- **Both outcomes compressed to zero give `UV + VU = 0`**, in any ring. -/
theorem anticomm_of_sectors {R : Type*} [Ring R] {Pp Pm V : R} (hsum : Pp + Pm = 1)
    (hp : Pp * V * Pp = 0) (hm : Pm * V * Pm = 0) :
    (Pp - Pm) * V + V * (Pp - Pm) = 0 := by
  have hV : V = (Pp + Pm) * V * (Pp + Pm) := by rw [hsum, one_mul, mul_one]
  have : (Pp - Pm) * V + V * (Pp - Pm) =
      (Pp - Pm) * V * (Pp + Pm) + (Pp + Pm) * V * (Pp - Pm) := by
    rw [hsum, mul_one, one_mul]
  rw [this]
  have e : (Pp - Pm) * V * (Pp + Pm) + (Pp + Pm) * V * (Pp - Pm) =
      2 * (Pp * V * Pp) - 2 * (Pm * V * Pm) := by noncomm_ring
  rw [e, hp, hm]; simp

/-- **One bit on both sectors of `U` forces `UV + VU = 0`:** if the maximally mixed state of
each outcome of `U` gains exactly one bit of collision entropy under the Lüders map of `V`, the two
ports anticommute. -/
theorem one_bit_forces_anticomm {Pp Pm : Matrix d d ℝ} (hsum : Pp + Pm = 1)
    (hp : Pp * Pp = Pp) (hm : Pm * Pm = Pm) (hps : Ppᵀ = Pp) (hms : Pmᵀ = Pm)
    (hQ : Q * Q = Q) (hQs : Qᵀ = Q)
    (bp : (luders Q Pp * luders Q Pp).trace = (1 / 2 : ℝ) * Pp.trace)
    (bm : (luders Q Pm * luders Q Pm).trace = (1 / 2 : ℝ) * Pm.trace) :
    (Pp - Pm) * ((2 : ℝ) • Q - 1) + ((2 : ℝ) • Q - 1) * (Pp - Pm) = 0 := by
  apply anticomm_of_sectors hsum
  · exact (compress_zero_iff hp).mp ((one_bit_iff hp hQ hps hQs).2.mp bp)
  · exact (compress_zero_iff hm).mp ((one_bit_iff hm hQ hms hQs).2.mp bm)

/-- **Conversely, anticommuting ports give one bit on each sector:** `UV + VU = 0` with
`U = P₊ − P₋` gives `P₊ V P₊ = 0`, in any ring. -/
theorem compress_zero_of_anticomm {R : Type*} [Ring R] {Pp Pm V : R} (hsum : Pp + Pm = 1)
    (hp : Pp * Pp = Pp) (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0)
    (h : (Pp - Pm) * V + V * (Pp - Pm) = 0) (two : ∀ x : R, x + x = 0 → x = 0) :
    Pp * V * Pp = 0 := by
  have e : Pp * ((Pp - Pm) * V + V * (Pp - Pm)) * Pp = Pp * V * Pp + Pp * V * Pp := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, hp, hpm]
    rw [mul_assoc (Pp * V) Pm Pp, hmp, mul_zero, mul_assoc (Pp * V) Pp Pp, hp]
    simp only [zero_mul]
    abel
  apply two
  rw [← e, h]; simp

end ObeliskV6.Analysis.Information.OneBitClifford
