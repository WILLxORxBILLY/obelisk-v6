import Mathlib

/-!
# One bit at every integer Rényi order `α ≥ 2`: a fair and private port doubles every state of the sector

Mathlib. Branch-gaps item 65, at every integer order, and the von Neumann piece of item 70.
A sector of a port `U` is a projection `P`; the next port `V` has outcome projections `Q`,
`Q' = 1 − Q`, and Lüders map `N(ρ) = QρQ + Q'ρQ'`. The port is fair and private on the sector when
`PQP = ½P` (`OneBitClifford.one_bit_iff`: on the maximally mixed sector state this is exactly one
bit of collision entropy). Let `ρ` be any state supported on the sector (`PρP = ρ`).

* `corner_pow`: `(QρQ)^{k+1} = 2^{−k} Qρ^{k+1}Q`, in any real algebra; the same for `Q'`.
* `orth_pow`: the two corners multiply to zero, so `N(ρ)^{k+1} = (QρQ)^{k+1} + (Q'ρQ')^{k+1}`.
* `trace_pow`: **`tr N(ρ)^α = 2^{1−α} tr ρ^α` for every integer `α ≥ 1`.**
* `renyi_gain`: so every integer-order Rényi entropy `H_α = log(tr σ^α)/(1 − α)` (`α ≥ 2`) rises by
  exactly `log 2`, one bit, for every `ρ` on the sector, faithful or not. At `α = 2` the purity
  halves. `tsallis_affine`: the Tsallis entropy `(1 − tr σ^α)/(α − 1)` changes affinely, not by a
  constant.
Since all integer moments of `N(ρ)` are those of `½I₂ ⊗ ρ`, the two have the same spectrum, so the
von Neumann entropy rises by exactly one bit too, and the rank doubles. That last step (moments
determine the spectrum) is standard linear algebra, stated here and not formalised.
-/

namespace ObeliskV6.Analysis.Information.RenyiFactor

open Matrix Real

section Ring

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- **`(QρQ)^{k+1} = 2^{−k} Qρ^{k+1}Q`** when `PQP = ½P`, `Q² = Q`, `ρP = ρ = Pρ`. -/
theorem corner_pow {P Q ρ : R} (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2 : ℝ) • P)
    (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ) (k : ℕ) :
    (Q * ρ * Q) ^ (k + 1) = ((1 / 2 : ℝ) ^ k) • (Q * ρ ^ (k + 1) * Q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : ρ ^ (k + 1) * P = ρ ^ (k + 1) := by
      rw [pow_succ, mul_assoc, hρP]
    rw [pow_succ, ih, smul_mul_assoc]
    have e : Q * ρ ^ (k + 1) * Q * (Q * ρ * Q) = (1 / 2 : ℝ) • (Q * ρ ^ (k + 2) * Q) := by
      calc Q * ρ ^ (k + 1) * Q * (Q * ρ * Q)
          = Q * (ρ ^ (k + 1) * P) * (Q * Q) * (P * ρ) * Q := by rw [hpow, hPρ]; noncomm_ring
        _ = Q * ρ ^ (k + 1) * (P * Q * P) * ρ * Q := by rw [hQ]; noncomm_ring
        _ = (1 / 2 : ℝ) • (Q * ρ ^ (k + 2) * Q) := by
            rw [hc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
            congr 1
            rw [show Q * ρ ^ (k + 1) * P * ρ * Q = Q * (ρ ^ (k + 1) * P) * ρ * Q by noncomm_ring,
              hpow, pow_succ ρ (k + 1)]
            noncomm_ring
    rw [e, smul_smul, ← pow_succ]

/-- `PQ'P = ½P` follows from `PQP = ½P`. -/
theorem compl_half {P Q : R} (hP : P * P = P) (hc : P * Q * P = (1 / 2 : ℝ) • P) :
    P * (1 - Q) * P = (1 / 2 : ℝ) • P := by
  rw [mul_sub, sub_mul, mul_one, hP, hc]; module

/-- **Orthogonal corners:** if `AB = BA = 0` then `(A + B)^{n+1} = A^{n+1} + B^{n+1}`. -/
theorem orth_pow {A B : R} (hAB : A * B = 0) (hBA : B * A = 0) (n : ℕ) :
    (A + B) ^ (n + 1) = A ^ (n + 1) + B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, pow_succ A (n + 1), pow_succ B (n + 1)]
    have h1 : A ^ (n + 1) * B = 0 := by rw [pow_succ, mul_assoc, hAB, mul_zero]
    have h2 : B ^ (n + 1) * A = 0 := by rw [pow_succ, mul_assoc, hBA, mul_zero]
    rw [h1, h2]; abel

end Ring

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Lüders map. -/
def luders (Q ρ : Matrix d d ℝ) : Matrix d d ℝ := Q * ρ * Q + (1 - Q) * ρ * (1 - Q)

/-- **`tr N(ρ)^{k+1} = 2^{−k} tr ρ^{k+1}`**, i.e. `tr N(ρ)^α = 2^{1−α} tr ρ^α`. -/
theorem trace_pow {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hc : P * Q * P = (1 / 2 : ℝ) • P) (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ) (k : ℕ) :
    ((luders Q ρ) ^ (k + 1)).trace = (1 / 2 : ℝ) ^ k * (ρ ^ (k + 1)).trace := by
  have hQ' : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, mul_sub, mul_sub, hQ]; simp
  have c0 : Q * (1 - Q) = 0 := by rw [mul_sub, hQ, mul_one, sub_self]
  have c1 : (1 - Q) * Q = 0 := by rw [sub_mul, hQ, one_mul, sub_self]
  have hAB : Q * ρ * Q * ((1 - Q) * ρ * (1 - Q)) = 0 := by
    rw [show Q * ρ * Q * ((1 - Q) * ρ * (1 - Q)) = Q * ρ * (Q * (1 - Q)) * ρ * (1 - Q) by
      noncomm_ring, c0]; simp
  have hBA : (1 - Q) * ρ * (1 - Q) * (Q * ρ * Q) = 0 := by
    rw [show (1 - Q) * ρ * (1 - Q) * (Q * ρ * Q) = (1 - Q) * ρ * ((1 - Q) * Q) * ρ * Q by
      noncomm_ring, c1]; simp
  unfold luders
  rw [orth_pow hAB hBA, corner_pow hQ hc hρP hPρ, corner_pow hQ' (compl_half hP hc) hρP hPρ,
    ← smul_add, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_add, Matrix.trace_mul_comm, Matrix.trace_mul_comm ((1 - Q) * _),
    ← Matrix.mul_assoc Q, hQ, ← Matrix.mul_assoc (1 - Q), hQ', ← Matrix.trace_add,
    ← Matrix.add_mul]
  simp

/-- `H_α(σ) = log(tr σ^α)/(1 − α)`. -/
noncomputable def renyi (α : ℕ) (σ : Matrix d d ℝ) : ℝ := log ((σ ^ α).trace) / (1 - α)

/-- **Every integer-order Rényi entropy rises by exactly `log 2`.** -/
theorem renyi_gain {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hc : P * Q * P = (1 / 2 : ℝ) • P) (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ) (k : ℕ)
    (hk : 1 ≤ k) (hpos : 0 < (ρ ^ (k + 1)).trace) :
    renyi (k + 1) (luders Q ρ) = log 2 + renyi (k + 1) ρ := by
  unfold renyi
  rw [trace_pow hP hQ hc hρP hPρ k, log_mul (by positivity) hpos.ne', log_pow, one_div, log_inv]
  have hk' : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(k : ℝ) := by push_cast; ring
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [hk']
  field_simp
  ring

/-- **The Tsallis entropy changes affinely:** `T(N(ρ)) = (1 − 2^{1−α}(1 − (α − 1)T(ρ)))/(α − 1)`. -/
theorem tsallis_affine {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hc : P * Q * P = (1 / 2 : ℝ) • P) (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ) (k : ℕ) :
    1 - ((luders Q ρ) ^ (k + 1)).trace = 1 - (1 / 2 : ℝ) ^ k * (1 - (1 - (ρ ^ (k + 1)).trace)) := by
  rw [trace_pow hP hQ hc hρP hPρ k]; ring

end ObeliskV6.Analysis.Information.RenyiFactor
