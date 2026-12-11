import Mathlib
import ObeliskV6.Analysis.Information.OneBitClifford

/-!
# Approximate one-bit equalities force exact balance

Mathlib. Branch-gaps item 76, in collision-entropy form on the maximally mixed sector states. A port
`U` has sectors `P₊ + P₋ = 1`; the next port `V = 2Q − 1` has Lüders map `N`. The collision
deficit of a sector is `δ(P) = tr N(P)² − ½ tr P ≥ 0` (`OneBitClifford.one_bit_iff`); it is zero
exactly at one bit.

* `deficit_eq`: **`δ(P) = 2 tr (PQP − ½P)² = ½ tr (PVP)²`**: the deficit is exactly half the
  squared Frobenius norm of the compression `PVP`. No commutation is assumed.
* `dev_sq_le`: `(tr(PQ) − ½ tr P)² ≤ tr P · ½ δ(P)` (Cauchy–Schwarz for the Frobenius pairing).
* `balance_dev`: `tr Q − ½ d = (tr(P₊Q) − ½ tr P₊) + (tr(P₋Q) − ½ tr P₋)`, `d = tr 1`.
* `exact_balance`: if `tr Q = s` and `d` are whole numbers and
  `√(tr P₊ · δ₊/2) + √(tr P₋ · δ₋/2) < ½`, then `2s = d`. So small deficits on both sectors of `U`
  force `V`'s outcomes to split the space exactly in half, and `d` to be even. At zero deficit this
  is the balance of `SeedClifford.all_balanced`.
Not here: the von Neumann form (`δ ≥ λ tr φ(|A|)`, through the pinching identity and joint
convexity) and the four-cycle score version.
-/

namespace ObeliskV6.Analysis.Information.ApproxBalance

open Matrix Real ObeliskV6.Analysis.Information.OneBitClifford

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **The deficit is half the squared compression:** `δ(P) = 2 tr (PQP − ½P)²`. -/
theorem deficit_eq {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) :
    (luders Q P * luders Q P).trace - (1 / 2 : ℝ) * P.trace =
      2 * ((P * Q * P - (1 / 2 : ℝ) • P) * (P * Q * P - (1 / 2 : ℝ) • P)).trace := by
  have hPX : P * (P * Q * P) = P * Q * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  have hXP : P * Q * P * P = P * Q * P := by rw [Matrix.mul_assoc, hP]
  rw [(collision_after hP hQ).trans (collision_split hP hPX hXP)]; ring

/-- `PVP = 2 (PQP − ½P)`, so `δ(P) = ½ tr (PVP)²`. -/
theorem compression_eq {P Q : Matrix d d ℝ} (hP : P * P = P) :
    P * ((2 : ℝ) • Q - 1) * P = (2 : ℝ) • (P * Q * P - (1 / 2 : ℝ) • P) := by
  rw [mul_sub, sub_mul, mul_one, hP, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
  norm_num

/-- Frobenius Cauchy–Schwarz: `tr(PY)² ≤ tr(P²) tr(Y²)` for symmetric `P`, `Y`. -/
theorem frob_cs {P Y : Matrix d d ℝ} (hPs : Pᵀ = P) (hYs : Yᵀ = Y) :
    (P * Y).trace ^ 2 ≤ (P * P).trace * (Y * Y).trace := by
  have e : ∀ A B : Matrix d d ℝ, Bᵀ = B →
      (A * B).trace = ∑ p : d × d, A p.1 p.2 * B p.1 p.2 := by
    intro A B hB
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.transpose_apply B i j, hB]
  rw [e P Y hYs, e P P hPs, e Y Y hYs]
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : d × d => P p.1 p.2)
    (fun p => Y p.1 p.2)

/-- **`(tr(PQ) − ½ tr P)² ≤ tr P · ½ δ(P)`.** -/
theorem dev_sq_le {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hPs : Pᵀ = P)
    (hQs : Qᵀ = Q) :
    ((P * Q).trace - (1 / 2 : ℝ) * P.trace) ^ 2 ≤
      P.trace * ((1 / 2 : ℝ) * ((luders Q P * luders Q P).trace - (1 / 2 : ℝ) * P.trace)) := by
  set Y := P * Q * P - (1 / 2 : ℝ) • P with hY
  have hYs : Yᵀ = Y := by
    rw [hY, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      hPs, hQs, Matrix.mul_assoc]
  have hPY : (P * Y).trace = (P * Q).trace - (1 / 2 : ℝ) * P.trace := by
    rw [hY, Matrix.mul_sub, Matrix.mul_smul, hP, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [show P * (P * Q * P) = P * Q * P by simp only [← Matrix.mul_assoc, hP],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
  have cs := frob_cs hPs hYs
  rw [hPY, hP] at cs
  rw [deficit_eq hP hQ]
  linarith

/-- `tr Q − ½ tr 1` splits over the two sectors of `U`. -/
theorem balance_dev {Pp Pm Q : Matrix d d ℝ} (hsum : Pp + Pm = 1) :
    Q.trace - (1 / 2 : ℝ) * (1 : Matrix d d ℝ).trace =
      ((Pp * Q).trace - (1 / 2 : ℝ) * Pp.trace) + ((Pm * Q).trace - (1 / 2 : ℝ) * Pm.trace) := by
  have hq : Q.trace = ((Pp + Pm) * Q).trace := by rw [hsum, Matrix.one_mul]
  rw [hq, ← hsum, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
  ring

/-- **Small deficits force exact balance:** `2 tr Q = d`. -/
theorem exact_balance {Pp Pm Q : Matrix d d ℝ} (hsum : Pp + Pm = 1)
    (hp : Pp * Pp = Pp) (hm : Pm * Pm = Pm) (hps : Ppᵀ = Pp) (hms : Pmᵀ = Pm)
    (hQ : Q * Q = Q) (hQs : Qᵀ = Q) {s : ℕ} (hs : Q.trace = s)
    (small : sqrt (Pp.trace * ((1 / 2 : ℝ) * ((luders Q Pp * luders Q Pp).trace -
        (1 / 2 : ℝ) * Pp.trace))) +
      sqrt (Pm.trace * ((1 / 2 : ℝ) * ((luders Q Pm * luders Q Pm).trace -
        (1 / 2 : ℝ) * Pm.trace))) < 1 / 2) :
    2 * s = Fintype.card d := by
  have ep := abs_le_sqrt (dev_sq_le hp hQ hps hQs)
  have em := abs_le_sqrt (dev_sq_le hm hQ hms hQs)
  have hb := balance_dev (Q := Q) hsum
  rw [hs, Matrix.trace_one] at hb
  have h1 : |(s : ℝ) - (1 / 2 : ℝ) * (Fintype.card d : ℝ)| < 1 / 2 := by
    rw [hb]; exact (abs_add_le _ _).trans_lt (by linarith)
  have h2 : |(2 * s : ℤ) - (Fintype.card d : ℤ)| < 1 := by
    have : |((2 * s : ℤ) : ℝ) - ((Fintype.card d : ℤ) : ℝ)| < 1 := by
      push_cast
      have := abs_lt.mp h1
      rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have := abs_lt.mp h2
  omega

end ObeliskV6.Analysis.Information.ApproxBalance
