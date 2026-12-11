import ObeliskV6.Forms.JointPorts

/-!
# Forms — the quaternion splitting criterion for every pair of operations

Lean core only, over any field `F` with `2 ≠ 0`. `JointPorts.joint_iff_norm` decided the pair
problem for the normal form `A_d = [[0, d], [1, 0]]`. Here it is decided for **every** traceless
operation with `A² = d ≠ 0`:

* `split_iff_norm`: an operation `B` with `B² = e` and `AB = −BA` exists exactly when
  `e = u² − d v²` for some `u, v`.

Proof: every such `A` is conjugate to `A_d` (`conj_normal`: the basis `v, A v` for a vector `v` not
on a port line; three cases by which entries of `A` vanish), and conjugation carries anticommuting
pairs and their squares to anticommuting pairs (`transfer`).

**Reading.** A pair `(A, B)` with `A² = d`, `B² = e`, `AB = −BA` is exactly a representation of the
quaternion algebra `(d, e)_F` on `F²`; for `d, e ≠ 0` such a representation exists exactly when the
algebra is split (`(d, e) ≅ M₂(F)`), and `split_iff_norm` says this happens exactly when `e` is a
norm from `F(√d)`. That a nonzero representation of a central simple algebra of dimension `4` into
`M₂(F)` is an isomorphism, and that the split/non-split dichotomy is the class `[d] ⌣ [e]` in
`Br(F)[2] ≅ H²(Γ_F; ℤ/2)`, are cited (Lam, *Introduction to Quadratic Forms over Fields*, ch. III;
Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*, ch. 1). With `JointPorts.pair_differs`
(`(2, 7)_ℚ` split, `(2, 3)_ℚ` not) and `CyclotomicCarry.minus_one_two_splits` this is the algebra
side of `branch-gaps.md` item 115; the Galois realisation of `E`, `w₂ = [2] ⌣ [d]` and the Brauer
pullback of the referenced class are not formalised here.
-/
namespace ObeliskV6.Forms.QuaternionSplit

open Lean.Grind
open ObeliskV6.Forms.SquareClass (mul_eq_zero')
open ObeliskV6.Forms.JointPorts
open ObeliskV6.Forms.JointPorts.Mat

variable {F : Type} [Field F]

def one : Mat F := ⟨1, 0, 0, 1⟩

omit [Field F] in
theorem mat_eq {M N : Mat F} (h1 : M.p = N.p) (h2 : M.q = N.q) (h3 : M.r = N.r) (h4 : M.s = N.s) :
    M = N := by
  cases M; cases N; simp only [Mat.mk.injEq]; exact ⟨h1, h2, h3, h4⟩

theorem mul_assoc' (X Y Z : Mat F) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  apply mat_eq <;> simp only [Mat.mul] <;> grind

theorem one_mul' (X : Mat F) : (one : Mat F).mul X = X := by
  apply mat_eq <;> simp only [Mat.mul, one] <;> grind

theorem mul_one' (X : Mat F) : X.mul (one : Mat F) = X := by
  apply mat_eq <;> simp only [Mat.mul, one] <;> grind

theorem mul_neg' (X Y : Mat F) : X.mul Y.neg = (X.mul Y).neg := by
  apply mat_eq <;> simp only [Mat.mul, Mat.neg] <;> grind

theorem neg_mul' (X Y : Mat F) : X.neg.mul Y = (X.mul Y).neg := by
  apply mat_eq <;> simp only [Mat.mul, Mat.neg] <;> grind

theorem conj_scal (P Q : Mat F) (hQP : Q.mul P = one) (e : F) :
    (Q.mul (scal e)).mul P = scal e := by
  have h := congrArg Mat.p hQP; have h' := congrArg Mat.q hQP
  have h'' := congrArg Mat.r hQP; have h''' := congrArg Mat.s hQP
  simp only [Mat.mul, one] at h h' h'' h'''
  apply mat_eq <;> simp only [Mat.mul, scal] <;> grind

theorem conj_mul (P Q : Mat F) (hPQ : P.mul Q = one) (X Y : Mat F) :
    ((Q.mul X).mul P).mul ((Q.mul Y).mul P) = (Q.mul (X.mul Y)).mul P := by
  have h : P.mul (Q.mul (Y.mul P)) = Y.mul P := by rw [← mul_assoc', hPQ, one_mul']
  simp only [mul_assoc']
  rw [h]

/-- The pair condition for `A` and a square `e`. -/
def Joint (A : Mat F) (e : F) : Prop := ∃ B : Mat F, A.mul B = (B.mul A).neg ∧ B.mul B = scal e

/-- **Conjugation carries anticommuting pairs to anticommuting pairs.** -/
theorem transfer (A P Q : Mat F) (hPQ : P.mul Q = one) (hQP : Q.mul P = one) (e : F)
    (h : Joint A e) : Joint ((Q.mul A).mul P) e := by
  obtain ⟨B, hB, hsq⟩ := h
  refine ⟨(Q.mul B).mul P, ?_, ?_⟩
  · rw [conj_mul P Q hPQ, conj_mul P Q hPQ, hB]
    apply mat_eq <;> simp only [Mat.mul, Mat.neg] <;> grind
  · rw [conj_mul P Q hPQ, hsq, conj_scal P Q hQP]

theorem joint_conj_iff (A P Q : Mat F) (hPQ : P.mul Q = one) (hQP : Q.mul P = one) (e : F) :
    Joint A e ↔ Joint ((Q.mul A).mul P) e := by
  refine ⟨transfer A P Q hPQ hQP e, fun h => ?_⟩
  have := transfer _ Q P hQP hPQ e h
  have e1 : (P.mul ((Q.mul A).mul P)).mul Q = A := by
    rw [mul_assoc', mul_assoc', hPQ, mul_one', ← mul_assoc', hPQ, one_mul']
  rwa [e1] at this

/-- **Every traceless `A` with `A² = d ≠ 0` is conjugate to `A_d`.** -/
theorem conj_normal (h2 : (2 : F) ≠ 0) (A : Mat F) (htr : A.s = -A.p) (d : F)
    (hsq : A.mul A = scal d) (hd : d ≠ 0) :
    ∃ P Q : Mat F, P.mul Q = one ∧ Q.mul P = one ∧ (Q.mul A).mul P = Ad d := by
  have hd' : A.p * A.p + A.q * A.r = d := by
    have := congrArg Mat.p hsq; simp only [Mat.mul, scal] at this; rw [← this]
  by_cases hr : A.r = 0
  · by_cases hq : A.q = 0
    · -- `A = diag(p, −p)`, `p ≠ 0`; basis `(1, 1)`, `(p, −p)`
      have hp : A.p ≠ 0 := by
        intro z; apply hd; rw [← hd', z, hq]; grind
      have h2p : 2 * A.p ≠ 0 := by
        intro z; rcases mul_eq_zero' z with z | z
        · exact h2 z
        · exact hp z
      refine ⟨⟨1, A.p, 1, -A.p⟩, ⟨(2 * A.p)⁻¹ * A.p, (2 * A.p)⁻¹ * A.p,
        (2 * A.p)⁻¹, -(2 * A.p)⁻¹⟩, ?_, ?_, ?_⟩
      · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
      · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
      · apply mat_eq <;> simp only [Mat.mul, Ad] <;> rw [htr, hr, hq] <;> grind
    · -- basis `(0, 1)`, `(q, −p)`
      refine ⟨⟨0, A.q, 1, -A.p⟩, ⟨A.p * A.q⁻¹, 1, A.q⁻¹, 0⟩, ?_, ?_, ?_⟩
      · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
      · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
      · apply mat_eq <;> simp only [Mat.mul, Ad] <;> rw [htr, hr] <;> rw [hr] at hd' <;> grind
  · -- basis `(1, 0)`, `(p, r)`
    refine ⟨⟨1, A.p, 0, A.r⟩, ⟨1, -(A.p * A.r⁻¹), 0, A.r⁻¹⟩, ?_, ?_, ?_⟩
    · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
    · apply mat_eq <;> simp only [Mat.mul, one] <;> grind
    · apply mat_eq <;> simp only [Mat.mul, Ad] <;> rw [htr] <;> grind

/-- **The splitting criterion for every pair.** For any traceless `A` with `A² = d ≠ 0`, an
operation `B` with `B² = e` and `AB = −BA` exists exactly when `e = u² − d v²`. -/
theorem split_iff_norm (h2 : (2 : F) ≠ 0) (A : Mat F) (htr : A.s = -A.p) (d : F)
    (hsq : A.mul A = scal d) (hd : d ≠ 0) (e : F) :
    Joint A e ↔ ∃ u v : F, e = u * u - d * (v * v) := by
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := conj_normal h2 A htr d hsq hd
  rw [joint_conj_iff A P Q hPQ hQP e, hA]
  exact joint_iff_norm d e hd

end ObeliskV6.Forms.QuaternionSplit
