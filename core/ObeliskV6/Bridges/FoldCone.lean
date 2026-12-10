import Obelisk.ExteriorField
import ObeliskV6.Forms.Gauss

/-!
# Join: the two fields fold into the cone

Lean core only. Joins `Obelisk.ExteriorField` (an excitation is two ports `p, q`; its form
`[p w][q w]` has norm `4ac − h² = −[p q]²`, `norm_eq`) to the Gaussian rationals `Forms.Gauss`.

**1. The fold.** Two ports `u, v` give the symmetric matrix `S = u vᵀ + v uᵀ` (`foldM`), and
`fold_det`: `det S = −[u v]²`. `tensor_split`: `2 (u ⊗ v) = S + [u v] ε` with `ε = [[0, 1], [−1, 0]]`:
the tensor of the two fields is its symmetric part (the binary forms, `Sym² ≅ sl(2)`) plus its
antisymmetric part, which is the bracket alone (`Λ²` is one-dimensional).

**2. Where each pair lands.**
* Two real ports (`Excitation ℚ`): `norm ≤ 0` (`ExteriorField.norm_nonpos`), zero exactly when
  they coincide (`norm_eq_zero_iff`): distinct real directions give the exterior, coincident ones
  the boundary; `real_never_interior`: no real pair reaches the interior.
* A conjugate pair (`u` and `ū` over `ℚ(i)`): `conj_real`: the form has rational coefficients;
  `conj_norm`: its norm is `4 m²` with `m = Im(u₁ ū₂)`, so `conj_interior`: when `u` and `ū` are
  independent (`m ≠ 0`) the real form has positive norm and vanishes at no rational direction
  (`ExteriorField.interior_has_no_port`): the interior. `conj_boundary`: when `m = 0` it is on the
  boundary.
So the exterior is the pairs of real directions, the interior the conjugate pairs, the boundary
the coincident pairs: the two fields fold into the cone.

**Prior work.** `V ⊗ V = Sym²V ⊕ Λ²V` and the discriminant of a binary form as minus the square of
the bracket of its roots are classical (the binary forms of Gauss; real and conjugate roots as
the signs of the discriminant). This module adds the join to the excitations of
`Obelisk.ExteriorField` and the conjugate pair as the route to the interior.
-/
namespace ObeliskV6.Bridges.FoldCone

open Obelisk.ExteriorField
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)

section Ring
variable {α : Type} [Lean.Grind.CommRing α]

/-- `S = u vᵀ + v uᵀ`, entries `(a, b, c, d)` row by row. -/
structure Sym2 (α : Type) where
  a : α
  b : α
  c : α
  d : α

def foldM (p q : Port α) : Sym2 α :=
  ⟨2 * p.u * q.u, p.u * q.v + p.v * q.u, p.v * q.u + p.u * q.v, 2 * p.v * q.v⟩

def detS (S : Sym2 α) : α := S.a * S.d - S.b * S.c

theorem fold_det (p q : Port α) : detS (foldM p q) = -(bracket p q * bracket p q) := by
  simp only [detS, foldM, bracket]; grind

/-- `2 (u ⊗ v) = S + [u v] ε`, entry by entry. -/
theorem tensor_split (p q : Port α) :
    2 * (p.u * q.u) = (foldM p q).a ∧
    2 * (p.u * q.v) = (foldM p q).b + bracket p q ∧
    2 * (p.v * q.u) = (foldM p q).c - bracket p q ∧
    2 * (p.v * q.v) = (foldM p q).d := by
  simp only [foldM, bracket]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end Ring

/-- No pair of rational ports reaches the interior. -/
theorem real_never_interior (E : Excitation Rat) : ¬ 0 < norm E := by
  have := norm_nonpos E; grind

def conjPort (p : Port GQ) : Port GQ := ⟨conj p.u, conj p.v⟩

/-- The excitation of a port and its conjugate. -/
def conjPair (p : Port GQ) : Excitation GQ := ⟨p, conjPort p⟩

/-- `Im(u₁ ū₂)`. -/
def m (p : Port GQ) : Rat := (p.u * conj p.v).im

theorem conj_real (p : Port GQ) :
    (a (conjPair p)).im = 0 ∧ (h (conjPair p)).im = 0 ∧ (c (conjPair p)).im = 0 := by
  simp only [a, h, c, conjPair, conjPort, conj]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> grind

theorem conj_norm (p : Port GQ) : norm (conjPair p) = ⟨4 * m p * m p, 0⟩ := by
  rw [norm_eq]
  simp only [bracket, conjPair, conjPort, m, conj]
  ext <;> simp <;> grind

/-- The real form of a conjugate pair: its coefficients over `ℚ`. -/
def realE (p : Port GQ) : Rat × Rat × Rat :=
  ((a (conjPair p)).re, (h (conjPair p)).re, (c (conjPair p)).re)

theorem real_norm (p : Port GQ) :
    4 * (realE p).1 * (realE p).2.2 - (realE p).2.1 * (realE p).2.1 = 4 * m p * m p := by
  have e := congrArg GQ.re (conj_norm p)
  obtain ⟨_, _, _⟩ := conj_real p
  simp only [norm] at e
  simp only [realE]
  have ha := (conj_real p).1; have hh := (conj_real p).2.1; have hc := (conj_real p).2.2
  revert e ha hh hc
  generalize a (conjPair p) = A; generalize h (conjPair p) = H; generalize c (conjPair p) = C
  intro e ha hh hc
  simp at e; rw [ha, hh, hc] at e; simp at e
  have h4 : GQ.re 4 = 4 := rfl
  rw [h4] at e; grind

theorem sq_pos (x : Rat) (hx : x ≠ 0) : 0 < x * x := by
  by_cases hl : x < 0
  · have h1 : 0 < -x := by grind
    have := Rat.mul_pos h1 h1; grind
  · have h1 : 0 < x := by grind
    exact Rat.mul_pos h1 h1

/-- **A conjugate pair with `u`, `ū` independent is in the interior**: its real form has positive
norm and vanishes at no rational direction. -/
theorem conj_interior (p : Port GQ) (hm : m p ≠ 0) (w : Port Rat) (hw : IsDirection w) :
    (realE p).1 * (w.u * w.u) + (realE p).2.1 * (w.u * w.v) + (realE p).2.2 * (w.v * w.v) ≠ 0 :=
  interior_has_no_port _ _ _ w hw (by
    rw [real_norm]; have := sq_pos (m p) hm; grind)

/-- With `m = 0` the conjugate pair is on the boundary. -/
theorem conj_boundary (p : Port GQ) (hm : m p = 0) : norm (conjPair p) = 0 := by
  rw [conj_norm, hm]; ext <;> simp

end ObeliskV6.Bridges.FoldCone
