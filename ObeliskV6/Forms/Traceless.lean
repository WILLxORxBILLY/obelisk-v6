import ObeliskV6.Forms.BinaryForm

/-!
# Forms — the boundary from what a change leaves fixed: traceless 2 × 2 matrices

Lean core only. Rational arithmetic.

**The construction.** Directions are the points `[u : w]` of the line of a two-dimensional space.
A change of directions is a 2 × 2 matrix up to its multiple of the identity, which moves no
direction: a traceless matrix `A = [[a, b], [c, −a]]` (`Traceless`), three numbers. No quadratic
form is put in. `A` fixes the direction `v = (u, w)` when `v ∧ Av = 0` (`fixPoly`):
`c u² − 2a uw − b w² = 0`. The quadratic is forced by asking for a fixed direction.

**Proved.**
1. `mul_self`: `A² = (a² + bc)·I` (`sq A = a² + bc`). With `a = x`, `b = z − t`, `c = z + t`,
   `sq = x² + z² − t²` (`sq_coords`). `anticomm`: for traceless `A`, `B`,
   `AB + BA = tr(AB)·I`. `killing`: the Killing form `tr(ad_A ad_B)` is `4 tr(AB)`, and
   `K(A, A) = 8 sq A`: the form of signature `(2, 1)` comes from the commutator alone.
2. **One object stated twice.** `J = XZ = [[0, −1], [1, 0]]`. `ofForm Q = J Q` for a symmetric form
   `Q = tI + xX + zZ` of `Forms.BinaryForm` is traceless (`ofForm_matrix`); `toForm` inverts it
   (`toForm_ofForm`, `ofForm_toForm`). `fixPoly_ofForm`: the fixed-direction quadratic of `J Q` is
   the value of `Q`, so the ports of `A` (its fixed directions) are the roots of the form, with
   no sign. `sq_ofForm`: `sq (J Q) = −det Q`.
3. The four parts, from `BinaryForm` through the bridge: `exterior_two_ports` (`sq A = s²`,
   `s ≠ 0`: two ports), `boundary_square` (`A ≠ 0`, `sq A = 0`: the fixed quadratic is `λℓ²`,
   one port), `boundary_image_eq_kernel` (`A² = 0`, and `A` sends every vector into its own kernel
   line), `interior_no_port` (`sq A < 0`: no port), `zero_all_ports` (`A = 0`: every direction).
   `fixed_iff_eigen`: a port is a direction `v` with `Av = λv`.

**Stated choices and scope.** The full symmetry of the line fixes no unit: the finite cylinder
needs a normalisation, which the second derivation supplies (`D = ρ − hω`,
`BinaryForm.remainder`; joined to the invariants in `Bridges.FormBoundary`). `sq A < 0` is both
halves of the double cone (positive and negative definite `toForm A`); picking one half is a
positivity convention (`BinaryForm.posDef_iff`: `t > 0`). Square zero of the generator is not a
non-invertible symmetry: the flow `I + sA` of a square-zero `A` is invertible, with inverse
`I − sA` (`flow_invertible`). The non-invertible statement is the relation of `Bridges.SwapShadow`.
-/
namespace ObeliskV6.Forms.Traceless

open ObeliskV6.Forms.HarmonicQuadruple (M2 X Z toRat)
open ObeliskV6.Forms.BinaryForm

/-- `[[a, b], [c, −a]]`. -/
structure Traceless where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

namespace Traceless

def matrix (A : Traceless) : M2 Rat := ⟨A.a, A.b, A.c, -A.a⟩

/-- `A² = sq A · I`. -/
def sq (A : Traceless) : Rat := A.a * A.a + A.b * A.c

/-- `v ∧ Av` for `v = (u, w)`. -/
def fixPoly (A : Traceless) (u w : Rat) : Rat := A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)

/-- `A v`. -/
def app (A : Traceless) (u w : Rat) : Rat × Rat := (A.a * u + A.b * w, A.c * u - A.a * w)

/-- The commutator `[A, B]`, traceless. -/
def comm (A B : Traceless) : Traceless :=
  ⟨A.b * B.c - A.c * B.b, 2 * (A.a * B.b - A.b * B.a), 2 * (A.c * B.a - A.a * B.c)⟩

/-- `tr(AB)`. -/
def trMul (A B : Traceless) : Rat := 2 * A.a * B.a + A.b * B.c + A.c * B.b

def zero : Traceless := ⟨0, 0, 0⟩

def smul (k : Rat) (A : Traceless) : Traceless := ⟨k * A.a, k * A.b, k * A.c⟩

end Traceless

open Traceless

/-! ## 1. Composition -/

theorem mul_self (A : Traceless) : A.matrix.mul A.matrix = ⟨A.sq, 0, 0, A.sq⟩ := by
  simp only [Traceless.matrix, sq, M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem sq_coords (x z t : Rat) : (⟨x, z - t, z + t⟩ : Traceless).sq = x * x + z * z - t * t := by
  simp only [Traceless.sq]; grind

theorem fixPoly_wedge (A : Traceless) (u w : Rat) :
    A.fixPoly u w = u * (A.app u w).2 - w * (A.app u w).1 := by
  simp only [fixPoly, app]; grind

theorem comm_matrix (A B : Traceless) :
    (comm A B).matrix = ⟨(A.matrix.mul B.matrix).a - (B.matrix.mul A.matrix).a,
      (A.matrix.mul B.matrix).b - (B.matrix.mul A.matrix).b,
      (A.matrix.mul B.matrix).c - (B.matrix.mul A.matrix).c,
      (A.matrix.mul B.matrix).d - (B.matrix.mul A.matrix).d⟩ := by
  simp only [Traceless.matrix, comm, M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `AB + BA = tr(AB)·I`. -/
theorem anticomm (A B : Traceless) :
    (A.matrix.mul B.matrix).a + (B.matrix.mul A.matrix).a = trMul A B ∧
      (A.matrix.mul B.matrix).b + (B.matrix.mul A.matrix).b = 0 ∧
      (A.matrix.mul B.matrix).c + (B.matrix.mul A.matrix).c = 0 ∧
      (A.matrix.mul B.matrix).d + (B.matrix.mul A.matrix).d = trMul A B := by
  simp only [Traceless.matrix, trMul, M2.mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

def e1 : Traceless := ⟨1, 0, 0⟩
def e2 : Traceless := ⟨0, 1, 0⟩
def e3 : Traceless := ⟨0, 0, 1⟩

/-- `tr(ad_A ad_B)` in the basis `e1, e2, e3` (coordinates `a`, `b`, `c`). -/
def killing (A B : Traceless) : Rat :=
  (comm A (comm B e1)).a + (comm A (comm B e2)).b + (comm A (comm B e3)).c

/-- **The Killing form is `4 tr(AB)`**, and `K(A, A) = 8 sq A`. -/
theorem killing_eq (A B : Traceless) : killing A B = 4 * trMul A B ∧ killing A A = 8 * A.sq := by
  simp only [killing, comm, trMul, Traceless.sq, e1, e2, e3]; constructor <;> grind

/-- **Square zero is not a non-invertible symmetry.** For `A² = 0`, `(I + sA)(I − sA) = I`. -/
theorem flow_invertible (A : Traceless) (h : A.sq = 0) (s : Rat) :
    (M2.mk (1 + s * A.a) (s * A.b) (s * A.c) (1 - s * A.a)).mul
      (M2.mk (1 - s * A.a) (-(s * A.b)) (-(s * A.c)) (1 + s * A.a)) = M2.one := by
  simp only [Traceless.sq] at h
  simp only [M2.mul, M2.one, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 2. The bridge to the symmetric forms -/

/-- `J Q` for `Q = [[t + z, x], [x, t − z]]` and `J = XZ = [[0, −1], [1, 0]]`. -/
def ofForm (Q : Form) : Traceless := ⟨-Q.x, -(Q.t - Q.z), Q.t + Q.z⟩

/-- The symmetric form `−J A`. -/
def toForm (A : Traceless) : Form := ⟨(A.c - A.b) / 2, -A.a, (A.c + A.b) / 2⟩

theorem ofForm_matrix (Q : Form) :
    (ofForm Q).matrix = (toRat (X.mul Z)).mul (Form.matrix Q) := by
  simp only [ofForm, Traceless.matrix, toRat, X, Z, M2.mul, Form.matrix, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> grind

theorem toForm_ofForm (Q : Form) : toForm (ofForm Q) = Q := by
  obtain ⟨t, x, z⟩ := Q
  simp only [toForm, ofForm, Form.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem ofForm_toForm (A : Traceless) : ofForm (toForm A) = A := by
  obtain ⟨a, b, c⟩ := A
  simp only [toForm, ofForm, Traceless.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **Ports are roots.** The fixed-direction quadratic of `J Q` is the value of `Q`. -/
theorem fixPoly_ofForm (Q : Form) (u w : Rat) : (ofForm Q).fixPoly u w = Q.val u w := by
  simp only [fixPoly, ofForm, Form.val]; grind

theorem fixPoly_toForm (A : Traceless) (u w : Rat) : A.fixPoly u w = (toForm A).val u w := by
  rw [← fixPoly_ofForm, ofForm_toForm]

theorem sq_ofForm (Q : Form) : (ofForm Q).sq = -Q.det := by
  simp only [Traceless.sq, ofForm, Form.det]; grind

theorem sq_toForm (A : Traceless) : A.sq = -(toForm A).det := by
  rw [← sq_ofForm, ofForm_toForm]

theorem toForm_zero_iff (A : Traceless) : (toForm A).IsZero ↔ A = Traceless.zero := by
  obtain ⟨a, b, c⟩ := A
  simp only [toForm, Form.IsZero, Traceless.zero, Traceless.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨by grind, by grind, by grind⟩

/-! ## 3. The four parts -/

/-- **Fixed directions are eigenvectors.** -/
theorem fixed_iff_eigen (A : Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) :
    A.fixPoly u w = 0 ↔ ∃ l : Rat, A.app u w = (l * u, l * w) := by
  rw [fixPoly_wedge]
  constructor
  · intro h
    by_cases hu : u = 0
    · have hw : w ≠ 0 := by rcases hv with h' | h'; exact absurd hu h'; exact h'
      refine ⟨(A.app u w).2 / w, ?_⟩
      have : (A.app u w).1 = 0 := by
        subst hu
        have : w * (A.app 0 w).1 = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with e | e; exact absurd e hw; exact e
      simp only [Prod.ext_iff]; refine ⟨by rw [this, hu]; grind, by grind⟩
    · refine ⟨(A.app u w).1 / u, ?_⟩
      simp only [Prod.ext_iff]; refine ⟨by grind, ?_⟩
      apply mlc _ _ _ hu; grind
  · rintro ⟨l, hl⟩; rw [hl]; grind

theorem exterior_two_ports (A : Traceless) (s : Rat) (hs : s ≠ 0) (hsq : A.sq = s * s)
    (hc : A.c ≠ 0) :
    ∃ u₁ w₁ u₂ w₂ : Rat, A.fixPoly u₁ w₁ = 0 ∧ A.fixPoly u₂ w₂ = 0 ∧
      (u₁ ≠ 0 ∨ w₁ ≠ 0) ∧ (u₂ ≠ 0 ∨ w₂ ≠ 0) ∧ ¬ Same u₁ w₁ u₂ w₂ := by
  have hd : (toForm A).det = -(s * s) := by have := sq_toForm A; grind
  have hp : (toForm A).t + (toForm A).z ≠ 0 := by simp only [toForm]; grind
  obtain ⟨-, -, r1, r2, d⟩ := indefinite_two_roots (toForm A) s hs hd hp
  refine ⟨_, _, _, _, by rw [fixPoly_toForm]; exact r1, by rw [fixPoly_toForm]; exact r2,
    Or.inr hp, Or.inr hp, d⟩

theorem interior_no_port (A : Traceless) (h : A.sq < 0) (u w : Rat) (hz : A.fixPoly u w = 0) :
    u = 0 ∧ w = 0 := by
  have hd : 0 < (toForm A).det := by have := sq_toForm A; grind
  rw [fixPoly_toForm] at hz
  by_cases ht : 0 < (toForm A).t
  · exact posDef_no_root _ ht hd u w hz
  · have ht' : 0 < (toForm A).neg.t := by
      have : (toForm A).t ≠ 0 := by
        intro e; have := sq_nn (toForm A).x; have := sq_nn (toForm A).z
        simp only [Form.det] at hd; rw [e] at hd; grind
      simp only [Form.neg]; grind
    refine posDef_no_root _ ht' (by rw [det_neg]; exact hd) u w ?_
    rw [val_neg, hz]; grind

theorem boundary_square (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) :
    ∃ lam p q : Rat, lam ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0) ∧
      ∀ u w, A.fixPoly u w = lam * ((p * u + q * w) * (p * u + q * w)) := by
  have hd : (toForm A).det = 0 := by have := sq_toForm A; grind
  have hz : ¬ (toForm A).IsZero := fun e => hA ((toForm_zero_iff A).mp e)
  obtain ⟨lam, p, q, hl, hpq, hf⟩ := rank_one_is_square (toForm A) hd hz
  exact ⟨lam, p, q, hl, hpq, fun u w => by rw [fixPoly_toForm]; exact hf u w⟩

theorem boundary_one_port (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) (u w u' w' : Rat)
    (h1 : A.fixPoly u w = 0) (h2 : A.fixPoly u' w' = 0) : Same u w u' w' := by
  have hd : (toForm A).det = 0 := by have := sq_toForm A; grind
  have hz : ¬ (toForm A).IsZero := fun e => hA ((toForm_zero_iff A).mp e)
  rw [fixPoly_toForm] at h1 h2
  exact rank_one_one_root _ hd hz u w u' w' h1 h2

/-- A kernel vector of a nonzero square-zero element. -/
def kerVec (A : Traceless) : Rat × Rat := if A.a = 0 ∧ A.b = 0 then (0, 1) else (A.b, -A.a)

theorem kerVec_spec (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) :
    A.app (kerVec A).1 (kerVec A).2 = (0, 0) ∧ ((kerVec A).1 ≠ 0 ∨ (kerVec A).2 ≠ 0) := by
  obtain ⟨a, b, c⟩ := A
  simp only [Traceless.sq] at h
  unfold kerVec
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [and_self, ite_true, app, Prod.mk.injEq]
    refine ⟨⟨by grind, by grind⟩, Or.inr (by decide)⟩
  · simp only [hab, ite_false]
    simp only [app, Prod.mk.injEq]
    refine ⟨⟨by grind, by grind⟩, ?_⟩
    refine Classical.byContradiction fun hn => hab ⟨?_, ?_⟩
    · refine Classical.byContradiction fun ha => hn (Or.inr (by grind))
    · refine Classical.byContradiction fun hb => hn (Or.inl hb)

/-- A 2 × 2 matrix killing two independent vectors is zero. -/
theorem kill_two (A : Traceless) (u w u' w' : Rat) (h1 : A.app u w = (0, 0))
    (h2 : A.app u' w' = (0, 0)) (hd : ¬ Same u w u' w') : A = Traceless.zero := by
  simp only [app, Prod.mk.injEq] at h1 h2
  simp only [Same] at hd
  have ka : A.a * (u * w' - w * u') = 0 := by grind
  have kb : A.b * (u * w' - w * u') = 0 := by grind
  have kc : A.c * (u * w' - w * u') = 0 := by grind
  obtain ⟨a, b, c⟩ := A
  simp only [Traceless.zero, Traceless.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rcases Rat.mul_eq_zero.mp ka with e | e; exact e; exact absurd e hd
  · rcases Rat.mul_eq_zero.mp kb with e | e; exact e; exact absurd e hd
  · rcases Rat.mul_eq_zero.mp kc with e | e; exact e; exact absurd e hd

/-- **Image = kernel on the boundary.** A nonzero square-zero `A` kills the line of `kerVec A` and
sends every vector into it. -/
theorem boundary_image_eq_kernel (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) (u w : Rat) :
    A.app (kerVec A).1 (kerVec A).2 = (0, 0) ∧
      Same (kerVec A).1 (kerVec A).2 (A.app u w).1 (A.app u w).2 ∧
      (A.app (A.app u w).1 (A.app u w).2) = (0, 0) := by
  obtain ⟨hk, hkn⟩ := kerVec_spec A hA h
  have hsq : A.app (A.app u w).1 (A.app u w).2 = (0, 0) := by
    simp only [Traceless.sq] at h; simp only [app, Prod.mk.injEq]; constructor <;> grind
  refine ⟨hk, ?_, hsq⟩
  refine Classical.byContradiction fun hn => hA (kill_two A _ _ _ _ hk hsq hn)

theorem zero_all_ports (u w : Rat) : Traceless.zero.fixPoly u w = 0 := by
  simp only [fixPoly, Traceless.zero]; grind

end ObeliskV6.Forms.Traceless
