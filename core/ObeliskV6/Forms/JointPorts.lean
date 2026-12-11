import ObeliskV6.Forms.GodelBridge

/-!
# Forms — joint ports: what a pair of operations carries that its parts do not

Lean core only, over any field `F` (`Lean.Grind.Field`). `SquareClass` decides one operation: `A`
with `A² = d` has a port exactly when `d` is a square. Here two operations are asked to coexist.

* `anticomm_form`: with `A_d = [[0, d], [1, 0]]` (`A_d² = d`, `d ≠ 0`), every matrix anticommuting
  with `A_d` is `[[u, −d v], [v, −u]]`, and its square is `(u² − d v²) I`.
* **`joint_iff_norm`: an operation with square `e` anticommuting with `A_d` exists exactly when
  `e = u² − d v²` for some `u, v`** (`e` is a norm from `F(√d)`; equivalently the quaternion
  algebra `(d, e)_F` splits; classical: Hilbert symbol, e.g. Lam, *Introduction to Quadratic Forms
  over Fields*, ch. III; Voight, *Quaternion Algebras*, ch. 5).
* **`pair_differs`: the pair is not determined by its parts.** Over `ℚ`, `2`, `3` and `7` are all
  positive non-squares, so `A² = 2`, `B² = 3`, `B² = 7` each have no rational port; yet an
  anticommuting pair with squares `(2, 7)` exists (`u = 3, v = 1`) and one with `(2, 3)` does not
  (`no_norm_2_3`: `u² − 2 v² = 3` has no rational solution, by descent mod `3`).
* **Harmonic symmetry** (`harmonic_D8`): with `Z = diag(1, −1)`, `J = [[0, −1], [1, 0]]`,
  `F = I − J`, `C = Z`: `F² = −2J` is not scalar, `F⁴ = −4I`, `C² = I`, `C F C = 2 F⁻¹`
  (`F (I + J) = 2I`): projectively `[F]` has order 4 and `[C][F][C]⁻¹ = [F]⁻¹`, the dihedral group
  of order 8.
* **The field from involutions** (`involution_fixing_infty`, `add_from_involutions`,
  `mul_from_involutions`): among affine maps `x ↦ α x + β` (the projective maps fixing `∞`), the
  non-identity involutions are exactly `x ↦ c − x`, and `R_c ∘ R_0 = (· + c)`; with
  `I_c(x) = c/x`, `I_c ∘ I_1 = (c · ·)` off `0`. So the projective involutions acting on the line,
  with `0, 1, ∞` named, recover addition and multiplication (von Staudt's construction).

The mathematics is classical; what is added is the core-Lean statement and its place in the
invariants: one operation is settled by its square class `[d] ∈ F×/(F×)²`, and an anticommuting
pair by the norm / quaternion class `(d, e) ∈ Br(F)[2]`. Note that `(d, e)` **is** determined by
the pair of full square classes `([d], [e])` (rescaling `d ↦ a² d`, `e ↦ b² e` preserves
`e = u² − d v²` via `(b u, b v / a)`). What `pair_differs` (`(2, 7)` vs `(2, 3)`) proves is that
joint realisability is **not** determined by the two individual binary square/non-square indicators
(whether each operation separately admits a rational port), since `3` and `7` are both non-squares
yet lie in distinct square classes of `ℚ×/(ℚ×)²`.
-/
namespace ObeliskV6.Forms.JointPorts

open Lean.Grind
open ObeliskV6.Forms.SquareClass

variable {F : Type} [Field F]

/-- A `2 × 2` matrix `[[p, q], [r, s]]`. -/
structure Mat (F : Type) where
  p : F
  q : F
  r : F
  s : F

namespace Mat
def mul (M N : Mat F) : Mat F :=
  ⟨M.p * N.p + M.q * N.r, M.p * N.q + M.q * N.s, M.r * N.p + M.s * N.r, M.r * N.q + M.s * N.s⟩
def neg (M : Mat F) : Mat F := ⟨-M.p, -M.q, -M.r, -M.s⟩
def scal (x : F) : Mat F := ⟨x, 0, 0, x⟩
end Mat

open Mat

/-- `A_d = [[0, d], [1, 0]]`, with `A_d² = d`. -/
def Ad (d : F) : Mat F := ⟨0, d, 1, 0⟩

theorem Ad_sq (d : F) : (Ad d).mul (Ad d) = scal d := by
  simp only [Ad, Mat.mul, scal, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Every matrix anticommuting with `A_d` is `[[u, −d v], [v, −u]]`.** -/
theorem anticomm_form (d : F) (hd : d ≠ 0) (B : Mat F) :
    (Ad d).mul B = ((B.mul (Ad d)).neg) ↔ B.q = -(d * B.r) ∧ B.s = -B.p := by
  simp only [Ad, Mat.mul, Mat.neg, Mat.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by grind, ?_⟩
    have : d * (B.s + B.p) = 0 := by grind
    rcases mul_eq_zero' this with e | e
    · exact absurd e hd
    · grind
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem form_sq (d u v : F) :
    (Mat.mk u (-(d * v)) v (-u)).mul (Mat.mk u (-(d * v)) v (-u)) = scal (u * u - d * (v * v)) := by
  simp only [Mat.mul, scal, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **An operation with square `e` anticommuting with `A_d` exists exactly when `e` is a norm
`u² − d v²`.** -/
theorem joint_iff_norm (d e : F) (hd : d ≠ 0) :
    (∃ B : Mat F, (Ad d).mul B = (B.mul (Ad d)).neg ∧ B.mul B = scal e) ↔
      ∃ u v : F, e = u * u - d * (v * v) := by
  constructor
  · rintro ⟨B, hB, hsq⟩
    obtain ⟨h1, h2⟩ := (anticomm_form d hd B).mp hB
    refine ⟨B.p, B.r, ?_⟩
    have := congrArg Mat.p hsq
    simp only [Mat.mul, scal] at this
    rw [h1] at this; grind
  · rintro ⟨u, v, he⟩
    refine ⟨⟨u, -(d * v), v, -u⟩, (anticomm_form d hd _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [form_sq, he]

/-! ## Over `ℚ`: the pair is not determined by its parts -/

theorem three_dvd_sum_sq (a b : Int) (h : 3 ∣ a * a + b * b) : 3 ∣ a ∧ 3 ∣ b := by
  have ea : a = a % 3 + 3 * (a / 3) := by omega
  have eb : b = b % 3 + 3 * (b / 3) := by omega
  have ra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have rb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  obtain ⟨m, hm⟩ := h
  generalize a % 3 = x at ea ra
  generalize b % 3 = y at eb rb
  generalize a / 3 = k at ea
  generalize b / 3 = l at eb
  subst ea eb
  rcases ra with rfl | rfl | rfl <;> rcases rb with rfl | rfl | rfl <;>
    first
    | exact ⟨⟨k, by omega⟩, ⟨l, by omega⟩⟩
    | (exfalso
       have : (0 + 3 * k) * (0 + 3 * k) + (1 + 3 * l) * (1 + 3 * l) =
         3 * (3 * k * k + 3 * l * l + 2 * l) + 1 := by grind
       omega)
    | (exfalso
       have : (0 + 3 * k) * (0 + 3 * k) + (2 + 3 * l) * (2 + 3 * l) =
         3 * (3 * k * k + 3 * l * l + 4 * l + 1) + 1 := by grind
       omega)
    | (exfalso
       have : (1 + 3 * k) * (1 + 3 * k) + (0 + 3 * l) * (0 + 3 * l) =
         3 * (3 * k * k + 2 * k + 3 * l * l) + 1 := by grind
       omega)
    | (exfalso
       have : (2 + 3 * k) * (2 + 3 * k) + (0 + 3 * l) * (0 + 3 * l) =
         3 * (3 * k * k + 4 * k + 1 + 3 * l * l) + 1 := by grind
       omega)
    | (exfalso
       have : (1 + 3 * k) * (1 + 3 * k) + (1 + 3 * l) * (1 + 3 * l) =
         3 * (3 * k * k + 2 * k + 3 * l * l + 2 * l) + 2 := by grind
       omega)
    | (exfalso
       have : (1 + 3 * k) * (1 + 3 * k) + (2 + 3 * l) * (2 + 3 * l) =
         3 * (3 * k * k + 2 * k + 3 * l * l + 4 * l + 1) + 2 := by grind
       omega)
    | (exfalso
       have : (2 + 3 * k) * (2 + 3 * k) + (1 + 3 * l) * (1 + 3 * l) =
         3 * (3 * k * k + 4 * k + 1 + 3 * l * l + 2 * l) + 2 := by grind
       omega)
    | (exfalso
       have : (2 + 3 * k) * (2 + 3 * k) + (2 + 3 * l) * (2 + 3 * l) =
         3 * (3 * k * k + 4 * k + 3 * l * l + 4 * l + 2) + 2 := by grind
       omega)

/-- `a² − 2 b² = 3 m²` in integers forces `m = 0` (descent mod `3`). -/
theorem no_int_2_3 (a b m : Int) (h : a * a - 2 * (b * b) = 3 * (m * m)) : m = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := three_dvd_sum_sq a b ⟨m * m + b * b, by grind⟩
  have h2 : 3 * (a' * a' - 2 * (b' * b')) = m * m := by grind
  obtain ⟨m', rfl⟩ := ObeliskV6.Forms.NoRationalPort.three_dvd_sq m ⟨_, h2.symm⟩
  have h3 : a' * a' - 2 * (b' * b') = 3 * (m' * m') := by grind
  by_cases z : m' = 0
  · subst z; simp
  · exact absurd (no_int_2_3 a' b' m' h3) z
termination_by m.natAbs
decreasing_by
  have _e : (3 * m').natAbs = 3 * m'.natAbs := by rw [Int.natAbs_mul]; rfl
  have : 0 < m'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- **`u² − 2 v² = 3` has no rational solution.** -/
theorem no_norm_2_3 (u v : Rat) : u * u - 2 * (v * v) ≠ 3 := by
  intro h
  have hu : u = (u.num : Rat) / (u.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hv : v = (v.num : Rat) / (v.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have du : (u.den : Rat) ≠ 0 := by have := u.den_nz; intro e; apply this; exact_mod_cast e
  have dv : (v.den : Rat) ≠ 0 := by have := v.den_nz; intro e; apply this; exact_mod_cast e
  have hN : (u.den : Rat) * (v.den : Rat) ≠ 0 := by
    intro z; rcases mul_eq_zero' z with z | z
    · exact du z
    · exact dv z
  have eu : u * ((u.den : Rat) * v.den) = ((u.num * v.den : Int) : Rat) := by
    rw [hu]; push_cast; grind
  have ev : v * ((u.den : Rat) * v.den) = ((v.num * u.den : Int) : Rat) := by
    rw [hv]; push_cast; grind
  have hR : ((u.num * v.den : Int) : Rat) * ((u.num * v.den : Int) : Rat) -
      2 * (((v.num * u.den : Int) : Rat) * ((v.num * u.den : Int) : Rat)) =
      3 * ((((u.den : Int) * v.den : Int) : Rat) * (((u.den : Int) * v.den : Int) : Rat)) := by
    rw [← eu, ← ev]
    have e3 : ((((u.den : Int) * v.den : Int) : Rat)) = (u.den : Rat) * v.den := by push_cast; rfl
    rw [e3]
    have : (u * u - 2 * (v * v)) * (((u.den : Rat) * v.den) * ((u.den : Rat) * v.den)) =
        3 * (((u.den : Rat) * v.den) * ((u.den : Rat) * v.den)) := by rw [h]
    grind
  have hZ : (u.num * v.den) * (u.num * v.den) - 2 * ((v.num * u.den) * (v.num * u.den)) =
      3 * (((u.den : Int) * v.den) * ((u.den : Int) * v.den)) := by
    apply Rat.intCast_inj.mp
    push_cast
    push_cast at hR
    exact hR
  have hz := no_int_2_3 _ _ _ hZ
  apply hN
  have : ((((u.den : Int) * v.den : Int) : Rat)) = 0 := by rw [hz]; rfl
  push_cast at this
  exact this

theorem seven_dvd_sq (a : Int) (h : 7 ∣ a * a) : 7 ∣ a := by
  have e : a = a % 7 + 7 * (a / 7) := by omega
  have hr : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by
    omega
  obtain ⟨m, hm⟩ := h
  generalize a % 7 = r at e hr
  generalize a / 7 = k at e
  subst e
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, by omega⟩
  · exfalso; have : (1 + 7 * k) * (1 + 7 * k) = 7 * (7 * k * k + 2 * k) + 1 := by grind
    omega
  · exfalso; have : (2 + 7 * k) * (2 + 7 * k) = 7 * (7 * k * k + 4 * k) + 4 := by grind
    omega
  · exfalso; have : (3 + 7 * k) * (3 + 7 * k) = 7 * (7 * k * k + 6 * k + 1) + 2 := by grind
    omega
  · exfalso; have : (4 + 7 * k) * (4 + 7 * k) = 7 * (7 * k * k + 8 * k + 2) + 2 := by grind
    omega
  · exfalso; have : (5 + 7 * k) * (5 + 7 * k) = 7 * (7 * k * k + 10 * k + 3) + 4 := by grind
    omega
  · exfalso; have : (6 + 7 * k) * (6 + 7 * k) = 7 * (7 * k * k + 12 * k + 5) + 1 := by grind
    omega

theorem no_sqrt7_int (a b : Int) (h : a * a = 7 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := seven_dvd_sq a ⟨b * b, h⟩
  subst ha
  have h2 : b * b = 7 * (a' * a') := by grind
  obtain ⟨b', hb'⟩ := seven_dvd_sq b ⟨a' * a', h2⟩
  subst hb'
  have h3 : a' * a' = 7 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z; simp
  · exact absurd (no_sqrt7_int a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 7 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- **The pair differs while the parts agree.** `2, 3, 7` are positive non-squares in `ℚ` (no
port for any one operation), yet an anticommuting pair with squares `(2, 7)` exists and one with
squares `(2, 3)` does not. -/
theorem pair_differs :
    ¬ IsSquare (2 : Rat) ∧ ¬ IsSquare (3 : Rat) ∧ ¬ IsSquare (7 : Rat) ∧
      (∃ B : Mat Rat, (Ad (2 : Rat)).mul B = (B.mul (Ad 2)).neg ∧ B.mul B = scal 7) ∧
      ¬ (∃ B : Mat Rat, (Ad (2 : Rat)).mul B = (B.mul (Ad 2)).neg ∧ B.mul B = scal 3) := by
  refine ⟨?_, rat_three_not_square, ?_, ?_, ?_⟩
  · exact ObeliskV6.Forms.GodelBridge.rat_not_square_of_int (m := 2)
      ObeliskV6.Forms.Incompleteness.no_sqrt2_int
  · exact ObeliskV6.Forms.GodelBridge.rat_not_square_of_int (m := 7) no_sqrt7_int
  · exact (joint_iff_norm 2 7 (by decide)).mpr ⟨3, 1, by grind⟩
  · rw [joint_iff_norm 2 3 (by decide)]
    rintro ⟨u, v, h⟩
    exact no_norm_2_3 u v h.symm

/-! ## Harmonic symmetry -/

def Zm : Mat F := ⟨1, 0, 0, -1⟩
def Jm : Mat F := ⟨0, -1, 1, 0⟩
def Fm : Mat F := ⟨1, 1, -1, 1⟩  -- `I − J`
def Fi : Mat F := ⟨1, -1, 1, 1⟩  -- `I + J`

/-- **The dihedral relations of the harmonic frame.** -/
theorem harmonic_D8 :
    (Fm : Mat F).mul Fm = ⟨0, 2, -2, 0⟩ ∧
    ((Fm : Mat F).mul Fm).mul (Fm.mul Fm) = scal (-4) ∧
    (Zm : Mat F).mul Zm = scal 1 ∧
    ((Zm : Mat F).mul Fm).mul Zm = Fi ∧
    (Fm : Mat F).mul Fi = scal 2 := by
  simp only [Fm, Fi, Zm, Mat.mul, scal, Mat.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-! ## The field from involutions -/

/-- **Among maps `x ↦ α x + β` (`α ≠ 0`), the non-identity involutions are exactly `x ↦ c − x`.** -/
theorem involution_fixing_infty (h2 : (2 : F) ≠ 0) (α β : F)
    (hinv : ∀ x, α * (α * x + β) + β = x) (hne : ¬ (α = 1 ∧ β = 0)) : α = -1 := by
  have h0 := hinv 0
  have h1 := hinv 1
  have ha2 : α * α = 1 := by grind
  have hb : β * (α + 1) = 0 := by grind
  have : (α - 1) * (α + 1) = 0 := by grind
  rcases mul_eq_zero' this with e | e
  · exfalso
    have hα : α = 1 := by grind
    rw [hα] at hb
    have : β * 2 = 0 := by grind
    rcases mul_eq_zero' this with e' | e'
    · exact hne ⟨hα, e'⟩
    · exact h2 e'
  · grind

/-- `R_c(x) = c − x`: `R_c ∘ R_0` is translation by `c`. -/
theorem add_from_involutions (c x : F) : (c - (0 - x)) = x + c := by grind

/-- `I_c(x) = c / x`: `I_c ∘ I_1` is multiplication by `c`, off `0`. -/
theorem mul_from_involutions (c x : F) (hx : x ≠ 0) : c / (1 / x) = c * x := by
  have : (1 / x) ≠ 0 := by
    intro z; apply hx
    have : x * (1 / x) = 1 := by grind
    rw [z] at this; grind
  grind

end ObeliskV6.Forms.JointPorts
