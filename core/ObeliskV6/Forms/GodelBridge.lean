import ObeliskV6.Forms.SquareOrder
import ObeliskV6.Forms.Incompleteness

/-!
# Forms — the bridge to Gödel: the Lawvere obstruction, square classes, and Robinson's form

Lean core only. `ObeliskV6.Forms.Incompleteness` is the diagonal at the level of Lawvere: a change
defeats every self-description exactly when the field has a non-square. That alone is **not**
Gödel's theorem: over `ℝ` the quarter turn `J` defeats self-description (`−1` is not a square),
yet the first-order theory of `ℝ` is complete and decidable (Tarski). This module shows where the
two part.

**1. Lawvere's fixed-point theorem** (`lawvere`): if `φ : R → R → B` represents every map
`R → B`, every `f : B → B` has a fixed point. `not_point_surjective`: so over a field with a
non-square `x`, for every `R` and `φ : R → R → Dir F` there is a map `R → Dir F` that `φ` does not
represent, even up to direction (`Incompleteness` is the contrapositive instance).

**2. Two square classes against many.**
* `two_classes`: under the three square rules of `SquareOrder` (the fields where order is the
  squares, e.g. `ℝ`), any two nonzero elements have a square product or a square negative
  product: there are exactly two square classes, and they are the two signs (`class_is_sign`).
* `rat_classes`: over `ℚ` the positive numbers `1, 2, 3, 6` lie in four different square classes
  (no product of two different ones is a square; `no_sqrt2`, `no_sqrt3`, `no_sqrt6`), so with the
  sign at least eight. (That `ℚ*/ℚ*²` is infinite, one class per square-free integer, is classical.)

**3. Julia Robinson's quadratic form defines `ℤ` in `ℚ`.** With
`φ(A, B, K) := ∃ X Y Z, 2 + A B K² + B Z² = X² + A Y²` (a value condition for the ternary form
`⟨1, A, −B⟩`, a square-class condition), J. Robinson, *Definability and decision problems in
arithmetic*, J. Symbolic Logic 14 (1949) 98–114, proves
`q ∈ ℤ ⇔ ∀ A B, (φ(A,B,0) ∧ ∀ m, φ(A,B,m) → φ(A,B,m+1)) → φ(A,B,q)`.
* `int_robinson`: **every integer satisfies the formula** (proved here, by induction, `K²`
  symmetric).
* `RobinsonHard` (cited, not proved): every rational satisfying it is an integer; the proof uses
  Hasse–Minkowski and quadratic reciprocity.
* `robinson_defines_Z`: with the cited half, the formula defines exactly `ℤ`.

**The step to Gödel (stated, not formalised here).** From `ℤ` one gets `ℕ` (Lagrange's four
squares), so the first-order theory of `ℚ` in the field language, the language in which "is a
square" and "has a port" are written, interprets Robinson's arithmetic `Q`. By Tarski–Mostowski–
Robinson (*Undecidable theories*, 1953) it is essentially undecidable, and by Gödel–Rosser every
consistent computably axiomatised theory that proves the instances used by the interpretation is
incomplete. Over a real closed field the same language has a complete decidable theory (Tarski,
*A decision method for elementary algebra and geometry*, 1948/1951). Sharpenings of the definition:
Poonen, Amer. J. Math. 131 (2009) 675–682 (∀∃); Koenigsmann, Ann. of Math. 183 (2016) 73–93 (∀).
The formal syntax and provability predicate are not built here (core Lean); they are the next step.

**Reading, and its limit.** The Lawvere obstruction lives wherever a square root is missing. Over
`ℚ` Robinson's form turns the abundance of square classes (the Hilbert symbols at every prime,
through Hasse–Minkowski) into the integers, and that is where Gödel enters. The number of square
classes is **not** the dividing line: what makes `ℝ` decidable is real closure (roots of odd degree
as well as square roots), not having two square classes. Fields with exactly two square classes,
the signs, can be undecidable: the theory of Euclidean fields (exactly the fields of
`SquareOrder`'s rules) is undecidable (M. Ziegler, *Einige unentscheidbare Körpertheorien*,
Enseign. Math. 28 (1982) 269–280), and so is the field of constructible reals, the smallest
Euclidean field (Mazur–Rubin–Shlapentokh, *Defining ℤ using unit groups*, Acta Arith. (2024),
arXiv:2303.02521, answering Tarski's 1948 question). Conversely `ℚ_p` (four or eight classes) and
pseudofinite fields are decidable (Ax–Kochen, Ershov, Ax).
-/
namespace ObeliskV6.Forms.GodelBridge

open Lean.Grind
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.SquareOrder

/-! ## 1. Lawvere -/

/-- **Lawvere's fixed-point theorem** (Lawvere 1969, in `Set`). -/
theorem lawvere {R B : Type} (φ : R → R → B) (hφ : ∀ g : R → B, ∃ r, ∀ x, φ r x = g x)
    (f : B → B) : ∃ b, f b = b := by
  obtain ⟨r, hr⟩ := hφ (fun x => f (φ x x))
  exact ⟨φ r r, (hr r).symm⟩

section Field
variable {F : Type} [Field F]

/-- **Over a field with a non-square, no family of directions represents every map, even up to
direction.** -/
theorem not_point_surjective (h2 : (2 : F) ≠ 0) (x : F) (hx : ¬ IsSquare x)
    (R : Type) (φ : R → R → Dir F) :
    ∃ g : R → Dir F, ¬ ∃ r, ∀ y, SameDir (g y) (φ r y) := by
  have he := (escape_iff_not_square (⟨0, x, 1⟩ : T F) h2).mpr (by
    have : (⟨0, x, 1⟩ : T F).sq = x := by simp only [T.sq]; grind
    rw [this]; exact hx)
  exact ⟨fun r => act ⟨0, x, 1⟩ (φ r r), he R φ⟩

/-! ## 2. Two square classes -/

variable (R : SquareRules F)
include R

theorem not_square_of_neg_square (x : F) (hx : x ≠ 0) (h : IsSquare (-x)) : ¬ IsSquare x :=
  fun h' => hx (square_antisymm R x h' h)

/-- **Under the square rules there are exactly two square classes**: for nonzero `x`, `y`,
exactly one of `x y`, `−x y` is a square. -/
theorem two_classes (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    (IsSquare (x * y) ∨ IsSquare (-(x * y))) ∧ ¬ (IsSquare (x * y) ∧ IsSquare (-(x * y))) := by
  refine ⟨R.total _, fun ⟨h1, h2⟩ => ?_⟩
  have := square_antisymm R _ h1 h2
  rcases mul_eq_zero' this with e | e
  · exact hx e
  · exact hy e

/-- **The class is the sign**: `x y` is a square exactly when `x` and `y` are both squares or both
negatives of squares. -/
theorem class_is_sign (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  rcases R.total x with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rcases R.total y with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨fun _ => ⟨fun _ => ⟨t, ht⟩, fun _ => ⟨s, hs⟩⟩, fun _ => ⟨s * t, by rw [hs, ht]; grind⟩⟩
  · have hyn : ¬ IsSquare y := not_square_of_neg_square R y hy ⟨t, ht⟩
    constructor
    · intro hxy
      exfalso
      have hneg : IsSquare (-(x * y)) := ⟨s * t, by
        have : -(x * y) = x * (-y) := by grind
        rw [this, hs, ht]; grind⟩
      exact (two_classes R x y hx hy).2 ⟨hxy, hneg⟩
    · intro h; exact absurd (h.mp ⟨s, hs⟩) hyn
  · have hxn : ¬ IsSquare x := not_square_of_neg_square R x hx ⟨s, hs⟩
    constructor
    · intro hxy
      exfalso
      have hneg : IsSquare (-(x * y)) := ⟨s * t, by
        have : -(x * y) = (-x) * y := by grind
        rw [this, hs, ht]; grind⟩
      exact (two_classes R x y hx hy).2 ⟨hxy, hneg⟩
    · intro h; exact absurd (h.mpr ⟨t, ht⟩) hxn
  · have hxn : ¬ IsSquare x := not_square_of_neg_square R x hx ⟨s, hs⟩
    have hyn : ¬ IsSquare y := not_square_of_neg_square R y hy ⟨t, ht⟩
    refine ⟨fun _ => ⟨fun h => absurd h hxn, fun h => absurd h hyn⟩, fun _ => ⟨s * t, ?_⟩⟩
    have : x * y = (-x) * (-y) := by grind
    rw [this, hs, ht]; grind

omit R
end Field

/-! ## Over `ℚ`: many classes -/

theorem no_sqrt6_int (a b : Int) (h : a * a = 6 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := Incompleteness.two_dvd_sq a ⟨3 * (b * b), by grind⟩
  subst ha
  have h2 : 2 * (a' * a') = 3 * (b * b) := by grind
  obtain ⟨b', hb'⟩ := Incompleteness.two_dvd_sq b (by
    -- `b²` is even since `3 b² = 2 a'²`
    have : b * b = 2 * (a' * a') - 2 * (b * b) := by grind
    exact ⟨a' * a' - b * b, by grind⟩)
  subst hb'
  have h3 : a' * a' = 6 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z; simp
  · exact absurd (no_sqrt6_int a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 2 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- From an integer descent to "`m` is not a rational square". -/
theorem rat_not_square_of_int {m : Int} (hm : ∀ a b : Int, a * a = m * (b * b) → b = 0) :
    ¬ IsSquare (m : Rat) := by
  rintro ⟨q, hq⟩
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e; apply this; exact_mod_cast e
  rw [hself] at hq
  have hR : (q.num : Rat) * q.num = (m : Rat) * ((q.den : Rat) * q.den) := by grind
  have hZ : q.num * q.num = m * ((q.den : Int) * q.den) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    exact hR
  have := hm _ _ hZ
  have := q.den_nz
  omega

theorem sq_scale (k m : Rat) (hk : k ≠ 0) (h : IsSquare (k * k * m)) : IsSquare m := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s / k, by grind⟩

/-- **Over `ℚ`, `1, 2, 3, 6` lie in four different square classes**: no product of two different
ones is a square. -/
theorem rat_classes :
    ¬ IsSquare ((1 : Rat) * 2) ∧ ¬ IsSquare ((1 : Rat) * 3) ∧ ¬ IsSquare ((1 : Rat) * 6) ∧
      ¬ IsSquare ((2 : Rat) * 3) ∧ ¬ IsSquare ((2 : Rat) * 6) ∧ ¬ IsSquare ((3 : Rat) * 6) := by
  have n2 : ¬ IsSquare (2 : Rat) := rat_not_square_of_int (m := 2) Incompleteness.no_sqrt2_int
  have n3 : ¬ IsSquare (3 : Rat) := rat_not_square_of_int (m := 3)
    ObeliskV6.Forms.NoRationalPort.no_sqrt3
  have n6 : ¬ IsSquare (6 : Rat) := rat_not_square_of_int (m := 6) no_sqrt6_int
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : Rat) * 2 = 2 by grind]; exact n2
  · rw [show (1 : Rat) * 3 = 3 by grind]; exact n3
  · rw [show (1 : Rat) * 6 = 6 by grind]; exact n6
  · rw [show (2 : Rat) * 3 = 6 by grind]; exact n6
  · intro h; apply n3
    exact sq_scale 2 3 (by decide) (by rw [show (2 : Rat) * 2 * 3 = 2 * 6 by grind]; exact h)
  · intro h; apply n2
    exact sq_scale 3 2 (by decide) (by rw [show (3 : Rat) * 3 * 2 = 3 * 6 by grind]; exact h)

/-! ## 3. Robinson's form -/

/-- `φ(A, B, K)`: `2 + A B K² + B Z²` is a value of `X² + A Y²` for some `Z`. -/
def phi (A B K : Rat) : Prop := ∃ X Y Z : Rat, 2 + A * B * K * K + B * Z * Z = X * X + A * Y * Y

/-- Robinson's formula. -/
def RobinsonSet (q : Rat) : Prop :=
  ∀ A B : Rat, (phi A B 0 ∧ ∀ m : Rat, phi A B m → phi A B (m + 1)) → phi A B q

theorem phi_neg (A B K : Rat) (h : phi A B K) : phi A B (-K) := by
  obtain ⟨X, Y, Z, e⟩ := h
  exact ⟨X, Y, Z, by grind⟩

theorem nat_robinson (n : Nat) : RobinsonSet (n : Rat) := by
  intro A B ⟨h0, hs⟩
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have := hs _ ih
    rwa [show ((k : Rat) + 1) = ((k + 1 : Nat) : Rat) by push_cast; rfl] at this

/-- **Every integer satisfies Robinson's formula.** -/
theorem int_robinson (n : Int) : RobinsonSet (n : Rat) := by
  intro A B hyp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · have := nat_robinson k A B hyp
    rwa [show ((k : Int) : Rat) = (k : Rat) by rfl]
  · have := phi_neg A B _ (nat_robinson k A B hyp)
    rwa [show (((-(k : Int)) : Int) : Rat) = -(k : Rat) by push_cast; rfl]

/-- **Cited** (J. Robinson, *Definability and decision problems in arithmetic*, J. Symbolic Logic
14 (1949) 98–114, the definition of `ℤ` in `ℚ`; the proof uses the Hasse–Minkowski theorem and
quadratic reciprocity): every rational satisfying the formula is an integer. -/
def RobinsonHard : Prop := ∀ q : Rat, RobinsonSet q → ∃ n : Int, q = n

/-- **With the cited half, Robinson's quadratic-form formula defines exactly `ℤ` in `ℚ`.** -/
theorem robinson_defines_Z (h : RobinsonHard) (q : Rat) : RobinsonSet q ↔ ∃ n : Int, q = n :=
  ⟨h q, fun ⟨n, e⟩ => e ▸ int_robinson n⟩

end ObeliskV6.Forms.GodelBridge
