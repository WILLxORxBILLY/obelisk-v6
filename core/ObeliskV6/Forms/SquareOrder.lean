import ObeliskV6.Forms.SquareClass

/-!
# Forms — order from squares: the ordered invariants follow from three rules about squares

Lean core only. `ObeliskV6.Forms.SquareClass` showed that over any field the port layer is decided
by squares. Here the order itself is **derived** from squares. Over a field `F`, take three rules:

* (S1) a sum of squares is a square;
* (S2) for every `x`, `x` or `−x` is a square;
* (S3) `−1` is not a square.

Define `x ≤ y` as "`y − x` is a square". Then:

* `le_refl`, `le_trans`, `le_antisymm`, `le_total`, `add_le_add_right`, `mul_nonneg`: it is a total
  order compatible with addition and multiplication by nonnegatives (an ordered field);
  `two_ne_zero` holds automatically.
* **`port_iff_nonneg`: an element has a port exactly when `0 ≤ A²`**, and
  **`no_port_iff_neg`: it has none exactly when `A² < 0`**. So the sign trichotomy of the locked
  invariants (interior `A² < 0`, boundary `A² = 0`, exterior `A² > 0`) is the square trichotomy of
  `SquareClass`, read in the order the squares define. `escape_iff_neg`: the diagonal argument is
  defeated exactly by the elements with `A² < 0`.

**Which ordered fields this covers, exactly.** `rat_agree_iff`: in `ℚ`, "port ⇔ `0 ≤ A²` for every
element" holds exactly when every nonnegative rational is a square; `rat_disagree`: it fails, at
`A = [[0, 3], [1, 0]]`, which has `A² = 3 > 0` and no rational port; `rat_S2_fails`: (S2) fails at
`3`. So over `ℚ` the order is an extra datum and the squares are strictly finer; over a field
obeying (S1)–(S3) (`ℝ`, the real algebraic numbers, the constructible reals) the order **is** the
squares and adds nothing to the port layer. (It does not make the first-order theory decidable: the
constructible reals obey (S1)–(S3) and have an undecidable theory, Mazur–Rubin–Shlapentokh 2024;
decidability of `ℝ` comes from real closure, Tarski.)

So the invariants' "ordered commutative ring" can be replaced by "a field and three rules about its
squares", with the same port structure, light cone (`J`) and diagonal. That a field whose squares
are the nonnegatives of an ordering has exactly one ordering is classical (Euclidean fields;
Artin–Schreier 1927 on real fields); what is shown here is that the ports, `J` and the diagonal of
the invariants need nothing more.
-/
namespace ObeliskV6.Forms.SquareOrder

open Lean.Grind
open ObeliskV6.Forms.SquareClass

variable {F : Type} [Field F]

/-- The three rules about squares. -/
structure SquareRules (F : Type) [Field F] : Prop where
  add : ∀ x y : F, IsSquare x → IsSquare y → IsSquare (x + y)
  total : ∀ x : F, IsSquare x ∨ IsSquare (-x)
  neg_one : ¬ IsSquare (-1 : F)

/-- The order the squares define. -/
def Le (x y : F) : Prop := IsSquare (y - x)

def Lt (x y : F) : Prop := Le x y ∧ x ≠ y

variable (R : SquareRules F)
include R

theorem two_ne_zero : (2 : F) ≠ 0 := by
  intro h
  apply R.neg_one
  exact ⟨1, by grind⟩

/-- A square whose negative is a square is zero. -/
theorem square_antisymm (x : F) (h1 : IsSquare x) (h2 : IsSquare (-x)) : x = 0 := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, ht⟩ := h2
  by_cases hs : s = 0
  · rw [hs]; grind
  · exfalso
    apply R.neg_one
    refine ⟨t * s⁻¹, ?_⟩
    have : t * s⁻¹ * (t * s⁻¹) = (t * t) * (s * s)⁻¹ := by grind
    rw [this, ← ht]
    have hss : s * s ≠ 0 := by
      intro z; rcases mul_eq_zero' z with z | z <;> exact hs z
    grind

omit R in
theorem le_refl (x : F) : Le x x := ⟨0, by grind⟩

theorem le_trans {x y z : F} (h1 : Le x y) (h2 : Le y z) : Le x z := by
  have := R.add _ _ h2 h1
  simp only [Le] at *
  have e : z - y + (y - x) = z - x := by grind
  rwa [e] at this

theorem le_antisymm {x y : F} (h1 : Le x y) (h2 : Le y x) : x = y := by
  simp only [Le] at *
  have e : x - y = -(y - x) := by grind
  rw [e] at h2
  have := square_antisymm R _ h1 h2
  grind

theorem le_total (x y : F) : Le x y ∨ Le y x := by
  rcases R.total (y - x) with h | h
  · exact Or.inl h
  · right; simp only [Le]
    have e : x - y = -(y - x) := by grind
    rw [e]; exact h

omit R in
theorem add_le_add_right {x y : F} (h : Le x y) (z : F) : Le (x + z) (y + z) := by
  simp only [Le] at *
  have e : y + z - (x + z) = y - x := by grind
  rw [e]; exact h

omit R in
theorem mul_nonneg {x y : F} (hx : Le 0 x) (hy : Le 0 y) : Le 0 (x * y) := by
  simp only [Le] at *
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨s * t, by grind⟩

/-- **An element has a port exactly when `0 ≤ A²`.** -/
theorem port_iff_nonneg (A : T F) : (∃ u w : F, IsPort A u w) ↔ Le 0 A.sq := by
  rw [port_iff_square A (two_ne_zero R)]
  simp only [Le]
  have e : A.sq - 0 = A.sq := by grind
  rw [e]

/-- **It has no port exactly when `A² < 0`.** -/
theorem no_port_iff_neg (A : T F) : (¬ ∃ u w : F, IsPort A u w) ↔ Lt A.sq 0 := by
  rw [port_iff_nonneg R]
  constructor
  · intro h
    rcases le_total R 0 A.sq with h1 | h1
    · exact absurd h1 h
    · exact ⟨h1, fun e => h (by rw [e]; exact le_refl _)⟩
  · rintro ⟨h1, h2⟩ h3
    exact h2 (le_antisymm R h1 h3)

/-- **The diagonal is defeated exactly by the elements with `A² < 0`.** -/
theorem escape_iff_neg (A : T F) : Diagonal.Escape SameDir (act A) ↔ Lt A.sq 0 := by
  rw [escape_iff_not_square A (two_ne_zero R), ← no_port_iff_neg R, port_iff_square A (two_ne_zero R)]

omit R

/-! ## `ℚ`: the order is an extra datum -/

/-- **In `ℚ`, ports agree with the sign of `A²` for every element exactly when every
nonnegative rational is a square.** -/
theorem rat_agree_iff :
    (∀ A : T Rat, (∃ u w : Rat, IsPort A u w) ↔ 0 ≤ A.sq) ↔ ∀ x : Rat, 0 ≤ x → IsSquare x := by
  constructor
  · intro h x hx
    have := (h ⟨0, x, 1⟩).mpr (by simp only [T.sq]; grind)
    rw [port_iff_square _ (by decide)] at this
    simp only [T.sq] at this
    obtain ⟨s, hs⟩ := this
    exact ⟨s, by grind⟩
  · intro h A
    rw [port_iff_square A (by decide)]
    constructor
    · rintro ⟨s, hs⟩; rw [hs]; exact ObeliskV6.Forms.BinaryForm.sq_nn s
    · exact h A.sq

/-- **It fails**: `[[0, 3], [1, 0]]` has `A² = 3 > 0` and no rational port. -/
theorem rat_disagree :
    (⟨0, 3, 1⟩ : T Rat).sq = 3 ∧ (0 : Rat) < 3 ∧ ¬ ∃ u w : Rat, IsPort (⟨0, 3, 1⟩ : T Rat) u w := by
  refine ⟨by simp only [T.sq]; grind, by decide, ?_⟩
  rw [port_iff_square _ (by decide)]
  have : (⟨0, 3, 1⟩ : T Rat).sq = 3 := by simp only [T.sq]; grind
  rw [this]
  exact rat_three_not_square

/-- **(S2) fails in `ℚ` at `3`.** -/
theorem rat_S2_fails : ¬ (IsSquare (3 : Rat) ∨ IsSquare (-3 : Rat)) := by
  rintro (h | ⟨s, hs⟩)
  · exact rat_three_not_square h
  · have := ObeliskV6.Forms.BinaryForm.sq_nn s
    grind

end ObeliskV6.Forms.SquareOrder
