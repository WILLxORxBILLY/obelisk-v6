import ObeliskV6.Forms.Diagonal

/-!
# Forms — order is not needed: ports, `J` and the diagonal are decided by squares in any field

Lean core only. Every statement below is over an arbitrary field `F` (`Lean.Grind.Field`) in which
`2 ≠ 0`; no order is assumed. A traceless element is `[[a, b], [c, −a]]`, `A² = sq A · I` with
`sq A = a² + bc`, and its ports are the nonzero `(u, w)` with `(u, w) ∧ A(u, w) = 0`.

**The reduction.** The locked invariants (`Obelisk/Primitives.lean`) are stated over an ordered
ring, and the three strata are read by the sign of `A²`. Here the same port structure is derived
with **no order**: only the field operations and the distinction *square / not a square*.

* `wedge_square`: the identity `(c u − a w)² = sq A · w² + c · fixPoly A u w`. It is the whole
  argument: at a port, `sq A` is the square of `(c u − a w)/w`.
* **`port_iff_square`: `A` has a port exactly when `sq A` is a square in `F`.** Interior (no port)
  is *not a square*; boundary is *zero*; exterior with ports is *a nonzero square*.
* `J_port_iff`: the specific quarter turn `J` (`J² = −1`) has a port exactly when `−1` is a square
  in `F`. More generally, a port-free traceless element exists in `F` iff `F×/(F×)² ≠ {1}` (not
  only when `−1` is a non-square: e.g. over `ℚ(i)`, `−1 = i²` is a square, yet `A = [[0, i], [1, 0]]`
  has `A² = i I` and no port because `i` is not a square in `ℚ(i)`; see `Forms.NoRationalPort`).
* **`escape_iff_not_square`: the diagonal argument of `Diagonal` holds over `F`**: `A` defeats every
  self-description of directions exactly when `sq A` is not a square.
* **Order is the special case** (`rat_negative_not_square`, `rat_instance`): in `ℚ` a negative
  number is never a square, so every element with `A² < 0` has no port and defeats every
  self-description; `ℚ` is one instance of the general theorems. Over `ℚ` the square classes are
  finer than the sign: a positive non-square (e.g. `3`) gives an exterior element with no rational
  port, which is `NoRationalPort` and `Diagonal.exterior_rational_escape`. So the sign trichotomy is
  what the square trichotomy becomes when every positive element is a square.

What this does not yet do: restate the cells and setpoints of `Primitives.lean` over a field; the
reduction here covers the port layer (`Forms`), where ports, `J`, and the diagonal live.
-/
namespace ObeliskV6.Forms.SquareClass

open Lean.Grind

variable {F : Type} [Field F]

/-- `[[a, b], [c, −a]]` over `F`. -/
structure T (F : Type) where
  a : F
  b : F
  c : F

namespace T

def sq (A : T F) : F := A.a * A.a + A.b * A.c

/-- `(u, w) ∧ A(u, w)`. -/
def fixPoly (A : T F) (u w : F) : F := A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)

def app (A : T F) (u w : F) : F × F := (A.a * u + A.b * w, A.c * u - A.a * w)

end T

/-- A port: a nonzero vector whose direction `A` keeps. -/
def IsPort (A : T F) (u w : F) : Prop := (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0

def IsSquare (x : F) : Prop := ∃ s : F, x = s * s

theorem mul_eq_zero' {x y : F} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  refine Classical.byContradiction fun hn => ?_
  have hx : x ≠ 0 := fun e => hn (Or.inl e)
  have hy : y ≠ 0 := fun e => hn (Or.inr e)
  have : y = x⁻¹ * (x * y) := by grind
  rw [h] at this
  exact hy (by grind)

/-- **The identity.** `(c u − a w)² = sq A · w² + c · fixPoly A u w`. -/
theorem wedge_square (A : T F) (u w : F) :
    (A.c * u - A.a * w) * (A.c * u - A.a * w) = A.sq * (w * w) + A.c * A.fixPoly u w := by
  simp only [T.sq, T.fixPoly]; grind

/-- At a port, `sq A` is a square. -/
theorem square_of_port (A : T F) (u w : F) (h : IsPort A u w) : IsSquare A.sq := by
  obtain ⟨hne, hz⟩ := h
  by_cases hw : w = 0
  · -- then `u ≠ 0` and `c u² = 0`, so `c = 0` and `sq A = a²`
    have hu : u ≠ 0 := by
      rcases hne with e | e
      · exact e
      · exact absurd hw e
    have h1 : A.c * (u * u) = 0 := by simp only [T.fixPoly] at hz; rw [hw] at hz; grind
    have hc : A.c = 0 := by
      rcases mul_eq_zero' h1 with e | e
      · exact e
      · rcases mul_eq_zero' e with e | e <;> exact absurd e hu
    exact ⟨A.a, by simp only [T.sq]; rw [hc]; grind⟩
  · refine ⟨(A.c * u - A.a * w) * w⁻¹, ?_⟩
    have e := wedge_square A u w
    rw [hz] at e
    have hw2 : w * w ≠ 0 := by
      intro z; rcases mul_eq_zero' z with z | z <;> exact hw z
    -- `sq = (cu − aw)² / w²`
    have : A.sq = (A.c * u - A.a * w) * (A.c * u - A.a * w) * (w * w)⁻¹ := by
      rw [e]; grind
    rw [this]; grind

/-- If `sq A` is a square, `A` has a port. -/
theorem port_of_square (A : T F) (h2 : (2 : F) ≠ 0) (hs : IsSquare A.sq) :
    ∃ u w : F, IsPort A u w := by
  obtain ⟨s, hs⟩ := hs
  by_cases h1 : A.b = 0 ∧ s - A.a = 0
  · by_cases h3 : A.a = 0 ∧ A.c = 0
    · -- `A = 0`: every direction is a port
      refine ⟨1, 0, Or.inl (by grind), ?_⟩
      simp only [T.fixPoly]; rw [h1.1, h3.1, h3.2]; grind
    · refine ⟨s + A.a, A.c, ?_, ?_⟩
      · refine Classical.byContradiction fun hn => h3 ⟨?_, ?_⟩
        · have e1 : s + A.a = 0 := Classical.byContradiction fun e => hn (Or.inl e)
          have : 2 * A.a = 0 := by grind
          rcases mul_eq_zero' this with e | e
          · exact absurd e h2
          · exact e
        · exact Classical.byContradiction fun e => hn (Or.inr e)
      · simp only [T.fixPoly]; rw [h1.1]
        have : s = A.a := by grind
        rw [this]; grind
  · refine ⟨A.b, s - A.a, ?_, ?_⟩
    · refine Classical.byContradiction fun hn => h1 ⟨?_, ?_⟩
      · exact Classical.byContradiction fun e => hn (Or.inl e)
      · exact Classical.byContradiction fun e => hn (Or.inr e)
    · simp only [T.fixPoly]
      simp only [T.sq] at hs
      have : A.c * (A.b * A.b) - 2 * A.a * (A.b * (s - A.a)) - A.b * ((s - A.a) * (s - A.a)) =
          A.b * (A.a * A.a + A.b * A.c - s * s) := by grind
      rw [this, hs]; grind

/-- **`A` has a port exactly when `A²` is a square in `F`.** No order is used. -/
theorem port_iff_square (A : T F) (h2 : (2 : F) ≠ 0) :
    (∃ u w : F, IsPort A u w) ↔ IsSquare A.sq :=
  ⟨fun ⟨u, w, h⟩ => square_of_port A u w h, port_of_square A h2⟩

/-- The quarter turn. -/
def J : T F := ⟨0, -1, 1⟩

theorem J_sq : (J : T F).sq = -1 := by simp only [J, T.sq]; grind

/-- **`J` has a port exactly when `−1` is a square in `F`.** -/
theorem J_port_iff (h2 : (2 : F) ≠ 0) : (∃ u w : F, IsPort (J : T F) u w) ↔ IsSquare (-1 : F) := by
  rw [port_iff_square _ h2, J_sq]

/-! ## The diagonal argument over any field -/

/-- A direction over `F`. -/
structure Dir (F : Type) [Field F] where
  u : F
  w : F
  ne : u ≠ 0 ∨ w ≠ 0

def SameDir (d d' : Dir F) : Prop := d.u * d'.w - d.w * d'.u = 0

theorem app_ne (A : T F) (u w : F) (h : A.app u w ≠ (0, 0)) :
    (A.app u w).1 ≠ 0 ∨ (A.app u w).2 ≠ 0 := by
  refine Classical.byContradiction fun hn => h ?_
  have h1 : (A.app u w).1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
  have h2 : (A.app u w).2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
  exact Prod.ext h1 h2

open Classical in
/-- The action of `A` on directions; a direction `A` kills is left where it is. -/
noncomputable def act (A : T F) (d : Dir F) : Dir F :=
  if h : A.app d.u d.w = (0, 0) then d else ⟨(A.app d.u d.w).1, (A.app d.u d.w).2, app_ne A _ _ h⟩

theorem act_same_iff (A : T F) (d : Dir F) : SameDir (act A d) d ↔ A.fixPoly d.u d.w = 0 := by
  unfold act SameDir
  split
  · rename_i h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [T.app] at e1 e2
    simp only [T.fixPoly]
    constructor <;> intro _ <;> grind
  · simp only [T.fixPoly, T.app]
    constructor <;> intro e <;> grind

/-- **The diagonal over any field: `A` defeats every self-description of directions exactly when
`A²` is not a square.** -/
theorem escape_iff_not_square (A : T F) (h2 : (2 : F) ≠ 0) :
    Diagonal.Escape SameDir (act A) ↔ ¬ IsSquare A.sq := by
  rw [Diagonal.escape_iff_moves_all, ← port_iff_square A h2]
  constructor
  · rintro h ⟨u, w, hne, hz⟩
    exact h ⟨u, w, hne⟩ ((act_same_iff A _).mpr hz)
  · rintro h d hd
    exact h ⟨d.u, d.w, d.ne, (act_same_iff A d).mp hd⟩

/-- **`J` defeats every self-description exactly when `−1` is not a square.** -/
theorem J_escape_iff (h2 : (2 : F) ≠ 0) :
    Diagonal.Escape SameDir (act (J : T F)) ↔ ¬ IsSquare (-1 : F) := by
  rw [escape_iff_not_square _ h2, J_sq]

/-! ## Order is the special case -/

/-- In `ℚ` a negative number is not a square. -/
theorem rat_negative_not_square (x : Rat) (h : x < 0) : ¬ IsSquare x := by
  rintro ⟨s, rfl⟩
  have := ObeliskV6.Forms.BinaryForm.sq_nn s
  grind

/-- **Over `ℚ`, every element with `A² < 0` has no port and defeats every self-description**:
the ordered statement is an instance of the field statement. -/
theorem rat_instance (A : T Rat) (h : A.sq < 0) :
    (¬ ∃ u w : Rat, IsPort A u w) ∧ Diagonal.Escape SameDir (act A) := by
  have hn := rat_negative_not_square _ h
  refine ⟨fun e => hn ((port_iff_square A (by decide)).mp e), ?_⟩
  exact (escape_iff_not_square A (by decide)).mpr hn

/-- **Over `ℚ` the square classes are finer than the sign**: `3` is positive and not a square. -/
theorem rat_three_not_square : ¬ IsSquare (3 : Rat) := by
  rintro ⟨q, hq⟩
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e; apply this; exact_mod_cast e
  rw [hself] at hq
  have hR : (q.num : Rat) * q.num = 3 * ((q.den : Rat) * q.den) := by grind
  have hZ : q.num * q.num = 3 * ((q.den : Int) * q.den) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    have : ((3 : Int) : Rat) = 3 := rfl
    rw [this]; exact hR
  have := ObeliskV6.Forms.NoRationalPort.no_sqrt3 _ _ hZ
  have := q.den_nz
  omega

end ObeliskV6.Forms.SquareClass
