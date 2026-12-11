import Obelisk.ExteriorField
import ObeliskV6.Forms.ComplexChange
import ObeliskV6.Forms.SharedPort
import ObeliskV6.Forms.SquareClass

/-!
# Join: the four port notions are one

Lean core only. Joins `Obelisk.ExteriorField` (a port is a direction `(u, v)`, and
`bracket`) to `Forms.Traceless`, `Forms.SharedPort`, `Forms.SquareClass` and
`Forms.ComplexChange`.

**The stated choice:** `Traceless.app` sends the direction `(u, w)` to `A · (u, w)`.
A port of `A` is a nonzero direction fixed by that map, read by the bracket.

**Proved.**
* `class_is_bracket`: over any field, `SquareClass.IsPort` is “nonzero, and the bracket
  with `A · v` vanishes”.
* `shared_is_bracket`: `SharedPort.Port` over `ℚ` is that statement for a traceless matrix.
* `complex_is_bracket`: `ComplexChange.Port` over `ℚ(i)` is the same statement.
* `class_iff_shared`, `complex_iff_shared`: on a rational traceless matrix and a rational
  vector, the three predicates agree. `act` is the map of ports.

Not built here: `SharesOne` over the two fields as one predicate.
-/

namespace ObeliskV6.Bridges.PortNotions

open Obelisk.ExteriorField
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Gauss

variable {F : Type} [Lean.Grind.Field F]

theorem class_is_bracket (A : ObeliskV6.Forms.SquareClass.T F) (u w : F) :
    ObeliskV6.Forms.SquareClass.IsPort A u w ↔
      (u ≠ 0 ∨ w ≠ 0) ∧
        bracket (⟨u, w⟩ : Port F) ⟨(A.app u w).1, (A.app u w).2⟩ = 0 := by
  simp only [ObeliskV6.Forms.SquareClass.IsPort, ObeliskV6.Forms.SquareClass.T.fixPoly,
    ObeliskV6.Forms.SquareClass.T.app, bracket]
  constructor <;> intro h <;> grind

def act (A : Traceless) (p : Port Rat) : Port Rat :=
  ⟨(A.app p.u p.v).1, (A.app p.u p.v).2⟩

theorem shared_is_bracket (A : Traceless) (u w : Rat) :
    ObeliskV6.Forms.SharedPort.Port A u w ↔
      (u ≠ 0 ∨ w ≠ 0) ∧ bracket (⟨u, w⟩ : Port Rat) (act A ⟨u, w⟩) = 0 := by
  simp only [ObeliskV6.Forms.SharedPort.Port, act, Traceless.fixPoly, Traceless.app, bracket]
  constructor <;> intro h <;> grind

def toClass (A : Traceless) : ObeliskV6.Forms.SquareClass.T Rat := ⟨A.a, A.b, A.c⟩

theorem class_iff_shared (A : Traceless) (u w : Rat) :
    ObeliskV6.Forms.SquareClass.IsPort (toClass A) u w ↔
      ObeliskV6.Forms.SharedPort.Port A u w := by
  simp only [ObeliskV6.Forms.SquareClass.IsPort, ObeliskV6.Forms.SquareClass.T.fixPoly, toClass,
    ObeliskV6.Forms.SharedPort.Port, Traceless.fixPoly]

def toComplex (A : Traceless) : ObeliskV6.Forms.ComplexChange.CT :=
  ⟨GQ.ofRat A.a, GQ.ofRat A.b, GQ.ofRat A.c⟩

theorem ofRat_zero (q : Rat) : GQ.ofRat q = 0 ↔ q = 0 := by
  simp only [GQ.ofRat, GQ.ext_iff]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨by rw [h]; rfl, rfl⟩

theorem ofRat_mul (x y : Rat) : GQ.ofRat x * GQ.ofRat y = GQ.ofRat (x * y) := by
  ext <;> simp [GQ.ofRat] <;> grind

theorem ofRat_sub (x y : Rat) : GQ.ofRat x - GQ.ofRat y = GQ.ofRat (x - y) := by
  ext <;> simp [GQ.ofRat] <;> grind

theorem ofRat_two : (2 : GQ) = GQ.ofRat 2 := by
  ext <;> rfl

theorem fix_cast (A : Traceless) (u w : Rat) :
    (toComplex A).fixPoly (GQ.ofRat u) (GQ.ofRat w) = GQ.ofRat (A.fixPoly u w) := by
  simp only [toComplex, ObeliskV6.Forms.ComplexChange.CT.fixPoly, Traceless.fixPoly]
  rw [ofRat_mul u u, ofRat_mul w w, ofRat_mul u w, ofRat_two]
  rw [ofRat_mul 2 A.a, ofRat_mul (2 * A.a) (u * w), ofRat_mul A.c (u * u), ofRat_mul A.b (w * w)]
  rw [ofRat_sub, ofRat_sub]

theorem complex_is_bracket (A : ObeliskV6.Forms.ComplexChange.CT) (u w : GQ) :
    ObeliskV6.Forms.ComplexChange.Port A u w ↔
      (u ≠ 0 ∨ w ≠ 0) ∧
        bracket (⟨u, w⟩ : Port GQ) ⟨(A.app u w).1, (A.app u w).2⟩ = 0 := by
  simp only [ObeliskV6.Forms.ComplexChange.Port, bracket]
  constructor
  · rintro ⟨hv, hf⟩
    refine ⟨hv, ?_⟩
    rw [ObeliskV6.Forms.ComplexChange.fixPoly_wedge] at hf
    simpa using hf
  · rintro ⟨hv, hb⟩
    refine ⟨hv, ?_⟩
    rw [ObeliskV6.Forms.ComplexChange.fixPoly_wedge]
    simpa using hb

theorem complex_iff_shared (A : Traceless) (u w : Rat) :
    ObeliskV6.Forms.ComplexChange.Port (toComplex A) (GQ.ofRat u) (GQ.ofRat w) ↔
      ObeliskV6.Forms.SharedPort.Port A u w := by
  simp only [ObeliskV6.Forms.ComplexChange.Port, ObeliskV6.Forms.SharedPort.Port]
  constructor
  · rintro ⟨hv, hf⟩
    refine ⟨?_, ?_⟩
    · rcases hv with h | h
      · exact Or.inl (fun hu => h ((ofRat_zero u).mpr hu))
      · exact Or.inr (fun hw => h ((ofRat_zero w).mpr hw))
    · rw [fix_cast] at hf
      exact (ofRat_zero _).mp hf
  · rintro ⟨hv, hf⟩
    refine ⟨?_, ?_⟩
    · rcases hv with h | h
      · exact Or.inl (fun hz => h ((ofRat_zero u).mp hz))
      · exact Or.inr (fun hz => h ((ofRat_zero w).mp hz))
    · rw [fix_cast]
      exact (ofRat_zero _).mpr hf

end ObeliskV6.Bridges.PortNotions
