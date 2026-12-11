import ObeliskV6.Forms.SquareClass
import ObeliskV6.Forms.SharedPort
import ObeliskV6.Forms.ComplexChange
import ObeliskV6.Bridges.PortNotions

/-!
# Join: `SharesOne` over `ℚ` and over `ℚ(i)` is one predicate over a field

Lean core only. Joins `Forms.SharedPort` (over `ℚ`) and `Forms.ComplexChange` (over `ℚ(i)`, the
type `GQ`) through `Forms.SquareClass`, which works over any field.

**Proved.**
* `SharesOne`: over any field `F`, two traceless matrices share exactly one port. They have a
  common port, and some port of the first is not fixed by the second.
* `sharedPort_iff`: `SharedPort.SharesOne A B` is `SharesOne` over `ℚ` of the same matrices.
* `complexChange_iff`: `ComplexChange.SharesOne A B` is `SharesOne` over `GQ` of the same matrices.
* `complex_of_rational`: a rational pair that shares one port over `ℚ` shares one over `ℚ(i)`, with
  the same ports.

There is no choice here: each matrix is sent to the matrix with the same three entries.
-/

namespace ObeliskV6.Bridges.SharesOneField

open ObeliskV6.Forms

variable {F : Type} [Lean.Grind.Field F]

/-- Over any field: `A` and `B` share exactly one port. -/
def SharesOne (A B : SquareClass.T F) : Prop :=
  (∃ u w, SquareClass.IsPort A u w ∧ SquareClass.IsPort B u w) ∧
    ∃ u w, SquareClass.IsPort A u w ∧ ¬ B.fixPoly u w = 0

/-- A complex traceless matrix as a matrix over the field `GQ`. -/
def ofCT (A : ComplexChange.CT) : SquareClass.T Gauss.GQ := ⟨A.a, A.b, A.c⟩

theorem sharedPort_iff (A B : Traceless.Traceless) :
    SharedPort.SharesOne A B ↔
      SharesOne (PortNotions.toClass A) (PortNotions.toClass B) := Iff.rfl

theorem complexChange_iff (A B : ComplexChange.CT) :
    ComplexChange.SharesOne A B ↔ SharesOne (ofCT A) (ofCT B) := Iff.rfl

theorem complex_of_rational (A B : Traceless.Traceless) (h : SharedPort.SharesOne A B) :
    ComplexChange.SharesOne (PortNotions.toComplex A) (PortNotions.toComplex B) := by
  obtain ⟨⟨u, w, hA, hB⟩, ⟨u', w', hA', hB'⟩⟩ := h
  refine ⟨⟨Gauss.GQ.ofRat u, Gauss.GQ.ofRat w, (PortNotions.complex_iff_shared A u w).mpr hA,
    (PortNotions.complex_iff_shared B u w).mpr hB⟩,
    ⟨Gauss.GQ.ofRat u', Gauss.GQ.ofRat w', (PortNotions.complex_iff_shared A u' w').mpr hA', ?_⟩⟩
  rw [PortNotions.fix_cast]
  exact fun e => hB' ((PortNotions.ofRat_zero _).mp e)

end ObeliskV6.Bridges.SharesOneField
