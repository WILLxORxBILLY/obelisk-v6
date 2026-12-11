import ObeliskV6.Bridges.ConeQuaternionMemory
import ObeliskV6.Bridges.Games.CHSHDefect
import ObeliskV6.Bridges.PortSquareClass

/-!
# Join: the memory invariant `𝓘` of two dualities is the square class of their sum

Lean core only, over `ℚ`. Joins `Forms.SquareClass` (`T.sq`, `IsSquare`, `port_iff_square`,
`escape_iff_not_square`) and `Bridges.PortSquareClass` (`tracelessPart`, `no_kept_line`) to
`Bridges.Information.MemoryInvariant` (`IsDuality`, `inv`, `sqc`), closing area pair `3–6`.

**The stated choice:** two dualities `A, B` (`IsDuality`: traceless, `A² = B² = I`) are compared
through their sum `A + B`, commutator `[A, B]`, and loop product `A B`, each read through
`PortSquareClass.tracelessPart`.

**Proved.**
* `sum_sq_is_inv`: for any two dualities `A, B` with `g(A, B) ≠ 1`, `A + B` is traceless and
  `(tracelessPart (A + B)).sq = 𝓘(A, B)`.
* `comm_sq_is_sqc`, `loop_sq_is_quarter_sqc`: `(tracelessPart [A, B]).sq = sqc(A, B) = 𝓘(𝓘 − 4)`
  and `4 · (tracelessPart (A B)).sq = 𝓘(𝓘 − 4)`.
* `sum_port_iff_inv_square`, `sum_escape_iff_inv_not_square`: `A + B` has a port over `ℚ` iff
  `𝓘(A, B)` is a rational square, and defeats every self-description of directions (`Diagonal.Escape`)
  iff `𝓘(A, B)` is not a rational square.
* `s3_sum_has_port`: at the `S₃` optimum `(t23, t13)` (`𝓘 = 1 = 1²`), `t23 + t13` has a rational port.
* `rat_two_not_square`, `q8_mirror_escapes`: no rational squares to `2`; at the `Q₈` pair `(tX, tZ)`
  (`𝓘 = 2`), the Hadamard mirror `tX + tZ = [[1, 1], [1, −1]]` has no rational port and defeats every
  rational self-description.
* `elliptic_loop_keeps_no_line`: strictly inside the elliptic window `0 < 𝓘(A, B) < 4`,
  `(tracelessPart (A B)).sq < 0`, and the loop `A B` keeps no rational line.

Not built here: square-class classification over `ℚ(√2)` where `tX + tZ` acquires ports.
-/

namespace ObeliskV6.Bridges.MemorySquareClass

open Obelisk.ExteriorField
open ObeliskV6.Forms
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Bridges.PortStabiliser
open ObeliskV6.Bridges.PortSquareClass
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.ConeQuaternionMemory

/-- **The square of `A + B` is `𝓘(A, B)`.** -/
theorem sum_sq_is_inv {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) (hg : g A B ≠ 1) :
    (tracelessPart (add A B)).sq = inv A B := by
  rw [duality_inv hA hB hg]
  have t1 := hA.traceless; have s1 := hA.square
  have t2 := hB.traceless; have s2 := hB.square
  simp only [tracelessPart, T.sq, add, g, trace, M2.mul]
  grind

/-- **The square of `[A, B]` is `sqc(A, B) = 𝓘(𝓘 − 4)`.** -/
theorem comm_sq_is_sqc {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) (hg : g A B ≠ 1) :
    (tracelessPart (comm A B)).sq = sqc A B ∧ sqc A B = inv A B * (inv A B - 4) := by
  refine ⟨?_, duality_sqc hA hB hg⟩
  have t1 := hA.traceless; have t2 := hB.traceless
  simp only [tracelessPart, T.sq, comm, sub, sqc, ObeliskV6.Forms.HarmonicQuadruple.det, M2.mul]
  grind

/-- **Four times the square of `tracelessPart (A B)` is `𝓘(𝓘 − 4)`.** -/
theorem loop_sq_is_quarter_sqc {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (hg : g A B ≠ 1) :
    (tracelessPart (A.mul B)).sq * 4 = inv A B * (inv A B - 4) := by
  rw [sq_disc (A.mul B) (by decide), ← duality_sqc hA hB hg, duality_sqc_g hA hB]
  have t1 := hA.traceless; have s1 := hA.square
  have t2 := hB.traceless; have s2 := hB.square
  simp only [g, trace, M2.mul]
  grind

/-- **`A + B` has a rational port exactly when `𝓘(A, B)` is a rational square.** -/
theorem sum_port_iff_inv_square {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (hg : g A B ≠ 1) :
    (∃ u w : Rat, IsPort (tracelessPart (add A B)) u w) ↔ IsSquare (inv A B) := by
  rw [port_iff_square _ (by decide), sum_sq_is_inv hA hB hg]

/-- **`A + B` defeats every rational self-description of directions iff `𝓘(A, B)` is not a square.** -/
theorem sum_escape_iff_inv_not_square {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (hg : g A B ≠ 1) :
    Diagonal.Escape SameDir (act (tracelessPart (add A B))) ↔ ¬ IsSquare (inv A B) := by
  rw [escape_iff_not_square _ (by decide), sum_sq_is_inv hA hB hg]

/-- At the `S₃` optimum `(t23, t13)` (`𝓘 = 1`), `t23 + t13` has a rational port. -/
theorem s3_sum_has_port :
    ∃ u w : Rat, IsPort (tracelessPart (add t23 t13)) u w := by
  have hg : g t23 t13 ≠ 1 := by rw [transpositions_inv.1]; decide +kernel
  rw [sum_port_iff_inv_square transpositions_dualities.1 transpositions_dualities.2 hg,
    transpositions_inv.2]
  exact ⟨1, by grind⟩

/-- `2` is not a square in `ℚ` (from `CHSHDefect.rat_sq_ne_eight`). -/
theorem rat_two_not_square : ¬ IsSquare (2 : Rat) := by
  rintro ⟨s, hs⟩
  have h8 : (2 * s) * (2 * s) = 8 := by grind
  exact ObeliskV6.Bridges.Games.CHSHDefect.rat_sq_ne_eight (2 * s) h8

/-- At the `Q₈` pair `(tX, tZ)` (`𝓘 = 2`), the Hadamard mirror `tX + tZ` has no rational port and
defeats every self-description of directions over `ℚ`. -/
theorem q8_mirror_escapes :
    (¬ ∃ u w : Rat, IsPort (tracelessPart (add tX.matrix tZ.matrix)) u w) ∧
      Diagonal.Escape SameDir (act (tracelessPart (add tX.matrix tZ.matrix))) := by
  have hg : g tX.matrix tZ.matrix ≠ 1 := by rw [g_tX_tZ]; decide
  rw [sum_port_iff_inv_square tX_duality tZ_duality hg,
    sum_escape_iff_inv_not_square tX_duality tZ_duality hg, q8_memory.2.1]
  exact ⟨rat_two_not_square, rat_two_not_square⟩

/-- **Strictly inside `0 < 𝓘 < 4`, the loop `A B` keeps no rational line.** -/
theorem elliptic_loop_keeps_no_line {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (hg : g A B ≠ 1) (h0 : 0 < inv A B) (h4 : inv A B < 4) :
    (tracelessPart (A.mul B)).sq < 0 ∧
      ∀ p : Port Rat, (p.u ≠ 0 ∨ p.v ≠ 0) → ¬ Keeps (A.mul B) p := by
  have hprod : 0 < inv A B * (4 - inv A B) := Rat.mul_pos h0 (by grind)
  have h4sq := loop_sq_is_quarter_sqc hA hB hg
  have hneg : (tracelessPart (A.mul B)).sq < 0 := by grind
  refine ⟨hneg, fun p hp => ?_⟩
  exact no_kept_line (A.mul B) (by decide) (rat_negative_not_square _ hneg) p hp

end ObeliskV6.Bridges.MemorySquareClass
