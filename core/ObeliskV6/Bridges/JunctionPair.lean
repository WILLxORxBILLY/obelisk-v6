import ObeliskV6.Forms.CodePair
import ObeliskV6.Forms.PortCrossRatio
import ObeliskV6.Bridges.SignedWords

/-!
# Join: the junction labels of two gapped boundaries are the two dualities

Lean core only. Joins `Forms.CodePair` (two gapped spin boundaries of `(ℤ/4)⁴`, `gtvw` and
`enriques`, whose junction labels `x = 0011` and `z = 0202` have `β(x, z) = 2`) to the two swaps
of the harmonic quadruple (`Forms.HarmonicQuadruple`, `Forms.PortCrossRatio`).

**Stated choice.** The junction's two labels are realised on the two-dimensional space of the
annulus by `x ↦ X` and `z ↦ Z` (the clock–shift pair at order 2). Nothing else is chosen.

**Proved.**
* `junction_phase`: the phase `(−1)^{β(x, z)/2}` of the two labels is `−1`, and it is the phase
  between `XZ` and `ZX`; it is also the commutator sign `ω(a, b) − ω(b, a)` of the swap
  multiplier (`Bridges.SignedWords.omega`) on the two generators.
* `junction_ports`: the label `x` (in `enriques`) is realised by the exterior element whose ports
  are both and neither; the label `z` (in `gtvw`) by the one whose ports are is and is not. The
  four ports have cross-ratio `−1`, the two labels share no port, and their commutator `2XZ` is an
  interior element.

So, under the realisation above, each of the two boundaries of the annulus carries one duality,
and the four distinctions are the four ports of the junction. The Ramond sign of
`Forms.RamondSign` is not joined here.
-/
namespace ObeliskV6.Bridges.JunctionPair

open ObeliskV6.Forms.HarmonicQuadruple (X Z bracket infty one pt)
open ObeliskV6.Forms.PortCrossRatio
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless

theorem junction_phase :
    ObeliskV6.Forms.CodePair.beta [0, 0, 1, 1] [0, 2, 0, 2] / 2 = 1 ∧
      X.mul Z = (Z.mul X).neg ∧
      (ObeliskV6.Bridges.SignedWords.omega (true, false) (false, true) -
        ObeliskV6.Bridges.SignedWords.omega (false, true) (true, false)) % 2 = 1 := by
  refine ⟨?_, ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute, ?_⟩
  · have := ObeliskV6.Forms.CodePair.labels_anticommute.2.2.2.2
    rw [this]
  · decide

theorem junction_ports :
    ObeliskV6.Forms.CodePair.enriques.contains [0, 0, 1, 1] = true ∧
      ObeliskV6.Forms.CodePair.gtvw.contains [0, 2, 0, 2] = true ∧
      Xt.matrix = ObeliskV6.Forms.HarmonicQuadruple.toRat X ∧
      Zt.matrix = ObeliskV6.Forms.HarmonicQuadruple.toRat Z ∧
      (∀ u w, Xt.fixPoly u w = 0 ↔ bracket one (u, w) = 0 ∨ bracket (pt (-1)) (u, w) = 0) ∧
      (∀ u w, Zt.fixPoly u w = 0 ↔
        bracket ObeliskV6.Forms.HarmonicQuadruple.zero (u, w) = 0 ∨ bracket infty (u, w) = 0) ∧
      crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero infty one (pt (-1)) = -1 ∧
      (comm Xt Zt).sq < 0 := by
  obtain ⟨h1, -, h3, -, -⟩ := ObeliskV6.Forms.CodePair.labels_anticommute
  refine ⟨h1, h3, Xt_matrix, Zt_matrix, ports_X, ports_Z, distinctions_cross_ratio, ?_⟩
  rw [comm_XZ.2.1]; decide

end ObeliskV6.Bridges.JunctionPair
