import ObeliskV6.Bridges.Information.MemoryInvariant
import ObeliskV6.Bridges.Information.PortCost
import ObeliskV6.Bridges.SelfDualHolonomy

/-!
# Join: the memory invariant is two plus the trace of the loop's holonomy

Lean core only. Joins `Bridges.Information.MemoryInvariant` (for two dualities,
`𝓘 = 2(1 + g)` and `g = tr(AB)/2`) to `Bridges.SelfDualHolonomy` (the matrix of a
linear map of ports).

**The stated choice:** a rational matrix is read as a Gaussian matrix with imaginary
part `0`, and the loop of the two ports is the matrix product `AB`.

**Proved.**
* `memory_is_holonomy`: for two traceless involutions with `g ≠ 1`, the port map of
  `AB` has holonomy matrix `AB`, the loop acts as that product, and
  `𝓘 = 2 + tr(AB)`.

Not built here: `𝓘 = 4 cos²(φ/2)` for a rotation by `φ`.
-/

namespace ObeliskV6.Bridges.MemoryHolonomy

open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.PortCost
open ObeliskV6.Bridges.SelfDualHolonomy
open ObeliskV6.Bridges.SharedPortMemory
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless

/-- A rational matrix as a Gaussian matrix with imaginary part `0`. -/
def embed (M : M2 Rat) : M2 GQ :=
  ⟨GQ.ofRat M.a, GQ.ofRat M.b, GQ.ofRat M.c, GQ.ofRat M.d⟩

theorem memory_is_holonomy (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (hg : g A.matrix B.matrix ≠ 1) :
    mat (app (embed (A.matrix.mul B.matrix))) = embed (A.matrix.mul B.matrix) ∧
      (∀ v, loop (ap A) (ap B) v = mv (A.matrix.mul B.matrix) v) ∧
      inv A.matrix B.matrix =
        2 + (embed (A.matrix.mul B.matrix)).a.re + (embed (A.matrix.mul B.matrix)).d.re := by
  have hA' : IsDuality A.matrix := matrix_duality A hA
  have hB' : IsDuality B.matrix := matrix_duality B hB
  have hinv := duality_inv hA' hB' hg
  refine ⟨?_, ?_, ?_⟩
  · simpa [embed] using mat_app (embed (A.matrix.mul B.matrix))
  · intro v
    exact loop_mv A B v
  · rw [hinv]
    simp only [g, trace, embed, GQ.ofRat]
    grind

end ObeliskV6.Bridges.MemoryHolonomy
