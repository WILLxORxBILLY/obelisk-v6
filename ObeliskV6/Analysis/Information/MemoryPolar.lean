import ObeliskV6.Analysis.Information.MemoryPolygon

/-!
# The polar of an invariant polygon is invariant under the same damped reflections

Mathlib, over `ℝ`. A reading, on the plane geometry of `Analysis.Information.MemoryPolygon`.

A convex polygon is given twice over: by vertices `V` and by edge functionals `N`
(`P = {x : ⟨n, x⟩ ≤ 1, n ∈ N}`, so `P` contains the origin in its interior); its polar
`P° = {y : ⟨y, v⟩ ≤ 1, v ∈ V}` has vertices `N` and edge functionals `V`. The damped reflection
`a·S_β` maps `P` into itself exactly when every image vertex satisfies every edge inequality,
`⟨n, a·S_β v⟩ ≤ 1` (`InvariantPair V N`).

Proved:
* `refl_symm`: `⟨n, S_β v⟩ = ⟨S_β n, v⟩`: the reflection is symmetric.
* `polar_invariant`: `InvariantPair V N ↔ InvariantPair N V`: `P` is invariant under `a·S_β`
  exactly when its polar is. So an invariant `k`-gon and its polar (also a `k`-gon) are carried by
  the same pair of gates, and vertices and edges play symmetric roles in every contact pattern:
  an image vertex on an edge of `P` is an image vertex of `P°` on an edge of `P°`.
-/

namespace ObeliskV6.Analysis.Information.MemoryPolar

open ObeliskV6.Analysis.Information.MemoryPolygon

/-- `⟨x, y⟩`. -/
def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- **The reflection is symmetric:** `⟨n, S_β v⟩ = ⟨S_β n, v⟩`. -/
theorem refl_symm (β : ℝ) (n v : ℝ × ℝ) : dot n (refl β v) = dot (refl β n) v := by
  simp only [dot, MemoryPolygon.refl]; ring

/-- Every image `a·S_β v` (`v ∈ V`) satisfies every edge inequality `⟨n, ·⟩ ≤ 1` (`n ∈ N`). -/
def InvariantPair (a β : ℝ) (V N : Set (ℝ × ℝ)) : Prop :=
  ∀ v ∈ V, ∀ n ∈ N, a * dot n (refl β v) ≤ 1

/-- **The polar is invariant exactly when the polygon is.** -/
theorem polar_invariant (a β : ℝ) (V N : Set (ℝ × ℝ)) :
    InvariantPair a β V N ↔ InvariantPair a β N V := by
  have key : ∀ x y : ℝ × ℝ, dot x (refl β y) = dot y (refl β x) := by
    intro x y; simp only [dot, MemoryPolygon.refl]; ring
  constructor
  · intro h n hn v hv; rw [key]; exact h v hv n hn
  · intro h v hv n hn; rw [key]; exact h n hn v hv

end ObeliskV6.Analysis.Information.MemoryPolar
