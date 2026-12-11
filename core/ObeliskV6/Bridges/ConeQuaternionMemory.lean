import ObeliskV6.Bridges.ChannelMemory
import ObeliskV6.Bridges.ConeBoundaryGroup
import ObeliskV6.Bridges.MemoryHolonomy

/-!
# Join: the loop of the cone's `i` and `j` is the lift of `k`, and its memory is `2`

Lean core only, over `ℚ`. Joins `Bridges.ConeBoundaryGroup` (the lifts of `i`, `j`, `k` of
the cone's `Q₈` are the word matrices `tX`, `tZ`, `tXZ`) to `Bridges.MemoryHolonomy`
(`𝓘 = 2 + tr(AB)` for two traceless involutions, with `AB` the holonomy of the loop) and to
`Bridges.ChannelMemory` (`𝓘 = 4/d²` for two channel signs, and the three-cell Gram
determinant).

**The stated choice (projective correspondence through `K`, not a `Q₈ → D₈` group homomorphism):**
the pair of involutive dualities associated to the Klein classes of `i` and `j` of the boundary
group `G` is the pair of word matrices `tX` and `tZ` (`ConeBoundaryGroup.reflections_are_words`).
Because `tX² = tZ² = +I` (generating `D₈`) while `i² = j² = −1` in `Q₈`, this is a projective
correspondence agreeing on commutators (`−I` vs `−1`) and the Klein quotient `K`, not a group
homomorphism carrying generator squares or group cohomology across the two extensions.

**Proved.**
* `loop_is_k`: `tX · tZ = tXZ`, and `i j = k` in `G`: the holonomy of the loop of the two
  ports is the word matrix of the product in `G`.
* `q8_holonomy`: `MemoryHolonomy.memory_is_holonomy` at `(tX, tZ)`: the port map of `tXZ` has
  holonomy matrix `tXZ`, the loop acts as `tXZ`, and `𝓘(tX, tZ) = 2 + tr(tXZ) = 2`.
* `q8_memory`: `g(tX, tZ) = 0` and `𝓘(tX, tZ) = 2`, on either order and with either sign of
  the second element (`i, j`; `j, i`; `i, −j`).
* `commutator_is_anticommutation`: the commutator of `i` and `j` in `G` is `−1`
  (`BoundaryCharacters.commutator`), and on the word matrices it is `tX tZ = −(tZ tX)`, so the
  anticommutator `tX tZ + tZ tX` is `2c I` with `c = 0`.
* `channel_constant`: for `d ≠ 0`, that anticommutator is the one `ChannelMemory` asks of two
  channel signs (`c = gramC d`) exactly when `4/d² = 2 = 𝓘(tX, tZ)`, which is `d² = 2`.
* `q8_gram`: for `d > 0`, the three-cell Gram determinant vanishes exactly when `4/d²` is `4`
  or `𝓘(tX, tZ)`. The cone's `Q₈` names the second root.

No rational `d` has `d² = 2`; the value is the root of the Gram factor, as in
`ChannelMemory`.
-/

namespace ObeliskV6.Bridges.ConeQuaternionMemory

open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.PortCost
open ObeliskV6.Bridges.SelfDualHolonomy
open ObeliskV6.Bridges.SharedPortMemory
open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.RefinementTable
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.ConeBoundaryGroup
open ObeliskV6.Bridges.MemoryHolonomy
open ObeliskV6.Bridges.ChannelMemory
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless

theorem tX_sq : tX.sq = 1 := by simp only [tX, Traceless.sq]; grind
theorem tZ_sq : tZ.sq = 1 := by simp only [tZ, Traceless.sq]; grind

theorem tX_duality : IsDuality tX.matrix :=
  ⟨by simp only [tX, Traceless.matrix], by simp only [tX, Traceless.matrix]; grind⟩
theorem tZ_duality : IsDuality tZ.matrix :=
  ⟨by simp only [tZ, Traceless.matrix], by simp only [tZ, Traceless.matrix]; grind⟩

theorem g_tX_tZ : g tX.matrix tZ.matrix = 0 := by
  simp only [g, trace, tX, tZ, Traceless.matrix, M2.mul]; grind

/-- **The loop of `i` and `j` is the lift of `k`.** -/
theorem loop_is_k :
    tX.matrix.mul tZ.matrix = tXZ.matrix ∧
      gmul (ι (toQ (false, gX))) (ι (toQ (false, gZ))) = ι (toQ (false, gXZ)) := by
  refine ⟨?_, by decide⟩
  simp only [tX, tZ, tXZ, Traceless.matrix, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The memory invariant of `i` and `j`.** -/
theorem q8_memory :
    g tX.matrix tZ.matrix = 0 ∧ inv tX.matrix tZ.matrix = 2 ∧
      inv tZ.matrix tX.matrix = 2 ∧ inv tX.matrix (neg tZ.matrix) = 2 := by
  have hg : g tX.matrix tZ.matrix ≠ 1 := by rw [g_tX_tZ]; grind
  have hg' : g tZ.matrix tX.matrix = 0 := by
    simp only [g, trace, tX, tZ, Traceless.matrix, M2.mul]; grind
  have hn : g tX.matrix (neg tZ.matrix) = 0 := by rw [g_neg, g_tX_tZ]; grind
  refine ⟨g_tX_tZ, ?_, ?_, ?_⟩
  · rw [duality_inv tX_duality tZ_duality hg, g_tX_tZ]; grind
  · rw [duality_inv tZ_duality tX_duality (by rw [hg']; grind), hg']; grind
  · rw [duality_inv tX_duality (neg_duality tZ_duality) (by rw [hn]; grind), hn]; grind

/-- **`MemoryHolonomy` at the cone's `i` and `j`: the holonomy is `tXZ` and `𝓘 = 2`.** -/
theorem q8_holonomy :
    mat (app (embed tXZ.matrix)) = embed tXZ.matrix ∧
      (∀ v, loop (ap tX) (ap tZ) v = mv tXZ.matrix v) ∧
      inv tX.matrix tZ.matrix = 2 + (embed tXZ.matrix).a.re + (embed tXZ.matrix).d.re ∧
      inv tX.matrix tZ.matrix = 2 := by
  have hg : g tX.matrix tZ.matrix ≠ 1 := by rw [g_tX_tZ]; grind
  obtain ⟨h1, h2, h3⟩ := memory_is_holonomy tX tZ tX_sq tZ_sq hg
  rw [loop_is_k.1] at h1 h2 h3
  exact ⟨h1, h2, h3, q8_memory.2.1⟩

/-- **The commutator `−1` of `i` and `j` is the anticommutation of their words.** -/
theorem commutator_is_anticommutation :
    gmul 1 2 = gmul (gmul 1 1) (gmul 2 1) ∧
      gmul 1 1 = ι (toQ (true, (false, false))) ∧
      tX.matrix.mul tZ.matrix = neg (tZ.matrix.mul tX.matrix) ∧
      add (tX.matrix.mul tZ.matrix) (tZ.matrix.mul tX.matrix) = ⟨2 * 0, 0, 0, 2 * 0⟩ := by
  refine ⟨ObeliskV6.Bridges.BoundaryCharacters.commutator, by decide, ?_, ?_⟩
  · simp only [tX, tZ, Traceless.matrix, M2.mul, neg, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [tX, tZ, Traceless.matrix, M2.mul, add, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **`ChannelMemory`'s anticommutator holds for `i` and `j` exactly at `4/d² = 2`.** -/
theorem channel_constant (d : Rat) (hd : d ≠ 0) :
    (add (tX.matrix.mul tZ.matrix) (tZ.matrix.mul tX.matrix) =
        ⟨2 * gramC d, 0, 0, 2 * gramC d⟩ ↔ 4 / d ^ 2 = inv tX.matrix tZ.matrix) ∧
      (4 / d ^ 2 = 2 ↔ d ^ 2 = 2) := by
  have hd2 : d ^ 2 ≠ 0 := by
    intro h; exact hd (by
      have : d * d = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h <;> exact h)
  rw [q8_memory.2.1, commutator_is_anticommutation.2.2.2, gramC_eq d hd]
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      simp only [M2.mk.injEq] at h
      grind
    · intro h
      simp only [M2.mk.injEq]
      refine ⟨?_, trivial, trivial, ?_⟩ <;> grind
  · constructor
    · intro h; grind
    · intro h; rw [h]; grind

/-- **The three-cell Gram degenerates at `4/d² = 4` or at `𝓘` of the cone's `i` and `j`.** -/
theorem q8_gram (d : Rat) (hd : 0 < d) :
    det (gram d (ncPairings 6)) = 0 ↔ 4 / d ^ 2 = 4 ∨ 4 / d ^ 2 = inv tX.matrix tZ.matrix := by
  rw [q8_memory.2.1]
  exact three_cell_value d hd

end ObeliskV6.Bridges.ConeQuaternionMemory
