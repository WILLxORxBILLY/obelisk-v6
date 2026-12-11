import ObeliskV6.Bridges.Information.MemoryInvariant
import ObeliskV6.Bridges.PairingGram

/-!
# Join: the memory invariant of two channel signs is `4/d²`

Lean core only, over `ℚ`. Joins `Bridges.Information.MemoryInvariant` (for two dualities,
`𝓘 = 2(1 + g)` with `g = tr(XZ)/2`) to `Bridges.PairingGram` (the loop-counting constant
`c = 2/d² − 1`, and the Gram determinants of two and three cells).

**The stated choice:** the two channel signs are dualities whose anticommutator is
`XZ + ZX = 2c I`, with `c` the constant read by loop counting.

**Proved.**
* `anticomm_trace`: that anticommutator forces `g = c`.
* `channel_memory`: then `𝓘 = 4/d²`, whenever `g ≠ 1` so that `𝓘` is defined.
* `two_cell_value`: the two-cell Gram determinant vanishes exactly when `4/d² = 4`,
  which is `d² = 1`. There `g = 1`, so `𝓘` itself is not defined; `4` is the value the
  formula takes at that root.
* `three_cell_value`: for `d > 0` the three-cell Gram determinant vanishes exactly when
  `4/d²` is `4` or `2`. The value `2` is where `PortCost.cost_four` gives a loop of order
  `4`; that order is not restated here.

Not built here: a real square root of `2`, and the order of the loop as a theorem of this module.
-/

namespace ObeliskV6.Bridges.ChannelMemory

open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Forms.HarmonicQuadruple (M2)

theorem trace_comm (A B : M2 Rat) : trace (A.mul B) = trace (B.mul A) := by
  simp only [trace, M2.mul]
  grind

/-- An anticommutator `XZ + ZX = 2c I` forces `g(X, Z) = c`. -/
theorem anticomm_trace (X Z : M2 Rat) (c : Rat)
    (h : add (X.mul Z) (Z.mul X) = ⟨2 * c, 0, 0, 2 * c⟩) : g X Z = c := by
  have htr : trace (add (X.mul Z) (Z.mul X)) = 4 * c := by
    simp only [h, trace]
    grind
  have hsum : trace (add (X.mul Z) (Z.mul X)) = trace (X.mul Z) + trace (Z.mul X) := by
    simp only [trace, add]
    grind
  have hc := trace_comm X Z
  simp only [g] at *
  grind

/-- **The memory invariant of the two channel signs is `4/d²`.** -/
theorem channel_memory (d : Rat) (hd : d ≠ 0) (X Z : M2 Rat)
    (hX : IsDuality X) (hZ : IsDuality Z)
    (hanti : add (X.mul Z) (Z.mul X) = ⟨2 * gramC d, 0, 0, 2 * gramC d⟩)
    (hg : g X Z ≠ 1) : g X Z = gramC d ∧ inv X Z = 4 / d ^ 2 := by
  have hgC : g X Z = gramC d := anticomm_trace X Z (gramC d) hanti
  have hinv := duality_inv hX hZ hg
  refine ⟨hgC, ?_⟩
  rw [hinv, hgC, gramC_eq d hd]
  grind

/-- **The two-cell Gram degenerates exactly where `4/d² = 4`.** -/
theorem two_cell_value (d : Rat) (hd : d ≠ 0) :
    det (gram d [p₁, p₂]) = 0 ↔ 4 / d ^ 2 = 4 := by
  rw [gram_two_det_zero_iff d hd]
  constructor
  · rintro (rfl | rfl) <;> grind
  · intro h
    have hsq : d ^ 2 = 1 := by grind
    have hfac : (d - 1) * (d + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hfac with h1 | h1
    · left
      grind
    · right
      grind

/-- **For `d > 0` the three-cell Gram degenerates exactly at the values `4` and `2`.** -/
theorem three_cell_value (d : Rat) (hd : 0 < d) :
    det (gram d (ncPairings 6)) = 0 ↔ 4 / d ^ 2 = 4 ∨ 4 / d ^ 2 = 2 := by
  rw [gram_three_det_zero_iff d hd]
  constructor
  · rintro (rfl | h)
    · left
      grind
    · right
      grind
  · rintro (h4 | h2)
    · left
      have hsq : d ^ 2 = 1 := by grind
      have hfac : (d - 1) * (d + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hfac with h1 | h1
      · grind
      · have hd1 : d = -1 := by grind
        rw [hd1] at hd
        exact absurd hd (by decide)
    · right
      grind

end ObeliskV6.Bridges.ChannelMemory
