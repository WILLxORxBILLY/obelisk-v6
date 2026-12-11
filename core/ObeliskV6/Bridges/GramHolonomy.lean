import ObeliskV6.Bridges.ChannelMemory
import ObeliskV6.Bridges.MemoryHolonomy
import ObeliskV6.Bridges.PortSquareClass
import ObeliskV6.Bridges.SpinBoundary

/-!
# Join: channel-sign holonomy has trace `2c`, and the Gram factors `d² − 1`, `d² − 2` as `sq`

Lean core only, over `ℚ`. Joins `Bridges.PairingGram` / `Bridges.ChannelMemory` (`gramC d = 2/d² − 1`,
two- and three-cell Gram determinants) to `Bridges.MemoryHolonomy` (`mat`, `loop`) and
`Forms.SquareClass` (`T.sq`, `IsPort`, `IsSquare`), closing area pairs `7–9` and `3–7`.

**The stated choice:** two channel signs are traceless involutions `A, B` (`A.sq = B.sq = 1`) with
`AB + BA = 2 (gramC d) I`; over `ℚ`, `(tZ, chanX d)` with
`chanX d = ⟨gramC d, 1, 1 − (gramC d)²⟩` is the canonical rational pair realising that law for
every `d ≠ 0`.

**Proved.**
* `channel_holonomy_trace` (`7–9`): for any traceless involutions `A, B` satisfying
  `AB + BA = 2 (gramC d) I`, the port map of `embed (AB)` has holonomy matrix `embed (AB)`,
  `loop (ap A) (ap B)` acts as `mv (AB)`, and the holonomy trace is `2 · gramC d = 4/d² − 2`.
* `two_cell_gram_iff_holonomy_trace`, `three_cell_gram_iff_holonomy_trace` (`7–9`): for `d ≠ 0`,
  the two-cell Gram degenerates iff that holonomy trace is `2` (`d² = 1`); for `d > 0`, the
  three-cell Gram degenerates iff that holonomy trace is `2` (`d = 1`) or `0` (`d² = 2`).
* `chanX_realizes` (`3–7`, `7–9`): for every `d`, `(chanX d).sq = 1` and
  `tZ · chanX d + chanX d · tZ = 2 (gramC d) I`.
* `reflLoop_sq_gram_two`, `reflLoop_port_iff` (`3–7`): multiplying the traceless part of the loop
  `tZ · chanX d` by `tZ` gives `reflLoop d = [[0, 1], [1 − (gramC d)², 0]]`, whose `SquareClass`
  square is `(2/d²)² (d² − 1)`; for `d ≠ 0` it has a rational port iff `IsSquare (d² − 1)`, and
  vanishes iff the two-cell Gram degenerates.
* `isingProbe_sq_gram_three`, `isingProbe_port_iff`, `three_cell_gram_iff_probes` (`3–7`): the
  scaled `A_c` matrix `isingProbe d = ⟨0, d, −d · gramC d⟩` has `(isingProbe d).sq = d² − 2` for
  `d ≠ 0`, has a rational port iff `IsSquare (d² − 2)`, and vanishes alongside `reflLoop d` at the
  exact roots of the three-cell Gram determinant.
-/

namespace ObeliskV6.Bridges.GramHolonomy

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Bridges.SelfDualHolonomy
open ObeliskV6.Bridges.SharedPortMemory
open ObeliskV6.Bridges.PortSquareClass
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.PortCost
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.ChannelMemory
open ObeliskV6.Bridges.MemoryHolonomy
open ObeliskV6.Bridges.SpinBoundary

/-! ## 1. Pair `7–9`: holonomy trace `2c` and Gram degeneracies -/

/-- **For any traceless involutions meeting the channel anticommutator, the loop holonomy has trace
`2 · gramC d = 4/d² − 2`.** -/
theorem channel_holonomy_trace (d : Rat) (hd : d ≠ 0) (A B : Traceless)
    (hanti : add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      ⟨2 * gramC d, 0, 0, 2 * gramC d⟩) :
    mat (app (embed (A.matrix.mul B.matrix))) = embed (A.matrix.mul B.matrix) ∧
      (∀ v, loop (ap A) (ap B) v = mv (A.matrix.mul B.matrix) v) ∧
      (embed (A.matrix.mul B.matrix)).a.re + (embed (A.matrix.mul B.matrix)).d.re =
        2 * gramC d ∧
      2 * gramC d = 4 / d ^ 2 - 2 := by
  have hg : g A.matrix B.matrix = gramC d := anticomm_trace A.matrix B.matrix (gramC d) hanti
  refine ⟨?_, fun v => loop_mv A B v, ?_, ?_⟩
  · simpa [embed] using mat_app (embed (A.matrix.mul B.matrix))
  · simp only [g, trace] at hg
    simp only [embed, GQ.ofRat]
    grind
  · rw [gramC_eq d hd]; grind

/-- **The two-cell Gram degenerates (`d ≠ 0`) iff the channel loop's holonomy trace is `2`.** -/
theorem two_cell_gram_iff_holonomy_trace (d : Rat) (hd : d ≠ 0) (A B : Traceless)
    (hanti : add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      ⟨2 * gramC d, 0, 0, 2 * gramC d⟩) :
    det (gram d [p₁, p₂]) = 0 ↔
      (embed (A.matrix.mul B.matrix)).a.re + (embed (A.matrix.mul B.matrix)).d.re = 2 := by
  obtain ⟨_, _, htr, hform⟩ := channel_holonomy_trace d hd A B hanti
  rw [two_cell_value d hd, htr, hform]
  grind

/-- **For `d > 0`, the three-cell Gram degenerates iff the channel loop's holonomy trace is `2`
(`d = 1`) or `0` (`d² = 2`).** -/
theorem three_cell_gram_iff_holonomy_trace (d : Rat) (hd : 0 < d) (A B : Traceless)
    (hanti : add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      ⟨2 * gramC d, 0, 0, 2 * gramC d⟩) :
    det (gram d (ncPairings 6)) = 0 ↔
      (embed (A.matrix.mul B.matrix)).a.re + (embed (A.matrix.mul B.matrix)).d.re = 2 ∨
        (embed (A.matrix.mul B.matrix)).a.re + (embed (A.matrix.mul B.matrix)).d.re = 0 := by
  have hd0 : d ≠ 0 := Rat.ne_of_gt hd
  obtain ⟨_, _, htr, hform⟩ := channel_holonomy_trace d hd0 A B hanti
  rw [three_cell_value d hd, htr, hform]
  grind

/-! ## 2. Pair `3–7`: explicit rational channel partner and the Gram factors `d² − 1`, `d² − 2` -/

/-- Canonical rational traceless involution realising `tZ · X + X · tZ = 2 (gramC d) I`. -/
def chanX (d : Rat) : Traceless := ⟨gramC d, 1, 1 - gramC d * gramC d⟩

theorem chanX_realizes (d : Rat) :
    (chanX d).sq = 1 ∧
      add (tZ.matrix.mul (chanX d).matrix) ((chanX d).matrix.mul tZ.matrix) =
        ⟨2 * gramC d, 0, 0, 2 * gramC d⟩ := by
  refine ⟨by simp only [chanX, Traceless.sq]; grind, ?_⟩
  simp only [tZ, chanX, Traceless.matrix, M2.mul, add, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `tZ` times the traceless part of the holonomy loop `tZ · chanX d`: `[[0, 1], [1 − c², 0]]`. -/
def reflLoop (d : Rat) : M2 Rat :=
  tZ.matrix.mul ⟨0, 1, gramC d * gramC d - 1, 0⟩

/-- **`(tracelessPart (reflLoop d)).sq = (2/d²)² (d² − 1)`.** -/
theorem reflLoop_sq_gram_two (d : Rat) (hd : d ≠ 0) :
    (tracelessPart (reflLoop d)).sq = (2 / d ^ 2) * (2 / d ^ 2) * (d ^ 2 - 1) := by
  have hd2 : d ^ 2 ≠ 0 := by
    intro h; apply hd
    have : d * d = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  simp only [reflLoop, tZ, Traceless.matrix, M2.mul, tracelessPart, T.sq]
  rw [gramC_eq d hd]
  grind

/-- **`reflLoop d` has a rational port iff the two-cell Gram factor `d² − 1` is a rational square.** -/
theorem reflLoop_port_iff (d : Rat) (hd : d ≠ 0) :
    (∃ u w : Rat, IsPort (tracelessPart (reflLoop d)) u w) ↔ IsSquare (d ^ 2 - 1) := by
  have hd2 : d ^ 2 ≠ 0 := by
    intro h; apply hd
    have : d * d = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  rw [port_iff_square _ (by decide), reflLoop_sq_gram_two d hd]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * (d ^ 2 / 2), ?_⟩
    grind
  · rintro ⟨t, ht⟩
    refine ⟨(2 / d ^ 2) * t, ?_⟩
    rw [ht]; grind

/-- Scaled `A_c` traceless element reading the three-cell Ising factor `d² − 2`. -/
def isingProbe (d : Rat) : T Rat := ⟨0, d, -(d * gramC d)⟩

/-- **For `d ≠ 0`, `(isingProbe d).sq = d² − 2`.** -/
theorem isingProbe_sq_gram_three (d : Rat) (hd : d ≠ 0) :
    (isingProbe d).sq = d ^ 2 - 2 := by
  have hd2 : d ^ 2 ≠ 0 := by
    intro h; apply hd
    have : d * d = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  simp only [isingProbe, T.sq]
  rw [gramC_eq d hd]
  grind

/-- **`isingProbe d` has a rational port iff the Ising Gram factor `d² − 2` is a rational square.** -/
theorem isingProbe_port_iff (d : Rat) (hd : d ≠ 0) :
    (∃ u w : Rat, IsPort (isingProbe d) u w) ↔ IsSquare (d ^ 2 - 2) := by
  rw [port_iff_square _ (by decide), isingProbe_sq_gram_three d hd]

/-- **The two- and three-cell Gram determinants vanish iff the squares of `reflLoop d` and
`isingProbe d` vanish.** -/
theorem gram_zeros_iff_null_squares (d : Rat) (hd : 0 < d) :
    (det (gram d [p₁, p₂]) = 0 ↔ (tracelessPart (reflLoop d)).sq = 0) ∧
      (det (gram d (ncPairings 6)) = 0 ↔
        (tracelessPart (reflLoop d)).sq = 0 ∨ (isingProbe d).sq = 0) := by
  have hd0 : d ≠ 0 := Rat.ne_of_gt hd
  have hd2 : d ^ 2 ≠ 0 := by
    intro h; apply hd0
    have : d * d = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  rw [reflLoop_sq_gram_two d hd0, isingProbe_sq_gram_three d hd0,
    gram_two_det_zero_iff d hd0, gram_three_det_zero_iff d hd]
  have hk : (2 / d ^ 2) * (2 / d ^ 2) ≠ 0 := by grind
  have h1 : (2 / d ^ 2) * (2 / d ^ 2) * (d ^ 2 - 1) = 0 ↔ d = 1 ∨ d = -1 := by
    constructor
    · intro h
      have hz : d ^ 2 - 1 = 0 := by grind
      have hfac : (d - 1) * (d + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hfac with e | e
      · left; grind
      · right; grind
    · rintro (rfl | rfl) <;> grind
  have hpos : d = -1 → False := fun e => by rw [e] at hd; exact absurd hd (by decide)
  refine ⟨h1.symm, ?_⟩
  rw [h1]
  constructor
  · rintro (rfl | h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (by grind)
  · rintro ((rfl | hm) | h)
    · exact Or.inl rfl
    · exact False.elim (hpos hm)
    · exact Or.inr (by grind)

end ObeliskV6.Bridges.GramHolonomy
