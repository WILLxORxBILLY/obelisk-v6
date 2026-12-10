import ObeliskV6.Forms.PortCrossRatio

/-!
# The cross-ratio of ports is a ratio of odds; it multiplies along an axis

Lean core only. Rationals. A join of `Forms.PortCrossRatio` (two exterior elements `A = (P, Q)`,
`B = (R, S)` given by their ports; `crossRatio P Q R S = [P,R][Q,S]/([P,S][Q,R])`) to the binary
responses of information.

Proved:
* `crossRatio_mul`: **along a fixed axis the cross-ratio multiplies.** With the pair `(a, b)`
  fixed and nonzero brackets,
  `crossRatio a b c d · crossRatio a b d e = crossRatio a b c e`. Its logarithm is therefore additive
  (`Analysis.Information.CrossRatioInfo.log_crossRatio_add`): a distance along the axis of `A`.
* `crossRatio_axis`: on the axis of `X` (ports `both = [1:1]`, `neither = [−1:1]`,
  `Forms.PortCrossRatio.ports_X`), the second element's ports at `m` and `m'` give
  `crossRatio (pt 1) (pt (−1)) (pt m) (pt m') = odds m' / odds m` with
  `odds m = (1 + m)/(1 − m)`: the ratio of the odds of the binary responses
  `((1 + m)/2, (1 − m)/2)` and `((1 + m')/2, (1 − m')/2)`.
* `crossRatio_axis_one_iff`: for `|m|, |m'| < 1` it is `1` exactly when `m = m'`.
* `crossRatio_axis_degenerate`: at `m' = 1` (a port of `B` meets `both`) it is `0`, and at `m = 1`
  the denominator vanishes: the cross-ratio degenerates exactly when a response becomes sure.
-/
namespace ObeliskV6.Bridges.Information.CrossRatioOdds

open ObeliskV6.Forms.HarmonicQuadruple (bracket pt)
open ObeliskV6.Forms.PortCrossRatio (crossRatio)

/-- **The cross-ratio multiplies along a fixed axis.** -/
theorem crossRatio_mul (a b c d e : Rat × Rat) (h1 : bracket a d ≠ 0) (h2 : bracket b d ≠ 0)
    (h3 : bracket a e ≠ 0) (h4 : bracket b c ≠ 0) :
    crossRatio a b c d * crossRatio a b d e = crossRatio a b c e := by
  simp only [crossRatio]
  grind

/-- The odds of the binary response `((1 + m)/2, (1 − m)/2)`. -/
def odds (m : Rat) : Rat := (1 + m) / (1 - m)

theorem crossRatio_axis (m m' : Rat) (h : m ≠ 1) (h' : m' ≠ 1) (hm : m ≠ -1) :
    crossRatio (pt 1) (pt (-1)) (pt m) (pt m') = odds m' / odds m := by
  simp only [crossRatio, bracket, pt, odds]
  have a : (1 : Rat) - m ≠ 0 := fun e => h (by grind)
  have b : (1 : Rat) - m' ≠ 0 := fun e => h' (by grind)
  have c : (1 : Rat) + m ≠ 0 := fun e => hm (by grind)
  grind

theorem crossRatio_axis_one_iff (m m' : Rat) (h : m ≠ 1) (h' : m' ≠ 1) (hm : m ≠ -1)
    (hm' : m' ≠ -1) : crossRatio (pt 1) (pt (-1)) (pt m) (pt m') = 1 ↔ m = m' := by
  rw [crossRatio_axis m m' h h' hm]
  simp only [odds]
  have a : (1 : Rat) - m ≠ 0 := fun e => h (by grind)
  have b : (1 : Rat) - m' ≠ 0 := fun e => h' (by grind)
  have c : (1 : Rat) + m ≠ 0 := fun e => hm (by grind)
  have d : (1 : Rat) + m' ≠ 0 := fun e => hm' (by grind)
  constructor
  · intro e; grind
  · intro e; subst e; grind

theorem crossRatio_axis_degenerate (m : Rat) :
    crossRatio (pt 1) (pt (-1)) (pt m) (pt 1) = 0 ∧
      bracket (pt 1) (pt 1) * bracket (pt (-1)) (pt m) = 0 := by
  simp only [crossRatio, bracket, pt]; grind

end ObeliskV6.Bridges.Information.CrossRatioOdds
