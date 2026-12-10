import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Forms.HarmonicResponse

/-!
# Below one bit, if leaving the probe is not a majority, the majority response is the harmonic
# conjugation of an exterior element

Lean core only. Joins `Bridges.Information.OneBit` (the selection theorem on multiplier laws) to
`Forms.HarmonicResponse` (every exterior element acts on directions as harmonic conjugation with
respect to its ports, and the full projective symmetry forces it).

In the frame where the ports are `0 = [0 : 1]` and `∞ = [1 : 0]`, a response multiplies the
probe `x = [x : 1]` by a nonzero `u`. Proved:
* `harmonic_is_minus_one`: the exterior element with ports `0` and `∞` sends every probe `[x : 1]`
  to `[−x : 1]`: its response is the multiplier `−1`.
* `one_bit_harmonic`: **the one-bit theorem with `−1` read as that element.** For a symmetric
  response law with collision probability `> ½` and at most `½` on leaving the probe, there is a
  multiplier `u` of weight `> ½`, unique, and on every probe it acts exactly as the exterior
  element with ports `0`, `∞` (`Forms.HarmonicResponse.respond`): below one bit, exactly one
  response is a majority, it is leaving the probe or harmonic conjugation, and if leaving the probe
  is not a majority it is the harmonic conjugation of an exterior element. Without that hypothesis
  the claim fails: `δ₁` is symmetric with `C = 1` and its majority is the identity.
-/
namespace ObeliskV6.Bridges.Information.OneBitHarmonic

open ObeliskV6.Bridges.Information.OneBit
open ObeliskV6.Forms.HarmonicResponse (respond zeroP infP)
open ObeliskV6.Forms.BinaryForm (Same)

/-- The exterior element with ports `0` and `∞` multiplies every probe by `−1`. -/
theorem harmonic_is_minus_one (x : Rat) :
    Same (-x) 1 (respond zeroP infP (x, 1)).1 (respond zeroP infP (x, 1)).2 := by
  simp only [Same, respond, zeroP, infP, ObeliskV6.Forms.PortCrossRatio.portElt,
    ObeliskV6.Forms.Traceless.Traceless.app]
  grind

/-- **Below one bit, the unique majority response is the harmonic conjugation of an exterior
element.** -/
theorem one_bit_harmonic (μ : Law) (hsym : μ.Symmetric) (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) :
    ∃ u, 1 / 2 < μ.w u ∧ (∀ v, 1 / 2 < μ.w v → v = u) ∧
      ∀ x : Rat, Same (u * x) 1 (respond zeroP infP (x, 1)).1 (respond zeroP infP (x, 1)).2 := by
  have h := one_bit μ hsym hC hid
  refine ⟨-1, h, fun v hv => majority_unique μ hv h, fun x => ?_⟩
  have := harmonic_is_minus_one x
  simp only [Same] at this ⊢
  grind

end ObeliskV6.Bridges.Information.OneBitHarmonic
