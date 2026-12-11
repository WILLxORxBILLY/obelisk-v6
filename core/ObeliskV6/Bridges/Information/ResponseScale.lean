import ObeliskV6.Bridges.DualityResponse
import ObeliskV6.Forms.HarmonicQuadruple

/-!
# The interior generator fixes its response up to orientation; the scale lives in the generator

Lean core only. Rationals. On the generator equation of `Bridges.DualityResponse`
(`invariance_iff`: the graph `H = κF` is preserved by `A = [[a, b], [c, −a]]` exactly when
`bκ² + 2aκ − c = 0`), in the `2 × 2` case with the complex structure `J = [[0, −1], [1, 0]]`.

**The stated choice:** restricting the response `κ` to the real `2 × 2` plane
`κ = αI + λJ = [[α, −λ], [λ, α]]` (`Forms.HarmonicQuadruple.M2 Rat`) spanned by `1` and `J`.

A response in the plane of `1` and `J` is `κ = αI + λJ = [[α, −λ], [λ, α]]`. Proved:
* `response_iff`: `κ` satisfies the generator equation exactly when `λ(bα + a) = 0` and
  `b(α² − λ²) + 2aα − c = 0`.
* `response_determined`: for an interior generator (`s = a² + bc < 0`, so `b ≠ 0`) and a genuine
  complex response (`λ ≠ 0`), the equation holds exactly when `α = −a/b` and `b²λ² = −s`: the
  generator fixes `κ` up to the sign of `λ` (the orientation of `J`). **There is no continuous family
  of responses for an entropy to select from**: the only freedom left is discrete.
* `scale_invariant`: multiplying the generator by `t ≠ 0` leaves the equation's solutions unchanged.
  So the generator's scale is invisible to the response, which is the finite form of the conformal
  freedom noted in `Bridges.DualityResponse`: a scale principle has to act on something other than
  `κ` (the state the response is read against, or its normalisation;
  `Analysis.Information.ScaleAndArea`).
-/
namespace ObeliskV6.Bridges.Information.ResponseScale

/-- The two entries of `bκ² + 2aκ − c I` for `κ = αI + lJ` (the matrix is `[[p, −q], [q, p]]`). -/
def eqDiag (a b c α l : Rat) : Rat := b * (α * α - l * l) + 2 * a * α - c
def eqOff (a b α l : Rat) : Rat := 2 * l * (b * α + a)

/-- `κ² = [[α² − l², −2αl], [2αl, α² − l²]]`, so the generator equation has these two entries. -/
theorem response_iff (a b c α l : Rat) :
    -- (1,1) entry and (2,1) entry of `bκ² + 2aκ − c I`
    (b * (α * α - l * l) + 2 * a * α - c = 0 ∧ b * (2 * α * l) + 2 * a * l = 0) ↔
      (eqDiag a b c α l = 0 ∧ eqOff a b α l = 0) := by
  unfold eqDiag eqOff
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by grind⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by grind⟩

/-- **The interior generator fixes the response up to the sign of `l`.** -/
theorem response_determined (a b c α l : Rat) (hb : b ≠ 0) (hl : l ≠ 0) :
    (eqDiag a b c α l = 0 ∧ eqOff a b α l = 0) ↔
      (b * α + a = 0 ∧ b * b * (l * l) = -(a * a + b * c)) := by
  unfold eqDiag eqOff
  constructor
  · rintro ⟨h1, h2⟩
    have hα : b * α + a = 0 := by
      have : l * (b * α + a) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h
      · exact absurd h hl
      · exact h
    refine ⟨hα, ?_⟩
    have hα' : b * α = -a := by grind
    have : b * (b * (α * α - l * l) + 2 * a * α - c) = 0 := by rw [h1]; grind
    grind
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by grind⟩
    have hα' : b * α = -a := by grind
    have : b * (b * (α * α - l * l) + 2 * a * α - c) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact absurd h hb
    · exact h

/-- **The generator's scale is invisible to the response.** -/
theorem scale_invariant (a b c α l t : Rat) (ht : t ≠ 0) :
    (eqDiag (t * a) (t * b) (t * c) α l = 0 ∧ eqOff (t * a) (t * b) α l = 0) ↔
      (eqDiag a b c α l = 0 ∧ eqOff a b α l = 0) := by
  unfold eqDiag eqOff
  have e1 : t * b * (α * α - l * l) + 2 * (t * a) * α - t * c =
      t * (b * (α * α - l * l) + 2 * a * α - c) := by grind
  have e2 : 2 * l * (t * b * α + t * a) = t * (2 * l * (b * α + a)) := by grind
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.mul_eq_zero.mp h1).resolve_left ht, (Rat.mul_eq_zero.mp h2).resolve_left ht⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨by grind, by grind⟩

/-- The response `κ = αI + lJ` as a `Forms.HarmonicQuadruple.M2 Rat` matrix. -/
def planeMat (α l : Rat) : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat := ⟨α, -l, l, α⟩

/-- On the scalar axis `l = 0`, `eqDiag` and `eqOff` reduce to `DualityResponse.invariance_iff`. -/
theorem scalar_invariance_iff (a b c α : Rat) :
    (eqDiag a b c α 0 = 0 ∧ eqOff a b α 0 = 0) ↔ c - a * α = α * (a + b * α) := by
  rw [ObeliskV6.Bridges.DualityResponse.invariance_iff]
  unfold eqDiag eqOff
  constructor
  · rintro ⟨h1, _⟩; grind
  · intro h; exact ⟨by grind, by grind⟩

/-- In `Forms.HarmonicQuadruple.M2 Rat`, `b κ² + 2a κ − c I = 0` for `κ = planeMat α l` holds
exactly when `eqDiag a b c α l = 0 ∧ eqOff a b α l = 0`. -/
theorem planeMat_eq_iff (a b c α l : Rat) :
    (let κ := planeMat α l
     let κ2 := κ.mul κ
     (⟨b * κ2.a + 2 * a * κ.a - c, b * κ2.b + 2 * a * κ.b,
       b * κ2.c + 2 * a * κ.c, b * κ2.d + 2 * a * κ.d - c⟩ :
        ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) = ⟨0, 0, 0, 0⟩) ↔
    (eqDiag a b c α l = 0 ∧ eqOff a b α l = 0) := by
  dsimp only [planeMat, ObeliskV6.Forms.HarmonicQuadruple.M2.mul]
  rw [ObeliskV6.Forms.HarmonicQuadruple.M2.mk.injEq]
  unfold eqDiag eqOff
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by grind, by grind⟩
  · rintro ⟨h1, h2⟩; refine ⟨by grind, by grind, by grind, by grind⟩

end ObeliskV6.Bridges.Information.ResponseScale
