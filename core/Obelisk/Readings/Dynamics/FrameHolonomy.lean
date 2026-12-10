import Obelisk.Readings.Dynamics.Divisible

/-!
# Reading: two-port frames carry a calibration as well as a sign, and when the sign is all

Lean core only, over `ℚ`. No process here; the statements are about the frame changes that a
transport between readings composes, and about when a transport round loops can be recalibrated to
signs alone.

**The frames.** Two shared ports, placed at `0` and `∞` on the line, leave the frame changes
`x ↦ k x` and `x ↦ k / x` (`k > 0`) that keep the pair and the interval between them. In the
logarithmic coordinate `t = log x` they are `t ↦ η t + s` with `η = ±1`: a calibration `s` and a
sign `η`. This is the added structure: the logarithmic coordinate is a chosen chart. A frame change
is the pair `(s, η)` (`Frame`); composing is `(s, η)(u, θ) = (s + η u, η θ)` (`comp_act`).

**Proved.**
* `recalibrate`: changing the reference coordinate by `t ↦ t + a` changes a loop's frame `(s, η)`
  to `(s + (1 − η) a, η)`: a translation (`η = 1`) cannot be removed, a reflection can be centred.
* `two_reflections`: two reflections compose to the translation by the difference of their
  calibrations, `(s, −1)(u, −1) = (s − u, 1)`.
* `binary_iff`: a finite family of loop frames has a common fixed point, so a recalibration that
  makes every one of them `t ↦ ± t`, exactly when every translation in it is zero and every two
  reflections in it compose to the identity. So the transport is purely binary exactly when every
  orientation-keeping loop (a translation, or a product of two reflections) has zero translation.
-/

namespace Obelisk.Readings.Dynamics.FrameHolonomy

/-- A frame change `t ↦ η t + s`, with `η = 1` (`flip = false`) or `η = −1` (`flip = true`). -/
structure Frame where
  s : Rat
  flip : Bool

def Frame.sign (g : Frame) : Rat := if g.flip then -1 else 1

def Frame.act (g : Frame) (t : Rat) : Rat := g.sign * t + g.s

/-- `(s, η)(u, θ) = (s + η u, η θ)`. -/
def Frame.comp (g h : Frame) : Frame := ⟨g.s + g.sign * h.s, g.flip != h.flip⟩

theorem comp_act (g h : Frame) (t : Rat) : (g.comp h).act t = g.act (h.act t) := by
  cases g with
  | mk s f => cases h with
    | mk u e => cases f <;> cases e <;> simp [Frame.comp, Frame.act, Frame.sign] <;> grind

/-- Conjugating by the recalibration `t ↦ t + a`. -/
def recal (a : Rat) (g : Frame) : Frame := ⟨g.s + (1 - g.sign) * a, g.flip⟩

theorem recalibrate (a : Rat) (g : Frame) (t : Rat) :
    (recal a g).act (t + a) = g.act t + a := by
  cases g with
  | mk s f => cases f <;> simp [recal, Frame.act, Frame.sign] <;> grind

theorem two_reflections (s u : Rat) :
    (Frame.comp ⟨s, true⟩ ⟨u, true⟩) = ⟨s - u, false⟩ := by
  simp [Frame.comp, Frame.sign]; grind

/-- A translation has a fixed point exactly when it is zero; a reflection `(s, −1)` fixes `s/2`. -/
theorem fixes_iff (g : Frame) (t : Rat) :
    g.act t = t ↔ (g.flip = false ∧ g.s = 0) ∨ (g.flip = true ∧ t = g.s / 2) := by
  cases g with
  | mk s f => cases f <;> simp [Frame.act, Frame.sign] <;> constructor <;> intro h <;> grind

/-- **Binary reduction.** A finite family of loop frames has a common fixed point exactly when its
translations are zero and every two of its reflections compose to the identity. -/
theorem binary_iff (hs : List Frame) :
    (∃ t, ∀ g ∈ hs, g.act t = t) ↔
      (∀ g ∈ hs, g.flip = false → g.s = 0) ∧
      (∀ g ∈ hs, ∀ h ∈ hs, g.flip = true → h.flip = true → (g.comp h).s = 0) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun g hg hf => ?_, fun g hg h hh hgf hhf => ?_⟩
    · rcases (fixes_iff g t).mp (ht g hg) with h | h
      · exact h.2
      · rw [hf] at h; exact absurd h.1 (by decide)
    · have eg := (fixes_iff g t).mp (ht g hg)
      have eh := (fixes_iff h t).mp (ht h hh)
      rw [hgf] at eg; rw [hhf] at eh
      simp at eg eh
      cases g with
      | mk s f => cases h with
        | mk u e =>
          simp only at hgf hhf eg eh
          subst hgf; subst hhf
          simp [Frame.comp, Frame.sign]; grind
  · rintro ⟨htr, hrf⟩
    by_cases hr : ∃ g ∈ hs, g.flip = true
    · obtain ⟨g₀, hg₀, hf₀⟩ := hr
      refine ⟨g₀.s / 2, fun g hg => ?_⟩
      cases hgf : g.flip
      · have := htr g hg hgf
        exact (fixes_iff g _).mpr (Or.inl ⟨hgf, this⟩)
      · have := hrf g hg g₀ hg₀ hgf hf₀
        apply (fixes_iff g _).mpr (Or.inr ⟨hgf, ?_⟩)
        cases g with
        | mk s f => simp only at hgf; subst hgf; simp [Frame.comp, Frame.sign] at this; grind
    · refine ⟨0, fun g hg => ?_⟩
      cases hgf : g.flip
      · exact (fixes_iff g 0).mpr (Or.inl ⟨hgf, htr g hg hgf⟩)
      · exact absurd ⟨g, hg, hgf⟩ hr

end Obelisk.Readings.Dynamics.FrameHolonomy
