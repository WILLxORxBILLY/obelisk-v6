import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/SurfaceReading.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a volume factor: the mirror stretch `(1 − h)/r`, reciprocal under the swap and `1` on the boundary; an odd trace on the boundary vanishes. -/

namespace Obelisk
variable {Θ Y : Type}

/-- Cylindrical volume factor for the radius-depth exchange. -/
def mirrorStretch (p : Pt Rat Θ) : Rat := (1 - p.h) / p.r

theorem mirror_stretch_reciprocal (p : Pt Rat Θ) (hr : 0 < p.r) (hh : p.h < 1) :
    mirrorStretch p * mirrorStretch (swap p) = 1 := by
  have hd : 1 - p.h ≠ 0 := by grind
  have hn : p.r ≠ 0 := by grind
  simp only [mirrorStretch, swap]
  simp only [Rat.div_def]
  grind [Rat.mul_inv_cancel p.r hn, Rat.mul_inv_cancel (1 - p.h) hd]

theorem mirror_stretch_one_on_surface (p : Pt Rat Θ) (hp : OnLateralInterface p) :
    mirrorStretch p = 1 := by
  have hr : p.r ≠ 0 := by unfold OnLateralInterface at hp; grind
  unfold mirrorStretch
  rw [← hp.2.2, Rat.div_def, Rat.mul_inv_cancel _ hr]

/-- Any mirror multiplier that equals one on the boundary gives the same vanishing trace. -/
theorem odd_surface_zero (f w : Pt Rat Θ → Rat)
    (unitWeight : ∀ p, OnLateralInterface p → w p = 1)
    (odd : ∀ p, OnLateralInterface p → w p * f (swap p) = -f p)
    (p : Pt Rat Θ) (hp : OnLateralInterface p) : f p = 0 := by
  have fixed : swap p = p := by
    cases p; simp only [OnLateralInterface, swap, Pt.mk.injEq] at *; grind
  have h := odd p hp
  rw [unitWeight p hp, fixed] at h
  grind

/-- A trace on the boundary only uses the oddness identity on the boundary itself.
This includes cylindrical and half-density multipliers whenever their
restriction to the boundary is one. -/
theorem surface_trace_blind_of_unit_weight
    (read : ({p : Pt Rat Θ // OnLateralInterface p} → Rat) → Y)
    (base f w : Pt Rat Θ → Rat)
    (unitWeight : ∀ p, OnLateralInterface p → w p = 1)
    (odd : ∀ p, OnLateralInterface p → w p * f (swap p) = -f p) :
    read (fun p => base p.val + f p.val) = read (fun p => base p.val) := by
  apply congrArg read
  funext p
  rw [odd_surface_zero f w unitWeight odd p.val p.property]
  grind

theorem surface_reading_blind (read : ({p : Pt Rat Θ // OnLateralInterface p} → Rat) → Y)
    (base f : Pt Rat Θ → Rat) (odd : ∀ p, f (swap p) = -f p) :
    read (fun p => base p.val + f p.val) = read (fun p => base p.val) := by
  apply congrArg read
  funext p
  have hz := odd_surface_zero f (fun _ => 1) (fun _ _ => rfl)
    (fun q _ => by rw [odd]; grind) p.val p.property
  grind

theorem weighted_surface_reading_blind (read : ({p : Pt Rat Θ // OnLateralInterface p} → Rat) → Y)
    (base f : Pt Rat Θ → Rat) (odd : ∀ p, mirrorStretch p * f (swap p) = -f p) :
    read (fun p => base p.val + f p.val) = read (fun p => base p.val) :=
  surface_trace_blind_of_unit_weight read base f mirrorStretch
    mirror_stretch_one_on_surface (fun p _ => odd p)

end Obelisk
