import Obelisk.Readings.SurfaceReading

/-! # Guard entries for `Obelisk.Readings.SurfaceReading`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SurfaceReading.lean` -/

/--
info: def Obelisk.mirrorStretch : {Θ : Type} → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => (1 - p.h) / p.r
-/
#guard_msgs in
#print Obelisk.mirrorStretch

/--
info: 'Obelisk.mirror_stretch_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_stretch_reciprocal

/--
info: Obelisk.mirror_stretch_reciprocal {Θ : Type} (p : Obelisk.Pt Rat Θ) (hr : 0 < p.r) (hh : p.h < 1) :
  Obelisk.mirrorStretch p * Obelisk.mirrorStretch (Obelisk.swap p) = 1
-/
#guard_msgs in
#check Obelisk.mirror_stretch_reciprocal

/--
info: 'Obelisk.mirror_stretch_one_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_stretch_one_on_surface

/--
info: Obelisk.mirror_stretch_one_on_surface {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.OnLateralInterface p) :
  Obelisk.mirrorStretch p = 1
-/
#guard_msgs in
#check Obelisk.mirror_stretch_one_on_surface

/--
info: 'Obelisk.odd_surface_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.odd_surface_zero

/--
info: Obelisk.odd_surface_zero {Θ : Type} (f w : Obelisk.Pt Rat Θ → Rat)
  (unitWeight : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p = 1)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p * f (Obelisk.swap p) = -f p)
  (p : Obelisk.Pt Rat Θ) (hp : Obelisk.OnLateralInterface p) : f p = 0
-/
#guard_msgs in
#check Obelisk.odd_surface_zero

/--
info: 'Obelisk.surface_trace_blind_of_unit_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.surface_trace_blind_of_unit_weight

/--
info: Obelisk.surface_trace_blind_of_unit_weight {Θ Y : Type}
  (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y) (base f w : Obelisk.Pt Rat Θ → Rat)
  (unitWeight : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p = 1)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p * f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.surface_trace_blind_of_unit_weight

/--
info: 'Obelisk.surface_reading_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.surface_reading_blind

/--
info: Obelisk.surface_reading_blind {Θ Y : Type} (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y)
  (base f : Obelisk.Pt Rat Θ → Rat) (odd : ∀ (p : Obelisk.Pt Rat Θ), f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.surface_reading_blind

/--
info: 'Obelisk.weighted_surface_reading_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weighted_surface_reading_blind

/--
info: Obelisk.weighted_surface_reading_blind {Θ Y : Type}
  (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y) (base f : Obelisk.Pt Rat Θ → Rat)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.mirrorStretch p * f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.weighted_surface_reading_blind
