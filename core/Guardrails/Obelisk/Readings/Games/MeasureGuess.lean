import Obelisk.Readings.Games.MeasureGuess

/-! # Guard entries for `Obelisk.Readings.Games.MeasureGuess`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.MeasureGuess — `Obelisk/Readings/Games/MeasureGuess.lean` -/

/--
info: def Obelisk.Games.guessPay : Rat → Rat :=
fun (D : Rat) => Obelisk.BaseNorm.absA D
-/
#guard_msgs in
#print Obelisk.Games.guessPay

/--
info: def Obelisk.Games.measurePay : Rat → Rat → Rat → Rat :=
fun (k D v : Rat) => Obelisk.BaseNorm.baseNorm k D v
-/
#guard_msgs in
#print Obelisk.Games.measurePay

/--
info: def Obelisk.Games.value : Rat → Rat → Rat → Rat :=
fun (k D v : Rat) => Obelisk.Games.measurePay k D v - Obelisk.Games.guessPay D
-/
#guard_msgs in
#print Obelisk.Games.value

/--
info: 'Obelisk.Games.half_trace_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.half_trace_norm

/--
info: Obelisk.Games.half_trace_norm (D w : Rat) :
  Obelisk.BaseNorm.absA (D + w) + Obelisk.BaseNorm.absA (D - w) =
    2 * Obelisk.BaseNorm.maxA (Obelisk.BaseNorm.absA D) (Obelisk.BaseNorm.absA w)
-/
#guard_msgs in
#check Obelisk.Games.half_trace_norm

/--
info: 'Obelisk.Games.value_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_nonneg

/--
info: Obelisk.Games.value_nonneg (k D v : Rat) : 0 ≤ Obelisk.Games.value k D v
-/
#guard_msgs in
#check Obelisk.Games.value_nonneg

/--
info: 'Obelisk.Games.value_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_zero_iff

/--
info: Obelisk.Games.value_zero_iff (k D v : Rat) :
  Obelisk.Games.value k D v = 0 ↔ k * Obelisk.BaseNorm.absA v ≤ Obelisk.BaseNorm.absA D
-/
#guard_msgs in
#check Obelisk.Games.value_zero_iff

/--
info: 'Obelisk.Games.value_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_outside

/--
info: Obelisk.Games.value_outside (k D v : Rat) (h : Obelisk.BaseNorm.absA D ≤ k * Obelisk.BaseNorm.absA v) :
  Obelisk.Games.value k D v = k * Obelisk.BaseNorm.absA v - Obelisk.BaseNorm.absA D
-/
#guard_msgs in
#check Obelisk.Games.value_outside

/--
info: 'Obelisk.Games.value_zero_iff_inK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_zero_iff_inK

/--
info: Obelisk.Games.value_zero_iff_inK (m k : Rat) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (D v : Rat) (hD : 0 ≤ D) :
  Obelisk.Games.value k D v = 0 ↔ Obelisk.BaseNorm.InK m D v
-/
#guard_msgs in
#check Obelisk.Games.value_zero_iff_inK

/--
info: def Obelisk.Games.valueAt : {Θ : Type} → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => Obelisk.Games.value 1 (1 - p.h) p.r
-/
#guard_msgs in
#print Obelisk.Games.valueAt

/--
info: 'Obelisk.Games.exterior_r_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.exterior_r_nonneg

/--
info: Obelisk.Games.exterior_r_nonneg {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.IsExteriorSite p) : 0 ≤ p.r
-/
#guard_msgs in
#check Obelisk.Games.exterior_r_nonneg

/--
info: 'Obelisk.Games.value_exterior_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_exterior_eq_departure

/--
info: Obelisk.Games.value_exterior_eq_departure {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.IsExteriorSite p) :
  Obelisk.Games.valueAt p = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.Games.value_exterior_eq_departure

/--
info: 'Obelisk.Games.value_zero_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_zero_iff_boundary

/--
info: Obelisk.Games.value_zero_iff_boundary {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.IsExteriorSite p) :
  Obelisk.Games.valueAt p = 0 ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.Games.value_zero_iff_boundary

/--
info: 'Obelisk.Games.value_zero_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.value_zero_in_cone

/--
info: Obelisk.Games.value_zero_in_cone {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.InCone p) : Obelisk.Games.valueAt p = 0
-/
#guard_msgs in
#check Obelisk.Games.value_zero_in_cone

/--
info: def Obelisk.Games.step : Rat → Rat → Rat → Rat :=
fun (s a b : Rat) => s * a / (s * a + (1 - s) * b)
-/
#guard_msgs in
#print Obelisk.Games.step

/--
info: 'Obelisk.Games.step_rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.step_rest_iff

/--
info: Obelisk.Games.step_rest_iff (s a b : Rat) (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
  Obelisk.Games.step s a b = s ↔ a = b
-/
#guard_msgs in
#check Obelisk.Games.step_rest_iff

/--
info: 'Obelisk.Games.rest_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rest_iff_boundary

/--
info: Obelisk.Games.rest_iff_boundary {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.IsExteriorSite p) (s : Rat)
  (hs0 : 0 < s) (hs1 : s < 1) :
  Obelisk.Games.step s (Obelisk.Games.measurePay 1 (1 - p.h) p.r) (Obelisk.Games.guessPay (1 - p.h)) = s ↔
    Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.Games.rest_iff_boundary
