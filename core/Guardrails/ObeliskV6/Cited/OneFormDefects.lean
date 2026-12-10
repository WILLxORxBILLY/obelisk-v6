import ObeliskV6.Cited.OneFormDefects

/-! # Guard entries for `ObeliskV6.Cited.OneFormDefects`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.OneFormDefects — `core/ObeliskV6/Cited/OneFormDefects.lean` -/

/--
info: def ObeliskV6.Cited.OneFormDefects.ThreeGlobalForms : Nat → Prop → Prop :=
fun (forms : Nat) (tExchangesSO3 : Prop) => forms = 3 ∧ tExchangesSO3
-/
#guard_msgs in
#print ObeliskV6.Cited.OneFormDefects.ThreeGlobalForms

/--
info: def ObeliskV6.Cited.OneFormDefects.SpinDependence : Nat → Nat → Prop :=
fun (periodSpin periodNonSpin : Nat) => periodSpin = 4 ∧ periodNonSpin = 8
-/
#guard_msgs in
#print ObeliskV6.Cited.OneFormDefects.SpinDependence

/--
info: def ObeliskV6.Cited.OneFormDefects.DualitySquare : Nat → Prop :=
fun (orderOnForms : Nat) => orderOnForms = 2
-/
#guard_msgs in
#print ObeliskV6.Cited.OneFormDefects.DualitySquare

/--
info: def ObeliskV6.Cited.OneFormDefects.TrialityCube : Nat → Prop :=
fun (orderOnForms : Nat) => orderOnForms = 3
-/
#guard_msgs in
#print ObeliskV6.Cited.OneFormDefects.TrialityCube
