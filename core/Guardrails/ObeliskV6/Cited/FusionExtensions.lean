import ObeliskV6.Cited.FusionExtensions

/-! # Guard entries for `ObeliskV6.Cited.FusionExtensions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.FusionExtensions — `core/ObeliskV6/Cited/FusionExtensions.lean` -/

/--
info: def ObeliskV6.Cited.FusionExtensions.Grouplike : Prop → Prop → Prop :=
fun (unitIsVect allInvertible : Prop) => unitIsVect → allInvertible
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.Grouplike

/--
info: def ObeliskV6.Cited.FusionExtensions.TYDefectCriterion : Prop → Prop → Prop :=
fun (data hasDefect : Prop) => data → hasDefect
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYDefectCriterion

/--
info: def ObeliskV6.Cited.FusionExtensions.TYDefectFusion : {α : Type} → List α → (List α → Prop) → Prop :=
fun {α : Type} (conjugate : List α) (fusionIs : List α → Prop) => fusionIs conjugate
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYDefectFusion
