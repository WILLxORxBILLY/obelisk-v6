import ObeliskV6.Cited.EnergySign

/-! # Guard entries for `ObeliskV6.Cited.EnergySign`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.EnergySign — `core/ObeliskV6/Cited/EnergySign.lean` -/

/--
info: def ObeliskV6.Cited.EnergySign.PositiveEnergy : {Op : Type} → (Op → Prop) → (Op → Prop) → Prop :=
fun {Op : Type} (physical positive : Op → Prop) => ∀ (κ : Op), physical κ → positive κ
-/
#guard_msgs in
#print ObeliskV6.Cited.EnergySign.PositiveEnergy
