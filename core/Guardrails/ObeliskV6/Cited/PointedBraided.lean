import ObeliskV6.Cited.PointedBraided

/-! # Guard entries for `ObeliskV6.Cited.PointedBraided`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.PointedBraided — `core/ObeliskV6/Cited/PointedBraided.lean` -/

/--
info: def ObeliskV6.Cited.PointedBraided.PreMetricEquivalence : {Q : Type} → (Q → Prop) → (Q → Prop) → Prop :=
fun {Q : Type} (isQuadratic fromGroup : Q → Prop) => ∀ (q : Q), isQuadratic q → fromGroup q
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedBraided.PreMetricEquivalence

/--
info: def ObeliskV6.Cited.PointedBraided.Fractionalization : Prop → Prop → Prop → Prop → Prop :=
fun (h3zero h2zero existsFrac uniqueFrac : Prop) => (h3zero → existsFrac) ∧ (h3zero → h2zero → uniqueFrac)
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedBraided.Fractionalization

/--
info: def ObeliskV6.Cited.PointedBraided.MaxwellSL2R : Prop → Prop :=
fun (invariant : Prop) => invariant
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedBraided.MaxwellSL2R
