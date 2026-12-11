import ObeliskV6.Bridges.DictionaryAnyField

/-! # Guard entries for `ObeliskV6.Bridges.DictionaryAnyField`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DictionaryAnyField — `core/ObeliskV6/Bridges/DictionaryAnyField.lean` -/

/--
info: 'ObeliskV6.Bridges.DictionaryAnyField.two_routes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryAnyField.two_routes

/--
info: ObeliskV6.Bridges.DictionaryAnyField.two_routes :
  ObeliskV6.Cited.QuaternionEmbedding.classSign ObeliskV6.Cited.QuaternionEmbedding.obstruction = 1 ∧
    3 * 3 + 1 * 1 = -1 ∧ 3 * 3 = 2 * -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryAnyField.two_routes
