import ObeliskV6.Cited.PremetricLightCone

/-! # Guard entries for `ObeliskV6.Cited.PremetricLightCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.PremetricLightCone — `core/ObeliskV6/Cited/PremetricLightCone.lean` -/

/--
info: def ObeliskV6.Cited.PremetricLightCone.ClosureSymmetryGivesMetric : {Op : Type} →
  (Op → Prop) → (Op → Prop) → (Op → Prop) → Prop :=
fun {Op : Type} (closure symmetric lorentzianConformal : Op → Prop) =>
  ∀ (J : Op), closure J → symmetric J → lorentzianConformal J
-/
#guard_msgs in
#print ObeliskV6.Cited.PremetricLightCone.ClosureSymmetryGivesMetric

/--
info: def ObeliskV6.Cited.PremetricLightCone.ReciprocityExcludesEuclidean : {Op : Type} → (Op → Prop) → (Op → Prop) → Prop :=
fun {Op : Type} (reciprocal lorentzian : Op → Prop) => ∀ (J : Op), reciprocal J → lorentzian J
-/
#guard_msgs in
#print ObeliskV6.Cited.PremetricLightCone.ReciprocityExcludesEuclidean

/--
info: def ObeliskV6.Cited.PremetricLightCone.StarDeterminesConformalClass : {Op Met : Type} →
  (Met → Op) → (Met → Met → Prop) → Prop :=
fun {Op Met : Type} (star : Met → Op) (conformal : Met → Met → Prop) =>
  ∀ (g g' : Met), star g = star g' → conformal g g'
-/
#guard_msgs in
#print ObeliskV6.Cited.PremetricLightCone.StarDeterminesConformalClass
