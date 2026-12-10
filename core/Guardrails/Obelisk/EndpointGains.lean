import Obelisk.EndpointGains

/-! # Guard entries for `Obelisk.EndpointGains`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/EndpointGains.lean` -/

/--
info: def Obelisk.endpointRatio : Rat → Rat → Rat → Rat → Rat :=
fun (a b c d : Rat) => a * d / (b * c)
-/
#guard_msgs in
#print Obelisk.endpointRatio

/--
info: 'Obelisk.product_weight_cancels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.product_weight_cancels

/--
info: Obelisk.product_weight_cancels (u v x y a b c d : Rat) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
  Obelisk.endpointRatio (u * a * x) (u * b * y) (v * c * x) (v * d * y) = Obelisk.endpointRatio a b c d
-/
#guard_msgs in
#check Obelisk.product_weight_cancels

/--
info: 'Obelisk.endpoint_unknown_gains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.endpoint_unknown_gains

/--
info: Obelisk.endpoint_unknown_gains (l u v x y a b c d : Rat) (hl : l ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0)
  (hy : y ≠ 0) :
  Obelisk.endpointRatio (l * u * a * x) (l * u * b * y) (l * v * c * x) (l * v * d * y) = Obelisk.endpointRatio a b c d
-/
#guard_msgs in
#check Obelisk.endpoint_unknown_gains

/--
info: 'Obelisk.pooling_changes_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooling_changes_cross_ratio

/--
info: Obelisk.pooling_changes_cross_ratio :
  have j := 1 / 4;
  have a := j / 2;
  have b := j;
  have c := j / 4;
  have d := j / 2;
  Obelisk.endpointRatio a b c d = 1 ∧ Obelisk.endpointRatio a ((b + c) / 2) ((b + c) / 2) d = 16 / 25
-/
#guard_msgs in
#check Obelisk.pooling_changes_cross_ratio
