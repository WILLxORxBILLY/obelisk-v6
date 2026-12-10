import ObeliskV6.Bridges.SharedPortShadow

/-! # Guard entries for `ObeliskV6.Bridges.SharedPortShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SharedPortShadow — `core/ObeliskV6/Bridges/SharedPortShadow.lean` -/

/--
info: def ObeliskV6.Bridges.SharedPortShadow.Upper : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Prop :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.c = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortShadow.Upper

/--
info: 'ObeliskV6.Bridges.SharedPortShadow.upper_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortShadow.upper_mul

/--
info: ObeliskV6.Bridges.SharedPortShadow.upper_mul (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hM : ObeliskV6.Bridges.SharedPortShadow.Upper M) (hN : ObeliskV6.Bridges.SharedPortShadow.Upper N) :
  ObeliskV6.Bridges.SharedPortShadow.Upper (M.mul N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortShadow.upper_mul

/--
info: 'ObeliskV6.Bridges.SharedPortShadow.perm_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortShadow.perm_upper

/--
info: ObeliskV6.Bridges.SharedPortShadow.perm_upper (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h : ObeliskV6.Bridges.SharedPortShadow.Upper M) :
  ObeliskV6.Bridges.ReadingShadow.perm M = ObeliskV6.Bridges.FlowShadow.det M
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortShadow.perm_upper

/--
info: 'ObeliskV6.Bridges.SharedPortShadow.never_collapses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortShadow.never_collapses

/--
info: ObeliskV6.Bridges.SharedPortShadow.never_collapses (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h : ObeliskV6.Bridges.SharedPortShadow.Upper M) (hd : ObeliskV6.Bridges.FlowShadow.det M = 1) :
  ObeliskV6.Bridges.ReadingShadow.perm M = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortShadow.never_collapses

/--
info: 'ObeliskV6.Bridges.SharedPortShadow.upper_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortShadow.upper_shadow

/--
info: ObeliskV6.Bridges.SharedPortShadow.upper_shadow (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h : ObeliskV6.Bridges.SharedPortShadow.Upper M) (hd : ObeliskV6.Bridges.FlowShadow.det M ≠ 0) :
  Obelisk.Readings.Dynamics.TEq 2 (ObeliskV6.Bridges.FlowShadow.shadowM M)
    (ObeliskV6.Bridges.FlowShadow.bndT (M.b * M.b * (M.b * M.b + M.d * M.d)⁻¹))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortShadow.upper_shadow

/--
info: 'ObeliskV6.Bridges.SharedPortShadow.bndT_divides_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortShadow.bndT_divides_iff

/--
info: ObeliskV6.Bridges.SharedPortShadow.bndT_divides_iff (x₁ x₂ : Rat) (h₁ : 0 ≤ x₁) (h₁' : x₁ < 1) (h₂ : x₂ ≤ 1) :
  Obelisk.Readings.Dynamics.DividesFrom 2 (ObeliskV6.Bridges.FlowShadow.bndT x₁)
      (ObeliskV6.Bridges.FlowShadow.bndT x₂) ↔
    x₁ ≤ x₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortShadow.bndT_divides_iff
