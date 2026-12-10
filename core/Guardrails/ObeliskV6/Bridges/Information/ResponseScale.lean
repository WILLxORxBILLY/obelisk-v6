import ObeliskV6.Bridges.Information.ResponseScale

/-! # Guard entries for `ObeliskV6.Bridges.Information.ResponseScale`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.ResponseScale — `core/ObeliskV6/Bridges/Information/ResponseScale.lean` -/

/--
info: def ObeliskV6.Bridges.Information.ResponseScale.eqDiag : Rat → Rat → Rat → Rat → Rat → Rat :=
fun (a b c α l : Rat) => b * (α * α - l * l) + 2 * a * α - c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ResponseScale.eqDiag

/--
info: def ObeliskV6.Bridges.Information.ResponseScale.eqOff : Rat → Rat → Rat → Rat → Rat :=
fun (a b α l : Rat) => 2 * l * (b * α + a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ResponseScale.eqOff

/--
info: 'ObeliskV6.Bridges.Information.ResponseScale.response_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ResponseScale.response_iff

/--
info: ObeliskV6.Bridges.Information.ResponseScale.response_iff (a b c α l : Rat) :
  b * (α * α - l * l) + 2 * a * α - c = 0 ∧ b * (2 * α * l) + 2 * a * l = 0 ↔
    ObeliskV6.Bridges.Information.ResponseScale.eqDiag a b c α l = 0 ∧
      ObeliskV6.Bridges.Information.ResponseScale.eqOff a b α l = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ResponseScale.response_iff

/--
info: 'ObeliskV6.Bridges.Information.ResponseScale.response_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ResponseScale.response_determined

/--
info: ObeliskV6.Bridges.Information.ResponseScale.response_determined (a b c α l : Rat) (hb : b ≠ 0) (hl : l ≠ 0) :
  ObeliskV6.Bridges.Information.ResponseScale.eqDiag a b c α l = 0 ∧
      ObeliskV6.Bridges.Information.ResponseScale.eqOff a b α l = 0 ↔
    b * α + a = 0 ∧ b * b * (l * l) = -(a * a + b * c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ResponseScale.response_determined

/--
info: 'ObeliskV6.Bridges.Information.ResponseScale.scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ResponseScale.scale_invariant

/--
info: ObeliskV6.Bridges.Information.ResponseScale.scale_invariant (a b c α l t : Rat) (ht : t ≠ 0) :
  ObeliskV6.Bridges.Information.ResponseScale.eqDiag (t * a) (t * b) (t * c) α l = 0 ∧
      ObeliskV6.Bridges.Information.ResponseScale.eqOff (t * a) (t * b) α l = 0 ↔
    ObeliskV6.Bridges.Information.ResponseScale.eqDiag a b c α l = 0 ∧
      ObeliskV6.Bridges.Information.ResponseScale.eqOff a b α l = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ResponseScale.scale_invariant
