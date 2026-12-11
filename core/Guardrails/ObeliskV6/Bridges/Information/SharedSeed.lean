import ObeliskV6.Bridges.Information.SharedSeed

/-! # Guard entries for `ObeliskV6.Bridges.Information.SharedSeed`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.SharedSeed — `core/ObeliskV6/Bridges/Information/SharedSeed.lean` -/

/--
info: def ObeliskV6.Bridges.Information.SharedSeed.tableHalves : Bool → Bool → Bool → Bool → Nat :=
fun (b s p o : Bool) => if b = p then if o = s then 2 else 0 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SharedSeed.tableHalves

/--
info: def ObeliskV6.Bridges.Information.SharedSeed.msg : Bool → Bool → Bool → Bool :=
fun (b s k : Bool) => if b = true then s ^^ k else s
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SharedSeed.msg

/--
info: def ObeliskV6.Bridges.Information.SharedSeed.answer : Bool → Bool → Bool → Bool :=
fun (m k p : Bool) => if p = true then m ^^ k else m
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SharedSeed.answer

/--
info: def ObeliskV6.Bridges.Information.SharedSeed.simCount : Bool → Bool → Bool → Bool → Nat :=
fun (b s p o : Bool) =>
  (if
        ObeliskV6.Bridges.Information.SharedSeed.answer (ObeliskV6.Bridges.Information.SharedSeed.msg b s false) false
            p =
          o then
      1
    else 0) +
    if
        ObeliskV6.Bridges.Information.SharedSeed.answer (ObeliskV6.Bridges.Information.SharedSeed.msg b s true) true p =
          o then
      1
    else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SharedSeed.simCount

/--
info: 'ObeliskV6.Bridges.Information.SharedSeed.protocol_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SharedSeed.protocol_exact

/--
info: ObeliskV6.Bridges.Information.SharedSeed.protocol_exact (b s p o : Bool) :
  ObeliskV6.Bridges.Information.SharedSeed.simCount b s p o =
    ObeliskV6.Bridges.Information.SharedSeed.tableHalves b s p o
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SharedSeed.protocol_exact

/--
info: def ObeliskV6.Bridges.Information.SharedSeed.crossing : List (Bool × Bool) :=
[(false, false), (false, true), (true, false), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SharedSeed.crossing

/--
info: 'ObeliskV6.Bridges.Information.SharedSeed.joint_states' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SharedSeed.joint_states

/--
info: ObeliskV6.Bridges.Information.SharedSeed.joint_states :
  (∀ (x : Bool × Bool), x ∈ ObeliskV6.Bridges.Information.SharedSeed.crossing) ∧
    ObeliskV6.Bridges.Information.SharedSeed.crossing.length = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SharedSeed.joint_states

/--
info: 'ObeliskV6.Bridges.Information.SharedSeed.unseeded_two_states_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SharedSeed.unseeded_two_states_fail

/--
info: ObeliskV6.Bridges.Information.SharedSeed.unseeded_two_states_fail (r : Rat) (x z : Nat → Rat) (P : Nat → Nat → Rat) :
  ¬Obelisk.Readings.Dynamics.MemoryCost.TurnModel 2 r (1 / 2) x z P
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SharedSeed.unseeded_two_states_fail
