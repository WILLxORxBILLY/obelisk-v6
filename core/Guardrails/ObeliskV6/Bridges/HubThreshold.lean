import ObeliskV6.Bridges.HubThreshold

/-! # Guard entries for `ObeliskV6.Bridges.HubThreshold`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.HubThreshold — `core/ObeliskV6/Bridges/HubThreshold.lean` -/

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_equal

/--
info: ObeliskV6.Bridges.HubThreshold.m4_equal (a : Rat) (ha : a ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) =
    2 * (a * a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_equal

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_kappa_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_kappa_zero

/--
info: ObeliskV6.Bridges.HubThreshold.m4_kappa_zero (a s : Rat) (hs : 0 ≤ s) (h : s * s = 2 * (a * a)) :
  2 * (a * a) ≤ 1 ↔ s ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_kappa_zero

/--
info: 'ObeliskV6.Bridges.HubThreshold.hub_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.hub_threshold

/--
info: ObeliskV6.Bridges.HubThreshold.hub_threshold (s T δ κ I : Rat) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hδ : δ < 0)
  (hI : I = s * s + κ * (κ + s * T) / δ) : I ≤ 1 + T * T / (4 * -δ) ∧ (0 ≤ κ * (κ + s * T) → I ≤ 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.hub_threshold

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_room

/--
info: ObeliskV6.Bridges.HubThreshold.m4_room (a : Rat) (ha : a ≠ 0) (h : a * a ≤ 1 / 2) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) ≤
      1 ∧
    ObeliskV6.Forms.PathTrace.Iw (1 / 2) = 9 / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_room
