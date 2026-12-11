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
info: 'ObeliskV6.Bridges.HubThreshold.hub_sq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.hub_sq_le_one

/--
info: ObeliskV6.Bridges.HubThreshold.hub_sq_le_one (s : Rat) (hs : 0 ≤ s) : s * s ≤ 1 ↔ s ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.hub_sq_le_one

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_rat_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_rat_obstruction

/--
info: ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_rat_obstruction (a s : Rat) (h : s * s = 2 * (a * a)) : a = 0 ∧ s = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_rat_obstruction

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_pythagorean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_pythagorean

/--
info: ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_pythagorean (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hpy : a * a + b * b = c * c) :
  have s := 2 * a * b / c;
  0 ≤ s ∧
    s * s =
        ObeliskV6.Bridges.Information.MemoryInvariant.inv
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift b 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) ∧
      (ObeliskV6.Bridges.Information.MemoryInvariant.inv
            (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
            (ObeliskV6.Bridges.Information.MemoryInvariant.shift b 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) ≤
          1 ↔
        s ≤ 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_pythagorean

/--
info: 'ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_witness

/--
info: ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_witness :
  3 / 10 * (3 / 10) + 4 / 10 * (4 / 10) = 5 / 10 * (5 / 10) ∧
    12 / 25 * (12 / 25) =
        ObeliskV6.Bridges.Information.MemoryInvariant.inv
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 10) 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (4 / 10) 0
            ObeliskV6.Bridges.Information.MemoryLadder.S1) ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 10) 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (4 / 10) 0
            ObeliskV6.Bridges.Information.MemoryLadder.S1) ≤
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.HubThreshold.m4_kappa_zero_witness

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
