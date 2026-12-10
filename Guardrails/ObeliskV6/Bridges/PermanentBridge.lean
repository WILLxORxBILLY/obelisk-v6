import ObeliskV6.Bridges.PermanentBridge

/-! # Guard entries for `ObeliskV6.Bridges.PermanentBridge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PermanentBridge — `ObeliskV6/Bridges/PermanentBridge.lean` -/

/--
info: 'ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact

/--
info: ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact (n : Nat) :
  Obelisk.Readings.NullPermanent.factRat n = (↑(ObeliskV6.Tables.fact n) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.factRat_eq_fact

/--
info: 'ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm

/--
info: ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm (n : Nat) (t : Nat → Nat → Int) :
  (Obelisk.Readings.NullPermanent.permLap n fun (r c : Nat) => (↑(t r c) : Rat)) = (↑(ObeliskV6.Tables.perm n t) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.permLap_eq_perm

/--
info: 'ObeliskV6.Bridges.PermanentBridge.perm_border_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PermanentBridge.perm_border_tables

/--
info: ObeliskV6.Bridges.PermanentBridge.perm_border_tables (m : Nat) (T : Nat → Nat → Int)
  (hsupp : ∀ (a b : Nat), 0 < a → a < m + 2 → b < m + 1 → T a b = 0) :
  (↑(ObeliskV6.Tables.perm (m + 2) fun (a b : Nat) => 1 + T a b) : Rat) =
    (↑(ObeliskV6.Tables.fact (m + 2)) : Rat) +
        (↑((ObeliskV6.Tables.S (m + 1) fun (j : Nat) => T 0 j) + T 0 (m + 1) +
                ObeliskV6.Tables.S (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) :
            Rat) *
          (↑(ObeliskV6.Tables.fact (m + 1)) : Rat) +
      (↑(ObeliskV6.Tables.S (m + 1) fun (j : Nat) => T 0 j) : Rat) *
          (↑(ObeliskV6.Tables.S (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) : Rat) *
        (↑(ObeliskV6.Tables.fact m) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PermanentBridge.perm_border_tables
