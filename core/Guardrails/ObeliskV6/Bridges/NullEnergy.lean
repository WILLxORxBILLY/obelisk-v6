import ObeliskV6.Bridges.NullEnergy

/-! # Guard entries for `ObeliskV6.Bridges.NullEnergy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.NullEnergy — `core/ObeliskV6/Bridges/NullEnergy.lean` -/

/--
info: def ObeliskV6.Bridges.NullEnergy.boostF : Rat →
  Rat → ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6 :=
fun (a a' : Rat) (F : ObeliskV6.Bridges.EnergyOrientation.F6) (k : Nat) =>
  have c := (a + a') / 2;
  have s := (a - a') / 2;
  if k = 0 then c * F 0 + s * F 4
  else
    if k = 1 then c * F 1 - s * F 3
    else
      if k = 2 then F 2
      else if k = 3 then -s * F 1 + c * F 3 else if k = 4 then s * F 0 + c * F 4 else if k = 5 then F 5 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullEnergy.boostF

/--
info: 'ObeliskV6.Bridges.NullEnergy.boost_commutes_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.boost_commutes_J

/--
info: ObeliskV6.Bridges.NullEnergy.boost_commutes_J (a a' : Rat) (F : ObeliskV6.Bridges.EnergyOrientation.F6) (k : Nat)
  (hk : k < 6) :
  ObeliskV6.Bridges.NullEnergy.boostF a a' (ObeliskV6.Bridges.EnergyOrientation.jm F) k =
    ObeliskV6.Bridges.EnergyOrientation.jm (ObeliskV6.Bridges.NullEnergy.boostF a a' F) k
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.boost_commutes_J

/--
info: def ObeliskV6.Bridges.NullEnergy.Pplus : ObeliskV6.Bridges.EnergyOrientation.F6 → Rat :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) => (F 0 + F 4) * (F 0 + F 4) + (F 1 - F 3) * (F 1 - F 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullEnergy.Pplus

/--
info: def ObeliskV6.Bridges.NullEnergy.Pminus : ObeliskV6.Bridges.EnergyOrientation.F6 → Rat :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) => (F 0 - F 4) * (F 0 - F 4) + (F 1 + F 3) * (F 1 + F 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullEnergy.Pminus

/--
info: def ObeliskV6.Bridges.NullEnergy.P0 : ObeliskV6.Bridges.EnergyOrientation.F6 → Rat :=
fun (F : ObeliskV6.Bridges.EnergyOrientation.F6) => F 2 * F 2 + F 5 * F 5
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullEnergy.P0

/--
info: 'ObeliskV6.Bridges.NullEnergy.boosted_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.boosted_energy

/--
info: ObeliskV6.Bridges.NullEnergy.boosted_energy (α l a a' : Rat) (h : a * a' = 1)
  (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  2 *
      ObeliskV6.Bridges.EnergyOrientation.energy (ObeliskV6.Bridges.EnergyOrientation.resp α l)
        (ObeliskV6.Bridges.NullEnergy.boostF a a' F) =
    l *
      (a * a * ObeliskV6.Bridges.NullEnergy.Pplus F + a' * a' * ObeliskV6.Bridges.NullEnergy.Pminus F +
        2 * ObeliskV6.Bridges.NullEnergy.P0 F)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.boosted_energy

/--
info: 'ObeliskV6.Bridges.NullEnergy.plus_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.plus_boost

/--
info: ObeliskV6.Bridges.NullEnergy.plus_boost (a a' : Rat) (h : a * a' = 1) (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  ObeliskV6.Bridges.NullEnergy.Pplus (ObeliskV6.Bridges.NullEnergy.boostF a a' F) =
    a * a * ObeliskV6.Bridges.NullEnergy.Pplus F
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.plus_boost

/--
info: 'ObeliskV6.Bridges.NullEnergy.minus_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.minus_boost

/--
info: ObeliskV6.Bridges.NullEnergy.minus_boost (a a' : Rat) (h : a * a' = 1) (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  ObeliskV6.Bridges.NullEnergy.Pminus (ObeliskV6.Bridges.NullEnergy.boostF a a' F) =
    a' * a' * ObeliskV6.Bridges.NullEnergy.Pminus F
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.minus_boost

/--
info: 'ObeliskV6.Bridges.NullEnergy.Pplus_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.Pplus_nn

/--
info: ObeliskV6.Bridges.NullEnergy.Pplus_nn (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  0 ≤ ObeliskV6.Bridges.NullEnergy.Pplus F
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.Pplus_nn

/--
info: 'ObeliskV6.Bridges.NullEnergy.Pminus_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.Pminus_nn

/--
info: ObeliskV6.Bridges.NullEnergy.Pminus_nn (F : ObeliskV6.Bridges.EnergyOrientation.F6) :
  0 ≤ ObeliskV6.Bridges.NullEnergy.Pminus F
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.Pminus_nn

/--
info: 'ObeliskV6.Bridges.NullEnergy.Pplus_e01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.Pplus_e01

/--
info: ObeliskV6.Bridges.NullEnergy.Pplus_e01 : ObeliskV6.Bridges.NullEnergy.Pplus ObeliskV6.Bridges.EnergyOrientation.e01 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.Pplus_e01

/--
info: 'ObeliskV6.Bridges.NullEnergy.null_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.null_nonneg_iff

/--
info: ObeliskV6.Bridges.NullEnergy.null_nonneg_iff (l : Rat) :
  (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pplus F) ↔ 0 ≤ l
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.null_nonneg_iff

/--
info: 'ObeliskV6.Bridges.NullEnergy.one_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.one_sign

/--
info: ObeliskV6.Bridges.NullEnergy.one_sign (α l : Rat)
  (hpos : ObeliskV6.Bridges.EnergyOrientation.PositiveOn (ObeliskV6.Bridges.EnergyOrientation.resp α l)) :
  (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pplus F) ∧
    (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pminus F) ∧
      ∀ (a a' : Rat),
        a * a' = 1 →
          ∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6),
            (∃ (k : Nat), k < 6 ∧ ObeliskV6.Bridges.NullEnergy.boostF a a' F k ≠ 0) →
              0 <
                ObeliskV6.Bridges.EnergyOrientation.energy (ObeliskV6.Bridges.EnergyOrientation.resp α l)
                  (ObeliskV6.Bridges.NullEnergy.boostF a a' F)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.one_sign

/--
info: 'ObeliskV6.Bridges.NullEnergy.wrong_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.wrong_root

/--
info: ObeliskV6.Bridges.NullEnergy.wrong_root :
  -1 * ObeliskV6.Bridges.NullEnergy.Pplus ObeliskV6.Bridges.EnergyOrientation.e01 < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.wrong_root

/--
info: 'ObeliskV6.Bridges.NullEnergy.one_datum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullEnergy.one_datum

/--
info: ObeliskV6.Bridges.NullEnergy.one_datum
  (physical : (ObeliskV6.Bridges.EnergyOrientation.F6 → ObeliskV6.Bridges.EnergyOrientation.F6) → Prop)
  (hcite : ObeliskV6.Cited.EnergySign.PositiveEnergy physical ObeliskV6.Bridges.EnergyOrientation.PositiveOn)
  (α l : Rat) (hphys : physical (ObeliskV6.Bridges.EnergyOrientation.resp α l)) :
  0 < l ∧
    (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pplus F) ∧
      (∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6), 0 ≤ l * ObeliskV6.Bridges.NullEnergy.Pminus F) ∧
        ∀ (a a' : Rat),
          a * a' = 1 →
            ∀ (F : ObeliskV6.Bridges.EnergyOrientation.F6),
              ObeliskV6.Bridges.NullEnergy.Pplus (ObeliskV6.Bridges.NullEnergy.boostF a a' F) =
                  a * a * ObeliskV6.Bridges.NullEnergy.Pplus F ∧
                ObeliskV6.Bridges.NullEnergy.Pminus (ObeliskV6.Bridges.NullEnergy.boostF a a' F) =
                  a' * a' * ObeliskV6.Bridges.NullEnergy.Pminus F
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullEnergy.one_datum
