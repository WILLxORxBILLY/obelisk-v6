import ObeliskV6.Bridges.DistinctionGroup

/-! # Guard entries for `ObeliskV6.Bridges.DistinctionGroup`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DistinctionGroup — `core/ObeliskV6/Bridges/DistinctionGroup.lean` -/

/--
info: inductive ObeliskV6.Bridges.DistinctionGroup.Name : Type
number of parameters: 0
constructors:
ObeliskV6.Bridges.DistinctionGroup.Name.is : ObeliskV6.Bridges.DistinctionGroup.Name
ObeliskV6.Bridges.DistinctionGroup.Name.isNot : ObeliskV6.Bridges.DistinctionGroup.Name
ObeliskV6.Bridges.DistinctionGroup.Name.both : ObeliskV6.Bridges.DistinctionGroup.Name
ObeliskV6.Bridges.DistinctionGroup.Name.neither : ObeliskV6.Bridges.DistinctionGroup.Name
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.Name

/--
info: def ObeliskV6.Bridges.DistinctionGroup.toG : ObeliskV6.Bridges.DistinctionGroup.Name → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (x : ObeliskV6.Bridges.DistinctionGroup.Name) =>
  match x with
  | ObeliskV6.Bridges.DistinctionGroup.Name.is => (true, false)
  | ObeliskV6.Bridges.DistinctionGroup.Name.isNot => (false, true)
  | ObeliskV6.Bridges.DistinctionGroup.Name.both => (true, true)
  | ObeliskV6.Bridges.DistinctionGroup.Name.neither => (false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.toG

/--
info: def ObeliskV6.Bridges.DistinctionGroup.toPort : ObeliskV6.Bridges.DistinctionGroup.Name →
  Obelisk.ExteriorField.Port Rat :=
fun (x : ObeliskV6.Bridges.DistinctionGroup.Name) =>
  match x with
  | ObeliskV6.Bridges.DistinctionGroup.Name.is => Obelisk.Distinctions.is
  | ObeliskV6.Bridges.DistinctionGroup.Name.isNot => Obelisk.Distinctions.isNot
  | ObeliskV6.Bridges.DistinctionGroup.Name.both => Obelisk.Distinctions.both
  | ObeliskV6.Bridges.DistinctionGroup.Name.neither => Obelisk.Distinctions.neither
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.toPort

/--
info: def ObeliskV6.Bridges.DistinctionGroup.onIs : ObeliskV6.Bridges.DistinctionGroup.Name →
  ObeliskV6.Bridges.DistinctionGroup.Name :=
fun (x : ObeliskV6.Bridges.DistinctionGroup.Name) =>
  match x with
  | ObeliskV6.Bridges.DistinctionGroup.Name.is => ObeliskV6.Bridges.DistinctionGroup.Name.isNot
  | ObeliskV6.Bridges.DistinctionGroup.Name.isNot => ObeliskV6.Bridges.DistinctionGroup.Name.is
  | ObeliskV6.Bridges.DistinctionGroup.Name.both => ObeliskV6.Bridges.DistinctionGroup.Name.both
  | ObeliskV6.Bridges.DistinctionGroup.Name.neither => ObeliskV6.Bridges.DistinctionGroup.Name.neither
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.onIs

/--
info: def ObeliskV6.Bridges.DistinctionGroup.onBoth : ObeliskV6.Bridges.DistinctionGroup.Name →
  ObeliskV6.Bridges.DistinctionGroup.Name :=
fun (x : ObeliskV6.Bridges.DistinctionGroup.Name) =>
  match x with
  | ObeliskV6.Bridges.DistinctionGroup.Name.is => ObeliskV6.Bridges.DistinctionGroup.Name.is
  | ObeliskV6.Bridges.DistinctionGroup.Name.isNot => ObeliskV6.Bridges.DistinctionGroup.Name.isNot
  | ObeliskV6.Bridges.DistinctionGroup.Name.both => ObeliskV6.Bridges.DistinctionGroup.Name.neither
  | ObeliskV6.Bridges.DistinctionGroup.Name.neither => ObeliskV6.Bridges.DistinctionGroup.Name.both
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.onBoth

/--
info: def ObeliskV6.Bridges.DistinctionGroup.dIs : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => (g.snd, g.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.dIs

/--
info: def ObeliskV6.Bridges.DistinctionGroup.dBoth : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => (!g.snd, !g.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DistinctionGroup.dBoth

/--
info: 'ObeliskV6.Bridges.DistinctionGroup.labels' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DistinctionGroup.labels

/--
info: ObeliskV6.Bridges.DistinctionGroup.labels :
  ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is =
      ObeliskV6.Bridges.RefinementTable.gZ ∧
    ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot =
        ObeliskV6.Bridges.RefinementTable.gX ∧
      ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both =
          ObeliskV6.Bridges.RefinementTable.gXZ ∧
        ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.neither =
            ObeliskV6.Cocycles.Z2xZ2.zero ∧
          ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is ≠
              ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot ∧
            ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is ≠
                ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both ∧
              ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is ≠
                  ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.neither ∧
                ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot ≠
                    ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both ∧
                  ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot ≠
                      ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.neither ∧
                    ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both ≠
                      ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.neither
-/
#guard_msgs in
#check ObeliskV6.Bridges.DistinctionGroup.labels

/--
info: 'ObeliskV6.Bridges.DistinctionGroup.exchange_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DistinctionGroup.exchange_matches

/--
info: ObeliskV6.Bridges.DistinctionGroup.exchange_matches (n : ObeliskV6.Bridges.DistinctionGroup.Name) :
  Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchIs (ObeliskV6.Bridges.DistinctionGroup.toPort n))
      (ObeliskV6.Bridges.DistinctionGroup.toPort (ObeliskV6.Bridges.DistinctionGroup.onIs n)) ∧
    ObeliskV6.Bridges.DistinctionGroup.dIs (ObeliskV6.Bridges.DistinctionGroup.toG n) =
        ObeliskV6.Bridges.DistinctionGroup.toG (ObeliskV6.Bridges.DistinctionGroup.onIs n) ∧
      Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchBoth (ObeliskV6.Bridges.DistinctionGroup.toPort n))
          (ObeliskV6.Bridges.DistinctionGroup.toPort (ObeliskV6.Bridges.DistinctionGroup.onBoth n)) ∧
        ObeliskV6.Bridges.DistinctionGroup.dBoth (ObeliskV6.Bridges.DistinctionGroup.toG n) =
          ObeliskV6.Bridges.DistinctionGroup.toG (ObeliskV6.Bridges.DistinctionGroup.onBoth n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DistinctionGroup.exchange_matches

/--
info: 'ObeliskV6.Bridges.DistinctionGroup.dIs_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DistinctionGroup.dIs_hom

/--
info: ObeliskV6.Bridges.DistinctionGroup.dIs_hom (a b c d : Bool) :
  ObeliskV6.Bridges.DistinctionGroup.dIs (ObeliskV6.Cocycles.Z2xZ2.add (a, b) (c, d)) =
    ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.DistinctionGroup.dIs (a, b))
      (ObeliskV6.Bridges.DistinctionGroup.dIs (c, d))
-/
#guard_msgs in
#check ObeliskV6.Bridges.DistinctionGroup.dIs_hom

/--
info: 'ObeliskV6.Bridges.DistinctionGroup.dBoth_affine' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DistinctionGroup.dBoth_affine

/--
info: ObeliskV6.Bridges.DistinctionGroup.dBoth_affine (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.DistinctionGroup.dBoth g =
    ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.DistinctionGroup.dIs g)
      (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DistinctionGroup.dBoth_affine

/--
info: 'ObeliskV6.Bridges.DistinctionGroup.commutator_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DistinctionGroup.commutator_sign

/--
info: ObeliskV6.Bridges.DistinctionGroup.commutator_sign (p : Obelisk.ExteriorField.Port Rat) :
  ObeliskV6.Bridges.RefinementTable.chiB
        (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot)
        (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is) =
      true ∧
    Obelisk.Distinctions.exchIs (Obelisk.Distinctions.exchBoth p) =
      Obelisk.Distinctions.opp (Obelisk.Distinctions.exchBoth (Obelisk.Distinctions.exchIs p))
-/
#guard_msgs in
#check ObeliskV6.Bridges.DistinctionGroup.commutator_sign
