import ObeliskV6.Bridges.ToricDatum

/-! # Guard entries for `ObeliskV6.Bridges.ToricDatum`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ToricDatum — `core/ObeliskV6/Bridges/ToricDatum.lean` -/

/--
info: def ObeliskV6.Bridges.ToricDatum.over : Nat → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (x : Nat) =>
  if (x % 2 == 0) = true then ObeliskV6.Bridges.LadderBoundaries.gX else ObeliskV6.Bridges.LadderBoundaries.gZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricDatum.over

/--
info: 'ObeliskV6.Bridges.ToricDatum.monodromy_is_linking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricDatum.monodromy_is_linking

/--
info: ObeliskV6.Bridges.ToricDatum.monodromy_is_linking :
  (ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
      (ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq p) == p) ==
        (ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Bridges.ToricDatum.over p.fst)
            (ObeliskV6.Bridges.ToricDatum.over p.snd) ==
          0)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricDatum.monodromy_is_linking

/--
info: 'ObeliskV6.Bridges.ToricDatum.over_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricDatum.over_values

/--
info: ObeliskV6.Bridges.ToricDatum.over_values :
  ObeliskV6.Bridges.ToricDatum.over 0 = ObeliskV6.Bridges.LadderBoundaries.gX ∧
    ObeliskV6.Bridges.ToricDatum.over 2 = ObeliskV6.Bridges.LadderBoundaries.gX ∧
      ObeliskV6.Bridges.ToricDatum.over 1 = ObeliskV6.Bridges.LadderBoundaries.gZ ∧
        ObeliskV6.Bridges.ToricDatum.over 3 = ObeliskV6.Bridges.LadderBoundaries.gZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricDatum.over_values

/--
info: def ObeliskV6.Bridges.ToricDatum.hyperbolic : ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ((if a.fst = true then 1 else 0) * if a.snd = true then 1 else 0) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricDatum.hyperbolic

/--
info: 'ObeliskV6.Bridges.ToricDatum.toric_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricDatum.toric_metric

/--
info: ObeliskV6.Bridges.ToricDatum.toric_metric :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.OneFormSandwich.qf a == ObeliskV6.Bridges.ToricDatum.hyperbolic a) =
      true ∧
    (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          a == ObeliskV6.Cocycles.Z2xZ2.zero ||
            ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Bridges.LadderSurface.chi a b == 1) =
        true ∧
      ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gX = 0 ∧
        ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gZ = 0 ∧
          ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gXZ = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricDatum.toric_metric

/--
info: structure ObeliskV6.Bridges.ToricDatum.MetricDatum : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.ToricDatum.MetricDatum.qA : ObeliskV6.Cocycles.Z2xZ2.G → Int
  ObeliskV6.Bridges.ToricDatum.MetricDatum.nondeg : (ObeliskV6.Cocycles.Z2xZ2.allG.all
        fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        a == ObeliskV6.Cocycles.Z2xZ2.zero ||
          ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (self.qA (ObeliskV6.Cocycles.Z2xZ2.add a b) - self.qA a - self.qA b) % 2 == 1) =
      true
  ObeliskV6.Bridges.ToricDatum.MetricDatum.inH : ObeliskV6.Cocycles.Z2xZ2.G → Bool
  ObeliskV6.Bridges.ToricDatum.MetricDatum.piG : ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int
  ObeliskV6.Bridges.ToricDatum.MetricDatum.vanish : (ObeliskV6.Cocycles.Z2xZ2.allG.all
        fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        !self.inH a ||
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) => self.piG a b c d == 0) =
      true
constructor:
  ObeliskV6.Bridges.ToricDatum.MetricDatum.mk (qA : ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (nondeg :
      (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          a == ObeliskV6.Cocycles.Z2xZ2.zero ||
            ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
              (qA (ObeliskV6.Cocycles.Z2xZ2.add a b) - qA a - qA b) % 2 == 1) =
        true)
    (inH : ObeliskV6.Cocycles.Z2xZ2.G → Bool)
    (piG :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (vanish :
      (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          !inH a ||
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) => piG a b c d == 0) =
        true) :
    ObeliskV6.Bridges.ToricDatum.MetricDatum
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricDatum.MetricDatum

/--
info: def ObeliskV6.Bridges.ToricDatum.toricDatum : ObeliskV6.Bridges.ToricDatum.MetricDatum :=
{ qA := ObeliskV6.Bridges.OneFormSandwich.qf, nondeg := ObeliskV6.Bridges.ToricDatum.toricDatum._proof_1,
  inH := ObeliskV6.Bridges.TwoCategoryDatum.inHG, piG := ObeliskV6.Cocycles.Z2xZ2.pi,
  vanish := ObeliskV6.Bridges.ToricDatum.toricDatum._proof_2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricDatum.toricDatum

/--
info: 'ObeliskV6.Bridges.ToricDatum.toricDatum_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricDatum.toricDatum_spec

/--
info: ObeliskV6.Bridges.ToricDatum.toricDatum_spec :
  ObeliskV6.Bridges.ToricDatum.toricDatum.qA ObeliskV6.Bridges.LadderBoundaries.gXZ = 1 ∧
    ObeliskV6.Bridges.ToricDatum.toricDatum.qA ObeliskV6.Bridges.LadderBoundaries.gX = 0 ∧
      ObeliskV6.Cited.FusionTwo.klein.Nontrivial
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricDatum.toricDatum_spec
