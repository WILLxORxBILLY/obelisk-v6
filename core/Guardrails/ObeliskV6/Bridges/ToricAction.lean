import ObeliskV6.Bridges.ToricAction

/-! # Guard entries for `ObeliskV6.Bridges.ToricAction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ToricAction — `core/ObeliskV6/Bridges/ToricAction.lean` -/

/--
info: def ObeliskV6.Bridges.ToricAction.rho : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (h a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  if (h == (false, true)) = true then ObeliskV6.Bridges.LadderSurface.swap a else a
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.rho

/--
info: def ObeliskV6.Bridges.ToricAction.hList : List ObeliskV6.Cocycles.Z2xZ2.G :=
[ObeliskV6.Cocycles.Z2xZ2.zero, (false, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.hList

/--
info: 'ObeliskV6.Bridges.ToricAction.rho_preserves_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.rho_preserves_q

/--
info: ObeliskV6.Bridges.ToricAction.rho_preserves_q :
  (ObeliskV6.Bridges.ToricAction.hList.all fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Bridges.ToricAction.rho h a) ==
          ObeliskV6.Bridges.OneFormSandwich.qf a) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.rho_preserves_q

/--
info: 'ObeliskV6.Bridges.ToricAction.rho_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.rho_hom

/--
info: ObeliskV6.Bridges.ToricAction.rho_hom :
  (ObeliskV6.Bridges.ToricAction.hList.all fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.ToricAction.hList.all fun (h' : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.ToricAction.rho (ObeliskV6.Cocycles.Z2xZ2.add h h') a ==
            ObeliskV6.Bridges.ToricAction.rho h (ObeliskV6.Bridges.ToricAction.rho h' a)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.rho_hom

/--
info: 'ObeliskV6.Bridges.ToricAction.rho_is_mirror' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.rho_is_mirror

/--
info: ObeliskV6.Bridges.ToricAction.rho_is_mirror :
  ObeliskV6.Bridges.ToricAction.rho (false, true) ObeliskV6.Bridges.LadderBoundaries.gX =
      ObeliskV6.Bridges.LadderBoundaries.gZ ∧
    ObeliskV6.Bridges.ToricAction.rho (false, true) ObeliskV6.Bridges.LadderBoundaries.gZ =
        ObeliskV6.Bridges.LadderBoundaries.gX ∧
      ObeliskV6.Bridges.ToricAction.rho (false, true) ObeliskV6.Bridges.LadderBoundaries.gXZ =
        ObeliskV6.Bridges.LadderBoundaries.gXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.rho_is_mirror

/--
info: def ObeliskV6.Bridges.ToricAction.normMap : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Cocycles.Z2xZ2.add a (ObeliskV6.Bridges.LadderSurface.swap a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.normMap

/--
info: def ObeliskV6.Bridges.ToricAction.kerNorm : List ObeliskV6.Cocycles.Z2xZ2.G :=
List.filter
  (fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.ToricAction.normMap a == ObeliskV6.Cocycles.Z2xZ2.zero)
  ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.kerNorm

/--
info: def ObeliskV6.Bridges.ToricAction.imNorm : List ObeliskV6.Cocycles.Z2xZ2.G :=
(List.map ObeliskV6.Bridges.ToricAction.normMap ObeliskV6.Cocycles.Z2xZ2.allG).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.imNorm

/--
info: 'ObeliskV6.Bridges.ToricAction.kernel_eq_image' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.kernel_eq_image

/--
info: ObeliskV6.Bridges.ToricAction.kernel_eq_image :
  ObeliskV6.Bridges.ToricAction.kerNorm = [ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Bridges.LadderBoundaries.gXZ] ∧
    ObeliskV6.Bridges.ToricAction.imNorm = [ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Bridges.LadderBoundaries.gXZ]
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.kernel_eq_image

/--
info: 'ObeliskV6.Bridges.ToricAction.fractionalization_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.fractionalization_unique

/--
info: ObeliskV6.Bridges.ToricAction.fractionalization_unique (existsFrac uniqueFrac : Prop)
  (h :
    ObeliskV6.Cited.PointedBraided.Fractionalization
      (ObeliskV6.Bridges.ToricAction.kerNorm = ObeliskV6.Bridges.ToricAction.imNorm)
      (ObeliskV6.Bridges.ToricAction.kerNorm = ObeliskV6.Bridges.ToricAction.imNorm) existsFrac uniqueFrac) :
  existsFrac ∧ uniqueFrac
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.fractionalization_unique

/--
info: structure ObeliskV6.Bridges.ToricAction.RhoDatum : Type
number of parameters: 0
parents:
  ObeliskV6.Bridges.ToricAction.RhoDatum.toMetricDatum : ObeliskV6.Bridges.ToricDatum.MetricDatum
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
  ObeliskV6.Bridges.ToricAction.RhoDatum.rhoA : ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G
  ObeliskV6.Bridges.ToricAction.RhoDatum.rho_q : (ObeliskV6.Bridges.ToricAction.hList.all
        fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          self.qA (self.rhoA h a) == self.qA a) =
      true
  ObeliskV6.Bridges.ToricAction.RhoDatum.rho_hom : (ObeliskV6.Bridges.ToricAction.hList.all
        fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.ToricAction.hList.all fun (h' : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
            self.rhoA (ObeliskV6.Cocycles.Z2xZ2.add h h') a == self.rhoA h (self.rhoA h' a)) =
      true
constructor:
  ObeliskV6.Bridges.ToricAction.RhoDatum.mk (toMetricDatum : ObeliskV6.Bridges.ToricDatum.MetricDatum)
    (rhoA : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G)
    (rho_q :
      (ObeliskV6.Bridges.ToricAction.hList.all fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
            toMetricDatum.qA (rhoA h a) == toMetricDatum.qA a) =
        true)
    (rho_hom :
      (ObeliskV6.Bridges.ToricAction.hList.all fun (h : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.ToricAction.hList.all fun (h' : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
              rhoA (ObeliskV6.Cocycles.Z2xZ2.add h h') a == rhoA h (rhoA h' a)) =
        true) :
    ObeliskV6.Bridges.ToricAction.RhoDatum
field notation resolution order:
  ObeliskV6.Bridges.ToricAction.RhoDatum, ObeliskV6.Bridges.ToricDatum.MetricDatum
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.RhoDatum

/--
info: def ObeliskV6.Bridges.ToricAction.toricRhoDatum : ObeliskV6.Bridges.ToricAction.RhoDatum :=
let __MetricDatum := ObeliskV6.Bridges.ToricDatum.toricDatum;
{ toMetricDatum := __MetricDatum, rhoA := ObeliskV6.Bridges.ToricAction.rho,
  rho_q := ObeliskV6.Bridges.ToricAction.toricRhoDatum._proof_1,
  rho_hom := ObeliskV6.Bridges.ToricAction.toricRhoDatum._proof_2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.toricRhoDatum

/--
info: def ObeliskV6.Bridges.ToricAction.NondegQuadratic : (ObeliskV6.Cocycles.Z2xZ2.G → Int) → Prop :=
fun (q : ObeliskV6.Cocycles.Z2xZ2.G → Int) =>
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      a == ObeliskV6.Cocycles.Z2xZ2.zero ||
        ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (q (ObeliskV6.Cocycles.Z2xZ2.add a b) - q a - q b) % 2 == 1) =
    true
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricAction.NondegQuadratic

/--
info: 'ObeliskV6.Bridges.ToricAction.qf_nondeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.qf_nondeg

/--
info: ObeliskV6.Bridges.ToricAction.qf_nondeg :
  ObeliskV6.Bridges.ToricAction.NondegQuadratic ObeliskV6.Bridges.OneFormSandwich.qf
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.qf_nondeg

/--
info: 'ObeliskV6.Bridges.ToricAction.toric_category' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricAction.toric_category

/--
info: ObeliskV6.Bridges.ToricAction.toric_category (fromGroup : (ObeliskV6.Cocycles.Z2xZ2.G → Int) → Prop)
  (h : ObeliskV6.Cited.PointedBraided.PreMetricEquivalence ObeliskV6.Bridges.ToricAction.NondegQuadratic fromGroup) :
  fromGroup ObeliskV6.Bridges.OneFormSandwich.qf
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricAction.toric_category
