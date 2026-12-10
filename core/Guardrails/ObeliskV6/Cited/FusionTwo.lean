import ObeliskV6.Cited.FusionTwo

/-! # Guard entries for `ObeliskV6.Cited.FusionTwo`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.FusionTwo — `ObeliskV6/Cited/FusionTwo.lean` -/

/--
info: structure ObeliskV6.Cited.FusionTwo.PointedDatum : Type
number of parameters: 0
fields:
  ObeliskV6.Cited.FusionTwo.PointedDatum.pi : ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int
  ObeliskV6.Cited.FusionTwo.PointedDatum.cocycle : (ObeliskV6.Cocycles.Z2xZ2.allG.all
        fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Cocycles.Z2xZ2.d4 self.pi a b c d e % 2 == 0) =
      true
constructor:
  ObeliskV6.Cited.FusionTwo.PointedDatum.mk
    (pi :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (cocycle :
      (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                  ObeliskV6.Cocycles.Z2xZ2.d4 pi a b c d e % 2 == 0) =
        true) :
    ObeliskV6.Cited.FusionTwo.PointedDatum
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.PointedDatum

/--
info: def ObeliskV6.Cited.FusionTwo.PointedDatum.Nontrivial : ObeliskV6.Cited.FusionTwo.PointedDatum → Prop :=
fun (D : ObeliskV6.Cited.FusionTwo.PointedDatum) =>
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int), (↑(D.pi a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.PointedDatum.Nontrivial

/--
info: def ObeliskV6.Cited.FusionTwo.klein : ObeliskV6.Cited.FusionTwo.PointedDatum :=
{ pi := ObeliskV6.Cocycles.Z2xZ2.pi, cocycle := ObeliskV6.Cocycles.Z2xZ2.pi_cocycle }
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.klein

/--
info: 'ObeliskV6.Cited.FusionTwo.klein_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.FusionTwo.klein_nontrivial

/--
info: ObeliskV6.Cited.FusionTwo.klein_nontrivial : ObeliskV6.Cited.FusionTwo.klein.Nontrivial
-/
#guard_msgs in
#check ObeliskV6.Cited.FusionTwo.klein_nontrivial

/--
info: def ObeliskV6.Cited.FusionTwo.CorollaryE : Nat → Nat → Prop :=
fun (components doubleCosets : Nat) => components = doubleCosets
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.CorollaryE
