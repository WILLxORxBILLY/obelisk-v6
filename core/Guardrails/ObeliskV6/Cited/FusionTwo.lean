import ObeliskV6.Cited.FusionTwo

/-! # Guard entries for `ObeliskV6.Cited.FusionTwo`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.FusionTwo — `core/ObeliskV6/Cited/FusionTwo.lean` -/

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
info: structure ObeliskV6.Cited.FusionTwo.Inclusion (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Cited.FusionTwo.Inclusion.elts : List α
  ObeliskV6.Cited.FusionTwo.Inclusion.mul : α → α → α
  ObeliskV6.Cited.FusionTwo.Inclusion.inH : α → Bool
constructor:
  ObeliskV6.Cited.FusionTwo.Inclusion.mk {α : Type} (elts : List α) (mul : α → α → α) (inH : α → Bool) :
    ObeliskV6.Cited.FusionTwo.Inclusion α
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.Inclusion

/--
info: def ObeliskV6.Cited.FusionTwo.Inclusion.doubleCoset : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionTwo.Inclusion α → α → List α :=
fun {α : Type} [BEq α] (I : ObeliskV6.Cited.FusionTwo.Inclusion α) (g : α) =>
  List.filter
    (fun (x : α) =>
      I.elts.any fun (h₁ : α) => I.inH h₁ && I.elts.any fun (h₂ : α) => I.inH h₂ && I.mul (I.mul h₁ g) h₂ == x)
    I.elts
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.Inclusion.doubleCoset

/--
info: def ObeliskV6.Cited.FusionTwo.Inclusion.doubleCosetCount : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionTwo.Inclusion α → Nat :=
fun {α : Type} [BEq α] (I : ObeliskV6.Cited.FusionTwo.Inclusion α) => (List.map I.doubleCoset I.elts).eraseDups.length
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.Inclusion.doubleCosetCount

/--
info: def ObeliskV6.Cited.FusionTwo.CorollaryE : {α : Type} → [BEq α] → ObeliskV6.Cited.FusionTwo.Inclusion α → Nat → Prop :=
fun {α : Type} [BEq α] (I : ObeliskV6.Cited.FusionTwo.Inclusion α) (components : Nat) => components = I.doubleCosetCount
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionTwo.CorollaryE
