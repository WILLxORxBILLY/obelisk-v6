import ObeliskV6.Cited.ENO
import ObeliskV6.Cited.FusionTwo
import ObeliskV6.Cited.ZSMV

/-! # Guardrails for the layer `Cited`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cited: Etingof–Nikshych–Ostrik, arXiv:0909.3140v2 — `ObeliskV6/Cited/ENO.lean` -/

/--
info: def ObeliskV6.Cited.ENO.Prop_10_3_cyclic : Nat → Prop :=
fun (n : Nat) =>
  ((ObeliskV6.Forms.Hyperbolic.lagrangians n).all fun (L : List (Nat × Nat)) =>
      (ObeliskV6.Forms.Hyperbolic.divisors n).any fun (d : Nat) => ObeliskV6.Forms.Hyperbolic.Ldlist n d == L) =
    true
-/
#guard_msgs in
#print ObeliskV6.Cited.ENO.Prop_10_3_cyclic

/--
info: def ObeliskV6.Cited.ENO.GradeOneClass : (Nat × Nat) × Nat × Nat → Nat → Prop :=
fun (c1 : (Nat × Nat) × Nat × Nat) (k : Nat) =>
  c1 ∈ ObeliskV6.Forms.Orthogonal.symmetries ∧ ObeliskV6.Forms.Orthogonal.kerCount c1 = k
-/
#guard_msgs in
#print ObeliskV6.Cited.ENO.GradeOneClass

/--
info: 'ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked

/--
info: ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked (n : Nat) :
  n ∈ [1, 2, 3, 4, 5, 6, 7] → ObeliskV6.Cited.ENO.Prop_10_3_cyclic n
-/
#guard_msgs in
#check ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked

/-! ## ObeliskV6.Cited.ENO — `ObeliskV6/Cited/ENO.lean` -/

/--
info: 'ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all

/--
info: ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all (n : Nat) : ObeliskV6.Cited.ENO.Prop_10_3_cyclic n
-/
#guard_msgs in
#check ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all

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

/-! ## ObeliskV6.Cited.ZSMV — `ObeliskV6/Cited/ZSMV.lean` -/

/--
info: def ObeliskV6.Cited.ZSMV.Eq_4_4 : Nat → (Nat → Nat) → (Nat → Rat) → Prop :=
fun (size : Nat) (dsq : Nat → Nat) (e : Nat → Rat) =>
  ∀ (a : Nat), a < size → e a = (↑(List.map dsq (List.range size)).sum : Rat) / (↑(dsq a) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.ZSMV.Eq_4_4
