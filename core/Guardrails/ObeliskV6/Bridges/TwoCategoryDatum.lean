import ObeliskV6.Bridges.TwoCategoryDatum

/-! # Guard entries for `ObeliskV6.Bridges.TwoCategoryDatum`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TwoCategoryDatum — `core/ObeliskV6/Bridges/TwoCategoryDatum.lean` -/

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.sgn : Bool → Obelisk.MeridianSymmetry.Sign :=
fun (b : Bool) => if b = true then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.sgn

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.toSym : ObeliskV6.Cocycles.Z2xZ2.G → Obelisk.MeridianSymmetry.Sym :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  { swap := false, ex := ObeliskV6.Bridges.TwoCategoryDatum.sgn g.fst,
    ey := ObeliskV6.Bridges.TwoCategoryDatum.sgn g.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.toSym

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul (g h : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.TwoCategoryDatum.toSym (ObeliskV6.Cocycles.Z2xZ2.add g h) =
    (ObeliskV6.Bridges.TwoCategoryDatum.toSym g).mul (ObeliskV6.Bridges.TwoCategoryDatum.toSym h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_mul

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  Obelisk.MeridianSymmetry.inKlein (ObeliskV6.Bridges.TwoCategoryDatum.toSym g) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_in_klein

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective (g h : ObeliskV6.Cocycles.Z2xZ2.G)
  (e : ObeliskV6.Bridges.TwoCategoryDatum.toSym g = ObeliskV6.Bridges.TwoCategoryDatum.toSym h) : g = h
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_injective

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein (s : Obelisk.MeridianSymmetry.Sym)
  (hs : Obelisk.MeridianSymmetry.inKlein s = true) :
  ∃ (g : ObeliskV6.Cocycles.Z2xZ2.G), ObeliskV6.Bridges.TwoCategoryDatum.toSym g = s
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_onto_klein

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.toSym_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.toSym_values

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.toSym_values :
  ObeliskV6.Bridges.TwoCategoryDatum.toSym (true, false) = Obelisk.MeridianSymmetry.sx ∧
    ObeliskV6.Bridges.TwoCategoryDatum.toSym (false, true) = Obelisk.MeridianSymmetry.sy ∧
      ObeliskV6.Bridges.TwoCategoryDatum.toSym (true, true) = Obelisk.MeridianSymmetry.c ∧
        ObeliskV6.Bridges.TwoCategoryDatum.toSym ObeliskV6.Cocycles.Z2xZ2.zero = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.toSym_values

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.inHG : ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => !g.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.inHG

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.TwoCategoryDatum.inHG g = true ↔
    Obelisk.MeridianSymmetry.inH (ObeliskV6.Bridges.TwoCategoryDatum.toSym g) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.inHG_iff

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H (a b c d : ObeliskV6.Cocycles.Z2xZ2.G)
  (ha : ObeliskV6.Bridges.TwoCategoryDatum.inHG a = true) : ObeliskV6.Cocycles.Z2xZ2.pi a b c d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.pi_vanishes_on_H

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff (g g' : ObeliskV6.Cocycles.Z2xZ2.G) :
  (∃ (h1 : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (h2 : ObeliskV6.Cocycles.Z2xZ2.G),
        ObeliskV6.Bridges.TwoCategoryDatum.inHG h1 = true ∧
          ObeliskV6.Bridges.TwoCategoryDatum.inHG h2 = true ∧
            ObeliskV6.Cocycles.Z2xZ2.add h1 (ObeliskV6.Cocycles.Z2xZ2.add g h2) = g') ↔
    g.fst = g'.fst
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.double_coset_klein_iff

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels : List Bool :=
(List.map (fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => g.fst) ObeliskV6.Cocycles.Z2xZ2.allG).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count : ObeliskV6.Bridges.TwoCategoryDatum.kleinLabels.length = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.klein_label_count

/--
info: def ObeliskV6.Bridges.TwoCategoryDatum.kleinInclusion : ObeliskV6.Cited.FusionTwo.Inclusion
  ObeliskV6.Cocycles.Z2xZ2.G :=
{ elts := ObeliskV6.Cocycles.Z2xZ2.allG, mul := ObeliskV6.Cocycles.Z2xZ2.add,
  inH := ObeliskV6.Bridges.TwoCategoryDatum.inHG }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategoryDatum.kleinInclusion

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.klein_double_cosets' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.klein_double_cosets

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.klein_double_cosets :
  ObeliskV6.Bridges.TwoCategoryDatum.kleinInclusion.doubleCosetCount = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.klein_double_cosets

/--
info: 'ObeliskV6.Bridges.TwoCategoryDatum.klein_components' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategoryDatum.klein_components

/--
info: ObeliskV6.Bridges.TwoCategoryDatum.klein_components (components : Nat)
  (hE : ObeliskV6.Cited.FusionTwo.CorollaryE ObeliskV6.Bridges.TwoCategoryDatum.kleinInclusion components) :
  components = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategoryDatum.klein_components
