import ObeliskV6.Bridges.TwoCategory

/-! # Guard entries for `ObeliskV6.Bridges.TwoCategory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TwoCategory — `core/ObeliskV6/Bridges/TwoCategory.lean` -/

/--
info: def ObeliskV6.Bridges.TwoCategory.cosetLabels : List Obelisk.MeridianSymmetry.Coset :=
(List.map Obelisk.MeridianSymmetry.coset Obelisk.MeridianSymmetry.elts).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategory.cosetLabels

/--
info: 'ObeliskV6.Bridges.TwoCategory.double_coset_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.double_coset_count

/--
info: ObeliskV6.Bridges.TwoCategory.double_coset_count : ObeliskV6.Bridges.TwoCategory.cosetLabels.length = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.double_coset_count

/--
info: def ObeliskV6.Bridges.TwoCategory.meridianInclusion : ObeliskV6.Cited.FusionTwo.Inclusion
  Obelisk.MeridianSymmetry.Sym :=
{ elts := Obelisk.MeridianSymmetry.elts, mul := Obelisk.MeridianSymmetry.Sym.mul, inH := Obelisk.MeridianSymmetry.inH }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoCategory.meridianInclusion

/--
info: 'ObeliskV6.Bridges.TwoCategory.meridian_double_cosets' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.meridian_double_cosets

/--
info: ObeliskV6.Bridges.TwoCategory.meridian_double_cosets :
  ObeliskV6.Bridges.TwoCategory.meridianInclusion.doubleCosetCount = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.meridian_double_cosets

/--
info: 'ObeliskV6.Bridges.TwoCategory.meridian_components' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.meridian_components

/--
info: ObeliskV6.Bridges.TwoCategory.meridian_components (components : Nat)
  (hE : ObeliskV6.Cited.FusionTwo.CorollaryE ObeliskV6.Bridges.TwoCategory.meridianInclusion components) :
  components = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.meridian_components

/--
info: 'ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial

/--
info: ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial : ObeliskV6.Cited.FusionTwo.klein.Nontrivial
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoCategory.klein_datum_nontrivial
