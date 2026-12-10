import ObeliskV6.Forms.RamondSign

/-! # Guard entries for `ObeliskV6.Forms.RamondSign`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.RamondSign — `ObeliskV6/Forms/RamondSign.lean` -/

/--
info: def ObeliskV6.Forms.RamondSign.other : List ObeliskV6.Forms.CodePair.W :=
ObeliskV6.Forms.CodePair.span [[1, 1, 0, 0], [0, 2, 1, 3], [0, 0, 2, 2]]
-/
#guard_msgs in
#print ObeliskV6.Forms.RamondSign.other

/--
info: def ObeliskV6.Forms.RamondSign.IsShadow : List ObeliskV6.Forms.CodePair.W → ObeliskV6.Forms.CodePair.W → Bool :=
fun (C : List ObeliskV6.Forms.CodePair.W) (nu : ObeliskV6.Forms.CodePair.W) =>
  C.all fun (c : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.beta nu c == ObeliskV6.Forms.CodePair.q c
-/
#guard_msgs in
#print ObeliskV6.Forms.RamondSign.IsShadow

/--
info: def ObeliskV6.Forms.RamondSign.sgnR : ObeliskV6.Forms.CodePair.W → Int :=
fun (c : ObeliskV6.Forms.CodePair.W) => if (ObeliskV6.Forms.CodePair.q c == 0) = true then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Forms.RamondSign.sgnR

/--
info: def ObeliskV6.Forms.RamondSign.ramond : List ObeliskV6.Forms.CodePair.W →
  ObeliskV6.Forms.CodePair.W → List ObeliskV6.Forms.CodePair.W → ObeliskV6.Forms.CodePair.W → Int :=
fun (C : List ObeliskV6.Forms.CodePair.W) (nc : ObeliskV6.Forms.CodePair.W) (D : List ObeliskV6.Forms.CodePair.W)
    (nd : ObeliskV6.Forms.CodePair.W) =>
  List.foldl (fun (x1 x2 : Int) => x1 + x2) 0
    (List.flatMap
      (fun (c : ObeliskV6.Forms.CodePair.W) =>
        List.map
          (fun (d : ObeliskV6.Forms.CodePair.W) =>
            if (ObeliskV6.Forms.CodePair.addW c nc == ObeliskV6.Forms.CodePair.addW d nd) = true then
              ObeliskV6.Forms.RamondSign.sgnR c * ObeliskV6.Forms.RamondSign.sgnR d
            else 0)
          D)
      C)
-/
#guard_msgs in
#print ObeliskV6.Forms.RamondSign.ramond

/--
info: 'ObeliskV6.Forms.RamondSign.shadows' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.RamondSign.shadows

/--
info: ObeliskV6.Forms.RamondSign.shadows :
  ObeliskV6.Forms.RamondSign.IsShadow ObeliskV6.Forms.CodePair.gtvw [2, 0, 0, 0] = true ∧
    ObeliskV6.Forms.RamondSign.IsShadow ObeliskV6.Forms.CodePair.enriques [0, 0, 2, 0] = true ∧
      ObeliskV6.Forms.RamondSign.IsShadow ObeliskV6.Forms.RamondSign.other [2, 0, 0, 0] = true
-/
#guard_msgs in
#check ObeliskV6.Forms.RamondSign.shadows

/--
info: 'ObeliskV6.Forms.RamondSign.other_self_dual' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.RamondSign.other_self_dual

/--
info: ObeliskV6.Forms.RamondSign.other_self_dual : ObeliskV6.Forms.CodePair.selfDual ObeliskV6.Forms.RamondSign.other = true
-/
#guard_msgs in
#check ObeliskV6.Forms.RamondSign.other_self_dual

/--
info: 'ObeliskV6.Forms.RamondSign.other_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.RamondSign.other_odd

/--
info: ObeliskV6.Forms.RamondSign.other_odd :
  (ObeliskV6.Forms.RamondSign.other.any fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.q w != 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.RamondSign.other_odd

/--
info: 'ObeliskV6.Forms.RamondSign.counts_tie' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.RamondSign.counts_tie

/--
info: ObeliskV6.Forms.RamondSign.counts_tie :
  (List.filter (fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.gtvw.contains w)
          ObeliskV6.Forms.CodePair.enriques).length =
      8 ∧
    (List.filter (fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.RamondSign.other.contains w)
          ObeliskV6.Forms.CodePair.enriques).length =
      8
-/
#guard_msgs in
#check ObeliskV6.Forms.RamondSign.counts_tie

/--
info: 'ObeliskV6.Forms.RamondSign.signs_differ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.RamondSign.signs_differ

/--
info: ObeliskV6.Forms.RamondSign.signs_differ :
  ObeliskV6.Forms.RamondSign.ramond ObeliskV6.Forms.CodePair.enriques [0, 0, 2, 0] ObeliskV6.Forms.CodePair.gtvw
        [2, 0, 0, 0] =
      8 ∧
    ObeliskV6.Forms.RamondSign.ramond ObeliskV6.Forms.CodePair.enriques [0, 0, 2, 0] ObeliskV6.Forms.RamondSign.other
        [2, 0, 0, 0] =
      -8
-/
#guard_msgs in
#check ObeliskV6.Forms.RamondSign.signs_differ
