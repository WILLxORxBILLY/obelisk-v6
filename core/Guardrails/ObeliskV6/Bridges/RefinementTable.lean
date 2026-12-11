import ObeliskV6.Bridges.RefinementTable

/-! # Guard entries for `ObeliskV6.Bridges.RefinementTable`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.RefinementTable — `core/ObeliskV6/Bridges/RefinementTable.lean` -/

/--
info: def ObeliskV6.Bridges.RefinementTable.gX : ObeliskV6.Cocycles.Z2xZ2.G :=
(false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.gX

/--
info: def ObeliskV6.Bridges.RefinementTable.gZ : ObeliskV6.Cocycles.Z2xZ2.G :=
(true, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.gZ

/--
info: def ObeliskV6.Bridges.RefinementTable.gXZ : ObeliskV6.Cocycles.Z2xZ2.G :=
(true, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.gXZ

/--
info: 'ObeliskV6.Bridges.RefinementTable.gens_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.gens_eq

/--
info: ObeliskV6.Bridges.RefinementTable.gens_eq :
  ObeliskV6.Bridges.RefinementTable.gX = ObeliskV6.Bridges.LadderBoundaries.gX ∧
    ObeliskV6.Bridges.RefinementTable.gZ = ObeliskV6.Bridges.LadderBoundaries.gZ ∧
      ObeliskV6.Bridges.RefinementTable.gXZ = ObeliskV6.Bridges.LadderBoundaries.gXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.gens_eq

/--
info: def ObeliskV6.Bridges.RefinementTable.chiB : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) => a.fst && b.snd ^^ a.snd && b.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.chiB

/--
info: 'ObeliskV6.Bridges.RefinementTable.chiB_eq_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.chiB_eq_chi

/--
info: ObeliskV6.Bridges.RefinementTable.chiB_eq_chi :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.chiB a b == (ObeliskV6.Bridges.LadderSurface.chi a b % 2 == 1)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.chiB_eq_chi

/--
info: def ObeliskV6.Bridges.RefinementTable.refine : Bool × Bool → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (r : Bool × Bool) (a : ObeliskV6.Cocycles.Z2xZ2.G) => r.fst && a.snd ^^ r.snd && a.fst ^^ a.fst && a.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.refine

/--
info: def ObeliskV6.Bridges.RefinementTable.isRefinement : (ObeliskV6.Cocycles.Z2xZ2.G → Bool) → Bool :=
fun (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
    ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
      q (ObeliskV6.Cocycles.Z2xZ2.add a b) == (q a ^^ q b ^^ ObeliskV6.Bridges.RefinementTable.chiB a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.isRefinement

/--
info: def ObeliskV6.Bridges.RefinementTable.allR : List (Bool × Bool) :=
[(false, false), (true, false), (false, true), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.allR

/--
info: 'ObeliskV6.Bridges.RefinementTable.refine_is_refinement' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.refine_is_refinement

/--
info: ObeliskV6.Bridges.RefinementTable.refine_is_refinement :
  (ObeliskV6.Bridges.RefinementTable.allR.all fun (r : Bool × Bool) =>
      ObeliskV6.Bridges.RefinementTable.isRefinement (ObeliskV6.Bridges.RefinementTable.refine r)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.refine_is_refinement

/--
info: 'ObeliskV6.Bridges.RefinementTable.refinements_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.refinements_all

/--
info: ObeliskV6.Bridges.RefinementTable.refinements_all (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool)
  (hq : ObeliskV6.Bridges.RefinementTable.isRefinement q = true) (h0 : q ObeliskV6.Cocycles.Z2xZ2.zero = false)
  (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  q a =
    ObeliskV6.Bridges.RefinementTable.refine
      (q ObeliskV6.Bridges.RefinementTable.gX, q ObeliskV6.Bridges.RefinementTable.gZ) a
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.refinements_all

/--
info: def ObeliskV6.Bridges.RefinementTable.qWords : ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
ObeliskV6.Bridges.RefinementTable.refine (false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.qWords

/--
info: def ObeliskV6.Bridges.RefinementTable.qCone : ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
ObeliskV6.Bridges.RefinementTable.refine (true, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.qCone

/--
info: 'ObeliskV6.Bridges.RefinementTable.qWords_eq_qf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.qWords_eq_qf

/--
info: ObeliskV6.Bridges.RefinementTable.qWords_eq_qf :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.RefinementTable.qWords a == (ObeliskV6.Bridges.OneFormSandwich.qf a == 1)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.qWords_eq_qf

/--
info: 'ObeliskV6.Bridges.RefinementTable.differ_by_character' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.differ_by_character

/--
info: ObeliskV6.Bridges.RefinementTable.differ_by_character (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.RefinementTable.qCone a = (ObeliskV6.Bridges.RefinementTable.qWords a ^^ (a.fst ^^ a.snd))
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.differ_by_character

/--
info: def ObeliskV6.Bridges.RefinementTable.betaG : Bool × Bool × Bool →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (c : Bool × Bool × Bool) (a b : ObeliskV6.Cocycles.Z2xZ2.G) =>
  c.fst && a.fst && b.snd ^^ c.snd.fst && a.snd && b.snd ^^ c.snd.snd && a.fst && b.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.betaG

/--
info: def ObeliskV6.Bridges.RefinementTable.beta : Bool × Bool →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (r : Bool × Bool) => ObeliskV6.Bridges.RefinementTable.betaG (true, r.fst, r.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.beta

/--
info: 'ObeliskV6.Bridges.RefinementTable.beta_diag' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.beta_diag

/--
info: ObeliskV6.Bridges.RefinementTable.beta_diag :
  (ObeliskV6.Bridges.RefinementTable.allR.all fun (r : Bool × Bool) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.beta r a a == ObeliskV6.Bridges.RefinementTable.refine r a) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.beta_diag

/--
info: 'ObeliskV6.Bridges.RefinementTable.beta_skew' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.beta_skew

/--
info: ObeliskV6.Bridges.RefinementTable.beta_skew :
  (ObeliskV6.Bridges.RefinementTable.allR.all fun (r : Bool × Bool) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.RefinementTable.beta r a b ^^ ObeliskV6.Bridges.RefinementTable.beta r b a) ==
            ObeliskV6.Bridges.RefinementTable.chiB a b) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.beta_skew

/--
info: def ObeliskV6.Bridges.RefinementTable.emul : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) →
  Bool × ObeliskV6.Cocycles.Z2xZ2.G → Bool × ObeliskV6.Cocycles.Z2xZ2.G → Bool × ObeliskV6.Cocycles.Z2xZ2.G :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) (x y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
  (x.fst ^^ y.fst ^^ β x.snd y.snd, ObeliskV6.Cocycles.Z2xZ2.add x.snd y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.emul

/--
info: def ObeliskV6.Bridges.RefinementTable.elts : List (Bool × ObeliskV6.Cocycles.Z2xZ2.G) :=
List.flatMap (fun (s : Bool) => List.map (fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (s, a)) ObeliskV6.Cocycles.Z2xZ2.allG)
  [false, true]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.elts

/--
info: def ObeliskV6.Bridges.RefinementTable.isAbelian : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) →
  Bool :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  ObeliskV6.Bridges.RefinementTable.elts.all fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
    ObeliskV6.Bridges.RefinementTable.elts.all fun (y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.RefinementTable.emul β x y == ObeliskV6.Bridges.RefinementTable.emul β y x
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.isAbelian

/--
info: def ObeliskV6.Bridges.RefinementTable.order4 : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) → Nat :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  (List.filter
      (fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.emul β x x != (false, ObeliskV6.Cocycles.Z2xZ2.zero))
      ObeliskV6.Bridges.RefinementTable.elts).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.order4

/--
info: inductive ObeliskV6.Bridges.RefinementTable.Ext : Type
number of parameters: 0
constructors:
ObeliskV6.Bridges.RefinementTable.Ext.z2cubed : ObeliskV6.Bridges.RefinementTable.Ext
ObeliskV6.Bridges.RefinementTable.Ext.z4z2 : ObeliskV6.Bridges.RefinementTable.Ext
ObeliskV6.Bridges.RefinementTable.Ext.d4 : ObeliskV6.Bridges.RefinementTable.Ext
ObeliskV6.Bridges.RefinementTable.Ext.q8 : ObeliskV6.Bridges.RefinementTable.Ext
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.Ext

/--
info: def ObeliskV6.Bridges.RefinementTable.extType : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) →
  Option ObeliskV6.Bridges.RefinementTable.Ext :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  match ObeliskV6.Bridges.RefinementTable.isAbelian β, ObeliskV6.Bridges.RefinementTable.order4 β with
  | true, 0 => some ObeliskV6.Bridges.RefinementTable.Ext.z2cubed
  | true, 4 => some ObeliskV6.Bridges.RefinementTable.Ext.z4z2
  | false, 2 => some ObeliskV6.Bridges.RefinementTable.Ext.d4
  | false, 6 => some ObeliskV6.Bridges.RefinementTable.Ext.q8
  | x, x_1 => none
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.extType

/--
info: def ObeliskV6.Bridges.RefinementTable.gauss : (ObeliskV6.Cocycles.Z2xZ2.G → Bool) → Int :=
fun (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  (List.map (fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => if q a = true then -1 else 1) ObeliskV6.Cocycles.Z2xZ2.allG).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.gauss

/--
info: def ObeliskV6.Bridges.RefinementTable.walls : (ObeliskV6.Cocycles.Z2xZ2.G → Bool) → List ObeliskV6.Cocycles.Z2xZ2.G :=
fun (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  List.filter (fun (u : ObeliskV6.Cocycles.Z2xZ2.G) => u != ObeliskV6.Cocycles.Z2xZ2.zero && !q u)
    ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.walls

/--
info: def ObeliskV6.Bridges.RefinementTable.table : Bool × Bool →
  Option ObeliskV6.Bridges.RefinementTable.Ext × Int × List ObeliskV6.Cocycles.Z2xZ2.G :=
fun (r : Bool × Bool) =>
  (ObeliskV6.Bridges.RefinementTable.extType (ObeliskV6.Bridges.RefinementTable.beta r),
    ObeliskV6.Bridges.RefinementTable.gauss (ObeliskV6.Bridges.RefinementTable.refine r),
    ObeliskV6.Bridges.RefinementTable.walls (ObeliskV6.Bridges.RefinementTable.refine r))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.table

/--
info: 'ObeliskV6.Bridges.RefinementTable.words_row' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.words_row

/--
info: ObeliskV6.Bridges.RefinementTable.words_row :
  ObeliskV6.Bridges.RefinementTable.table (false, false) =
    (some ObeliskV6.Bridges.RefinementTable.Ext.d4, 2,
      [ObeliskV6.Bridges.RefinementTable.gX, ObeliskV6.Bridges.RefinementTable.gZ])
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.words_row

/--
info: 'ObeliskV6.Bridges.RefinementTable.words_walls_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.words_walls_eq

/--
info: ObeliskV6.Bridges.RefinementTable.words_walls_eq :
  ObeliskV6.Bridges.RefinementTable.walls ObeliskV6.Bridges.RefinementTable.qWords =
    ObeliskV6.Bridges.OneFormSandwich.quadLagr
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.words_walls_eq

/--
info: 'ObeliskV6.Bridges.RefinementTable.cone_row' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.cone_row

/--
info: ObeliskV6.Bridges.RefinementTable.cone_row :
  ObeliskV6.Bridges.RefinementTable.table (true, true) = (some ObeliskV6.Bridges.RefinementTable.Ext.q8, -2, [])
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.cone_row

/--
info: 'ObeliskV6.Bridges.RefinementTable.table_all' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.table_all

/--
info: ObeliskV6.Bridges.RefinementTable.table_all :
  ObeliskV6.Bridges.RefinementTable.table (true, false) =
      (some ObeliskV6.Bridges.RefinementTable.Ext.d4, 2,
        [ObeliskV6.Bridges.RefinementTable.gZ, ObeliskV6.Bridges.RefinementTable.gXZ]) ∧
    ObeliskV6.Bridges.RefinementTable.table (false, true) =
      (some ObeliskV6.Bridges.RefinementTable.Ext.d4, 2,
        [ObeliskV6.Bridges.RefinementTable.gX, ObeliskV6.Bridges.RefinementTable.gXZ])
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.table_all

/--
info: 'ObeliskV6.Bridges.RefinementTable.extension_classes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.extension_classes

/--
info: ObeliskV6.Bridges.RefinementTable.extension_classes :
  List.flatMap
      (fun (u : Bool) =>
        List.flatMap
          (fun (x : Bool) =>
            List.map
              (fun (z : Bool) =>
                ObeliskV6.Bridges.RefinementTable.extType (ObeliskV6.Bridges.RefinementTable.betaG (u, x, z)))
              [false, true])
          [false, true])
      [false, true] =
    [some ObeliskV6.Bridges.RefinementTable.Ext.z2cubed, some ObeliskV6.Bridges.RefinementTable.Ext.z4z2,
      some ObeliskV6.Bridges.RefinementTable.Ext.z4z2, some ObeliskV6.Bridges.RefinementTable.Ext.z4z2,
      some ObeliskV6.Bridges.RefinementTable.Ext.d4, some ObeliskV6.Bridges.RefinementTable.Ext.d4,
      some ObeliskV6.Bridges.RefinementTable.Ext.d4, some ObeliskV6.Bridges.RefinementTable.Ext.q8]
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.extension_classes

/--
info: def ObeliskV6.Bridges.RefinementTable.coneLift : Bool × ObeliskV6.Cocycles.Z2xZ2.G → Int × Nat :=
fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.ConeSign.bmul
    (ObeliskV6.Bridges.ConeSign.bmul (if x.fst = true then -1 else 1, 0)
      (if x.snd.snd = true then ObeliskV6.Bridges.ConeSign.Fhat else (1, 0)))
    (if x.snd.fst = true then ObeliskV6.Bridges.ConeSign.chat else (1, 0))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.coneLift

/--
info: 'ObeliskV6.Bridges.RefinementTable.cone_lift_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.cone_lift_hom

/--
info: ObeliskV6.Bridges.RefinementTable.cone_lift_hom :
  (ObeliskV6.Bridges.RefinementTable.elts.all fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.RefinementTable.elts.all fun (y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.coneLift
            (ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true)) x y) ==
          ObeliskV6.Bridges.ConeSign.bmul (ObeliskV6.Bridges.RefinementTable.coneLift x)
            (ObeliskV6.Bridges.RefinementTable.coneLift y)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.cone_lift_hom

/--
info: 'ObeliskV6.Bridges.RefinementTable.cone_lift_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.cone_lift_injective

/--
info: ObeliskV6.Bridges.RefinementTable.cone_lift_injective :
  (ObeliskV6.Bridges.RefinementTable.elts.all fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.RefinementTable.elts.all fun (y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.coneLift x != ObeliskV6.Bridges.RefinementTable.coneLift y || x == y) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.cone_lift_injective

/--
info: def ObeliskV6.Bridges.RefinementTable.auts : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[(ObeliskV6.Bridges.RefinementTable.gX, ObeliskV6.Bridges.RefinementTable.gZ),
  (ObeliskV6.Bridges.RefinementTable.gZ, ObeliskV6.Bridges.RefinementTable.gX),
  (ObeliskV6.Bridges.RefinementTable.gX, ObeliskV6.Bridges.RefinementTable.gXZ),
  (ObeliskV6.Bridges.RefinementTable.gXZ, ObeliskV6.Bridges.RefinementTable.gX),
  (ObeliskV6.Bridges.RefinementTable.gZ, ObeliskV6.Bridges.RefinementTable.gXZ),
  (ObeliskV6.Bridges.RefinementTable.gXZ, ObeliskV6.Bridges.RefinementTable.gZ)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.auts

/--
info: def ObeliskV6.Bridges.RefinementTable.autApply : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.add (if a.snd = true then g.fst else ObeliskV6.Cocycles.Z2xZ2.zero)
    (if a.fst = true then g.snd else ObeliskV6.Cocycles.Z2xZ2.zero)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.autApply

/--
info: 'ObeliskV6.Bridges.RefinementTable.auts_are_automorphisms' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.auts_are_automorphisms

/--
info: ObeliskV6.Bridges.RefinementTable.auts_are_automorphisms :
  (ObeliskV6.Bridges.RefinementTable.auts.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.RefinementTable.autApply g (ObeliskV6.Cocycles.Z2xZ2.add a b) ==
              ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.RefinementTable.autApply g a)
                (ObeliskV6.Bridges.RefinementTable.autApply g b) &&
            (a == b ||
              ObeliskV6.Bridges.RefinementTable.autApply g a != ObeliskV6.Bridges.RefinementTable.autApply g b)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.auts_are_automorphisms

/--
info: def ObeliskV6.Bridges.RefinementTable.carries : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G →
  (Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G → (Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) (P P' : (Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.RefinementTable.refine P'.fst (ObeliskV6.Bridges.RefinementTable.autApply g a) ==
        ObeliskV6.Bridges.RefinementTable.refine P.fst a) &&
    ObeliskV6.Bridges.RefinementTable.autApply g P.snd == P'.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.carries

/--
info: def ObeliskV6.Bridges.RefinementTable.evenPairs : List ((Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G) :=
List.flatMap
  (fun (r : Bool × Bool) =>
    List.map (fun (u : ObeliskV6.Cocycles.Z2xZ2.G) => (r, u))
      (ObeliskV6.Bridges.RefinementTable.walls (ObeliskV6.Bridges.RefinementTable.refine r)))
  (List.filter
    (fun (r : Bool × Bool) => ObeliskV6.Bridges.RefinementTable.gauss (ObeliskV6.Bridges.RefinementTable.refine r) == 2)
    ObeliskV6.Bridges.RefinementTable.allR)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RefinementTable.evenPairs

/--
info: 'ObeliskV6.Bridges.RefinementTable.s3_torsor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.s3_torsor

/--
info: ObeliskV6.Bridges.RefinementTable.s3_torsor :
  ObeliskV6.Bridges.RefinementTable.evenPairs.length = 6 ∧
    (ObeliskV6.Bridges.RefinementTable.evenPairs.all fun (P : (Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.evenPairs.all fun (P' : (Bool × Bool) × ObeliskV6.Cocycles.Z2xZ2.G) =>
          (List.filter
                (fun (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) =>
                  ObeliskV6.Bridges.RefinementTable.carries g P P')
                ObeliskV6.Bridges.RefinementTable.auts).length ==
            1) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.s3_torsor

/--
info: 'ObeliskV6.Bridges.RefinementTable.cone_fixed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RefinementTable.cone_fixed

/--
info: ObeliskV6.Bridges.RefinementTable.cone_fixed :
  (ObeliskV6.Bridges.RefinementTable.auts.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Bridges.RefinementTable.qCone (ObeliskV6.Bridges.RefinementTable.autApply g a) ==
          ObeliskV6.Bridges.RefinementTable.qCone a) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RefinementTable.cone_fixed
