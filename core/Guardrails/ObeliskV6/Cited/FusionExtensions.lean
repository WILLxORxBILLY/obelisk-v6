import ObeliskV6.Cited.FusionExtensions

/-! # Guard entries for `ObeliskV6.Cited.FusionExtensions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.FusionExtensions — `core/ObeliskV6/Cited/FusionExtensions.lean` -/

/--
info: structure ObeliskV6.Cited.FusionExtensions.TYGroupData (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Cited.FusionExtensions.TYGroupData.elts : List α
  ObeliskV6.Cited.FusionExtensions.TYGroupData.mul : α → α → α
  ObeliskV6.Cited.FusionExtensions.TYGroupData.inv : α → α
  ObeliskV6.Cited.FusionExtensions.TYGroupData.one : α
  ObeliskV6.Cited.FusionExtensions.TYGroupData.odd : α → Bool
  ObeliskV6.Cited.FusionExtensions.TYGroupData.inH : α → Bool
  ObeliskV6.Cited.FusionExtensions.TYGroupData.pi : α → α → α → α → Int
constructor:
  ObeliskV6.Cited.FusionExtensions.TYGroupData.mk {α : Type} (elts : List α) (mul : α → α → α) (inv : α → α) (one : α)
    (odd inH : α → Bool) (pi : α → α → α → α → Int) : ObeliskV6.Cited.FusionExtensions.TYGroupData α
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.Hl : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → List α :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) => List.filter T.inH T.elts
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.Hl

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.conj : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → α → α → α :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (g y : α) => T.mul (T.mul g y) (T.inv g)
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.conj

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.conjH : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → α → List α :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (g : α) => List.map (T.conj g) T.Hl
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.conjH

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.evens : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → List α :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) => List.filter (fun (g : α) => !T.odd g) T.elts
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.evens

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.odds : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → List α :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) => List.filter T.odd T.elts
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.odds

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.closeStep : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionExtensions.TYGroupData α → List α → List α :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (s : List α) =>
  (s ++ List.flatMap (fun (a : α) => List.map (fun (b : α) => T.mul a b) s) s).eraseDups
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.closeStep

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.normalClosure : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionExtensions.TYGroupData α → List α :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) =>
  List.foldl (fun (s : List α) (x : Nat) => T.closeStep s)
    (List.flatMap (fun (g : α) => List.map (T.conj g) T.Hl) T.elts).eraseDups (List.range T.elts.length)
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.normalClosure

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.conditions : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionExtensions.TYGroupData α → Bool :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) =>
  ((((((T.elts.all fun (a : α) => T.elts.all fun (b : α) => T.odd (T.mul a b) == (T.odd a ^^ T.odd b)) &&
                T.elts.any T.odd &&
              T.Hl.all fun (h : α) => !T.odd h) &&
            T.evens.all fun (g : α) => T.normalClosure.contains g) &&
          T.normalClosure.all fun (g : α) => !T.odd g) &&
        T.odds.all fun (g : α) =>
          T.odds.all fun (g' : α) => T.Hl.any fun (h₁ : α) => T.Hl.any fun (h₂ : α) => T.mul (T.mul h₁ g) h₂ == g') &&
      T.odds.all fun (g : α) =>
        List.filter (fun (h : α) => (T.conjH g).contains h) T.Hl == [T.one] &&
            (List.flatMap (fun (h : α) => List.map (fun (f : α) => T.mul h f) (T.conjH g)) T.Hl).eraseDups.length ==
              T.evens.length &&
          (List.flatMap (fun (h : α) => List.map (fun (f : α) => T.mul h f) (T.conjH g)) T.Hl).length ==
            T.evens.length) &&
    T.Hl.all fun (a : α) =>
      T.Hl.all fun (b : α) => T.Hl.all fun (c : α) => T.Hl.all fun (d : α) => T.pi a b c d % 2 == 0
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.conditions

/--
info: def ObeliskV6.Cited.FusionExtensions.TYGroupData.IsCocycle : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → Prop :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) =>
  ∀ (a b c d e : α),
    (T.pi b c d e - T.pi (T.mul a b) c d e + T.pi a (T.mul b c) d e - T.pi a b (T.mul c d) e + T.pi a b c (T.mul d e) -
          T.pi a b c d) %
        2 =
      0
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYGroupData.IsCocycle

/--
info: def ObeliskV6.Cited.FusionExtensions.TYDefectCriterion : {α : Type} →
  [BEq α] →
    ObeliskV6.Cited.FusionExtensions.TYGroupData α → (ObeliskV6.Cited.FusionExtensions.TYGroupData α → Prop) → Prop :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α)
    (hasDefect : ObeliskV6.Cited.FusionExtensions.TYGroupData α → Prop) =>
  T.IsCocycle → T.conditions = true → hasDefect T
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYDefectCriterion

/--
info: def ObeliskV6.Cited.FusionExtensions.TYDefectFusion : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionExtensions.TYGroupData α → (List α → Prop) → Prop :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (fusionIs : List α → Prop) =>
  ∀ (g : α), g ∈ T.elts → T.odd g = true → fusionIs (T.conjH g)
-/
#guard_msgs in
#print ObeliskV6.Cited.FusionExtensions.TYDefectFusion
