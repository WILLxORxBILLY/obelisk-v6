import ObeliskV6.Forms.CodePair

/-! # Guard entries for `ObeliskV6.Forms.CodePair`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.CodePair — `ObeliskV6/Forms/CodePair.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.CodePair.W : Type :=
List Nat
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.W

/--
info: def ObeliskV6.Forms.CodePair.addW : ObeliskV6.Forms.CodePair.W →
  ObeliskV6.Forms.CodePair.W → ObeliskV6.Forms.CodePair.W :=
fun (x y : ObeliskV6.Forms.CodePair.W) => List.map (fun (p : Nat × Nat) => (p.fst + p.snd) % 4) (List.zip x y)
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.addW

/--
info: def ObeliskV6.Forms.CodePair.smul : Nat → ObeliskV6.Forms.CodePair.W → ObeliskV6.Forms.CodePair.W :=
fun (k : Nat) (x : ObeliskV6.Forms.CodePair.W) => List.map (fun (a : Nat) => k * a % 4) x
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.smul

/--
info: def ObeliskV6.Forms.CodePair.q : ObeliskV6.Forms.CodePair.W → Nat :=
fun (w : ObeliskV6.Forms.CodePair.W) => (List.getD w 0 0 * List.getD w 2 0 + List.getD w 1 0 * List.getD w 3 0) % 4
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.q

/--
info: def ObeliskV6.Forms.CodePair.beta : ObeliskV6.Forms.CodePair.W → ObeliskV6.Forms.CodePair.W → Nat :=
fun (x y : ObeliskV6.Forms.CodePair.W) =>
  (ObeliskV6.Forms.CodePair.q (ObeliskV6.Forms.CodePair.addW x y) + 8 - ObeliskV6.Forms.CodePair.q x -
      ObeliskV6.Forms.CodePair.q y) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.beta

/--
info: def ObeliskV6.Forms.CodePair.allW : List ObeliskV6.Forms.CodePair.W :=
List.flatMap
  (fun (a : Nat) =>
    List.flatMap
      (fun (b : Nat) =>
        List.flatMap (fun (c : Nat) => List.map (fun (d : Nat) => [a, b, c, d]) (List.range 4)) (List.range 4))
      (List.range 4))
  (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.allW

/--
info: def ObeliskV6.Forms.CodePair.span : List ObeliskV6.Forms.CodePair.W → List ObeliskV6.Forms.CodePair.W :=
fun (x : List ObeliskV6.Forms.CodePair.W) => List.brecOn x ObeliskV6.Forms.CodePair.span._f
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.span

/--
info: def ObeliskV6.Forms.CodePair.gtvw : List ObeliskV6.Forms.CodePair.W :=
ObeliskV6.Forms.CodePair.span [[1, 1, 1, 1], [0, 0, 2, 2], [0, 2, 0, 2]]
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.gtvw

/--
info: def ObeliskV6.Forms.CodePair.enriques : List ObeliskV6.Forms.CodePair.W :=
ObeliskV6.Forms.CodePair.span [[0, 0, 1, 1], [1, 3, 0, 2]]
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.enriques

/--
info: def ObeliskV6.Forms.CodePair.selfDual : List ObeliskV6.Forms.CodePair.W → Bool :=
fun (C : List ObeliskV6.Forms.CodePair.W) =>
  (C.length == 16 &&
      C.all fun (x : ObeliskV6.Forms.CodePair.W) =>
        C.all fun (y : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.beta x y == 0) &&
    ObeliskV6.Forms.CodePair.allW.all fun (w : ObeliskV6.Forms.CodePair.W) =>
      (!C.all fun (c : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.beta w c == 0) || C.contains w
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.selfDual

/--
info: 'ObeliskV6.Forms.CodePair.gtvw_self_dual' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.gtvw_self_dual

/--
info: ObeliskV6.Forms.CodePair.gtvw_self_dual : ObeliskV6.Forms.CodePair.selfDual ObeliskV6.Forms.CodePair.gtvw = true
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.gtvw_self_dual

/--
info: 'ObeliskV6.Forms.CodePair.enriques_self_dual' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.enriques_self_dual

/--
info: ObeliskV6.Forms.CodePair.enriques_self_dual : ObeliskV6.Forms.CodePair.selfDual ObeliskV6.Forms.CodePair.enriques = true
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.enriques_self_dual

/--
info: 'ObeliskV6.Forms.CodePair.both_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.both_odd

/--
info: ObeliskV6.Forms.CodePair.both_odd :
  (ObeliskV6.Forms.CodePair.gtvw.any fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.q w != 0) = true ∧
    (ObeliskV6.Forms.CodePair.enriques.any fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.q w != 0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.both_odd

/--
info: def ObeliskV6.Forms.CodePair.common : List ObeliskV6.Forms.CodePair.W :=
List.filter (fun (w : ObeliskV6.Forms.CodePair.W) => ObeliskV6.Forms.CodePair.enriques.contains w)
  ObeliskV6.Forms.CodePair.gtvw
-/
#guard_msgs in
#print ObeliskV6.Forms.CodePair.common

/--
info: 'ObeliskV6.Forms.CodePair.annulus_eight' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.annulus_eight

/--
info: ObeliskV6.Forms.CodePair.annulus_eight : ObeliskV6.Forms.CodePair.common.length = 8
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.annulus_eight

/--
info: 'ObeliskV6.Forms.CodePair.intersection_generated' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.intersection_generated

/--
info: ObeliskV6.Forms.CodePair.intersection_generated :
  ((ObeliskV6.Forms.CodePair.span [[1, 3, 1, 3], [0, 0, 2, 2]]).all fun (w : ObeliskV6.Forms.CodePair.W) =>
        ObeliskV6.Forms.CodePair.common.contains w) =
      true ∧
    (ObeliskV6.Forms.CodePair.common.all fun (w : ObeliskV6.Forms.CodePair.W) =>
        (ObeliskV6.Forms.CodePair.span [[1, 3, 1, 3], [0, 0, 2, 2]]).contains w) =
      true
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.intersection_generated

/--
info: 'ObeliskV6.Forms.CodePair.labels_anticommute' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CodePair.labels_anticommute

/--
info: ObeliskV6.Forms.CodePair.labels_anticommute :
  ObeliskV6.Forms.CodePair.enriques.contains [0, 0, 1, 1] = true ∧
    ObeliskV6.Forms.CodePair.gtvw.contains [0, 0, 1, 1] = false ∧
      ObeliskV6.Forms.CodePair.gtvw.contains [0, 2, 0, 2] = true ∧
        ObeliskV6.Forms.CodePair.enriques.contains [0, 2, 0, 2] = false ∧
          ObeliskV6.Forms.CodePair.beta [0, 0, 1, 1] [0, 2, 0, 2] = 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CodePair.labels_anticommute
