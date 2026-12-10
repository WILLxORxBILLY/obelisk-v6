import ObeliskV6.Bridges.Games.GHZ

/-! # Guard entries for `ObeliskV6.Bridges.Games.GHZ`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.GHZ — `core/ObeliskV6/Bridges/Games/GHZ.lean` -/

/--
info: def ObeliskV6.Bridges.Games.GHZ.Xm : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.ManyCells.oneCell true false
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.Xm

/--
info: def ObeliskV6.Bridges.Games.GHZ.Zm : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.ManyCells.oneCell false true
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.Zm

/--
info: def ObeliskV6.Bridges.Games.GHZ.w3 : ObeliskV6.Bridges.ManyCells.Mat →
  ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (A B C : ObeliskV6.Bridges.ManyCells.Mat) =>
  ObeliskV6.Bridges.ManyCells.kron (ObeliskV6.Bridges.ManyCells.kron A B) C
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.w3

/--
info: def ObeliskV6.Bridges.Games.GHZ.XXX : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.Games.GHZ.w3 ObeliskV6.Bridges.Games.GHZ.Xm ObeliskV6.Bridges.Games.GHZ.Xm
  ObeliskV6.Bridges.Games.GHZ.Xm
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.XXX

/--
info: def ObeliskV6.Bridges.Games.GHZ.XZZ : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.Games.GHZ.w3 ObeliskV6.Bridges.Games.GHZ.Xm ObeliskV6.Bridges.Games.GHZ.Zm
  ObeliskV6.Bridges.Games.GHZ.Zm
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.XZZ

/--
info: def ObeliskV6.Bridges.Games.GHZ.ZXZ : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.Games.GHZ.w3 ObeliskV6.Bridges.Games.GHZ.Zm ObeliskV6.Bridges.Games.GHZ.Xm
  ObeliskV6.Bridges.Games.GHZ.Zm
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.ZXZ

/--
info: def ObeliskV6.Bridges.Games.GHZ.ZZX : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.Games.GHZ.w3 ObeliskV6.Bridges.Games.GHZ.Zm ObeliskV6.Bridges.Games.GHZ.Zm
  ObeliskV6.Bridges.Games.GHZ.Xm
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.ZZX

/--
info: 'ObeliskV6.Bridges.Games.GHZ.words_commute' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.words_commute

/--
info: ObeliskV6.Bridges.Games.GHZ.words_commute :
  ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XXX ObeliskV6.Bridges.Games.GHZ.XZZ =
      ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.XXX ∧
    ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XXX ObeliskV6.Bridges.Games.GHZ.ZXZ =
        ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZXZ ObeliskV6.Bridges.Games.GHZ.XXX ∧
      ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XXX ObeliskV6.Bridges.Games.GHZ.ZZX =
          ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZZX ObeliskV6.Bridges.Games.GHZ.XXX ∧
        ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.ZXZ =
            ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZXZ ObeliskV6.Bridges.Games.GHZ.XZZ ∧
          ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.ZZX =
              ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZZX ObeliskV6.Bridges.Games.GHZ.XZZ ∧
            ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZXZ ObeliskV6.Bridges.Games.GHZ.ZZX =
              ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.ZZX ObeliskV6.Bridges.Games.GHZ.ZXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.words_commute

/--
info: 'ObeliskV6.Bridges.Games.GHZ.product_rule' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.product_rule

/--
info: ObeliskV6.Bridges.Games.GHZ.product_rule :
  ObeliskV6.Bridges.ManyCells.mmul
      (ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.ZXZ)
      ObeliskV6.Bridges.Games.GHZ.ZZX =
    ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.Games.GHZ.XXX
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.product_rule

/--
info: def ObeliskV6.Bridges.Games.GHZ.mv : ObeliskV6.Bridges.ManyCells.Mat → List Int → List Int :=
fun (A : ObeliskV6.Bridges.ManyCells.Mat) (v : List Int) =>
  List.map
    (fun (row : List Int) =>
      List.foldl (fun (acc : Int) (k : Nat) => acc + row.getD k 0 * v.getD k 0) 0 (List.range row.length))
    A
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.mv

/--
info: def ObeliskV6.Bridges.Games.GHZ.psi : List Int :=
[-1, 1, 1, 1, 1, 1, 1, -1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.psi

/--
info: def ObeliskV6.Bridges.Games.GHZ.neg : List Int → List Int :=
fun (v : List Int) => List.map (fun (x : Int) => -x) v
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.neg

/--
info: 'ObeliskV6.Bridges.Games.GHZ.fixed_direction' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.fixed_direction

/--
info: ObeliskV6.Bridges.Games.GHZ.fixed_direction :
  ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.XXX ObeliskV6.Bridges.Games.GHZ.psi =
      ObeliskV6.Bridges.Games.GHZ.psi ∧
    ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.psi =
        ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi ∧
      ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.ZXZ ObeliskV6.Bridges.Games.GHZ.psi =
          ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi ∧
        ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.ZZX ObeliskV6.Bridges.Games.GHZ.psi =
          ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.fixed_direction

/--
info: def ObeliskV6.Bridges.Games.GHZ.sg : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.sg

/--
info: 'ObeliskV6.Bridges.Games.GHZ.no_classical' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.no_classical

/--
info: ObeliskV6.Bridges.Games.GHZ.no_classical (x1 z1 x2 z2 x3 z3 : Bool) :
  ¬(ObeliskV6.Bridges.Games.GHZ.sg x1 * ObeliskV6.Bridges.Games.GHZ.sg x2 * ObeliskV6.Bridges.Games.GHZ.sg x3 = 1 ∧
      ObeliskV6.Bridges.Games.GHZ.sg x1 * ObeliskV6.Bridges.Games.GHZ.sg z2 * ObeliskV6.Bridges.Games.GHZ.sg z3 = -1 ∧
        ObeliskV6.Bridges.Games.GHZ.sg z1 * ObeliskV6.Bridges.Games.GHZ.sg x2 * ObeliskV6.Bridges.Games.GHZ.sg z3 = -1 ∧
          ObeliskV6.Bridges.Games.GHZ.sg z1 * ObeliskV6.Bridges.Games.GHZ.sg z2 * ObeliskV6.Bridges.Games.GHZ.sg x3 =
            -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.no_classical

/--
info: def ObeliskV6.Bridges.Games.GHZ.wins : Bool → Bool → Bool → Bool → Bool → Bool → Nat :=
fun (x1 z1 x2 z2 x3 z3 : Bool) =>
  (((if
            ObeliskV6.Bridges.Games.GHZ.sg x1 * ObeliskV6.Bridges.Games.GHZ.sg x2 * ObeliskV6.Bridges.Games.GHZ.sg x3 =
              1 then
          1
        else 0) +
        if
            ObeliskV6.Bridges.Games.GHZ.sg x1 * ObeliskV6.Bridges.Games.GHZ.sg z2 * ObeliskV6.Bridges.Games.GHZ.sg z3 =
              -1 then
          1
        else 0) +
      if
          ObeliskV6.Bridges.Games.GHZ.sg z1 * ObeliskV6.Bridges.Games.GHZ.sg x2 * ObeliskV6.Bridges.Games.GHZ.sg z3 =
            -1 then
        1
      else 0) +
    if
        ObeliskV6.Bridges.Games.GHZ.sg z1 * ObeliskV6.Bridges.Games.GHZ.sg z2 * ObeliskV6.Bridges.Games.GHZ.sg x3 =
          -1 then
      1
    else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.wins

/--
info: 'ObeliskV6.Bridges.Games.GHZ.classical_three_of_four' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.classical_three_of_four

/--
info: ObeliskV6.Bridges.Games.GHZ.classical_three_of_four :
  (∀ (x1 z1 x2 z2 x3 z3 : Bool), ObeliskV6.Bridges.Games.GHZ.wins x1 z1 x2 z2 x3 z3 ≤ 3) ∧
    ObeliskV6.Bridges.Games.GHZ.wins false false false false false true = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.classical_three_of_four

/--
info: 'ObeliskV6.Bridges.Games.GHZ.quantum_certain' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.quantum_certain

/--
info: ObeliskV6.Bridges.Games.GHZ.quantum_certain :
  ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.XXX ObeliskV6.Bridges.Games.GHZ.psi =
      ObeliskV6.Bridges.Games.GHZ.psi ∧
    ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.XZZ ObeliskV6.Bridges.Games.GHZ.psi =
        ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi ∧
      ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.ZXZ ObeliskV6.Bridges.Games.GHZ.psi =
          ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi ∧
        ObeliskV6.Bridges.Games.GHZ.mv ObeliskV6.Bridges.Games.GHZ.ZZX ObeliskV6.Bridges.Games.GHZ.psi =
          ObeliskV6.Bridges.Games.GHZ.neg ObeliskV6.Bridges.Games.GHZ.psi
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.quantum_certain

/--
info: def ObeliskV6.Bridges.Games.GHZ.sympN3 : Nat → Nat → Bool :=
fun (v w : Nat) =>
  List.foldl
    (fun (acc : Bool) (i : Nat) =>
      acc ^^
        (ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt w (3 + i) ^^
          ObeliskV6.Bridges.ManyCells.bt v (3 + i) && ObeliskV6.Bridges.ManyCells.bt w i))
    false (List.range 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.sympN3

/--
info: def ObeliskV6.Bridges.Games.GHZ.xxx : Nat :=
7
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.xxx

/--
info: def ObeliskV6.Bridges.Games.GHZ.xzz : Nat :=
1 + 8 * 6
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.xzz

/--
info: def ObeliskV6.Bridges.Games.GHZ.zxz : Nat :=
2 + 8 * 5
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.zxz

/--
info: def ObeliskV6.Bridges.Games.GHZ.ghzL : List Nat :=
[0, ObeliskV6.Bridges.Games.GHZ.xxx, ObeliskV6.Bridges.Games.GHZ.xzz, ObeliskV6.Bridges.Games.GHZ.zxz,
  ObeliskV6.Bridges.Games.GHZ.xxx ^^^ ObeliskV6.Bridges.Games.GHZ.xzz,
  ObeliskV6.Bridges.Games.GHZ.xxx ^^^ ObeliskV6.Bridges.Games.GHZ.zxz,
  ObeliskV6.Bridges.Games.GHZ.xzz ^^^ ObeliskV6.Bridges.Games.GHZ.zxz,
  ObeliskV6.Bridges.Games.GHZ.xxx ^^^ ObeliskV6.Bridges.Games.GHZ.xzz ^^^ ObeliskV6.Bridges.Games.GHZ.zxz]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.ghzL

/--
info: 'ObeliskV6.Bridges.Games.GHZ.ghz_card' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.ghz_card

/--
info: ObeliskV6.Bridges.Games.GHZ.ghz_card : ObeliskV6.Bridges.Games.GHZ.ghzL.eraseDups.length = 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.ghz_card

/--
info: 'ObeliskV6.Bridges.Games.GHZ.ghz_isotropic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.ghz_isotropic

/--
info: ObeliskV6.Bridges.Games.GHZ.ghz_isotropic :
  (ObeliskV6.Bridges.Games.GHZ.ghzL.all fun (v : Nat) =>
      ObeliskV6.Bridges.Games.GHZ.ghzL.all fun (w : Nat) => !ObeliskV6.Bridges.Games.GHZ.sympN3 v w) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.ghz_isotropic

/--
info: def ObeliskV6.Bridges.Games.GHZ.yCount3 : Nat → Nat :=
fun (v : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt v (3 + i))
      (List.range 3)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.yCount3

/--
info: 'ObeliskV6.Bridges.Games.GHZ.ghz_real' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.ghz_real

/--
info: ObeliskV6.Bridges.Games.GHZ.ghz_real :
  (ObeliskV6.Bridges.Games.GHZ.ghzL.all fun (v : Nat) => ObeliskV6.Bridges.Games.GHZ.yCount3 v % 2 == 0) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.ghz_real

/--
info: def ObeliskV6.Bridges.Games.GHZ.support3 : Nat → Nat :=
fun (v : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.ManyCells.bt v i || ObeliskV6.Bridges.ManyCells.bt v (3 + i))
      (List.range 3)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.GHZ.support3

/--
info: 'ObeliskV6.Bridges.Games.GHZ.ghz_entangled' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.GHZ.ghz_entangled

/--
info: ObeliskV6.Bridges.Games.GHZ.ghz_entangled :
  (ObeliskV6.Bridges.Games.GHZ.ghzL.all fun (v : Nat) =>
      v == 0 || decide (2 ≤ ObeliskV6.Bridges.Games.GHZ.support3 v)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.GHZ.ghz_entangled
