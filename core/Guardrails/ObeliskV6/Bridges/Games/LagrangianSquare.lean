import ObeliskV6.Bridges.Games.LagrangianSquare

/-! # Guard entries for `ObeliskV6.Bridges.Games.LagrangianSquare`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.LagrangianSquare — `core/ObeliskV6/Bridges/Games/LagrangianSquare.lean` -/

/--
info: def ObeliskV6.Bridges.Games.LagrangianSquare.bosonic : List (List Nat) :=
List.filter (fun (S : List Nat) => S.all fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.qN v)
  ObeliskV6.Bridges.ManyCells.lagrangians
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.LagrangianSquare.bosonic

/--
info: def ObeliskV6.Bridges.Games.LagrangianSquare.cols : List (List Nat) :=
List.map
  (fun (c : Nat) =>
    List.map (fun (r : Nat) => (ObeliskV6.Bridges.Games.MagicSquare.sq.getD r []).getD c 0) (List.range 3))
  (List.range 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.LagrangianSquare.cols

/--
info: def ObeliskV6.Bridges.Games.LagrangianSquare.lines : List (List Nat) :=
List.map (fun (l : List Nat) => ObeliskV6.Bridges.ManyCells.isort (0 :: l))
  (ObeliskV6.Bridges.Games.MagicSquare.sq ++ ObeliskV6.Bridges.Games.LagrangianSquare.cols)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.LagrangianSquare.lines

/--
info: 'ObeliskV6.Bridges.Games.LagrangianSquare.bosonic_are_lines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.LagrangianSquare.bosonic_are_lines

/--
info: ObeliskV6.Bridges.Games.LagrangianSquare.bosonic_are_lines :
  ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.length = 6 ∧
    ObeliskV6.Bridges.Games.LagrangianSquare.lines.length = 6 ∧
      (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (S : List Nat) =>
            ObeliskV6.Bridges.Games.LagrangianSquare.lines.contains S) =
          true ∧
        (ObeliskV6.Bridges.Games.LagrangianSquare.lines.all fun (S : List Nat) =>
            ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains S) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.LagrangianSquare.bosonic_are_lines

/--
info: def ObeliskV6.Bridges.Games.LagrangianSquare.bosons : List Nat :=
List.filter (fun (v : Nat) => v != 0 && !ObeliskV6.Bridges.ManyCells.qN v) (List.range 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.LagrangianSquare.bosons

/--
info: 'ObeliskV6.Bridges.Games.LagrangianSquare.bosons_twice' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.LagrangianSquare.bosons_twice

/--
info: ObeliskV6.Bridges.Games.LagrangianSquare.bosons_twice :
  ObeliskV6.Bridges.Games.LagrangianSquare.bosons.length = 9 ∧
    (ObeliskV6.Bridges.Games.LagrangianSquare.bosons.all fun (v : Nat) =>
          (List.filter (fun (x : List Nat) => x.contains v) ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).length ==
            2) =
        true ∧
      ((List.filter ObeliskV6.Bridges.ManyCells.qN (List.range 16)).all fun (v : Nat) =>
          !ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.any fun (x : List Nat) => x.contains v) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.LagrangianSquare.bosons_twice

/--
info: def ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign : List Nat → Int :=
fun (S : List Nat) =>
  have P :=
    ObeliskV6.Bridges.ManyCells.mmul
      (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W (S.getD 1 0))
        (ObeliskV6.Bridges.ManyCells.W (S.getD 2 0)))
      (ObeliskV6.Bridges.ManyCells.W (S.getD 3 0));
  if (P == ObeliskV6.Bridges.Games.MagicSquare.I4) = true then 1
  else if (P == ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.Games.MagicSquare.I4) = true then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign

/--
info: 'ObeliskV6.Bridges.Games.LagrangianSquare.boundary_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.LagrangianSquare.boundary_signs

/--
info: ObeliskV6.Bridges.Games.LagrangianSquare.boundary_signs :
  ((List.map ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).all
        fun (s : Int) => s == 1 || s == -1) =
      true ∧
    (List.filter (fun (x : Int) => x == -1)
          (List.map ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign
            ObeliskV6.Bridges.Games.LagrangianSquare.bosonic)).length =
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.LagrangianSquare.boundary_signs

/--
info: 'ObeliskV6.Bridges.Games.LagrangianSquare.sign_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.LagrangianSquare.sign_product

/--
info: ObeliskV6.Bridges.Games.LagrangianSquare.sign_product :
  List.foldl (fun (x1 x2 : Int) => x1 * x2) 1
      (List.map ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign
        ObeliskV6.Bridges.Games.LagrangianSquare.bosonic) =
    -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.LagrangianSquare.sign_product

/--
info: 'ObeliskV6.Bridges.Games.LagrangianSquare.negative_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.LagrangianSquare.negative_boundary

/--
info: ObeliskV6.Bridges.Games.LagrangianSquare.negative_boundary :
  List.filter (fun (S : List Nat) => ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign S == -1)
      ObeliskV6.Bridges.Games.LagrangianSquare.bosonic =
    [ObeliskV6.Bridges.ManyCells.isort [0, 9, 6, 15]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.LagrangianSquare.negative_boundary
