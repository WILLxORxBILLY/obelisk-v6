import ObeliskV6.Bridges.Games.BoundaryCocycle

/-! # Guard entries for `ObeliskV6.Bridges.Games.BoundaryCocycle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.BoundaryCocycle — `core/ObeliskV6/Bridges/Games/BoundaryCocycle.lean` -/

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 : Nat → Nat → Bool :=
fun (v w : Nat) =>
  ObeliskV6.Bridges.ManyCells.bt v 3 && ObeliskV6.Bridges.ManyCells.bt w 0 ^^
      ObeliskV6.Bridges.ManyCells.bt v 4 && ObeliskV6.Bridges.ManyCells.bt w 1 ^^
    ObeliskV6.Bridges.ManyCells.bt v 5 && ObeliskV6.Bridges.ManyCells.bt w 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.beta3

/--
info: 'ObeliskV6.Bridges.Games.BoundaryCocycle.beta3_cocycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.BoundaryCocycle.beta3_cocycle

/--
info: ObeliskV6.Bridges.Games.BoundaryCocycle.beta3_cocycle :
  ((List.range 64).all fun (v : Nat) =>
      (List.range 64).all fun (w : Nat) =>
        (List.range 64).all fun (u : Nat) =>
          !(ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 w u ^^
                ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 (v ^^^ w) u ^^
              (ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 v (w ^^^ u) ^^
                ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 v w))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.BoundaryCocycle.beta3_cocycle

/--
info: 'ObeliskV6.Bridges.Games.BoundaryCocycle.product_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.BoundaryCocycle.product_rule

/--
info: ObeliskV6.Bridges.Games.BoundaryCocycle.product_rule :
  (ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.all fun (B : List Nat × List Int × List Int) =>
      B.fst.all fun (v : Nat) =>
        B.fst.all fun (w : Nat) =>
          ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3 v)
              (ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3 w) ==
            ObeliskV6.Bridges.ManyCells.smulM
              (if ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 v w = true then -1 else 1)
              (ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3 (v ^^^ w))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.BoundaryCocycle.product_rule

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.jParity : Nat → Bool :=
fun (n : Nat) => n / 2 % 2 == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.jParity

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.betaY : Nat → Nat → Bool :=
fun (v w : Nat) =>
  ObeliskV6.Bridges.Games.BoundaryCocycle.beta3 v w ^^
    (ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ v) ^^
        ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ w) ^^
      ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ (v ^^^ w)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.betaY

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.loc : Nat → Nat → Bool :=
fun (s v : Nat) => ObeliskV6.Bridges.Games.ThreeCellBoundaries.wordValue s v == -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.loc

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.splitsBy : List Nat → Nat → Bool :=
fun (L : List Nat) (s : Nat) =>
  L.all fun (v : Nat) =>
    L.all fun (w : Nat) =>
      ObeliskV6.Bridges.Games.BoundaryCocycle.betaY v w ==
        (ObeliskV6.Bridges.Games.BoundaryCocycle.loc s v ^^ ObeliskV6.Bridges.Games.BoundaryCocycle.loc s w ^^
          ObeliskV6.Bridges.Games.BoundaryCocycle.loc s (v ^^^ w))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.splitsBy

/--
info: 'ObeliskV6.Bridges.Games.BoundaryCocycle.local_split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.BoundaryCocycle.local_split_iff

/--
info: ObeliskV6.Bridges.Games.BoundaryCocycle.local_split_iff :
  (ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.all fun (B : List Nat × List Int × List Int) =>
      (List.range 512).any (ObeliskV6.Bridges.Games.BoundaryCocycle.splitsBy B.fst) ==
        !ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 B.fst) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.BoundaryCocycle.local_split_iff

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.ans2 : Nat → Nat → Nat → Bool :=
fun (s i l : Nat) => s / 2 ^ (3 * i + l) % 2 == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.ans2

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.letter2 : Nat → Nat → Option Nat :=
fun (v i : Nat) =>
  match ObeliskV6.Bridges.ManyCells.bt v i, ObeliskV6.Bridges.ManyCells.bt v (2 + i) with
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2
  | false, false => none
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.letter2

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.loc2 : Nat → Nat → Bool :=
fun (s v : Nat) =>
  List.foldl
    (fun (acc : Bool) (i : Nat) =>
      match ObeliskV6.Bridges.Games.BoundaryCocycle.letter2 v i with
      | some l => acc ^^ ObeliskV6.Bridges.Games.BoundaryCocycle.ans2 s i l
      | none => acc)
    false (List.range 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.loc2

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.nJ2 : Nat → Nat :=
fun (v : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt v (2 + i))
      (List.range 2)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.nJ2

/--
info: def ObeliskV6.Bridges.Games.BoundaryCocycle.betaY2 : Nat → Nat → Bool :=
fun (v w : Nat) =>
  ObeliskV6.Bridges.ManyCells.signN v w ^^
    (ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.BoundaryCocycle.nJ2 v) ^^
        ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.BoundaryCocycle.nJ2 w) ^^
      ObeliskV6.Bridges.Games.BoundaryCocycle.jParity (ObeliskV6.Bridges.Games.BoundaryCocycle.nJ2 (v ^^^ w)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.BoundaryCocycle.betaY2

/--
info: 'ObeliskV6.Bridges.Games.BoundaryCocycle.two_cell_local' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.BoundaryCocycle.two_cell_local

/--
info: ObeliskV6.Bridges.Games.BoundaryCocycle.two_cell_local :
  (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (L : List Nat) =>
      (List.range 64).any fun (s : Nat) =>
        L.all fun (v : Nat) =>
          L.all fun (w : Nat) =>
            ObeliskV6.Bridges.Games.BoundaryCocycle.betaY2 v w ==
              (ObeliskV6.Bridges.Games.BoundaryCocycle.loc2 s v ^^ ObeliskV6.Bridges.Games.BoundaryCocycle.loc2 s w ^^
                ObeliskV6.Bridges.Games.BoundaryCocycle.loc2 s (v ^^^ w))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.BoundaryCocycle.two_cell_local
