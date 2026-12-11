import ObeliskV6.Bridges.Games.ThreeCellBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.Games.ThreeCellBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.ThreeCellBoundaries — `core/ObeliskV6/Bridges/Games/ThreeCellBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3 : Nat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (v : Nat) =>
  ObeliskV6.Bridges.ManyCells.kron
    (ObeliskV6.Bridges.ManyCells.kron
      (ObeliskV6.Bridges.ManyCells.oneCell (ObeliskV6.Bridges.ManyCells.bt v 0) (ObeliskV6.Bridges.ManyCells.bt v 3))
      (ObeliskV6.Bridges.ManyCells.oneCell (ObeliskV6.Bridges.ManyCells.bt v 1) (ObeliskV6.Bridges.ManyCells.bt v 4)))
    (ObeliskV6.Bridges.ManyCells.oneCell (ObeliskV6.Bridges.ManyCells.bt v 2) (ObeliskV6.Bridges.ManyCells.bt v 5))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.q3 : Nat → Bool :=
fun (v : Nat) =>
  ObeliskV6.Bridges.ManyCells.bt v 0 && ObeliskV6.Bridges.ManyCells.bt v 3 ^^
      ObeliskV6.Bridges.ManyCells.bt v 1 && ObeliskV6.Bridges.ManyCells.bt v 4 ^^
    ObeliskV6.Bridges.ManyCells.bt v 2 && ObeliskV6.Bridges.ManyCells.bt v 5
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.q3

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ : Nat → Nat :=
fun (v : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt v (3 + i))
      (List.range 3)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries : List (List Nat × List Int × List Int) :=
[([0, 1, 2, 3, 4, 5, 6, 7], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 32, 33, 34, 35], [1, 0, 1, 0, 1, 0, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 4, 5, 16, 17, 20, 21], [1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 6, 7, 48, 49, 54, 55], [1, 0, 0, 1, 1, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 16, 17, 32, 33, 48, 49], [1, 0, 0, 0, 1, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 20, 21, 34, 35, 54, 55], [1, 1, 1, -1, 1, 1, 1, -1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 2, 4, 6, 8, 10, 12, 14], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 2, 5, 7, 40, 42, 45, 47], [1, 0, 1, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 2, 8, 10, 32, 34, 40, 42], [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 2, 12, 14, 33, 35, 45, 47], [1, 1, 1, 1, 1, -1, 1, -1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 3, 4, 7, 24, 27, 28, 31], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 3, 5, 6, 56, 59, 61, 62], [1, 0, 0, 1, 0, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 3, 24, 27, 32, 35, 56, 59], [1, 0, 0, 0, 0, 0, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 3, 28, 31, 33, 34, 61, 62], [1, 1, 1, -1, 1, -1, 1, 1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 4, 8, 12, 16, 20, 24, 28], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 4, 10, 14, 17, 21, 27, 31], [1, 1, 1, 1, 1, 1, -1, -1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 5, 16, 21, 40, 45, 56, 61], [1, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 5, 17, 20, 42, 47, 59, 62], [1, 1, 1, -1, 1, 1, -1, 1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 6, 8, 14, 48, 54, 56, 62], [1, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 6, 10, 12, 49, 55, 59, 61], [1, 1, 1, 1, 1, -1, -1, 1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 7, 24, 31, 40, 47, 48, 55], [1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 7, 27, 28, 42, 45, 49, 54], [1, 1, 1, -1, -1, 1, 1, 1], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 8, 16, 24, 32, 40, 48, 56], [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
  ([0, 8, 20, 28, 34, 42, 54, 62], [1, 1, 1, -1, 0, 0, 0, 0], [1, 1, 1, 1, 1, -1, -1]),
  ([0, 10, 17, 27, 32, 42, 49, 59], [1, 0, 1, 0, 1, 0, -1, 0], [1, 1, -1, 1, 1, 1, -1]),
  ([0, 10, 21, 31, 34, 40, 55, 61], [1, 0, 1, 0, 0, 1, 0, -1], [1, 1, -1, 1, 1, -1, 1]),
  ([0, 12, 16, 28, 33, 45, 49, 61], [1, 1, 0, 0, 1, -1, 0, 0], [1, 1, 1, 1, -1, 1, -1]),
  ([0, 12, 20, 24, 35, 47, 55, 59], [1, 1, 0, 0, 0, 0, 1, -1], [1, 1, 1, 1, -1, -1, 1]),
  ([0, 14, 17, 31, 33, 47, 48, 62], [1, 0, 0, 1, 1, 0, 0, -1], [1, 1, -1, 1, -1, 1, 1]),
  ([0, 14, 21, 27, 35, 45, 54, 56], [0, 1, 1, 0, 1, 0, 0, -1], [1, 1, -1, 1, -1, -1, -1])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.words : List Nat → List Nat :=
fun (L : List Nat) => List.filter (fun (x : Nat) => x != 0) L
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.words

/--
info: 'ObeliskV6.Bridges.Games.ThreeCellBoundaries.valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeCellBoundaries.valid

/--
info: ObeliskV6.Bridges.Games.ThreeCellBoundaries.valid :
  ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.length = 30 ∧
    (List.map (fun (x : List Nat × List Int × List Int) => x.fst)
              ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries).eraseDups.length =
        30 ∧
      (ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.all fun (B : List Nat × List Int × List Int) =>
          ((B.fst.length == 8 && B.fst.contains 0 &&
                B.fst.all fun (v : Nat) => B.fst.all fun (w : Nat) => B.fst.contains (v ^^^ w)) &&
              B.fst.all fun (v : Nat) => B.fst.all fun (w : Nat) => !ObeliskV6.Bridges.Games.GHZ.sympN3 v w) &&
            B.fst.all fun (v : Nat) => !ObeliskV6.Bridges.Games.ThreeCellBoundaries.q3 v) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeCellBoundaries.valid

/--
info: 'ObeliskV6.Bridges.Games.ThreeCellBoundaries.quantum_certain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeCellBoundaries.quantum_certain

/--
info: ObeliskV6.Bridges.Games.ThreeCellBoundaries.quantum_certain :
  (ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.all fun (B : List Nat × List Int × List Int) =>
      (B.snd.fst.any fun (x : Int) => x != 0) &&
        ((ObeliskV6.Bridges.Games.ThreeCellBoundaries.words B.fst).zip B.snd.snd).all fun (p : Nat × Int) =>
          ObeliskV6.Bridges.Games.GHZ.mv (ObeliskV6.Bridges.Games.ThreeCellBoundaries.W3 p.fst) B.snd.fst ==
            List.map (fun (x : Int) => p.snd * x) B.snd.fst) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeCellBoundaries.quantum_certain

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.letter : Nat → Nat → Option Nat :=
fun (v i : Nat) =>
  match ObeliskV6.Bridges.ManyCells.bt v i, ObeliskV6.Bridges.ManyCells.bt v (3 + i) with
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2
  | false, false => none
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.letter

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.answer : Nat → Nat → Nat → Int :=
fun (s i l : Nat) => if (s / 2 ^ (3 * i + l) % 2 == 1) = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.answer

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.wordValue : Nat → Nat → Int :=
fun (s v : Nat) =>
  List.foldl (fun (x1 x2 : Int) => x1 * x2) 1
    (List.map
      (fun (i : Nat) =>
        match ObeliskV6.Bridges.Games.ThreeCellBoundaries.letter v i with
        | some l => ObeliskV6.Bridges.Games.ThreeCellBoundaries.answer s i l
        | none => 1)
      (List.range 3))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.wordValue

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.wins : List Nat × List Int × List Int → Nat → Nat :=
fun (B : List Nat × List Int × List Int) (s : Nat) =>
  (List.filter
      (fun (p : Nat × Int) =>
        ObeliskV6.Bridges.Games.ThreeCellBoundaries.wordValue s p.fst ==
          if (ObeliskV6.Bridges.Games.ThreeCellBoundaries.nJ p.fst / 2 % 2 == 1) = true then -p.snd else p.snd)
      ((ObeliskV6.Bridges.Games.ThreeCellBoundaries.words B.fst).zip B.snd.snd)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.wins

/--
info: def ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 : List Nat → Bool :=
fun (L : List Nat) =>
  (ObeliskV6.Bridges.Games.ThreeCellBoundaries.words L).all fun (v : Nat) =>
    decide (2 ≤ ObeliskV6.Bridges.Games.GHZ.support3 v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3

/--
info: 'ObeliskV6.Bridges.Games.ThreeCellBoundaries.defect_iff_entangled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeCellBoundaries.defect_iff_entangled

/--
info: ObeliskV6.Bridges.Games.ThreeCellBoundaries.defect_iff_entangled :
  (ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries.all fun (B : List Nat × List Int × List Int) =>
      if ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 B.fst = true then
        ((List.range 512).all fun (s : Nat) => decide (ObeliskV6.Bridges.Games.ThreeCellBoundaries.wins B s ≤ 6)) &&
          (List.range 512).any fun (s : Nat) => ObeliskV6.Bridges.Games.ThreeCellBoundaries.wins B s == 6
      else (List.range 512).any fun (s : Nat) => ObeliskV6.Bridges.Games.ThreeCellBoundaries.wins B s == 7) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeCellBoundaries.defect_iff_entangled

/--
info: 'ObeliskV6.Bridges.Games.ThreeCellBoundaries.counts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeCellBoundaries.counts

/--
info: ObeliskV6.Bridges.Games.ThreeCellBoundaries.counts :
  (List.filter
          (fun (B : List Nat × List Int × List Int) => ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 B.fst)
          ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries).length =
      10 ∧
    (List.filter
          (fun (B : List Nat × List Int × List Int) => !ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 B.fst)
          ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries).length =
      20
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeCellBoundaries.counts

/--
info: 'ObeliskV6.Bridges.Games.ThreeCellBoundaries.mermin_boundary' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ThreeCellBoundaries.mermin_boundary

/--
info: ObeliskV6.Bridges.Games.ThreeCellBoundaries.mermin_boundary :
  ((List.filter
          (fun (B : List Nat × List Int × List Int) => ObeliskV6.Bridges.Games.ThreeCellBoundaries.entangled3 B.fst)
          ObeliskV6.Bridges.Games.ThreeCellBoundaries.boundaries).any
      fun (B : List Nat × List Int × List Int) =>
      B.fst == ObeliskV6.Bridges.ManyCells.isort ObeliskV6.Bridges.Games.GHZ.ghzL) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ThreeCellBoundaries.mermin_boundary
