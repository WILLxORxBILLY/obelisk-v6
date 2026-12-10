import ObeliskV6.Bridges.Games.MagicSquare

/-! # Guard entries for `ObeliskV6.Bridges.Games.MagicSquare`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.MagicSquare — `core/ObeliskV6/Bridges/Games/MagicSquare.lean` -/

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.I4 : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.ManyCells.W 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.I4

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.sq : List (List Nat) :=
[[1, 2, 3], [8, 4, 12], [9, 6, 15]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.sq

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.rowW : Nat → Nat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (r c : Nat) => ObeliskV6.Bridges.ManyCells.W ((ObeliskV6.Bridges.Games.MagicSquare.sq.getD r []).getD c 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.rowW

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.rows_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.rows_commute

/--
info: ObeliskV6.Bridges.Games.MagicSquare.rows_commute :
  ([0, 1, 2].all fun (r : Nat) =>
      [0, 1, 2].all fun (c : Nat) =>
        [0, 1, 2].all fun (c' : Nat) =>
          ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.Games.MagicSquare.rowW r c)
              (ObeliskV6.Bridges.Games.MagicSquare.rowW r c') ==
            ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.Games.MagicSquare.rowW r c')
              (ObeliskV6.Bridges.Games.MagicSquare.rowW r c)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.rows_commute

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.cols_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.cols_commute

/--
info: ObeliskV6.Bridges.Games.MagicSquare.cols_commute :
  ([0, 1, 2].all fun (c : Nat) =>
      [0, 1, 2].all fun (r : Nat) =>
        [0, 1, 2].all fun (r' : Nat) =>
          ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.Games.MagicSquare.rowW r c)
              (ObeliskV6.Bridges.Games.MagicSquare.rowW r' c) ==
            ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.Games.MagicSquare.rowW r' c)
              (ObeliskV6.Bridges.Games.MagicSquare.rowW r c)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.cols_commute

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.row_products' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.row_products

/--
info: ObeliskV6.Bridges.Games.MagicSquare.row_products :
  ObeliskV6.Bridges.ManyCells.mmul
        (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 1) (ObeliskV6.Bridges.ManyCells.W 2))
        (ObeliskV6.Bridges.ManyCells.W 3) =
      ObeliskV6.Bridges.Games.MagicSquare.I4 ∧
    ObeliskV6.Bridges.ManyCells.mmul
          (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 8) (ObeliskV6.Bridges.ManyCells.W 4))
          (ObeliskV6.Bridges.ManyCells.W 12) =
        ObeliskV6.Bridges.Games.MagicSquare.I4 ∧
      ObeliskV6.Bridges.ManyCells.mmul
          (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 9) (ObeliskV6.Bridges.ManyCells.W 6))
          (ObeliskV6.Bridges.ManyCells.W 15) =
        ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.Games.MagicSquare.I4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.row_products

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.col_products' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.col_products

/--
info: ObeliskV6.Bridges.Games.MagicSquare.col_products :
  ObeliskV6.Bridges.ManyCells.mmul
        (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 1) (ObeliskV6.Bridges.ManyCells.W 8))
        (ObeliskV6.Bridges.ManyCells.W 9) =
      ObeliskV6.Bridges.Games.MagicSquare.I4 ∧
    ObeliskV6.Bridges.ManyCells.mmul
          (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 2) (ObeliskV6.Bridges.ManyCells.W 4))
          (ObeliskV6.Bridges.ManyCells.W 6) =
        ObeliskV6.Bridges.Games.MagicSquare.I4 ∧
      ObeliskV6.Bridges.ManyCells.mmul
          (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 3) (ObeliskV6.Bridges.ManyCells.W 12))
          (ObeliskV6.Bridges.ManyCells.W 15) =
        ObeliskV6.Bridges.Games.MagicSquare.I4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.col_products

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.corner_is_Q' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.corner_is_Q

/--
info: ObeliskV6.Bridges.Games.MagicSquare.corner_is_Q :
  ObeliskV6.Bridges.ManyCells.W 15 = ObeliskV6.Bridges.RelationalCoordinate.Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.corner_is_Q

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.rowSign : Nat → Bool :=
fun (r : Nat) => r == 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.rowSign

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.colSign : Nat → Bool :=
fun (x : Nat) => false
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.colSign

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.aliceAns : Nat → Nat → Nat → Bool :=
fun (s r c : Nat) =>
  have b0 := ObeliskV6.Bridges.ManyCells.bt s (2 * r);
  have b1 := ObeliskV6.Bridges.ManyCells.bt s (2 * r + 1);
  if c = 0 then b0 else if c = 1 then b1 else b0 ^^ b1 ^^ ObeliskV6.Bridges.Games.MagicSquare.rowSign r
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.aliceAns

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.bobAns : Nat → Nat → Nat → Bool :=
fun (t r c : Nat) =>
  have b0 := ObeliskV6.Bridges.ManyCells.bt t (2 * c);
  have b1 := ObeliskV6.Bridges.ManyCells.bt t (2 * c + 1);
  if r = 0 then b0 else if r = 1 then b1 else b0 ^^ b1 ^^ ObeliskV6.Bridges.Games.MagicSquare.colSign c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.bobAns

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.winsCount : Nat → Nat → Nat :=
fun (s t : Nat) =>
  List.countP
    (fun (rc : Nat × Nat) =>
      ObeliskV6.Bridges.Games.MagicSquare.aliceAns s rc.fst rc.snd ==
        ObeliskV6.Bridges.Games.MagicSquare.bobAns t rc.fst rc.snd)
    (List.flatMap (fun (r : Nat) => List.map (fun (c : Nat) => (r, c)) (List.range 3)) (List.range 3))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.winsCount

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.classical_eight_of_nine' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.classical_eight_of_nine

/--
info: ObeliskV6.Bridges.Games.MagicSquare.classical_eight_of_nine :
  ((List.range 64).all fun (s : Nat) =>
        (List.range 64).all fun (t : Nat) => decide (ObeliskV6.Bridges.Games.MagicSquare.winsCount s t ≤ 8)) =
      true ∧
    ObeliskV6.Bridges.Games.MagicSquare.winsCount 0 0 = 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.classical_eight_of_nine

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.mv : ObeliskV6.Bridges.ManyCells.Mat → List Int → List Int :=
fun (A : ObeliskV6.Bridges.ManyCells.Mat) (v : List Int) =>
  List.map
    (fun (row : List Int) =>
      List.foldl (fun (acc : Int) (k : Nat) => acc + row.getD k 0 * v.getD k 0) 0 (List.range row.length))
    A
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.mv

/--
info: def ObeliskV6.Bridges.Games.MagicSquare.psi : List Int :=
List.map (fun (i : Nat) => if i / 4 = i % 4 then 1 else 0) (List.range 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.MagicSquare.psi

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.quantum_certain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.quantum_certain

/--
info: ObeliskV6.Bridges.Games.MagicSquare.quantum_certain :
  ([1, 2, 3, 8, 4, 12, 9, 6, 15].all fun (v : Nat) =>
      ObeliskV6.Bridges.Games.MagicSquare.mv
          (ObeliskV6.Bridges.ManyCells.kron (ObeliskV6.Bridges.ManyCells.W v) (ObeliskV6.Bridges.ManyCells.W v))
          ObeliskV6.Bridges.Games.MagicSquare.psi ==
        ObeliskV6.Bridges.Games.MagicSquare.psi) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.quantum_certain

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.corner_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.corner_forced

/--
info: ObeliskV6.Bridges.Games.MagicSquare.corner_forced :
  List.filter
      (fun (v : Nat) =>
        ObeliskV6.Bridges.ManyCells.mmul
              (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 9) (ObeliskV6.Bridges.ManyCells.W 6))
              (ObeliskV6.Bridges.ManyCells.W v) ==
            ObeliskV6.Bridges.Games.MagicSquare.I4 ||
          ObeliskV6.Bridges.ManyCells.mmul
              (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 9) (ObeliskV6.Bridges.ManyCells.W 6))
              (ObeliskV6.Bridges.ManyCells.W v) ==
            ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.Games.MagicSquare.I4)
      (List.range 16) =
    [15]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.corner_forced

/--
info: 'ObeliskV6.Bridges.Games.MagicSquare.corner_not_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.MagicSquare.corner_not_local

/--
info: ObeliskV6.Bridges.Games.MagicSquare.corner_not_local (A B : ObeliskV6.Bridges.Games.TwoCells.M2 Rat)
  (hA : A false true = A true false) (_hB : B false true = B true false) (c : Rat) :
  ¬∀ (p q : Bool × Bool), ObeliskV6.Bridges.Games.TwoCells.Q p q = c * ObeliskV6.Bridges.Games.TwoCells.kron A B p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.MagicSquare.corner_not_local
