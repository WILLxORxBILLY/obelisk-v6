import ObeliskV6.Bridges.Information.FoldedWall

/-! # Guard entries for `ObeliskV6.Bridges.Information.FoldedWall`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.FoldedWall — `core/ObeliskV6/Bridges/Information/FoldedWall.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Information.FoldedWall.Aut : Type :=
Nat × Nat
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.Aut

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.auts : List ObeliskV6.Bridges.Information.FoldedWall.Aut :=
[(1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.auts

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.idK : ObeliskV6.Bridges.Information.FoldedWall.Aut :=
(1, 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.idK

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.swapK : ObeliskV6.Bridges.Information.FoldedWall.Aut :=
(2, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.swapK

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.autApply : ObeliskV6.Bridges.Information.FoldedWall.Aut → Nat → Nat :=
fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) (k : Nat) =>
  (if k % 2 = 1 then f.fst else 0) ^^^ if k / 2 % 2 = 1 then f.snd else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.autApply

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.auts_are_automorphisms' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.auts_are_automorphisms

/--
info: ObeliskV6.Bridges.Information.FoldedWall.auts_are_automorphisms :
  (ObeliskV6.Bridges.Information.FoldedWall.auts.all fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
      (List.range 4).all fun (k : Nat) =>
        (List.range 4).all fun (l : Nat) =>
          ObeliskV6.Bridges.Information.FoldedWall.autApply f (k ^^^ l) ==
              ObeliskV6.Bridges.Information.FoldedWall.autApply f k ^^^
                ObeliskV6.Bridges.Information.FoldedWall.autApply f l &&
            (k == l ||
              ObeliskV6.Bridges.Information.FoldedWall.autApply f k !=
                ObeliskV6.Bridges.Information.FoldedWall.autApply f l)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.auts_are_automorphisms

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.onCell1 : Nat → Nat :=
fun (k : Nat) => k % 2 + 4 * (k / 2 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.onCell1

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.onCell2 : Nat → Nat :=
fun (k : Nat) => 2 * (k % 2) + 8 * (k / 2 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.onCell2

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.graphOf : ObeliskV6.Bridges.Information.FoldedWall.Aut → List Nat :=
fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
  ObeliskV6.Bridges.ManyCells.isort
    (List.map
      (fun (k : Nat) =>
        ObeliskV6.Bridges.Information.FoldedWall.onCell1 k +
          ObeliskV6.Bridges.Information.FoldedWall.onCell2 (ObeliskV6.Bridges.Information.FoldedWall.autApply f k))
      (List.range 4))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.graphOf

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.q1 : Nat → Bool :=
fun (k : Nat) => k == 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.q1

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.isometry : ObeliskV6.Bridges.Information.FoldedWall.Aut → Bool :=
fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
  (List.range 4).all fun (k : Nat) =>
    ObeliskV6.Bridges.Information.FoldedWall.q1 (ObeliskV6.Bridges.Information.FoldedWall.autApply f k) ==
      ObeliskV6.Bridges.Information.FoldedWall.q1 k
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.isometry

/--
info: def ObeliskV6.Bridges.Information.FoldedWall.bosonic : List Nat → Bool :=
fun (L : List Nat) => L.all fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.qN v
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldedWall.bosonic

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.graphOf_id' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.graphOf_id

/--
info: ObeliskV6.Bridges.Information.FoldedWall.graphOf_id :
  ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK = [0, 3, 12, 15]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.graphOf_id

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.graphOf_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.graphOf_swap

/--
info: ObeliskV6.Bridges.Information.FoldedWall.graphOf_swap :
  ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK = [0, 6, 9, 15]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.graphOf_swap

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.graphs_lagrangian' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.graphs_lagrangian

/--
info: ObeliskV6.Bridges.Information.FoldedWall.graphs_lagrangian :
  (ObeliskV6.Bridges.Information.FoldedWall.auts.all fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
        ObeliskV6.Bridges.ManyCells.lagrangians.contains (ObeliskV6.Bridges.Information.FoldedWall.graphOf f)) =
      true ∧
    (ObeliskV6.Bridges.ManyCells.dedupL
          (List.map ObeliskV6.Bridges.Information.FoldedWall.graphOf
            ObeliskV6.Bridges.Information.FoldedWall.auts)).length =
      6
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.graphs_lagrangian

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.entangled_are_graphs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.entangled_are_graphs

/--
info: ObeliskV6.Bridges.Information.FoldedWall.entangled_are_graphs :
  ((List.filter (fun (L : List Nat) => !ObeliskV6.Bridges.ManyCells.isProduct L)
            ObeliskV6.Bridges.ManyCells.lagrangians).all
        fun (L : List Nat) =>
        (List.map ObeliskV6.Bridges.Information.FoldedWall.graphOf
              ObeliskV6.Bridges.Information.FoldedWall.auts).contains
          L) =
      true ∧
    ((List.map ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.auts).all
          fun (L : List Nat) => !ObeliskV6.Bridges.ManyCells.isProduct L) =
        true ∧
      (List.filter (fun (L : List Nat) => !ObeliskV6.Bridges.ManyCells.isProduct L)
            ObeliskV6.Bridges.ManyCells.lagrangians).length =
        6
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.entangled_are_graphs

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.bosonic_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.bosonic_count

/--
info: ObeliskV6.Bridges.Information.FoldedWall.bosonic_count :
  (List.filter ObeliskV6.Bridges.Information.FoldedWall.bosonic ObeliskV6.Bridges.ManyCells.lagrangians).length = 6
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.bosonic_count

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.bosonic_products' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.bosonic_products

/--
info: ObeliskV6.Bridges.Information.FoldedWall.bosonic_products :
  List.filter ObeliskV6.Bridges.ManyCells.isProduct
      (List.filter ObeliskV6.Bridges.Information.FoldedWall.bosonic ObeliskV6.Bridges.ManyCells.lagrangians) =
    [[0, 1, 2, 3], [0, 2, 4, 6], [0, 1, 8, 9], [0, 4, 8, 12]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.bosonic_products

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.isometries' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.isometries

/--
info: ObeliskV6.Bridges.Information.FoldedWall.isometries :
  List.filter ObeliskV6.Bridges.Information.FoldedWall.isometry ObeliskV6.Bridges.Information.FoldedWall.auts =
    [ObeliskV6.Bridges.Information.FoldedWall.idK, ObeliskV6.Bridges.Information.FoldedWall.swapK]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.isometries

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.graph_bosonic_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.graph_bosonic_iff

/--
info: ObeliskV6.Bridges.Information.FoldedWall.graph_bosonic_iff :
  List.filter
        (fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
          ObeliskV6.Bridges.Information.FoldedWall.bosonic (ObeliskV6.Bridges.Information.FoldedWall.graphOf f))
        ObeliskV6.Bridges.Information.FoldedWall.auts =
      [ObeliskV6.Bridges.Information.FoldedWall.idK, ObeliskV6.Bridges.Information.FoldedWall.swapK] ∧
    (ObeliskV6.Bridges.Information.FoldedWall.auts.all fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
        ObeliskV6.Bridges.Information.FoldedWall.bosonic (ObeliskV6.Bridges.Information.FoldedWall.graphOf f) ==
          ObeliskV6.Bridges.Information.FoldedWall.isometry f) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.graph_bosonic_iff

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.bosonic_entangled' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.bosonic_entangled

/--
info: ObeliskV6.Bridges.Information.FoldedWall.bosonic_entangled :
  List.filter (fun (L : List Nat) => !ObeliskV6.Bridges.ManyCells.isProduct L)
      (List.filter ObeliskV6.Bridges.Information.FoldedWall.bosonic ObeliskV6.Bridges.ManyCells.lagrangians) =
    [ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK,
      ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.bosonic_entangled

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.vacua_are_graphs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.vacua_are_graphs

/--
info: ObeliskV6.Bridges.Information.FoldedWall.vacua_are_graphs :
  List.filter
      (fun (L : List Nat) =>
        ObeliskV6.Bridges.Information.FoldedWall.bosonic L && ObeliskV6.Bridges.Information.VacuumWords.invariant L)
      ObeliskV6.Bridges.ManyCells.lagrangians =
    [ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK,
      ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.vacua_are_graphs

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.exchange_invariant_bosonic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.exchange_invariant_bosonic

/--
info: ObeliskV6.Bridges.Information.FoldedWall.exchange_invariant_bosonic :
  List.filter
      (fun (L : List Nat) =>
        ObeliskV6.Bridges.Information.FoldedWall.bosonic L &&
          ObeliskV6.Bridges.Information.VacuumWords.keeps ObeliskV6.Bridges.Information.VacuumWords.exchV L)
      ObeliskV6.Bridges.ManyCells.lagrangians =
    [ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK,
      ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.exchange_invariant_bosonic

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.product_vacuum_fermionic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.product_vacuum_fermionic

/--
info: ObeliskV6.Bridges.Information.FoldedWall.product_vacuum_fermionic :
  ObeliskV6.Bridges.Information.VacuumWords.invariant [0, 5, 10, 15] = true ∧
    ObeliskV6.Bridges.Information.FoldedWall.bosonic [0, 5, 10, 15] = false ∧
      ObeliskV6.Bridges.ManyCells.isProduct [0, 5, 10, 15] = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.product_vacuum_fermionic

/--
info: 'ObeliskV6.Bridges.Information.FoldedWall.cell_swap_invariant_bosonic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldedWall.cell_swap_invariant_bosonic

/--
info: ObeliskV6.Bridges.Information.FoldedWall.cell_swap_invariant_bosonic :
  List.filter
        (fun (L : List Nat) =>
          ObeliskV6.Bridges.Information.FoldedWall.bosonic L &&
            ObeliskV6.Bridges.Information.VacuumWords.keeps ObeliskV6.Bridges.Information.VacuumWords.swapV L)
        ObeliskV6.Bridges.ManyCells.lagrangians =
      [[0, 1, 2, 3], [0, 4, 8, 12],
        ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK,
        ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK] ∧
    ObeliskV6.Bridges.ManyCells.isProduct [0, 1, 2, 3] = true ∧
      ObeliskV6.Bridges.ManyCells.isProduct [0, 4, 8, 12] = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldedWall.cell_swap_invariant_bosonic
