import ObeliskV6.Bridges.ToricSquare

/-! # Guard entries for `ObeliskV6.Bridges.ToricSquare`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ToricSquare — `core/ObeliskV6/Bridges/ToricSquare.lean` -/

/--
info: def ObeliskV6.Bridges.ToricSquare.k1 : Nat → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (v : Nat) => (ObeliskV6.Bridges.ManyCells.a1 v, ObeliskV6.Bridges.ManyCells.b1 v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricSquare.k1

/--
info: def ObeliskV6.Bridges.ToricSquare.k2 : Nat → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (v : Nat) => (ObeliskV6.Bridges.ManyCells.a2 v, ObeliskV6.Bridges.ManyCells.b2 v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricSquare.k2

/--
info: def ObeliskV6.Bridges.ToricSquare.pack : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Nat :=
fun (x y : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (((if x.fst = true then 1 else 0) + if y.fst = true then 2 else 0) + if x.snd = true then 4 else 0) +
    if y.snd = true then 8 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricSquare.pack

/--
info: 'ObeliskV6.Bridges.ToricSquare.cell_bijection' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.cell_bijection

/--
info: ObeliskV6.Bridges.ToricSquare.cell_bijection (v : Fin 16) :
  ObeliskV6.Bridges.ToricSquare.pack (ObeliskV6.Bridges.ToricSquare.k1 (↑v : Nat))
      (ObeliskV6.Bridges.ToricSquare.k2 (↑v : Nat)) =
    (↑v : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.cell_bijection

/--
info: 'ObeliskV6.Bridges.ToricSquare.pack_split_bool' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.pack_split_bool

/--
info: ObeliskV6.Bridges.ToricSquare.pack_split_bool (a b c d : Bool) :
  ObeliskV6.Bridges.ToricSquare.k1 (ObeliskV6.Bridges.ToricSquare.pack (a, b) (c, d)) = (a, b) ∧
    ObeliskV6.Bridges.ToricSquare.k2 (ObeliskV6.Bridges.ToricSquare.pack (a, b) (c, d)) = (c, d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.pack_split_bool

/--
info: 'ObeliskV6.Bridges.ToricSquare.pack_split' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.pack_split

/--
info: ObeliskV6.Bridges.ToricSquare.pack_split (x y : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.ToricSquare.k1 (ObeliskV6.Bridges.ToricSquare.pack x y) = x ∧
    ObeliskV6.Bridges.ToricSquare.k2 (ObeliskV6.Bridges.ToricSquare.pack x y) = y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.pack_split

/--
info: def ObeliskV6.Bridges.ToricSquare.polar : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (x y : ObeliskV6.Cocycles.Z2xZ2.G) => x.fst && y.snd ^^ x.snd && y.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricSquare.polar

/--
info: 'ObeliskV6.Bridges.ToricSquare.spin_is_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.spin_is_sum

/--
info: ObeliskV6.Bridges.ToricSquare.spin_is_sum (v : Fin 16) :
  ObeliskV6.Bridges.Games.SquareCocycle.beta (↑v : Nat) (↑v : Nat) =
    ((ObeliskV6.Bridges.ToricDatum.toricDatum.qA (ObeliskV6.Bridges.ToricSquare.k1 (↑v : Nat)) +
          ObeliskV6.Bridges.ToricDatum.toricDatum.qA (ObeliskV6.Bridges.ToricSquare.k2 (↑v : Nat))) %
        2 ==
      1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.spin_is_sum

/--
info: 'ObeliskV6.Bridges.ToricSquare.symp_is_sum' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.symp_is_sum

/--
info: ObeliskV6.Bridges.ToricSquare.symp_is_sum (v w : Fin 16) :
  (ObeliskV6.Bridges.Games.SquareCocycle.beta (↑v : Nat) (↑w : Nat) ^^
      ObeliskV6.Bridges.Games.SquareCocycle.beta (↑w : Nat) (↑v : Nat)) =
    (ObeliskV6.Bridges.ToricSquare.polar (ObeliskV6.Bridges.ToricSquare.k1 (↑v : Nat))
        (ObeliskV6.Bridges.ToricSquare.k1 (↑w : Nat)) ^^
      ObeliskV6.Bridges.ToricSquare.polar (ObeliskV6.Bridges.ToricSquare.k2 (↑v : Nat))
        (ObeliskV6.Bridges.ToricSquare.k2 (↑w : Nat)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.symp_is_sum

/--
info: 'ObeliskV6.Bridges.ToricSquare.bosonic_vacua' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricSquare.bosonic_vacua

/--
info: ObeliskV6.Bridges.ToricSquare.bosonic_vacua :
  ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
        (ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK) =
      true ∧
    ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
          (ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.swapK) =
        true ∧
      List.filter ObeliskV6.Bridges.Information.FoldedWall.isometry ObeliskV6.Bridges.Information.FoldedWall.auts =
          [ObeliskV6.Bridges.Information.FoldedWall.idK, ObeliskV6.Bridges.Information.FoldedWall.swapK] ∧
        (List.filter
              (fun (f : ObeliskV6.Bridges.Information.FoldedWall.Aut) =>
                ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
                  (ObeliskV6.Bridges.Information.FoldedWall.graphOf f))
              ObeliskV6.Bridges.Information.FoldedWall.auts).length =
          2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricSquare.bosonic_vacua
