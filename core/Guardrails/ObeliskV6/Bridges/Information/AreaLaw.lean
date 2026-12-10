import ObeliskV6.Bridges.Information.AreaLaw

/-! # Guard entries for `ObeliskV6.Bridges.Information.AreaLaw`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.AreaLaw — `core/ObeliskV6/Bridges/Information/AreaLaw.lean` -/

/--
info: def ObeliskV6.Bridges.Information.AreaLaw.normSq : ObeliskV6.Bridges.ManyCells.GI → Int :=
fun (x : ObeliskV6.Bridges.ManyCells.GI) => x.fst * x.fst + x.snd * x.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.AreaLaw.normSq

/--
info: def ObeliskV6.Bridges.Information.AreaLaw.red1 : ObeliskV6.Bridges.ManyCells.GMat →
  Nat → Nat → ObeliskV6.Bridges.ManyCells.GI :=
fun (M : ObeliskV6.Bridges.ManyCells.GMat) (a b : Nat) =>
  ObeliskV6.Bridges.ManyCells.gadd ((List.getD M (2 * a) []).getD (2 * b) (0, 0))
    ((List.getD M (2 * a + 1) []).getD (2 * b + 1) (0, 0))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.AreaLaw.red1

/--
info: def ObeliskV6.Bridges.Information.AreaLaw.purity16 : List Nat → Bool → Bool → Int :=
fun (L : List Nat) (e e' : Bool) =>
  ObeliskV6.Bridges.Information.AreaLaw.normSq
          (ObeliskV6.Bridges.Information.AreaLaw.red1 (ObeliskV6.Bridges.ManyCells.fourP L e e') 0 0) +
        ObeliskV6.Bridges.Information.AreaLaw.normSq
          (ObeliskV6.Bridges.Information.AreaLaw.red1 (ObeliskV6.Bridges.ManyCells.fourP L e e') 0 1) +
      ObeliskV6.Bridges.Information.AreaLaw.normSq
        (ObeliskV6.Bridges.Information.AreaLaw.red1 (ObeliskV6.Bridges.ManyCells.fourP L e e') 1 0) +
    ObeliskV6.Bridges.Information.AreaLaw.normSq
      (ObeliskV6.Bridges.Information.AreaLaw.red1 (ObeliskV6.Bridges.ManyCells.fourP L e e') 1 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.AreaLaw.purity16

/--
info: 'ObeliskV6.Bridges.Information.AreaLaw.cell_purity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.AreaLaw.cell_purity

/--
info: ObeliskV6.Bridges.Information.AreaLaw.cell_purity :
  (ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L : List Nat) =>
      ObeliskV6.Bridges.ManyCells.bools.all fun (e : Bool) =>
        ObeliskV6.Bridges.ManyCells.bools.all fun (e' : Bool) =>
          ObeliskV6.Bridges.Information.AreaLaw.purity16 L e e' ==
            if ObeliskV6.Bridges.ManyCells.isProduct L = true then 16 else 8) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.AreaLaw.cell_purity

/--
info: def ObeliskV6.Bridges.Information.AreaLaw.onFirst : List Nat → List Nat :=
fun (L : List Nat) =>
  List.filter (fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.a2 v && !ObeliskV6.Bridges.ManyCells.b2 v) L
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.AreaLaw.onFirst

/--
info: def ObeliskV6.Bridges.Information.AreaLaw.onSecond : List Nat → List Nat :=
fun (L : List Nat) =>
  List.filter (fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.a1 v && !ObeliskV6.Bridges.ManyCells.b1 v) L
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.AreaLaw.onSecond

/--
info: 'ObeliskV6.Bridges.Information.AreaLaw.crossing_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.AreaLaw.crossing_count

/--
info: ObeliskV6.Bridges.Information.AreaLaw.crossing_count :
  (ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L : List Nat) =>
      if ObeliskV6.Bridges.ManyCells.isProduct L = true then
        (ObeliskV6.Bridges.Information.AreaLaw.onFirst L).length == 2 &&
          (ObeliskV6.Bridges.Information.AreaLaw.onSecond L).length == 2
      else
        (ObeliskV6.Bridges.Information.AreaLaw.onFirst L).length == 1 &&
          (ObeliskV6.Bridges.Information.AreaLaw.onSecond L).length == 1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.AreaLaw.crossing_count
