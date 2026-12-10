import ObeliskV6.Bridges.Information.VacuumWords

/-! # Guard entries for `ObeliskV6.Bridges.Information.VacuumWords`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.VacuumWords — `core/ObeliskV6/Bridges/Information/VacuumWords.lean` -/

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.bitN : Bool → Nat → Nat :=
fun (b : Bool) (k : Nat) => if b = true then 2 ^ k else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.bitN

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.swapV : Nat → Nat :=
fun (v : Nat) =>
  ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.a2 v) 0 +
        ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.a1 v) 1 +
      ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.b2 v) 2 +
    ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.b1 v) 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.swapV

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.exchV : Nat → Nat :=
fun (v : Nat) =>
  ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.b1 v) 0 +
        ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.b2 v) 1 +
      ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.a1 v) 2 +
    ObeliskV6.Bridges.Information.VacuumWords.bitN (ObeliskV6.Bridges.ManyCells.a2 v) 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.exchV

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.keeps : (Nat → Nat) → List Nat → Bool :=
fun (f : Nat → Nat) (L : List Nat) => L.all fun (v : Nat) => L.contains (f v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.keeps

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.invariant : List Nat → Bool :=
fun (L : List Nat) =>
  ObeliskV6.Bridges.Information.VacuumWords.keeps ObeliskV6.Bridges.Information.VacuumWords.swapV L &&
    ObeliskV6.Bridges.Information.VacuumWords.keeps ObeliskV6.Bridges.Information.VacuumWords.exchV L
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.invariant

/--
info: 'ObeliskV6.Bridges.Information.VacuumWords.invariant_lagrangians' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.VacuumWords.invariant_lagrangians

/--
info: ObeliskV6.Bridges.Information.VacuumWords.invariant_lagrangians :
  List.filter ObeliskV6.Bridges.Information.VacuumWords.invariant ObeliskV6.Bridges.ManyCells.lagrangians =
      [[0, 6, 9, 15], [0, 5, 10, 15], [0, 3, 12, 15]] ∧
    List.filter ObeliskV6.Bridges.ManyCells.isProduct
        (List.filter ObeliskV6.Bridges.Information.VacuumWords.invariant ObeliskV6.Bridges.ManyCells.lagrangians) =
      [[0, 5, 10, 15]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.VacuumWords.invariant_lagrangians

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.swapM : ObeliskV6.Bridges.ManyCells.GMat :=
ObeliskV6.Bridges.ManyCells.ofInt [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.swapM

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.exchM : ObeliskV6.Bridges.ManyCells.GMat :=
ObeliskV6.Bridges.ManyCells.ofInt (ObeliskV6.Bridges.ManyCells.kron [[1, 1], [1, -1]] [[1, 1], [1, -1]])
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.exchM

/--
info: 'ObeliskV6.Bridges.Information.VacuumWords.exchM_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.VacuumWords.exchM_sq

/--
info: ObeliskV6.Bridges.Information.VacuumWords.exchM_sq :
  ObeliskV6.Bridges.ManyCells.gmm ObeliskV6.Bridges.Information.VacuumWords.exchM
      ObeliskV6.Bridges.Information.VacuumWords.exchM =
    ObeliskV6.Bridges.ManyCells.gscale (4, 0) ObeliskV6.Bridges.ManyCells.gI4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.VacuumWords.exchM_sq

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.stateInv : List Nat → Bool → Bool → Bool :=
fun (L : List Nat) (e e' : Bool) =>
  ObeliskV6.Bridges.ManyCells.gmm
        (ObeliskV6.Bridges.ManyCells.gmm ObeliskV6.Bridges.Information.VacuumWords.swapM
          (ObeliskV6.Bridges.ManyCells.fourP L e e'))
        ObeliskV6.Bridges.Information.VacuumWords.swapM ==
      ObeliskV6.Bridges.ManyCells.fourP L e e' &&
    ObeliskV6.Bridges.ManyCells.gmm
        (ObeliskV6.Bridges.ManyCells.gmm ObeliskV6.Bridges.Information.VacuumWords.exchM
          (ObeliskV6.Bridges.ManyCells.fourP L e e'))
        ObeliskV6.Bridges.Information.VacuumWords.exchM ==
      ObeliskV6.Bridges.ManyCells.gscale (4, 0) (ObeliskV6.Bridges.ManyCells.fourP L e e')
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.stateInv

/--
info: def ObeliskV6.Bridges.Information.VacuumWords.invStates : List (List Nat × Bool × Bool) :=
List.flatMap
  (fun (L : List Nat) =>
    List.flatMap
      (fun (e : Bool) =>
        List.filterMap
          (fun (e' : Bool) =>
            if ObeliskV6.Bridges.Information.VacuumWords.stateInv L e e' = true then some (L, e, e') else none)
          ObeliskV6.Bridges.ManyCells.bools)
      ObeliskV6.Bridges.ManyCells.bools)
  ObeliskV6.Bridges.ManyCells.lagrangians
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.VacuumWords.invStates

/--
info: 'ObeliskV6.Bridges.Information.VacuumWords.invariant_states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.VacuumWords.invariant_states

/--
info: ObeliskV6.Bridges.Information.VacuumWords.invariant_states :
  ObeliskV6.Bridges.Information.VacuumWords.invStates.length = 4 ∧
    (ObeliskV6.Bridges.Information.VacuumWords.invStates.all fun (s : List Nat × Bool × Bool) =>
          !ObeliskV6.Bridges.ManyCells.isProduct s.fst &&
            ObeliskV6.Bridges.Information.AreaLaw.purity16 s.fst s.snd.fst s.snd.snd == 8) =
        true ∧
      (ObeliskV6.Bridges.Information.VacuumWords.invStates.all fun (s : List Nat × Bool × Bool) =>
          s.snd.fst == s.snd.snd) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.VacuumWords.invariant_states
