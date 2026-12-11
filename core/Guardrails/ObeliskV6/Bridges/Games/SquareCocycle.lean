import ObeliskV6.Bridges.Games.SquareCocycle

/-! # Guard entries for `ObeliskV6.Bridges.Games.SquareCocycle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.SquareCocycle — `core/ObeliskV6/Bridges/Games/SquareCocycle.lean` -/

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.beta : Nat → Nat → Bool :=
fun (v w : Nat) => ObeliskV6.Bridges.ManyCells.signN v w
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.beta

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.beta_cocycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.beta_cocycle

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.beta_cocycle :
  ((List.range 16).all fun (v : Nat) =>
      (List.range 16).all fun (w : Nat) =>
        (List.range 16).all fun (u : Nat) =>
          !(ObeliskV6.Bridges.Games.SquareCocycle.beta w u ^^
                ObeliskV6.Bridges.Games.SquareCocycle.beta (ObeliskV6.Bridges.ManyCells.addN v w) u ^^
              (ObeliskV6.Bridges.Games.SquareCocycle.beta v (ObeliskV6.Bridges.ManyCells.addN w u) ^^
                ObeliskV6.Bridges.Games.SquareCocycle.beta v w))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.beta_cocycle

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.beta_antisym' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.beta_antisym

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.beta_antisym :
  ((List.range 16).all fun (v : Nat) =>
      (List.range 16).all fun (w : Nat) =>
        (ObeliskV6.Bridges.Games.SquareCocycle.beta v w ^^ ObeliskV6.Bridges.Games.SquareCocycle.beta w v) ==
          ObeliskV6.Bridges.ManyCells.sympN v w) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.beta_antisym

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.beta_diag' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.beta_diag

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.beta_diag :
  ((List.range 16).all fun (v : Nat) =>
      ObeliskV6.Bridges.Games.SquareCocycle.beta v v == ObeliskV6.Bridges.ManyCells.qN v) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.beta_diag

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.beta_nontrivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.beta_nontrivial

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.beta_nontrivial : ObeliskV6.Bridges.Games.SquareCocycle.beta 5 5 = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.beta_nontrivial

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.splits : List Nat → Nat → Bool :=
fun (L : List Nat) (e : Nat) =>
  have eps := fun (v : Nat) =>
    if (v == L.getD 1 0) = true then ObeliskV6.Bridges.ManyCells.bt e 0
    else
      if (v == L.getD 2 0) = true then ObeliskV6.Bridges.ManyCells.bt e 1
      else if (v == L.getD 3 0) = true then ObeliskV6.Bridges.ManyCells.bt e 2 else false;
  L.all fun (x : Nat) =>
    L.all fun (y : Nat) =>
      ObeliskV6.Bridges.Games.SquareCocycle.beta x y == (eps x ^^ eps y ^^ eps (ObeliskV6.Bridges.ManyCells.addN x y))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.splits

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.split_on_bosonic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.split_on_bosonic

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.split_on_bosonic :
  (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (L : List Nat) =>
      (List.range 8).any (ObeliskV6.Bridges.Games.SquareCocycle.splits L)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.split_on_bosonic

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.fermionic_not_split' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.fermionic_not_split

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.fermionic_not_split :
  ((List.filter (fun (S : List Nat) => S.any ObeliskV6.Bridges.ManyCells.qN)
          ObeliskV6.Bridges.ManyCells.lagrangians).all
      fun (L : List Nat) => !(List.range 8).any (ObeliskV6.Bridges.Games.SquareCocycle.splits L)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.fermionic_not_split

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.sign_is_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.sign_is_beta

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.sign_is_beta :
  (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (L : List Nat) =>
      ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign L ==
        if ObeliskV6.Bridges.Games.SquareCocycle.beta (L.getD 1 0) (L.getD 2 0) = true then -1 else 1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.sign_is_beta

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.lineElems : List Nat :=
List.flatMap (fun (L : List Nat) => List.filter (fun (x : Nat) => x != 0) L)
  ObeliskV6.Bridges.Games.LagrangianSquare.bosonic
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.lineElems

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.cycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.cycle

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.cycle :
  ObeliskV6.Bridges.Games.SquareCocycle.lineElems.isPerm
      (ObeliskV6.Bridges.Games.LagrangianSquare.bosons ++ ObeliskV6.Bridges.Games.LagrangianSquare.bosons) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.cycle

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.countP_append_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.countP_append_self

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.countP_append_self (l : List Nat) (p : Nat → Bool) :
  List.countP p (l ++ l) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.countP_append_self

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.gauge_invariant

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.gauge_invariant (ε : Nat → Bool) :
  List.countP ε ObeliskV6.Bridges.Games.SquareCocycle.lineElems % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.gauge_invariant

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.xPart : Nat → Nat :=
fun (v : Nat) =>
  (if ObeliskV6.Bridges.ManyCells.a1 v = true then 1 else 0) + if ObeliskV6.Bridges.ManyCells.a2 v = true then 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.xPart

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.hOf : List Nat → List Nat :=
fun (L : List Nat) =>
  ObeliskV6.Bridges.ManyCells.isort
    (ObeliskV6.Bridges.ManyCells.dedupL (List.map ObeliskV6.Bridges.Games.SquareCocycle.xPart L))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.hOf

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.torsion : List Nat → Bool :=
fun (L : List Nat) =>
  (ObeliskV6.Bridges.Games.SquareCocycle.hOf L).length == 4 &&
    (List.filter (fun (v : Nat) => ObeliskV6.Bridges.Games.SquareCocycle.xPart v == 1) L).any fun (v : Nat) =>
      ObeliskV6.Bridges.ManyCells.b2 v
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.torsion

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.ostrik_labels' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.ostrik_labels

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.ostrik_labels :
  (List.map
            (fun (L : List Nat) =>
              (ObeliskV6.Bridges.Games.SquareCocycle.hOf L, ObeliskV6.Bridges.Games.SquareCocycle.torsion L))
            ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).eraseDups.length =
      6 ∧
    (List.map ObeliskV6.Bridges.Games.SquareCocycle.hOf
              ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).eraseDups.length =
        5 ∧
      (List.filter (fun (L : List Nat) => (ObeliskV6.Bridges.Games.SquareCocycle.hOf L).length == 4)
              ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).length =
          2 ∧
        (List.filter ObeliskV6.Bridges.Games.SquareCocycle.torsion
              ObeliskV6.Bridges.Games.LagrangianSquare.bosonic).length =
          1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.ostrik_labels

/--
info: def ObeliskV6.Bridges.Games.SquareCocycle.psi : Nat → Nat → Bool :=
fun (x y : Nat) => x % 2 == 1 && y / 2 % 2 == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SquareCocycle.psi

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.torsion_class' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.torsion_class

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.torsion_class :
  ((List.range 4).all fun (x : Nat) =>
        (List.range 4).all fun (y : Nat) =>
          (List.range 4).all fun (z : Nat) =>
            !(ObeliskV6.Bridges.Games.SquareCocycle.psi y z ^^ ObeliskV6.Bridges.Games.SquareCocycle.psi (x ^^^ y) z ^^
                (ObeliskV6.Bridges.Games.SquareCocycle.psi x (y ^^^ z) ^^
                  ObeliskV6.Bridges.Games.SquareCocycle.psi x y))) =
      true ∧
    (ObeliskV6.Bridges.Games.SquareCocycle.psi 1 2 ^^ ObeliskV6.Bridges.Games.SquareCocycle.psi 2 1) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.torsion_class

/--
info: 'ObeliskV6.Bridges.Games.SquareCocycle.defect_is_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SquareCocycle.defect_is_torsion

/--
info: ObeliskV6.Bridges.Games.SquareCocycle.defect_is_torsion :
  (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (L : List Nat) =>
      (ObeliskV6.Bridges.Games.LagrangianSquare.boundarySign L == -1) ==
        ObeliskV6.Bridges.Games.SquareCocycle.torsion L) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SquareCocycle.defect_is_torsion
