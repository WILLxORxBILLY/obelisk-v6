import ObeliskV6.Bridges.ManyCells

/-! # Guard entries for `ObeliskV6.Bridges.ManyCells`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ManyCells — `core/ObeliskV6/Bridges/ManyCells.lean` -/

/--
info: def ObeliskV6.Bridges.ManyCells.wordSign : List Bool → List Bool → List Bool → List Bool → Bool :=
fun (x x_1 x_2 x_3 : List Bool) =>
  List.brecOn (motive := fun (x : List Bool) => List Bool → List Bool → List Bool → Bool) x
    ObeliskV6.Bridges.ManyCells.wordSign._f x_1 x_2 x_3
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.wordSign

/--
info: def ObeliskV6.Bridges.ManyCells.symp : List Bool → List Bool → List Bool → List Bool → Bool :=
fun (x x_1 x_2 x_3 : List Bool) =>
  List.brecOn (motive := fun (x : List Bool) => List Bool → List Bool → List Bool → Bool) x
    ObeliskV6.Bridges.ManyCells.symp._f x_1 x_2 x_3
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.symp

/--
info: 'ObeliskV6.Bridges.ManyCells.commSign_eq_symp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.commSign_eq_symp

/--
info: ObeliskV6.Bridges.ManyCells.commSign_eq_symp (a b a' b' : List Bool) :
  (ObeliskV6.Bridges.ManyCells.wordSign a b a' b' ^^ ObeliskV6.Bridges.ManyCells.wordSign a' b' a b) =
    ObeliskV6.Bridges.ManyCells.symp a b a' b'
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.commSign_eq_symp

/--
info: 'ObeliskV6.Bridges.ManyCells.symp_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.symp_self

/--
info: ObeliskV6.Bridges.ManyCells.symp_self (a b : List Bool) : ObeliskV6.Bridges.ManyCells.symp a b a b = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.symp_self

/--
info: 'ObeliskV6.Bridges.ManyCells.symp_comm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.symp_comm

/--
info: ObeliskV6.Bridges.ManyCells.symp_comm (a b a' b' : List Bool) :
  ObeliskV6.Bridges.ManyCells.symp a b a' b' = ObeliskV6.Bridges.ManyCells.symp a' b' a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.symp_comm

/--
info: def ObeliskV6.Bridges.ManyCells.zeros : Nat → List Bool :=
fun (x : Nat) => Nat.brecOn x ObeliskV6.Bridges.ManyCells.zeros._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.zeros

/--
info: def ObeliskV6.Bridges.ManyCells.unit : Nat → Nat → List Bool :=
fun (x x_1 : Nat) => Nat.brecOn (motive := fun (x : Nat) => Nat → List Bool) x ObeliskV6.Bridges.ManyCells.unit._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.unit

/--
info: 'ObeliskV6.Bridges.ManyCells.symp_zeros' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.symp_zeros

/--
info: ObeliskV6.Bridges.ManyCells.symp_zeros (n : Nat) (a b : List Bool) :
  ObeliskV6.Bridges.ManyCells.symp a b (ObeliskV6.Bridges.ManyCells.zeros n) (ObeliskV6.Bridges.ManyCells.zeros n) =
    false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.symp_zeros

/--
info: 'ObeliskV6.Bridges.ManyCells.symp_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.symp_unit

/--
info: ObeliskV6.Bridges.ManyCells.symp_unit (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n) (k : Nat) :
  ObeliskV6.Bridges.ManyCells.symp a b (ObeliskV6.Bridges.ManyCells.zeros n) (ObeliskV6.Bridges.ManyCells.unit n k) =
      a.getD k false ∧
    ObeliskV6.Bridges.ManyCells.symp a b (ObeliskV6.Bridges.ManyCells.unit n k) (ObeliskV6.Bridges.ManyCells.zeros n) =
      b.getD k false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.symp_unit

/--
info: 'ObeliskV6.Bridges.ManyCells.symp_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.symp_nondegenerate

/--
info: ObeliskV6.Bridges.ManyCells.symp_nondegenerate (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n)
  (k : Nat) :
  (a.getD k false = true →
      ObeliskV6.Bridges.ManyCells.symp a b (ObeliskV6.Bridges.ManyCells.zeros n)
          (ObeliskV6.Bridges.ManyCells.unit n k) =
        true) ∧
    (b.getD k false = true →
      ObeliskV6.Bridges.ManyCells.symp a b (ObeliskV6.Bridges.ManyCells.unit n k)
          (ObeliskV6.Bridges.ManyCells.zeros n) =
        true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.symp_nondegenerate

/--
info: def ObeliskV6.Bridges.ManyCells.bt : Nat → Nat → Bool :=
fun (v k : Nat) => v / 2 ^ k % 2 == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.bt

/--
info: def ObeliskV6.Bridges.ManyCells.a1 : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.a1

/--
info: def ObeliskV6.Bridges.ManyCells.a2 : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.a2

/--
info: def ObeliskV6.Bridges.ManyCells.b1 : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.b1

/--
info: def ObeliskV6.Bridges.ManyCells.b2 : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.b2

/--
info: def ObeliskV6.Bridges.ManyCells.sympN : Nat → Nat → Bool :=
fun (v w : Nat) =>
  ObeliskV6.Bridges.ManyCells.a1 v && ObeliskV6.Bridges.ManyCells.b1 w ^^
      ObeliskV6.Bridges.ManyCells.b1 v && ObeliskV6.Bridges.ManyCells.a1 w ^^
    (ObeliskV6.Bridges.ManyCells.a2 v && ObeliskV6.Bridges.ManyCells.b2 w ^^
      ObeliskV6.Bridges.ManyCells.b2 v && ObeliskV6.Bridges.ManyCells.a2 w)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.sympN

/--
info: def ObeliskV6.Bridges.ManyCells.signN : Nat → Nat → Bool :=
fun (v w : Nat) =>
  ObeliskV6.Bridges.ManyCells.b1 v && ObeliskV6.Bridges.ManyCells.a1 w ^^
    ObeliskV6.Bridges.ManyCells.b2 v && ObeliskV6.Bridges.ManyCells.a2 w
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.signN

/--
info: def ObeliskV6.Bridges.ManyCells.qN : Nat → Bool :=
fun (v : Nat) =>
  ObeliskV6.Bridges.ManyCells.a1 v && ObeliskV6.Bridges.ManyCells.b1 v ^^
    ObeliskV6.Bridges.ManyCells.a2 v && ObeliskV6.Bridges.ManyCells.b2 v
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.qN

/--
info: def ObeliskV6.Bridges.ManyCells.addN : Nat → Nat → Nat :=
fun (v w : Nat) => v ^^^ w
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.addN

/--
info: @[reducible] def ObeliskV6.Bridges.ManyCells.Mat : Type :=
List (List Int)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.Mat

/--
info: def ObeliskV6.Bridges.ManyCells.mmul : ObeliskV6.Bridges.ManyCells.Mat →
  ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (A B : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.map
    (fun (row : List Int) =>
      List.map
        (fun (j : Nat) =>
          List.foldl (fun (acc : Int) (k : Nat) => acc + row.getD k 0 * (List.getD B k []).getD j 0) 0
            (List.range row.length))
        (List.range (List.length B)))
    A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.mmul

/--
info: def ObeliskV6.Bridges.ManyCells.kron : ObeliskV6.Bridges.ManyCells.Mat →
  ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (A B : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.flatMap
    (fun (ra : List Int) =>
      List.map (fun (rb : List Int) => List.flatMap (fun (x : Int) => List.map (fun (y : Int) => x * y) rb) ra) B)
    A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.kron

/--
info: def ObeliskV6.Bridges.ManyCells.oneCell : Bool → Bool → ObeliskV6.Bridges.ManyCells.Mat :=
fun (a b : Bool) =>
  match a, b with
  | false, false => [[1, 0], [0, 1]]
  | false, true => [[1, 0], [0, -1]]
  | true, false => [[0, 1], [1, 0]]
  | true, true => [[0, -1], [1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.oneCell

/--
info: def ObeliskV6.Bridges.ManyCells.W : Nat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (v : Nat) =>
  ObeliskV6.Bridges.ManyCells.kron
    (ObeliskV6.Bridges.ManyCells.oneCell (ObeliskV6.Bridges.ManyCells.a1 v) (ObeliskV6.Bridges.ManyCells.b1 v))
    (ObeliskV6.Bridges.ManyCells.oneCell (ObeliskV6.Bridges.ManyCells.a2 v) (ObeliskV6.Bridges.ManyCells.b2 v))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.W

/--
info: def ObeliskV6.Bridges.ManyCells.smulM : Int → ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (c : Int) (A : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.map (fun (x : List Int) => List.map (fun (x : Int) => c * x) x) A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.smulM

/--
info: def ObeliskV6.Bridges.ManyCells.sgnI : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.sgnI

/--
info: 'ObeliskV6.Bridges.ManyCells.kron_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.kron_rule

/--
info: ObeliskV6.Bridges.ManyCells.kron_rule :
  ((List.range 16).all fun (v : Nat) =>
      (List.range 16).all fun (w : Nat) =>
        ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v) (ObeliskV6.Bridges.ManyCells.W w) ==
          ObeliskV6.Bridges.ManyCells.smulM (ObeliskV6.Bridges.ManyCells.sgnI (ObeliskV6.Bridges.ManyCells.signN v w))
            (ObeliskV6.Bridges.ManyCells.W (ObeliskV6.Bridges.ManyCells.addN v w))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.kron_rule

/--
info: 'ObeliskV6.Bridges.ManyCells.sq_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.sq_sign

/--
info: ObeliskV6.Bridges.ManyCells.sq_sign :
  ((List.range 16).all fun (v : Nat) =>
      ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v) (ObeliskV6.Bridges.ManyCells.W v) ==
        ObeliskV6.Bridges.ManyCells.smulM (ObeliskV6.Bridges.ManyCells.sgnI (ObeliskV6.Bridges.ManyCells.qN v))
          (ObeliskV6.Bridges.ManyCells.W 0)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.sq_sign

/--
info: def ObeliskV6.Bridges.ManyCells.ins : Nat → List Nat → List Nat :=
fun (x : Nat) (x_1 : List Nat) => List.brecOn x_1 (ObeliskV6.Bridges.ManyCells.ins._f x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.ins

/--
info: def ObeliskV6.Bridges.ManyCells.isort : List Nat → List Nat :=
fun (x : List Nat) => List.brecOn x ObeliskV6.Bridges.ManyCells.isort._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.isort

/--
info: def ObeliskV6.Bridges.ManyCells.dedupL : {α : Type} → [BEq α] → List α → List α :=
fun {α : Type} [BEq α] (x : List α) => List.brecOn x ObeliskV6.Bridges.ManyCells.dedupL._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.dedupL

/--
info: def ObeliskV6.Bridges.ManyCells.sub4 : Nat → Nat → List Nat :=
fun (x y : Nat) => ObeliskV6.Bridges.ManyCells.isort [0, x, y, ObeliskV6.Bridges.ManyCells.addN x y]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.sub4

/--
info: def ObeliskV6.Bridges.ManyCells.isotropic : List Nat → Bool :=
fun (S : List Nat) => S.all fun (v : Nat) => S.all fun (w : Nat) => !ObeliskV6.Bridges.ManyCells.sympN v w
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.isotropic

/--
info: def ObeliskV6.Bridges.ManyCells.lagrangians : List (List Nat) :=
ObeliskV6.Bridges.ManyCells.dedupL
  (List.flatMap
    (fun (x : Nat) =>
      List.filterMap
        (fun (y : Nat) =>
          if
              x ≠ 0 ∧
                y ≠ 0 ∧
                  x ≠ y ∧
                    x < y ∧ ObeliskV6.Bridges.ManyCells.isotropic (ObeliskV6.Bridges.ManyCells.sub4 x y) = true then
            some (ObeliskV6.Bridges.ManyCells.sub4 x y)
          else none)
        (List.range 16))
    (List.range 16))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.lagrangians

/--
info: 'ObeliskV6.Bridges.ManyCells.lagrangian_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.lagrangian_count

/--
info: ObeliskV6.Bridges.ManyCells.lagrangian_count : ObeliskV6.Bridges.ManyCells.lagrangians.length = 15
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.lagrangian_count

/--
info: 'ObeliskV6.Bridges.ManyCells.no_isotropic_eight' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.no_isotropic_eight

/--
info: ObeliskV6.Bridges.ManyCells.no_isotropic_eight :
  ((List.range 16).all fun (x : Nat) =>
      (List.range 16).all fun (y : Nat) =>
        (List.range 16).all fun (z : Nat) =>
          have S :=
            [0, x, y, z, ObeliskV6.Bridges.ManyCells.addN x y, ObeliskV6.Bridges.ManyCells.addN x z,
              ObeliskV6.Bridges.ManyCells.addN y z,
              ObeliskV6.Bridges.ManyCells.addN (ObeliskV6.Bridges.ManyCells.addN x y) z];
          (ObeliskV6.Bridges.ManyCells.dedupL S).length != 8 || !ObeliskV6.Bridges.ManyCells.isotropic S) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.no_isotropic_eight

/--
info: 'ObeliskV6.Bridges.ManyCells.isotropic_extends' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.isotropic_extends

/--
info: ObeliskV6.Bridges.ManyCells.isotropic_extends :
  ((List.range 16).all fun (v : Nat) =>
      ObeliskV6.Bridges.ManyCells.lagrangians.any fun (x : List Nat) => x.contains v) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.isotropic_extends

/--
info: 'ObeliskV6.Bridges.ManyCells.bosonic_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.bosonic_count

/--
info: ObeliskV6.Bridges.ManyCells.bosonic_count :
  (List.filter (fun (S : List Nat) => S.all fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.qN v)
          ObeliskV6.Bridges.ManyCells.lagrangians).length =
      6 ∧
    (List.filter (fun (S : List Nat) => S.any ObeliskV6.Bridges.ManyCells.qN)
          ObeliskV6.Bridges.ManyCells.lagrangians).length =
      9
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.bosonic_count

/--
info: def ObeliskV6.Bridges.ManyCells.a1' : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.a1'

/--
info: def ObeliskV6.Bridges.ManyCells.b1' : Nat → Bool :=
fun (v : Nat) => ObeliskV6.Bridges.ManyCells.bt v 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.b1'

/--
info: 'ObeliskV6.Bridges.ManyCells.one_cell' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.one_cell

/--
info: ObeliskV6.Bridges.ManyCells.one_cell :
  List.map (fun (x : Nat) => [0, x]) (List.filter (fun (x : Nat) => decide (x ≠ 0)) (List.range 4)) =
      [[0, 1], [0, 2], [0, 3]] ∧
    ((List.range 4).all fun (v : Nat) =>
        (List.range 4).all fun (w : Nat) =>
          v == 0 || w == 0 || v == w ||
            ObeliskV6.Bridges.ManyCells.a1' v && ObeliskV6.Bridges.ManyCells.b1' w ^^
              ObeliskV6.Bridges.ManyCells.b1' v && ObeliskV6.Bridges.ManyCells.a1' w) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.one_cell

/--
info: 'ObeliskV6.Bridges.ManyCells.one_cell_hyperbolic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.one_cell_hyperbolic

/--
info: ObeliskV6.Bridges.ManyCells.one_cell_hyperbolic :
  (∀ (a b : Nat), a < 2 → b < 2 → (ObeliskV6.Forms.Hyperbolic.inL 2 1 (a, b) ↔ b = 0)) ∧
    (∀ (a b : Nat), a < 2 → b < 2 → (ObeliskV6.Forms.Hyperbolic.inL 2 2 (a, b) ↔ a = 0)) ∧
      List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2) = [(0, 0), (1, 1)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.one_cell_hyperbolic

/--
info: @[reducible] def ObeliskV6.Bridges.ManyCells.GI : Type :=
Int × Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.GI

/--
info: def ObeliskV6.Bridges.ManyCells.gadd : ObeliskV6.Bridges.ManyCells.GI →
  ObeliskV6.Bridges.ManyCells.GI → ObeliskV6.Bridges.ManyCells.GI :=
fun (x y : ObeliskV6.Bridges.ManyCells.GI) => (x.fst + y.fst, x.snd + y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gadd

/--
info: def ObeliskV6.Bridges.ManyCells.gmulE : ObeliskV6.Bridges.ManyCells.GI →
  ObeliskV6.Bridges.ManyCells.GI → ObeliskV6.Bridges.ManyCells.GI :=
fun (x y : ObeliskV6.Bridges.ManyCells.GI) => (x.fst * y.fst - x.snd * y.snd, x.fst * y.snd + x.snd * y.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gmulE

/--
info: @[reducible] def ObeliskV6.Bridges.ManyCells.GMat : Type :=
List (List ObeliskV6.Bridges.ManyCells.GI)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.GMat

/--
info: def ObeliskV6.Bridges.ManyCells.gmm : ObeliskV6.Bridges.ManyCells.GMat →
  ObeliskV6.Bridges.ManyCells.GMat → ObeliskV6.Bridges.ManyCells.GMat :=
fun (A B : ObeliskV6.Bridges.ManyCells.GMat) =>
  List.map
    (fun (row : List ObeliskV6.Bridges.ManyCells.GI) =>
      List.map
        (fun (j : Nat) =>
          List.foldl
            (fun (acc : ObeliskV6.Bridges.ManyCells.GI) (k : Nat) =>
              ObeliskV6.Bridges.ManyCells.gadd acc
                (ObeliskV6.Bridges.ManyCells.gmulE (row.getD k (0, 0)) ((List.getD B k []).getD j (0, 0))))
            (0, 0) (List.range 4))
        (List.range 4))
    A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gmm

/--
info: def ObeliskV6.Bridges.ManyCells.gadd' : ObeliskV6.Bridges.ManyCells.GMat →
  ObeliskV6.Bridges.ManyCells.GMat → ObeliskV6.Bridges.ManyCells.GMat :=
fun (A B : ObeliskV6.Bridges.ManyCells.GMat) =>
  List.map
    (fun (i : Nat) =>
      List.map
        (fun (j : Nat) =>
          ObeliskV6.Bridges.ManyCells.gadd ((List.getD A i []).getD j (0, 0)) ((List.getD B i []).getD j (0, 0)))
        (List.range 4))
    (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gadd'

/--
info: def ObeliskV6.Bridges.ManyCells.gscale : ObeliskV6.Bridges.ManyCells.GI →
  ObeliskV6.Bridges.ManyCells.GMat → ObeliskV6.Bridges.ManyCells.GMat :=
fun (c : ObeliskV6.Bridges.ManyCells.GI) (A : ObeliskV6.Bridges.ManyCells.GMat) =>
  List.map (fun (x : List ObeliskV6.Bridges.ManyCells.GI) => List.map (ObeliskV6.Bridges.ManyCells.gmulE c) x) A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gscale

/--
info: def ObeliskV6.Bridges.ManyCells.ofInt : ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.GMat :=
fun (A : ObeliskV6.Bridges.ManyCells.Mat) => List.map (fun (x : List Int) => List.map (fun (x : Int) => (x, 0)) x) A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.ofInt

/--
info: def ObeliskV6.Bridges.ManyCells.gI4 : ObeliskV6.Bridges.ManyCells.GMat :=
ObeliskV6.Bridges.ManyCells.ofInt (ObeliskV6.Bridges.ManyCells.W 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gI4

/--
info: def ObeliskV6.Bridges.ManyCells.ipow : Nat → ObeliskV6.Bridges.ManyCells.GI :=
fun (x : Nat) => Nat.brecOn x ObeliskV6.Bridges.ManyCells.ipow._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.ipow

/--
info: def ObeliskV6.Bridges.ManyCells.hW : Nat → ObeliskV6.Bridges.ManyCells.GMat :=
fun (v : Nat) =>
  ObeliskV6.Bridges.ManyCells.gscale
    (ObeliskV6.Bridges.ManyCells.ipow
      ((if (ObeliskV6.Bridges.ManyCells.a1 v && ObeliskV6.Bridges.ManyCells.b1 v) = true then 1 else 0) +
        if (ObeliskV6.Bridges.ManyCells.a2 v && ObeliskV6.Bridges.ManyCells.b2 v) = true then 1 else 0))
    (ObeliskV6.Bridges.ManyCells.ofInt (ObeliskV6.Bridges.ManyCells.W v))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.hW

/--
info: def ObeliskV6.Bridges.ManyCells.sg : Bool → ObeliskV6.Bridges.ManyCells.GI :=
fun (b : Bool) => if b = true then (-1, 0) else (1, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.sg

/--
info: def ObeliskV6.Bridges.ManyCells.fourP : List Nat → Bool → Bool → ObeliskV6.Bridges.ManyCells.GMat :=
fun (L : List Nat) (e e' : Bool) =>
  ObeliskV6.Bridges.ManyCells.gmm
    (ObeliskV6.Bridges.ManyCells.gadd' ObeliskV6.Bridges.ManyCells.gI4
      (ObeliskV6.Bridges.ManyCells.gscale (ObeliskV6.Bridges.ManyCells.sg e)
        (ObeliskV6.Bridges.ManyCells.hW (L.getD 1 0))))
    (ObeliskV6.Bridges.ManyCells.gadd' ObeliskV6.Bridges.ManyCells.gI4
      (ObeliskV6.Bridges.ManyCells.gscale (ObeliskV6.Bridges.ManyCells.sg e')
        (ObeliskV6.Bridges.ManyCells.hW (L.getD 2 0))))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.fourP

/--
info: def ObeliskV6.Bridges.ManyCells.gtr : ObeliskV6.Bridges.ManyCells.GMat → ObeliskV6.Bridges.ManyCells.GI :=
fun (A : ObeliskV6.Bridges.ManyCells.GMat) =>
  List.foldl
    (fun (acc : ObeliskV6.Bridges.ManyCells.GI) (i : Nat) =>
      ObeliskV6.Bridges.ManyCells.gadd acc ((List.getD A i []).getD i (0, 0)))
    (0, 0) (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gtr

/--
info: def ObeliskV6.Bridges.ManyCells.bools : List Bool :=
[false, true]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.bools

/--
info: 'ObeliskV6.Bridges.ManyCells.stabiliser_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.stabiliser_rank_one

/--
info: ObeliskV6.Bridges.ManyCells.stabiliser_rank_one :
  (ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L : List Nat) =>
      ObeliskV6.Bridges.ManyCells.bools.all fun (e : Bool) =>
        ObeliskV6.Bridges.ManyCells.bools.all fun (e' : Bool) =>
          ObeliskV6.Bridges.ManyCells.gmm (ObeliskV6.Bridges.ManyCells.fourP L e e')
                (ObeliskV6.Bridges.ManyCells.fourP L e e') ==
              ObeliskV6.Bridges.ManyCells.gscale (4, 0) (ObeliskV6.Bridges.ManyCells.fourP L e e') &&
            ObeliskV6.Bridges.ManyCells.gtr (ObeliskV6.Bridges.ManyCells.fourP L e e') == (4, 0)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.stabiliser_rank_one

/--
info: def ObeliskV6.Bridges.ManyCells.common : List Nat → List Nat → Nat :=
fun (L L' : List Nat) => (List.filter (fun (v : Nat) => L'.contains v) L).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.common

/--
info: 'ObeliskV6.Bridges.ManyCells.overlap_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.overlap_rule

/--
info: ObeliskV6.Bridges.ManyCells.overlap_rule :
  (ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L : List Nat) =>
      ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L' : List Nat) =>
        have m := ObeliskV6.Bridges.ManyCells.common L L';
        have vals :=
          List.flatMap
            (fun (f : Bool) =>
              List.map
                (fun (f' : Bool) =>
                  ObeliskV6.Bridges.ManyCells.gtr
                    (ObeliskV6.Bridges.ManyCells.gmm (ObeliskV6.Bridges.ManyCells.fourP L false false)
                      (ObeliskV6.Bridges.ManyCells.fourP L' f f')))
                ObeliskV6.Bridges.ManyCells.bools)
            ObeliskV6.Bridges.ManyCells.bools;
        (vals.all fun (z : ObeliskV6.Bridges.ManyCells.GI) => z == (0, 0) || z == ((↑(4 * m) : Int), 0)) &&
          (List.filter (fun (x : Int × Int) => x != (0, 0)) vals).length * m == 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.overlap_rule

/--
info: def ObeliskV6.Bridges.ManyCells.firstCol : ObeliskV6.Bridges.ManyCells.GMat → List ObeliskV6.Bridges.ManyCells.GI :=
fun (A : ObeliskV6.Bridges.ManyCells.GMat) =>
  have cols :=
    List.map (fun (j : Nat) => List.map (fun (r : List ObeliskV6.Bridges.ManyCells.GI) => r.getD j (0, 0)) A)
      (List.range 4);
  (List.find?
        (fun (c : List ObeliskV6.Bridges.ManyCells.GI) => c.any fun (x : ObeliskV6.Bridges.ManyCells.GI) => x != (0, 0))
        cols).getD
    []
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.firstCol

/--
info: def ObeliskV6.Bridges.ManyCells.gdet : List ObeliskV6.Bridges.ManyCells.GI → ObeliskV6.Bridges.ManyCells.GI :=
fun (c : List ObeliskV6.Bridges.ManyCells.GI) =>
  ObeliskV6.Bridges.ManyCells.gadd (ObeliskV6.Bridges.ManyCells.gmulE (c.getD 0 (0, 0)) (c.getD 3 (0, 0)))
    (ObeliskV6.Bridges.ManyCells.gmulE (-1, 0) (ObeliskV6.Bridges.ManyCells.gmulE (c.getD 1 (0, 0)) (c.getD 2 (0, 0))))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.gdet

/--
info: def ObeliskV6.Bridges.ManyCells.isProduct : List Nat → Bool :=
fun (L : List Nat) =>
  L.any fun (v : Nat) => v != 0 && !ObeliskV6.Bridges.ManyCells.a2 v && !ObeliskV6.Bridges.ManyCells.b2 v
-/
#guard_msgs in
#print ObeliskV6.Bridges.ManyCells.isProduct

/--
info: 'ObeliskV6.Bridges.ManyCells.product_lagrangians' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.product_lagrangians

/--
info: ObeliskV6.Bridges.ManyCells.product_lagrangians :
  (ObeliskV6.Bridges.ManyCells.lagrangians.all fun (L : List Nat) =>
        ObeliskV6.Bridges.ManyCells.bools.all fun (e : Bool) =>
          ObeliskV6.Bridges.ManyCells.bools.all fun (e' : Bool) =>
            (ObeliskV6.Bridges.ManyCells.gdet
                  (ObeliskV6.Bridges.ManyCells.firstCol (ObeliskV6.Bridges.ManyCells.fourP L e e')) ==
                (0, 0)) ==
              ObeliskV6.Bridges.ManyCells.isProduct L) =
      true ∧
    (List.filter ObeliskV6.Bridges.ManyCells.isProduct ObeliskV6.Bridges.ManyCells.lagrangians).length = 9
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.product_lagrangians

/--
info: 'ObeliskV6.Bridges.ManyCells.product_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.product_det_zero

/--
info: ObeliskV6.Bridges.ManyCells.product_det_zero (u1 u2 w1 w2 : ObeliskV6.Forms.Gauss.GQ) :
  u1 * w1 * (u2 * w2) - u1 * w2 * (u2 * w1) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.product_det_zero

/--
info: 'ObeliskV6.Bridges.ManyCells.det_zero_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.det_zero_product

/--
info: ObeliskV6.Bridges.ManyCells.det_zero_product (v00 v01 v10 v11 : ObeliskV6.Forms.Gauss.GQ)
  (h : v00 * v11 - v01 * v10 = 0) (hv : v00 ≠ 0 ∨ v01 ≠ 0 ∨ v10 ≠ 0 ∨ v11 ≠ 0) :
  ∃ (u1 : ObeliskV6.Forms.Gauss.GQ),
    ∃ (u2 : ObeliskV6.Forms.Gauss.GQ),
      ∃ (w1 : ObeliskV6.Forms.Gauss.GQ),
        ∃ (w2 : ObeliskV6.Forms.Gauss.GQ), v00 = u1 * w1 ∧ v01 = u1 * w2 ∧ v10 = u2 * w1 ∧ v11 = u2 * w2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.det_zero_product

/--
info: 'ObeliskV6.Bridges.ManyCells.det_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ManyCells.det_local

/--
info: ObeliskV6.Bridges.ManyCells.det_local (g11 g12 g21 g22 k11 k12 k21 k22 v00 v01 v10 v11 : ObeliskV6.Forms.Gauss.GQ) :
  have w00 := g11 * (k11 * v00 + k12 * v01) + g12 * (k11 * v10 + k12 * v11);
  have w01 := g11 * (k21 * v00 + k22 * v01) + g12 * (k21 * v10 + k22 * v11);
  have w10 := g21 * (k11 * v00 + k12 * v01) + g22 * (k11 * v10 + k12 * v11);
  have w11 := g21 * (k21 * v00 + k22 * v01) + g22 * (k21 * v10 + k22 * v11);
  w00 * w11 - w01 * w10 = (g11 * g22 - g12 * g21) * (k11 * k22 - k12 * k21) * (v00 * v11 - v01 * v10)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ManyCells.det_local
