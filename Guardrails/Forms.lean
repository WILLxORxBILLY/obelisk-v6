import ObeliskV6.Forms.Enum
import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Forms.Bilinear
import ObeliskV6.Forms.PrimeSquare
import ObeliskV6.Forms.Mu4
import ObeliskV6.Forms.Orthogonal

/-! # Guardrails for the layer `Forms`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Forms: finite enumeration — `ObeliskV6/Forms/Enum.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Forms.subs.eq_1 : ∀ {α : Type}, ObeliskV6.Forms.subs [] = [[]]
@[backward_defeq] theorem ObeliskV6.Forms.subs.eq_2 : ∀ {α : Type} (x_1 : α) (xs : List α),
  ObeliskV6.Forms.subs (x_1 :: xs) =
    List.map (fun (x : List α) => x_1 :: x) (ObeliskV6.Forms.subs xs) ++ ObeliskV6.Forms.subs xs
-/
#guard_msgs in
#print equations ObeliskV6.Forms.subs

/--
info: equations:
theorem ObeliskV6.Forms.choose.eq_1 : ∀ {α : Type} (x : List α), ObeliskV6.Forms.choose 0 x = [[]]
@[backward_defeq] theorem ObeliskV6.Forms.choose.eq_2 : ∀ {α : Type} (n : Nat), ObeliskV6.Forms.choose n.succ [] = []
@[backward_defeq] theorem ObeliskV6.Forms.choose.eq_3 : ∀ {α : Type} (k : Nat) (x_2 : α) (xs : List α),
  ObeliskV6.Forms.choose k.succ (x_2 :: xs) =
    List.map (fun (x : List α) => x_2 :: x) (ObeliskV6.Forms.choose k xs) ++ ObeliskV6.Forms.choose (k + 1) xs
-/
#guard_msgs in
#print equations ObeliskV6.Forms.choose

/--
info: def ObeliskV6.Forms.allPairs : Nat → List (Nat × Nat) :=
fun (n : Nat) => List.flatMap (fun (a : Nat) => List.map (fun (b : Nat) => (a, b)) (List.range n)) (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Forms.allPairs

/--
info: def ObeliskV6.Forms.addP : Nat → Nat × Nat → Nat × Nat → Nat × Nat :=
fun (n : Nat) (x y : Nat × Nat) => ((x.fst + y.fst) % n, (x.snd + y.snd) % n)
-/
#guard_msgs in
#print ObeliskV6.Forms.addP

/--
info: def ObeliskV6.Forms.isoQ : Nat → Nat × Nat → Bool :=
fun (n : Nat) (x : Nat × Nat) => x.fst * x.snd % n == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.isoQ

/--
info: def ObeliskV6.Forms.isSub : Nat → List (Nat × Nat) → Bool :=
fun (n : Nat) (L : List (Nat × Nat)) =>
  L.contains (0, 0) && L.all fun (x : Nat × Nat) => L.all fun (y : Nat × Nat) => L.contains (ObeliskV6.Forms.addP n x y)
-/
#guard_msgs in
#print ObeliskV6.Forms.isSub

/--
info: def ObeliskV6.Forms.isSubgroupOfOrder : Nat → List (Nat × Nat) → Bool :=
fun (n : Nat) (L : List (Nat × Nat)) => L.length == n && ObeliskV6.Forms.isSub n L
-/
#guard_msgs in
#print ObeliskV6.Forms.isSubgroupOfOrder

/-! ## Forms: hyperbolic `ℤ/n ⊕ ℤ/n` (Lemmas 9 and 2) — `ObeliskV6/Forms/Hyperbolic.lean` -/

/--
info: def ObeliskV6.Forms.Hyperbolic.inL : Nat → Nat → Nat × Nat → Prop :=
fun (n d : Nat) (x : Nat × Nat) => d ∣ x.fst ∧ n / d ∣ x.snd
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.inL

/--
info: def ObeliskV6.Forms.Hyperbolic.lagrangians : Nat → List (List (Nat × Nat)) :=
fun (n : Nat) =>
  List.filter (ObeliskV6.Forms.isSub n)
    (ObeliskV6.Forms.choose n (List.filter (ObeliskV6.Forms.isoQ n) (ObeliskV6.Forms.allPairs n)))
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.lagrangians

/--
info: def ObeliskV6.Forms.Hyperbolic.divisors : Nat → List Nat :=
fun (n : Nat) => List.filter (fun (d : Nat) => decide (d > 0) && n % d == 0) (List.range (n + 1))
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.divisors

/--
info: def ObeliskV6.Forms.Hyperbolic.Ldlist : Nat → Nat → List (Nat × Nat) :=
fun (n d : Nat) =>
  List.filter (fun (x : Nat × Nat) => x.fst % d == 0 && x.snd % (n / d) == 0) (ObeliskV6.Forms.allPairs n)
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.Ldlist

/--
info: def ObeliskV6.Forms.Hyperbolic.lagrangiansBySubs : Nat → List (List (Nat × Nat)) :=
fun (n : Nat) =>
  List.filter (ObeliskV6.Forms.isSubgroupOfOrder n)
    (ObeliskV6.Forms.subs (List.filter (ObeliskV6.Forms.isoQ n) (ObeliskV6.Forms.allPairs n)))
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.lagrangiansBySubs

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_isotropic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_isotropic

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_isotropic (n d : Nat) (hd : d ∣ n) (x : Nat × Nat)
  (hx : ObeliskV6.Forms.Hyperbolic.inL n d x) : n ∣ x.fst * x.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_isotropic

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_zero

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_zero (n d : Nat) : ObeliskV6.Forms.Hyperbolic.inL n d (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_zero

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_closed

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_closed (n d : Nat) (hd : d ∣ n) (x y : Nat × Nat)
  (hx : ObeliskV6.Forms.Hyperbolic.inL n d x) (hy : ObeliskV6.Forms.Hyperbolic.inL n d y) :
  ObeliskV6.Forms.Hyperbolic.inL n d ((x.fst + y.fst) % n, (x.snd + y.snd) % n)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_closed

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_distinct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_distinct

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_distinct (n d d' : Nat) (hn : 0 < n) (hd : d ∣ n) (hd' : d' ∣ n)
  (h :
    ∀ (x : Nat × Nat),
      x.fst < n → x.snd < n → (ObeliskV6.Forms.Hyperbolic.inL n d x ↔ ObeliskV6.Forms.Hyperbolic.inL n d' x)) :
  d = d'
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_distinct

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_size' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_size

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_size :
  ([1, 2, 3, 4, 5, 6, 7].all fun (n : Nat) =>
      (ObeliskV6.Forms.Hyperbolic.divisors n).all fun (d : Nat) =>
        (ObeliskV6.Forms.Hyperbolic.Ldlist n d).length == n) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_size

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_eq_divisors' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_eq_divisors

/--
info: ObeliskV6.Forms.Hyperbolic.count_eq_divisors :
  List.map (fun (n : Nat) => (ObeliskV6.Forms.Hyperbolic.lagrangians n).length) [1, 2, 3, 4, 5, 6, 7] =
      [1, 2, 2, 3, 2, 4, 2] ∧
    List.map (fun (n : Nat) => (ObeliskV6.Forms.Hyperbolic.divisors n).length) [1, 2, 3, 4, 5, 6, 7] =
      [1, 2, 2, 3, 2, 4, 2]
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_eq_divisors

/--
info: 'ObeliskV6.Forms.Hyperbolic.all_are_Ld' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.all_are_Ld

/--
info: ObeliskV6.Forms.Hyperbolic.all_are_Ld :
  ([1, 2, 3, 4, 5, 6, 7].all fun (n : Nat) =>
      (ObeliskV6.Forms.Hyperbolic.lagrangians n).all fun (L : List (Nat × Nat)) =>
        (ObeliskV6.Forms.Hyperbolic.divisors n).any fun (d : Nat) => ObeliskV6.Forms.Hyperbolic.Ldlist n d == L) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.all_are_Ld

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_Z2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_Z2

/--
info: ObeliskV6.Forms.Hyperbolic.count_Z2 : (ObeliskV6.Forms.Hyperbolic.lagrangians 2).length = 2
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_Z2

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_Z3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_Z3

/--
info: ObeliskV6.Forms.Hyperbolic.count_Z3 : (ObeliskV6.Forms.Hyperbolic.lagrangians 3).length = 2
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_Z3

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_Z4' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_Z4

/--
info: ObeliskV6.Forms.Hyperbolic.count_Z4 : (ObeliskV6.Forms.Hyperbolic.lagrangians 4).length = 3
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_Z4

/--
info: 'ObeliskV6.Forms.Hyperbolic.list_Z2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.list_Z2

/--
info: ObeliskV6.Forms.Hyperbolic.list_Z2 : ObeliskV6.Forms.Hyperbolic.lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]]
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.list_Z2

/--
info: 'ObeliskV6.Forms.Hyperbolic.subs_enumeration_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.subs_enumeration_agrees

/--
info: ObeliskV6.Forms.Hyperbolic.subs_enumeration_agrees :
  ([2, 3, 4].all fun (n : Nat) =>
      ObeliskV6.Forms.Hyperbolic.lagrangiansBySubs n == ObeliskV6.Forms.Hyperbolic.lagrangians n) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.subs_enumeration_agrees

/-! ## Forms: quadratic, symmetric and alternating counts (Lemma 2) — `ObeliskV6/Forms/Bilinear.lean` -/

/--
info: def ObeliskV6.Forms.Bilinear.bil2 : Nat × Nat → Nat × Nat → Bool :=
fun (x y : Nat × Nat) => (x.fst * y.snd + y.fst * x.snd) % 2 == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.bil2

/--
info: def ObeliskV6.Forms.Bilinear.bilinearIsotropic2 : List (List (Nat × Nat)) :=
List.filter
  (fun (L : List (Nat × Nat)) =>
    ObeliskV6.Forms.isSubgroupOfOrder 2 L &&
      L.all fun (x : Nat × Nat) => L.all fun (y : Nat × Nat) => ObeliskV6.Forms.Bilinear.bil2 x y)
  (ObeliskV6.Forms.subs (ObeliskV6.Forms.allPairs 2))
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.bilinearIsotropic2

/--
info: def ObeliskV6.Forms.Bilinear.symB : Nat → Nat × Nat → Nat × Nat → Bool :=
fun (n : Nat) (x y : Nat × Nat) => (x.fst * y.snd + y.fst * x.snd) % n == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.symB

/--
info: def ObeliskV6.Forms.Bilinear.altB : Nat → Nat × Nat → Nat × Nat → Bool :=
fun (n : Nat) (x y : Nat × Nat) => (x.fst * y.snd + n * n - y.fst * x.snd) % n == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.altB

/--
info: def ObeliskV6.Forms.Bilinear.selfOrth : Nat → (Nat × Nat → Nat × Nat → Bool) → List (List (Nat × Nat)) :=
fun (n : Nat) (ok : Nat × Nat → Nat × Nat → Bool) =>
  List.filter
    (fun (L : List (Nat × Nat)) =>
      ObeliskV6.Forms.isSubgroupOfOrder n L && L.all fun (x : Nat × Nat) => L.all fun (y : Nat × Nat) => ok x y)
    (ObeliskV6.Forms.choose n (ObeliskV6.Forms.allPairs n))
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.selfOrth

/--
info: def ObeliskV6.Forms.Bilinear.quadCount : Nat → Nat :=
fun (n : Nat) => (ObeliskV6.Forms.Bilinear.selfOrth n fun (x x_1 : Nat × Nat) => ObeliskV6.Forms.isoQ n x).length
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.quadCount

/--
info: 'ObeliskV6.Forms.Bilinear.count_Z2_bilinear' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.count_Z2_bilinear

/--
info: ObeliskV6.Forms.Bilinear.count_Z2_bilinear : ObeliskV6.Forms.Bilinear.bilinearIsotropic2.length = 3
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.count_Z2_bilinear

/--
info: 'ObeliskV6.Forms.Bilinear.extra_not_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.extra_not_isotropic

/--
info: ObeliskV6.Forms.Bilinear.extra_not_isotropic :
  [(0, 0), (1, 1)] ∈ ObeliskV6.Forms.Bilinear.bilinearIsotropic2 ∧ ObeliskV6.Forms.isoQ 2 (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.extra_not_isotropic

/--
info: 'ObeliskV6.Forms.Bilinear.table' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.table

/--
info: ObeliskV6.Forms.Bilinear.table :
  List.map
      (fun (n : Nat) =>
        (ObeliskV6.Forms.Bilinear.quadCount n,
          (ObeliskV6.Forms.Bilinear.selfOrth n (ObeliskV6.Forms.Bilinear.symB n)).length,
          (ObeliskV6.Forms.Bilinear.selfOrth n (ObeliskV6.Forms.Bilinear.altB n)).length))
      [2, 3, 4] =
    [(2, 3, 3), (2, 2, 4), (3, 5, 7)]
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.table

/--
info: 'ObeliskV6.Forms.Bilinear.quad_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.quad_agrees

/--
info: ObeliskV6.Forms.Bilinear.quad_agrees :
  List.map ObeliskV6.Forms.Bilinear.quadCount [2, 3, 4] =
    List.map (fun (n : Nat) => (ObeliskV6.Forms.Hyperbolic.lagrangians n).length) [2, 3, 4]
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.quad_agrees

/--
info: def ObeliskV6.Forms.Bilinear.spinQ : Nat → Nat × Nat → Bool :=
fun (n : Nat) (x : Nat × Nat) => 2 * x.fst * x.snd % n == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.spinQ

/--
info: def ObeliskV6.Forms.Bilinear.spinLagrangians : Nat → List (List (Nat × Nat)) :=
fun (n : Nat) =>
  List.filter
    (fun (L : List (Nat × Nat)) =>
      L.all (ObeliskV6.Forms.Bilinear.spinQ n) && L.any fun (x : Nat × Nat) => !ObeliskV6.Forms.isoQ n x)
    (ObeliskV6.Forms.Bilinear.selfOrth n (ObeliskV6.Forms.Bilinear.symB n))
-/
#guard_msgs in
#print ObeliskV6.Forms.Bilinear.spinLagrangians

/--
info: 'ObeliskV6.Forms.Bilinear.spin_Z2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.spin_Z2

/--
info: ObeliskV6.Forms.Bilinear.spin_Z2 : ObeliskV6.Forms.Bilinear.spinLagrangians 2 = [[(0, 0), (1, 1)]]
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.spin_Z2

/--
info: 'ObeliskV6.Forms.Bilinear.spin_Z3_Z5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.spin_Z3_Z5

/--
info: ObeliskV6.Forms.Bilinear.spin_Z3_Z5 :
  ObeliskV6.Forms.Bilinear.spinLagrangians 3 = [] ∧ ObeliskV6.Forms.Bilinear.spinLagrangians 5 = []
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.spin_Z3_Z5

/--
info: 'ObeliskV6.Forms.Bilinear.spin_Z4' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.spin_Z4

/--
info: ObeliskV6.Forms.Bilinear.spin_Z4 :
  ObeliskV6.Forms.Bilinear.spinLagrangians 4 = [[(0, 0), (0, 2), (2, 1), (2, 3)], [(0, 0), (1, 2), (2, 0), (3, 2)]]
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.spin_Z4

/--
info: 'ObeliskV6.Forms.Bilinear.spin_Z4_exchange' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.spin_Z4_exchange

/--
info: ObeliskV6.Forms.Bilinear.spin_Z4_exchange :
  ([(0, 0), (0, 2), (2, 1), (2, 3)].all fun (x : Nat × Nat) =>
        [(0, 0), (1, 2), (2, 0), (3, 2)].contains (x.snd, x.fst)) =
      true ∧
    ([(0, 0), (1, 2), (2, 0), (3, 2)].all fun (x : Nat × Nat) =>
        [(0, 0), (0, 2), (2, 1), (2, 3)].contains (x.snd, x.fst)) =
      true
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.spin_Z4_exchange

/--
info: 'ObeliskV6.Forms.Bilinear.diagonal_not_spin' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Bilinear.diagonal_not_spin

/--
info: ObeliskV6.Forms.Bilinear.diagonal_not_spin (n : Nat) (hn : 3 ≤ n) : ObeliskV6.Forms.Bilinear.spinQ n (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Forms.Bilinear.diagonal_not_spin

/-! ## Forms: the metric group `ℤ/p²` (Lemmas 9 and 2) — `ObeliskV6/Forms/PrimeSquare.lean` -/

/--
info: def ObeliskV6.Forms.PrimeSquare.lagrP2 : Nat → Nat → List (List Nat) :=
fun (m k : Nat) =>
  List.filter
    (fun (L : List Nat) =>
      L.length == m && L.contains 0 && L.all fun (x : Nat) => L.all fun (y : Nat) => L.contains ((x + y) % (m * m)))
    (ObeliskV6.Forms.subs (List.filter (fun (x : Nat) => k * x * x % (m * m) == 0) (List.range (m * m))))
-/
#guard_msgs in
#print ObeliskV6.Forms.PrimeSquare.lagrP2

/--
info: def ObeliskV6.Forms.PrimeSquare.lagr4 : Nat → List (List Nat) :=
fun (k : Nat) =>
  List.filter
    (fun (L : List Nat) =>
      L.length == 2 && L.contains 0 && L.all fun (x : Nat) => L.all fun (y : Nat) => L.contains ((x + y) % 4))
    (ObeliskV6.Forms.subs (List.filter (fun (x : Nat) => k * x * x % 8 == 0) (List.range 4)))
-/
#guard_msgs in
#print ObeliskV6.Forms.PrimeSquare.lagr4

/--
info: 'ObeliskV6.Forms.PrimeSquare.pZ_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.pZ_isotropic

/--
info: ObeliskV6.Forms.PrimeSquare.pZ_isotropic (p k i : Nat) : p * p ∣ k * (p * i * (p * i))
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.pZ_isotropic

/--
info: 'ObeliskV6.Forms.PrimeSquare.p2_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.p2_unique

/--
info: ObeliskV6.Forms.PrimeSquare.p2_unique :
  ((([1, 2, 4, 5, 7, 8].all fun (k : Nat) => ObeliskV6.Forms.PrimeSquare.lagrP2 3 k == [[0, 3, 6]]) &&
        [1, 2, 3, 4].all fun (k : Nat) => ObeliskV6.Forms.PrimeSquare.lagrP2 5 k == [[0, 5, 10, 15, 20]]) &&
      decide
        (([1, 3].all fun (k : Nat) => ObeliskV6.Forms.PrimeSquare.lagrP2 7 k == [[0, 7, 14, 21, 28, 35, 42]]) = true)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.p2_unique

/--
info: 'ObeliskV6.Forms.PrimeSquare.count_Z9' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.count_Z9

/--
info: ObeliskV6.Forms.PrimeSquare.count_Z9 (k : Nat) :
  k ∈ [1, 2, 4, 5, 7, 8] → ObeliskV6.Forms.PrimeSquare.lagrP2 3 k = [[0, 3, 6]]
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.count_Z9

/--
info: 'ObeliskV6.Forms.PrimeSquare.z4_none' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.z4_none

/--
info: ObeliskV6.Forms.PrimeSquare.z4_none :
  ([1, 3, 5, 7].all fun (k : Nat) => (ObeliskV6.Forms.PrimeSquare.lagr4 k).length == 0) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.z4_none

/-! ## Forms: quadratic forms on `ℤ/2 ⊕ ℤ/2` with values in `ℤ/4` (Lemma 6) — `ObeliskV6/Forms/Mu4.lean` -/

/--
info: def ObeliskV6.Forms.Mu4.V4 : List ObeliskV6.Forms.Mu4.V :=
[(0, 0), (1, 0), (0, 1), (1, 1)]
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.V4

/--
info: def ObeliskV6.Forms.Mu4.addV : ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V :=
fun (x y : ObeliskV6.Forms.Mu4.V) => ((x.fst + y.fst) % 2, (x.snd + y.snd) % 2)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.addV

/--
info: def ObeliskV6.Forms.Mu4.ev : Nat × Nat × Nat → ObeliskV6.Forms.Mu4.V → Nat :=
fun (t : Nat × Nat × Nat) (x : ObeliskV6.Forms.Mu4.V) =>
  match x with
  | (1, 0) => t.fst
  | (0, 1) => t.snd.fst
  | (1, 1) => t.snd.snd
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.ev

/--
info: def ObeliskV6.Forms.Mu4.bil : Nat × Nat × Nat → ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V → Nat :=
fun (t : Nat × Nat × Nat) (x y : ObeliskV6.Forms.Mu4.V) =>
  (ObeliskV6.Forms.Mu4.ev t (ObeliskV6.Forms.Mu4.addV x y) + 8 - ObeliskV6.Forms.Mu4.ev t x -
      ObeliskV6.Forms.Mu4.ev t y) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.bil

/--
info: def ObeliskV6.Forms.Mu4.isQuadratic : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) =>
  ObeliskV6.Forms.Mu4.V4.all fun (x : ObeliskV6.Forms.Mu4.V) =>
    ObeliskV6.Forms.Mu4.V4.all fun (x' : ObeliskV6.Forms.Mu4.V) =>
      ObeliskV6.Forms.Mu4.V4.all fun (y : ObeliskV6.Forms.Mu4.V) =>
        ObeliskV6.Forms.Mu4.bil t (ObeliskV6.Forms.Mu4.addV x x') y ==
          (ObeliskV6.Forms.Mu4.bil t x y + ObeliskV6.Forms.Mu4.bil t x' y) % 4
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.isQuadratic

/--
info: def ObeliskV6.Forms.Mu4.allT : List (Nat × Nat × Nat) :=
List.flatMap
  (fun (a : Nat) => List.flatMap (fun (b : Nat) => List.map (fun (c : Nat) => (a, b, c)) (List.range 4)) (List.range 4))
  (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.allT

/--
info: def ObeliskV6.Forms.Mu4.Q : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.isQuadratic ObeliskV6.Forms.Mu4.allT
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Q

/--
info: def ObeliskV6.Forms.Mu4.nondegenerate : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) => ObeliskV6.Forms.Mu4.bil t (1, 0) (0, 1) == 2
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.nondegenerate

/--
info: def ObeliskV6.Forms.Mu4.Qnd : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.nondegenerate ObeliskV6.Forms.Mu4.Q
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Qnd

/--
info: def ObeliskV6.Forms.Mu4.symmetric : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) =>
  ObeliskV6.Forms.Mu4.V4.all fun (x : ObeliskV6.Forms.Mu4.V) =>
    ObeliskV6.Forms.Mu4.ev t x == ObeliskV6.Forms.Mu4.ev t (x.snd, x.fst)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.symmetric

/--
info: def ObeliskV6.Forms.Mu4.Qsym : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.symmetric ObeliskV6.Forms.Mu4.Qnd
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Qsym

/--
info: def ObeliskV6.Forms.Mu4.swap : Nat × Nat × Nat → Nat × Nat × Nat :=
fun (t : Nat × Nat × Nat) => (t.snd.fst, t.fst, t.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.swap

/--
info: 'ObeliskV6.Forms.Mu4.count_quadratic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_quadratic

/--
info: ObeliskV6.Forms.Mu4.count_quadratic : ObeliskV6.Forms.Mu4.Q.length = 32
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_quadratic

/--
info: 'ObeliskV6.Forms.Mu4.count_nondegenerate' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_nondegenerate

/--
info: ObeliskV6.Forms.Mu4.count_nondegenerate : ObeliskV6.Forms.Mu4.Qnd.length = 16
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_nondegenerate

/--
info: 'ObeliskV6.Forms.Mu4.count_symmetric' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_symmetric

/--
info: ObeliskV6.Forms.Mu4.count_symmetric : ObeliskV6.Forms.Mu4.Qsym.length = 4
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_symmetric

/--
info: 'ObeliskV6.Forms.Mu4.survivors' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.survivors

/--
info: ObeliskV6.Forms.Mu4.survivors : ObeliskV6.Forms.Mu4.Qsym = [(0, 0, 2), (1, 1, 0), (2, 2, 2), (3, 3, 0)]
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.survivors

/--
info: 'ObeliskV6.Forms.Mu4.swap_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.swap_closed

/--
info: ObeliskV6.Forms.Mu4.swap_closed :
  (ObeliskV6.Forms.Mu4.Qnd.all fun (t : Nat × Nat × Nat) =>
      ObeliskV6.Forms.Mu4.Qnd.contains (ObeliskV6.Forms.Mu4.swap t)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.swap_closed

/--
info: 'ObeliskV6.Forms.Mu4.swap_involutive' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.swap_involutive

/--
info: ObeliskV6.Forms.Mu4.swap_involutive :
  (ObeliskV6.Forms.Mu4.Qnd.all fun (t : Nat × Nat × Nat) =>
      ObeliskV6.Forms.Mu4.swap (ObeliskV6.Forms.Mu4.swap t) == t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.swap_involutive

/--
info: 'ObeliskV6.Forms.Mu4.fixed_iff_survivor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.fixed_iff_survivor

/--
info: ObeliskV6.Forms.Mu4.fixed_iff_survivor :
  List.filter (fun (t : Nat × Nat × Nat) => ObeliskV6.Forms.Mu4.swap t == t) ObeliskV6.Forms.Mu4.Qnd =
    ObeliskV6.Forms.Mu4.Qsym
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.fixed_iff_survivor

/-! ## Forms: the orthogonal group of hyperbolic `ℤ/2 ⊕ ℤ/2` (Lemma 3, part 4) — `ObeliskV6/Forms/Orthogonal.lean` -/

/--
info: def ObeliskV6.Forms.Orthogonal.q : Nat × Nat → Nat :=
fun (x : Nat × Nat) => x.fst * x.snd % 2
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.q

/--
info: def ObeliskV6.Forms.Orthogonal.lin : Nat × Nat → Nat × Nat → Nat × Nat → Nat × Nat :=
fun (u v x : Nat × Nat) => ((x.fst * u.fst + x.snd * v.fst) % 2, (x.fst * u.snd + x.snd * v.snd) % 2)
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.lin

/--
info: def ObeliskV6.Forms.Orthogonal.isSymmetry : Nat × Nat → Nat × Nat → Bool :=
fun (u v : Nat × Nat) =>
  (List.map (ObeliskV6.Forms.Orthogonal.lin u v) (ObeliskV6.Forms.allPairs 2)).eraseDups.length == 4 &&
    (ObeliskV6.Forms.allPairs 2).all fun (x : Nat × Nat) =>
      ObeliskV6.Forms.Orthogonal.q (ObeliskV6.Forms.Orthogonal.lin u v x) == ObeliskV6.Forms.Orthogonal.q x
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.isSymmetry

/--
info: def ObeliskV6.Forms.Orthogonal.symmetries : List ((Nat × Nat) × Nat × Nat) :=
List.filter (fun (p : (Nat × Nat) × Nat × Nat) => ObeliskV6.Forms.Orthogonal.isSymmetry p.fst p.snd)
  (List.flatMap (fun (u : Nat × Nat) => List.map (fun (v : Nat × Nat) => (u, v)) (ObeliskV6.Forms.allPairs 2))
    (ObeliskV6.Forms.allPairs 2))
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.symmetries

/--
info: def ObeliskV6.Forms.Orthogonal.identityRel : (Nat × Nat) × Nat × Nat :=
((1, 0), 0, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.identityRel

/--
info: def ObeliskV6.Forms.Orthogonal.exchangeRel : (Nat × Nat) × Nat × Nat :=
((0, 1), 1, 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.exchangeRel

/--
info: def ObeliskV6.Forms.Orthogonal.exch : Nat × Nat → Nat × Nat :=
fun (x : Nat × Nat) => (x.snd, x.fst)
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.exch

/--
info: def ObeliskV6.Forms.Orthogonal.kerCount : (Nat × Nat) × Nat × Nat → Nat :=
fun (g : (Nat × Nat) × Nat × Nat) =>
  (List.filter (fun (f : Nat) => (ObeliskV6.Forms.Orthogonal.lin g.fst g.snd (0, f)).fst == 0) (List.range 2)).length
-/
#guard_msgs in
#print ObeliskV6.Forms.Orthogonal.kerCount

/--
info: 'ObeliskV6.Forms.Orthogonal.bulk_symmetries' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.bulk_symmetries

/--
info: ObeliskV6.Forms.Orthogonal.bulk_symmetries :
  ObeliskV6.Forms.Orthogonal.symmetries =
    [ObeliskV6.Forms.Orthogonal.exchangeRel, ObeliskV6.Forms.Orthogonal.identityRel]
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.bulk_symmetries

/--
info: 'ObeliskV6.Forms.Orthogonal.exchangeRel_is_exch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.exchangeRel_is_exch

/--
info: ObeliskV6.Forms.Orthogonal.exchangeRel_is_exch :
  ((ObeliskV6.Forms.allPairs 2).all fun (x : Nat × Nat) =>
      ObeliskV6.Forms.Orthogonal.exch x ==
        ObeliskV6.Forms.Orthogonal.lin ObeliskV6.Forms.Orthogonal.exchangeRel.fst
          ObeliskV6.Forms.Orthogonal.exchangeRel.snd x) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.exchangeRel_is_exch

/--
info: 'ObeliskV6.Forms.Orthogonal.exchange_swaps_lagrangians' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.exchange_swaps_lagrangians

/--
info: ObeliskV6.Forms.Orthogonal.exchange_swaps_lagrangians :
  List.map (fun (L : List (Nat × Nat)) => List.map ObeliskV6.Forms.Orthogonal.exch L)
      (ObeliskV6.Forms.Hyperbolic.lagrangians 2) =
    (ObeliskV6.Forms.Hyperbolic.lagrangians 2).reverse
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.exchange_swaps_lagrangians

/--
info: 'ObeliskV6.Forms.Orthogonal.exchange_fixes_none' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.exchange_fixes_none

/--
info: ObeliskV6.Forms.Orthogonal.exchange_fixes_none :
  ((ObeliskV6.Forms.Hyperbolic.lagrangians 2).all fun (L : List (Nat × Nat)) =>
      List.map ObeliskV6.Forms.Orthogonal.exch L != L) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.exchange_fixes_none

/--
info: 'ObeliskV6.Forms.Orthogonal.kerCount_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.kerCount_values

/--
info: ObeliskV6.Forms.Orthogonal.kerCount_values :
  ObeliskV6.Forms.Orthogonal.kerCount ObeliskV6.Forms.Orthogonal.identityRel = 2 ∧
    ObeliskV6.Forms.Orthogonal.kerCount ObeliskV6.Forms.Orthogonal.exchangeRel = 1
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.kerCount_values

/--
info: 'ObeliskV6.Forms.Orthogonal.kerCount_one_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Orthogonal.kerCount_one_iff

/--
info: ObeliskV6.Forms.Orthogonal.kerCount_one_iff :
  (ObeliskV6.Forms.Orthogonal.symmetries.all fun (g : (Nat × Nat) × Nat × Nat) =>
      (ObeliskV6.Forms.Orthogonal.kerCount g == 1) == (g == ObeliskV6.Forms.Orthogonal.exchangeRel)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Orthogonal.kerCount_one_iff
