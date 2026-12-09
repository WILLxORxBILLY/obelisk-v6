import ObeliskV6.Forms.Enum
import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Forms.Bilinear
import ObeliskV6.Forms.PrimeSquare
import ObeliskV6.Forms.Mu4
import ObeliskV6.Forms.Orthogonal
import ObeliskV6.Forms.SpinOrbit475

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

/-! ## ObeliskV6.Forms.Hyperbolic — `ObeliskV6/Forms/Hyperbolic.lean` -/

/--
info: 'ObeliskV6.Forms.Hyperbolic.filter_flatMap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.filter_flatMap

/--
info: ObeliskV6.Forms.Hyperbolic.filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) (l : List α) :
  List.filter p (List.flatMap f l) = List.flatMap (fun (a : α) => List.filter p (f a)) l
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.filter_flatMap

/--
info: 'ObeliskV6.Forms.Hyperbolic.length_flatMap_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.length_flatMap_const

/--
info: ObeliskV6.Forms.Hyperbolic.length_flatMap_const {α β : Type} (c : Nat) (f : α → List β) (l : List α) :
  (∀ (a : α), a ∈ l → (f a).length = c) → (List.flatMap f l).length = l.length * c
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.length_flatMap_const

/--
info: 'ObeliskV6.Forms.Hyperbolic.flatMap_ite_filter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.flatMap_ite_filter

/--
info: ObeliskV6.Forms.Hyperbolic.flatMap_ite_filter {α β : Type} (p : α → Bool) (g : α → List β) (l : List α) :
  List.flatMap (fun (a : α) => if p a = true then g a else []) l = List.flatMap g (List.filter p l)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.flatMap_ite_filter

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_mult_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_mult_step

/--
info: ObeliskV6.Forms.Hyperbolic.count_mult_step (q m : Nat) (hm : 0 < m) :
  (List.filter (fun (x : Nat) => x % m == 0) (List.range ((q + 1) * m))).length =
    (List.filter (fun (x : Nat) => x % m == 0) (List.range (q * m))).length + 1
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_mult_step

/--
info: 'ObeliskV6.Forms.Hyperbolic.count_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.count_mult

/--
info: ObeliskV6.Forms.Hyperbolic.count_mult (q m : Nat) (hm : 0 < m) :
  (List.filter (fun (x : Nat) => x % m == 0) (List.range (q * m))).length = q
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.count_mult

/--
info: 'ObeliskV6.Forms.Hyperbolic.Ld_size_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.Ld_size_all

/--
info: ObeliskV6.Forms.Hyperbolic.Ld_size_all (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
  (ObeliskV6.Forms.Hyperbolic.Ldlist n d).length = n
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.Ld_size_all

/--
info: 'ObeliskV6.Forms.Hyperbolic.nat_bezout_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.nat_bezout_mod

/--
info: ObeliskV6.Forms.Hyperbolic.nat_bezout_mod (n : Nat) (hn : 0 < n) (s g a : Nat) :
  g + a ≤ s → ∃ (u : Nat), ∃ (v : Nat), (u * g + v * a) % n = g.gcd a % n
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.nat_bezout_mod

/--
info: def ObeliskV6.Forms.Hyperbolic.mulP : Nat → Nat → Nat × Nat → Nat × Nat :=
fun (n x : Nat) (x_1 : Nat × Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat × Nat → Nat × Nat) x (ObeliskV6.Forms.Hyperbolic.mulP._f n) x_1
-/
#guard_msgs in
#print ObeliskV6.Forms.Hyperbolic.mulP

/--
info: 'ObeliskV6.Forms.Hyperbolic.mulP_fst' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.mulP_fst

/--
info: ObeliskV6.Forms.Hyperbolic.mulP_fst (n : Nat) (hn : 0 < n) (x : Nat × Nat) (u : Nat) :
  (ObeliskV6.Forms.Hyperbolic.mulP n u x).fst = u * x.fst % n
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.mulP_fst

/--
info: 'ObeliskV6.Forms.Hyperbolic.mulP_mem' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.mulP_mem

/--
info: ObeliskV6.Forms.Hyperbolic.mulP_mem (n : Nat) (L : List (Nat × Nat)) (h0 : (0, 0) ∈ L)
  (hcl : ∀ (x : Nat × Nat), x ∈ L → ∀ (y : Nat × Nat), y ∈ L → ObeliskV6.Forms.addP n x y ∈ L) (x : Nat × Nat)
  (hx : x ∈ L) (u : Nat) : ObeliskV6.Forms.Hyperbolic.mulP n u x ∈ L
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.mulP_mem

/--
info: 'ObeliskV6.Forms.Hyperbolic.choose_sublist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.choose_sublist

/--
info: ObeliskV6.Forms.Hyperbolic.choose_sublist {α : Type} (k : Nat) (U L : List α) :
  L ∈ ObeliskV6.Forms.choose k U → L.Sublist U ∧ L.length = k
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.choose_sublist

/--
info: 'ObeliskV6.Forms.Hyperbolic.range_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.range_nodup

/--
info: ObeliskV6.Forms.Hyperbolic.range_nodup (n : Nat) : (List.range n).Nodup
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.range_nodup

/--
info: 'ObeliskV6.Forms.Hyperbolic.nodup_pair_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.nodup_pair_right

/--
info: ObeliskV6.Forms.Hyperbolic.nodup_pair_right (a : Nat) (l : List Nat) :
  l.Nodup → (List.map (fun (b : Nat) => (a, b)) l).Nodup
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.nodup_pair_right

/--
info: 'ObeliskV6.Forms.Hyperbolic.allPairs_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.allPairs_nodup

/--
info: ObeliskV6.Forms.Hyperbolic.allPairs_nodup (n : Nat) : (ObeliskV6.Forms.allPairs n).Nodup
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.allPairs_nodup

/--
info: 'ObeliskV6.Forms.Hyperbolic.nodup_sublist_subset_length_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.nodup_sublist_subset_length_le

/--
info: ObeliskV6.Forms.Hyperbolic.nodup_sublist_subset_length_le {α : Type} (U L₁ L₂ : List α) :
  U.Nodup → L₁.Sublist U → L₂.Sublist U → (∀ (x : α), x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.nodup_sublist_subset_length_le

/--
info: 'ObeliskV6.Forms.Hyperbolic.sublist_eq_of_subset_of_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.sublist_eq_of_subset_of_length

/--
info: ObeliskV6.Forms.Hyperbolic.sublist_eq_of_subset_of_length {α : Type} (U L₁ L₂ : List α) :
  U.Nodup → L₁.Sublist U → L₂.Sublist U → (∀ (x : α), x ∈ L₁ → x ∈ L₂) → L₂.length ≤ L₁.length → L₁ = L₂
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.sublist_eq_of_subset_of_length

/--
info: 'ObeliskV6.Forms.Hyperbolic.foldl_gcd_dvd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.foldl_gcd_dvd

/--
info: ObeliskV6.Forms.Hyperbolic.foldl_gcd_dvd (xs : List (Nat × Nat)) (g : Nat) :
  List.foldl (fun (acc : Nat) (z : Nat × Nat) => acc.gcd z.fst) g xs ∣ g
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.foldl_gcd_dvd

/--
info: 'ObeliskV6.Forms.Hyperbolic.fold_gcd_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.fold_gcd_witness

/--
info: ObeliskV6.Forms.Hyperbolic.fold_gcd_witness (n : Nat) (hn : 0 < n) (L : List (Nat × Nat)) (h0 : (0, 0) ∈ L)
  (hcl : ∀ (x : Nat × Nat), x ∈ L → ∀ (y : Nat × Nat), y ∈ L → ObeliskV6.Forms.addP n x y ∈ L) (M : List (Nat × Nat))
  (g : Nat) :
  (∀ (x : Nat × Nat), x ∈ M → x ∈ L) →
    g ∣ n →
      (∃ (b : Nat), (g % n, b) ∈ L) →
        have d := List.foldl (fun (acc : Nat) (x : Nat × Nat) => acc.gcd x.fst) g M;
        d ∣ n ∧ (∀ (x : Nat × Nat), x ∈ M → d ∣ x.fst) ∧ ∃ (b : Nat), (d % n, b) ∈ L
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.fold_gcd_witness

/--
info: 'ObeliskV6.Forms.Hyperbolic.all_are_Ld_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hyperbolic.all_are_Ld_all

/--
info: ObeliskV6.Forms.Hyperbolic.all_are_Ld_all (n : Nat) :
  ((ObeliskV6.Forms.Hyperbolic.lagrangians n).all fun (L : List (Nat × Nat)) =>
      (ObeliskV6.Forms.Hyperbolic.divisors n).any fun (d : Nat) => ObeliskV6.Forms.Hyperbolic.Ldlist n d == L) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Hyperbolic.all_are_Ld_all

/-! ## ObeliskV6.Forms.PrimeSquare — `ObeliskV6/Forms/PrimeSquare.lean` -/

/--
info: def ObeliskV6.Forms.PrimeSquare.IsPrime : Nat → Prop :=
fun (p : Nat) => 2 ≤ p ∧ ∀ (d : Nat), d ∣ p → d = 1 ∨ d = p
-/
#guard_msgs in
#print ObeliskV6.Forms.PrimeSquare.IsPrime

/--
info: 'ObeliskV6.Forms.PrimeSquare.prime_coprime_of_not_dvd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.prime_coprime_of_not_dvd

/--
info: ObeliskV6.Forms.PrimeSquare.prime_coprime_of_not_dvd {p x : Nat} (hp : ObeliskV6.Forms.PrimeSquare.IsPrime p)
  (hnd : ¬p ∣ x) : p.Coprime x
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.prime_coprime_of_not_dvd

/--
info: 'ObeliskV6.Forms.PrimeSquare.prime_sq_isotropic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.prime_sq_isotropic_iff

/--
info: ObeliskV6.Forms.PrimeSquare.prime_sq_isotropic_iff (p k x : Nat) (hp : ObeliskV6.Forms.PrimeSquare.IsPrime p)
  (hk : k.Coprime p) : p * p ∣ k * (x * x) ↔ p ∣ x
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.prime_sq_isotropic_iff

/--
info: 'ObeliskV6.Forms.PrimeSquare.filter_range_p2_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.filter_range_p2_iso

/--
info: ObeliskV6.Forms.PrimeSquare.filter_range_p2_iso (p k : Nat) (hp : ObeliskV6.Forms.PrimeSquare.IsPrime p)
  (hk : k.Coprime p) :
  List.filter (fun (x : Nat) => k * x * x % (p * p) == 0) (List.range (p * p)) =
    List.map (fun (i : Nat) => p * i) (List.range p)
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.filter_range_p2_iso

/--
info: 'ObeliskV6.Forms.PrimeSquare.subs_full_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.subs_full_length

/--
info: ObeliskV6.Forms.PrimeSquare.subs_full_length {α : Type} (l : List α) :
  List.filter (fun (s : List α) => s.length == l.length) (ObeliskV6.Forms.subs l) = [l]
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.subs_full_length

/--
info: 'ObeliskV6.Forms.PrimeSquare.p2_unique_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PrimeSquare.p2_unique_all

/--
info: ObeliskV6.Forms.PrimeSquare.p2_unique_all (p k : Nat) (hp : ObeliskV6.Forms.PrimeSquare.IsPrime p) (hk : k.Coprime p) :
  ObeliskV6.Forms.PrimeSquare.lagrP2 p k = [List.map (fun (i : Nat) => p * i) (List.range p)]
-/
#guard_msgs in
#check ObeliskV6.Forms.PrimeSquare.p2_unique_all

/-! ## ObeliskV6.Forms.SpinOrbit475 — `ObeliskV6/Forms/SpinOrbit475.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.SpinOrbit475.Word8 : Type :=
List Nat
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.Word8

/--
info: def ObeliskV6.Forms.SpinOrbit475.addW : ObeliskV6.Forms.SpinOrbit475.Word8 →
  ObeliskV6.Forms.SpinOrbit475.Word8 → ObeliskV6.Forms.SpinOrbit475.Word8 :=
fun (u v : ObeliskV6.Forms.SpinOrbit475.Word8) => List.zipWith (fun (x y : Nat) => (x + y) % 4) u v
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addW

/--
info: def ObeliskV6.Forms.SpinOrbit475.smulW : Nat →
  ObeliskV6.Forms.SpinOrbit475.Word8 → ObeliskV6.Forms.SpinOrbit475.Word8 :=
fun (k : Nat) (u : ObeliskV6.Forms.SpinOrbit475.Word8) => List.map (fun (x : Nat) => k * x % 4) u
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.smulW

/--
info: def ObeliskV6.Forms.SpinOrbit475.q4 : ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (w : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  (List.getD w 0 0 * List.getD w 4 0 + List.getD w 1 0 * List.getD w 5 0 + List.getD w 2 0 * List.getD w 6 0 +
      List.getD w 3 0 * List.getD w 7 0) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.q4

/--
info: def ObeliskV6.Forms.SpinOrbit475.beta4 : ObeliskV6.Forms.SpinOrbit475.Word8 →
  ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (u v : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  (List.getD u 0 0 * List.getD v 4 0 + List.getD u 4 0 * List.getD v 0 0 + List.getD u 1 0 * List.getD v 5 0 +
              List.getD u 5 0 * List.getD v 1 0 +
            List.getD u 2 0 * List.getD v 6 0 +
          List.getD u 6 0 * List.getD v 2 0 +
        List.getD u 3 0 * List.getD v 7 0 +
      List.getD u 7 0 * List.getD v 3 0) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.beta4

/--
info: def ObeliskV6.Forms.SpinOrbit475.nu475 : ObeliskV6.Forms.SpinOrbit475.Word8 :=
[0, 0, 0, 0, 0, 2, 2, 0]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.nu475

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475Gens : List ObeliskV6.Forms.SpinOrbit475.Word8 :=
[[1, 1, 0, 0, 1, 1, 0, 0], [3, 3, 2, 2, 1, 1, 0, 0], [3, 1, 0, 0, 3, 1, 0, 0], [3, 0, 3, 0, 1, 0, 1, 0],
  [3, 0, 2, 1, 1, 0, 0, 1]]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475Gens

/--
info: def ObeliskV6.Forms.SpinOrbit475.getDigit : Nat → Nat → Nat :=
fun (w i : Nat) => w >>> (2 * i) &&& 3
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.getDigit

/--
info: def ObeliskV6.Forms.SpinOrbit475.addPacked : Nat → Nat → Nat :=
fun (u v : Nat) =>
  List.foldl
    (fun (acc i : Nat) =>
      acc ||| ((ObeliskV6.Forms.SpinOrbit475.getDigit u i + ObeliskV6.Forms.SpinOrbit475.getDigit v i) % 4) <<< (2 * i))
    0 (List.range 8)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addPacked

/--
info: def ObeliskV6.Forms.SpinOrbit475.packWord : ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (l : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  List.foldl (fun (acc i : Nat) => acc ||| (List.getD l i 0 % 4) <<< (2 * i)) 0 (List.range 8)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.packWord

/--
info: def ObeliskV6.Forms.SpinOrbit475.q4P : Nat → Nat :=
fun (w : Nat) =>
  (ObeliskV6.Forms.SpinOrbit475.getDigit w 0 * ObeliskV6.Forms.SpinOrbit475.getDigit w 4 +
          ObeliskV6.Forms.SpinOrbit475.getDigit w 1 * ObeliskV6.Forms.SpinOrbit475.getDigit w 5 +
        ObeliskV6.Forms.SpinOrbit475.getDigit w 2 * ObeliskV6.Forms.SpinOrbit475.getDigit w 6 +
      ObeliskV6.Forms.SpinOrbit475.getDigit w 3 * ObeliskV6.Forms.SpinOrbit475.getDigit w 7) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.q4P

/--
info: def ObeliskV6.Forms.SpinOrbit475.beta4P : Nat → Nat → Nat :=
fun (u v : Nat) =>
  (ObeliskV6.Forms.SpinOrbit475.getDigit u 0 * ObeliskV6.Forms.SpinOrbit475.getDigit v 4 +
                  ObeliskV6.Forms.SpinOrbit475.getDigit u 4 * ObeliskV6.Forms.SpinOrbit475.getDigit v 0 +
                ObeliskV6.Forms.SpinOrbit475.getDigit u 1 * ObeliskV6.Forms.SpinOrbit475.getDigit v 5 +
              ObeliskV6.Forms.SpinOrbit475.getDigit u 5 * ObeliskV6.Forms.SpinOrbit475.getDigit v 1 +
            ObeliskV6.Forms.SpinOrbit475.getDigit u 2 * ObeliskV6.Forms.SpinOrbit475.getDigit v 6 +
          ObeliskV6.Forms.SpinOrbit475.getDigit u 6 * ObeliskV6.Forms.SpinOrbit475.getDigit v 2 +
        ObeliskV6.Forms.SpinOrbit475.getDigit u 3 * ObeliskV6.Forms.SpinOrbit475.getDigit v 7 +
      ObeliskV6.Forms.SpinOrbit475.getDigit u 7 * ObeliskV6.Forms.SpinOrbit475.getDigit v 3) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.beta4P

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475GensP : List Nat :=
List.map ObeliskV6.Forms.SpinOrbit475.packWord ObeliskV6.Forms.SpinOrbit475.orbit475Gens
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475GensP

/--
info: def ObeliskV6.Forms.SpinOrbit475.expandGenP : List Nat → Nat → List Nat :=
fun (words : List Nat) (g : Nat) =>
  have g2 := ObeliskV6.Forms.SpinOrbit475.addPacked g g;
  have g3 := ObeliskV6.Forms.SpinOrbit475.addPacked g2 g;
  List.foldl
    (fun (acc : List Nat) (w : Nat) =>
      have l1 := if acc.contains w = true then acc else w :: acc;
      have w1 := ObeliskV6.Forms.SpinOrbit475.addPacked w g;
      have l2 := if l1.contains w1 = true then l1 else w1 :: l1;
      have w2 := ObeliskV6.Forms.SpinOrbit475.addPacked w g2;
      have l3 := if l2.contains w2 = true then l2 else w2 :: l2;
      have w3 := ObeliskV6.Forms.SpinOrbit475.addPacked w g3;
      if l3.contains w3 = true then l3 else w3 :: l3)
    [] words
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.expandGenP

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475P : List Nat :=
List.foldl ObeliskV6.Forms.SpinOrbit475.expandGenP [0] ObeliskV6.Forms.SpinOrbit475.orbit475GensP
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475P

/--
info: def ObeliskV6.Forms.SpinOrbit475.nu475P : Nat :=
ObeliskV6.Forms.SpinOrbit475.packWord ObeliskV6.Forms.SpinOrbit475.nu475
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.nu475P

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_size' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_size

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_size :
  ObeliskV6.Forms.SpinOrbit475.orbit475P.length = 256 ∧ ObeliskV6.Forms.SpinOrbit475.orbit475P.Nodup
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_size

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_closed

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_closed :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have gs := ObeliskV6.Forms.SpinOrbit475.orbit475GensP;
  cs.contains 0 = true ∧
    (cs.all fun (u : Nat) => gs.all fun (g : Nat) => cs.contains (ObeliskV6.Forms.SpinOrbit475.addPacked u g)) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_closed

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have gs := ObeliskV6.Forms.SpinOrbit475.orbit475GensP;
  (cs.all fun (u : Nat) => gs.all fun (g : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P u g == 0) = true ∧
    (gs.all fun (u : Nat) => gs.all fun (v : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P u v == 0) = true ∧
      (cs.all fun (u : Nat) => ObeliskV6.Forms.SpinOrbit475.q4P u == 0 || ObeliskV6.Forms.SpinOrbit475.q4P u == 2) =
          true ∧
        (cs.any fun (u : Nat) => ObeliskV6.Forms.SpinOrbit475.q4P u == 2) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 1, 0, 0, 1, 1, 0, 0]) = true ∧
    cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [0, 0, 1, 1, 0, 0, 1, 1]) = true ∧
      cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 0, 1, 0, 3, 0, 3, 0]) = true ∧
        cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [0, 1, 0, 1, 0, 3, 0, 3]) = true ∧
          cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 0, 1, 0, 1, 0, 1, 0]) = false
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have nu := ObeliskV6.Forms.SpinOrbit475.nu475P;
  (cs.all fun (c : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P nu c == ObeliskV6.Forms.SpinOrbit475.q4P c) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockKind : Nat → Nat → Nat :=
fun (a b : Nat) =>
  match a % 4, b % 4 with
  | 0, 0 => 0
  | 2, 2 => 1
  | 0, 2 => 2
  | 2, 0 => 2
  | 1, 1 => 3
  | 3, 3 => 3
  | 1, 3 => 4
  | 3, 1 => 4
  | 0, 1 => 5
  | 0, 3 => 5
  | 1, 0 => 5
  | 3, 0 => 5
  | x, x_1 => 6
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockKind

/--
info: def ObeliskV6.Forms.SpinOrbit475.sortInsert : Nat → List Nat → List Nat :=
fun (x : Nat) (x_1 : List Nat) => List.brecOn x_1 (ObeliskV6.Forms.SpinOrbit475.sortInsert._f x)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.sortInsert

/--
info: def ObeliskV6.Forms.SpinOrbit475.sortList : List Nat → List Nat :=
fun (x : List Nat) => List.brecOn x ObeliskV6.Forms.SpinOrbit475.sortList._f
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.sortList

/--
info: def ObeliskV6.Forms.SpinOrbit475.wordMonomialP : Nat → List Nat :=
fun (c : Nat) =>
  have s := ObeliskV6.Forms.SpinOrbit475.addPacked c ObeliskV6.Forms.SpinOrbit475.nu475P;
  ObeliskV6.Forms.SpinOrbit475.sortList
    [ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 0)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 4),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 1)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 5),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 2)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 6),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 3)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 7)]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.wordMonomialP

/--
info: def ObeliskV6.Forms.SpinOrbit475.wordSignP : Nat → Int :=
fun (c : Nat) => if (ObeliskV6.Forms.SpinOrbit475.q4P c == 0) = true then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.wordSignP

/--
info: def ObeliskV6.Forms.SpinOrbit475.addTerm : List Nat → Int → List (List Nat × Int) → List (List Nat × Int) :=
fun (m : List Nat) (sgn : Int) (x : List (List Nat × Int)) =>
  List.brecOn x (ObeliskV6.Forms.SpinOrbit475.addTerm._f m sgn)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addTerm

/--
info: def ObeliskV6.Forms.SpinOrbit475.monomialCensus : List (List Nat × Int) :=
List.filter (fun (kv : List Nat × Int) => kv.snd != 0)
  (List.foldl
    (fun (acc : List (List Nat × Int)) (c : Nat) =>
      ObeliskV6.Forms.SpinOrbit475.addTerm (ObeliskV6.Forms.SpinOrbit475.wordMonomialP c)
        (ObeliskV6.Forms.SpinOrbit475.wordSignP c) acc)
    [] ObeliskV6.Forms.SpinOrbit475.orbit475P)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.monomialCensus

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census :
  ObeliskV6.Forms.SpinOrbit475.monomialCensus.length = 6 ∧
    ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 0, 2, 2], 8) = true ∧
      ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 1, 2, 2], 16) = true ∧
        ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 2, 3, 4], -32) = true ∧
          ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([1, 1, 2, 2], 8) = true ∧
            ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([1, 2, 3, 4], -32) = true ∧
              ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([3, 3, 4, 4], 32) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT00 : Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (A B C Ab Bb Cb : Rat) => (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 + C ^ 3 * Cb ^ 3) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT00

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT22 : Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (A B C Ab Bb Cb : Rat) => (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 - C ^ 3 * Cb ^ 3) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT22

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT02 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => B * Bb * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT02

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT11 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => Ab * B * (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT11

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT13 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => A * Bb * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT13

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly : Rat → Rat → Rat → Rat → Rat → Rat :=
fun (t00 t22 t02 t11 t13 : Rat) =>
  8 * t00 ^ 2 * t02 ^ 2 + 16 * t00 * t22 * t02 ^ 2 + 8 * t22 ^ 2 * t02 ^ 2 - 32 * t00 * t02 * t11 * t13 -
      32 * t22 * t02 * t11 * t13 +
    32 * t11 ^ 2 * t13 ^ 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square (t00 t22 t02 t11 t13 : Rat) :
  ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly t00 t22 t02 t11 t13 = 8 * ((t00 + t22) * t02 - 2 * t11 * t13) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights (A B C Ab Bb Cb eta6 etab6 : Rat)
  (hjac : 2 * eta6 = A * B * (A ^ 4 - B ^ 4)) (hjacb : 2 * etab6 = Ab * Bb * (Ab ^ 4 - Bb ^ 4)) :
  ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly (ObeliskV6.Forms.SpinOrbit475.blockT00 A B C Ab Bb Cb)
      (ObeliskV6.Forms.SpinOrbit475.blockT22 A B C Ab Bb Cb) (ObeliskV6.Forms.SpinOrbit475.blockT02 A B Ab Bb)
      (ObeliskV6.Forms.SpinOrbit475.blockT11 A B Ab Bb) (ObeliskV6.Forms.SpinOrbit475.blockT13 A B Ab Bb) =
    288 * eta6 ^ 2 * etab6 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights

/-! ## ObeliskV6.Forms.Mu4 — `ObeliskV6/Forms/Mu4.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.Mu4.V : Type :=
Nat × Nat
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.V
