import ObeliskV6.Forms.Bilinear

/-! # Guard entries for `ObeliskV6.Forms.Bilinear`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
