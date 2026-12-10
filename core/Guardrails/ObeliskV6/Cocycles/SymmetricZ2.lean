import ObeliskV6.Cocycles.SymmetricZ2

/-! # Guard entries for `ObeliskV6.Cocycles.SymmetricZ2`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `ObeliskV6/Cocycles/SymmetricZ2.lean` -/

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.bExp : Nat → Nat :=
fun (t : Nat) => (8 - 2 * t % 8) % 8
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.bExp

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.symmetric : Nat × Nat → Bool :=
fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.symmetric

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_two :
  List.filter ObeliskV6.Cocycles.SymmetricZ2.symmetric ObeliskV6.Cocycles.BraidedZ2.sols = [(0, 0), (0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two :
  List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p) ObeliskV6.Cocycles.BraidedZ2.sols =
    [(1, 2), (1, 6)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign :
  ((List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p)
          ObeliskV6.Cocycles.BraidedZ2.sols).all
      fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.SymmetricZ2.symmetric p == ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion :
  List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.symmetric p && p.snd % 8 == 4)
      ObeliskV6.Cocycles.BraidedZ2.sols =
    [(0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.kappa : Fin 2 → Fin 2 → Fin 2 :=
fun (a b : Fin 2) => a * b
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.kappa

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.cob1 : (Fin 2 → Fin 2) → Fin 2 → Fin 2 → Fin 2 :=
fun (c : Fin 2 → Fin 2) (a b : Fin 2) => c a + c b - c (a + b)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.cob1

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy (x y : Fin 2) :
  ¬∀ (a b : Fin 2),
      ObeliskV6.Cocycles.SymmetricZ2.cob1 (fun (g : Fin 2) => if g = 0 then x else y) a b =
        ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary (c : Fin 2 → Fin 2) :
  ¬∀ (a b : Fin 2), ObeliskV6.Cocycles.SymmetricZ2.cob1 c a b = ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary
