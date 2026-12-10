import ObeliskV6.Forms.Orthogonal

/-! # Guard entries for `ObeliskV6.Forms.Orthogonal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
