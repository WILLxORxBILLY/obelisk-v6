import ObeliskV6.Forms.PrimeSquare

/-! # Guard entries for `ObeliskV6.Forms.PrimeSquare`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
