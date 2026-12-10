import ObeliskV6.Forms.Hyperbolic

/-! # Guard entries for `ObeliskV6.Forms.Hyperbolic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
