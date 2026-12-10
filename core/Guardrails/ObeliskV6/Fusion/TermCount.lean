import ObeliskV6.Fusion.TermCount

/-! # Guard entries for `ObeliskV6.Fusion.TermCount`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Fusion: term count of the KOZ fusion rule (Lemma 11) — `ObeliskV6/Fusion/TermCount.lean` -/

/--
info: def ObeliskV6.Fusion.TermCount.homCount : Nat → Nat → Nat :=
fun (m N : Nat) => (List.filter (fun (x : Nat) => m * x % N == 0) (List.range N)).length
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.homCount

/--
info: def ObeliskV6.Fusion.TermCount.terms : Nat → Nat × List Nat → Nat :=
fun (N : Nat) (H : Nat × List Nat) =>
  N ^ H.fst *
    List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1
      (List.map (fun (t : Nat) => ObeliskV6.Fusion.TermCount.homCount t N) H.snd)
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.terms

/--
info: def ObeliskV6.Fusion.TermCount.S3 : Nat × List Nat :=
(0, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S3

/--
info: def ObeliskV6.Fusion.TermCount.L31 : Nat × List Nat :=
(0, [3])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.L31

/--
info: def ObeliskV6.Fusion.TermCount.RP3 : Nat × List Nat :=
(0, [2])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.RP3

/--
info: def ObeliskV6.Fusion.TermCount.S1S2 : Nat × List Nat :=
(1, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S1S2

/--
info: def ObeliskV6.Fusion.TermCount.T3 : Nat × List Nat :=
(3, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.T3

/--
info: def ObeliskV6.Fusion.TermCount.oneTermRule : Nat → Nat × List Nat → Bool :=
fun (N : Nat) (H : Nat × List Nat) => H.fst == 0 && H.snd.all fun (t : Nat) => t.gcd N == 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.oneTermRule

/--
info: 'ObeliskV6.Fusion.TermCount.hom_count_gcd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: ObeliskV6.Fusion.TermCount.hom_count_gcd :
  ((List.range 12).all fun (i : Nat) =>
      (List.range 12).all fun (j : Nat) => ObeliskV6.Fusion.TermCount.homCount (i + 1) (j + 1) == (i + 1).gcd (j + 1)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: 'ObeliskV6.Fusion.TermCount.terms_N2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.terms_N2

/--
info: ObeliskV6.Fusion.TermCount.terms_N2 :
  ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S3 = 1 ∧
    ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.L31 = 1 ∧
      ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.RP3 = 2 ∧
        ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S1S2 = 2 ∧
          ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.T3 = 8
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.terms_N2

/--
info: 'ObeliskV6.Fusion.TermCount.one_term_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.one_term_iff

/--
info: ObeliskV6.Fusion.TermCount.one_term_iff :
  ([2, 3].all fun (N : Nat) =>
      [ObeliskV6.Fusion.TermCount.S3, ObeliskV6.Fusion.TermCount.L31, ObeliskV6.Fusion.TermCount.RP3,
            ObeliskV6.Fusion.TermCount.S1S2, ObeliskV6.Fusion.TermCount.T3, (0, [4]), (0, [5]), (0, [6])].all
        fun (H : Nat × List Nat) =>
        (ObeliskV6.Fusion.TermCount.terms N H == 1) == ObeliskV6.Fusion.TermCount.oneTermRule N H) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.one_term_iff

/-! ## ObeliskV6.Fusion.TermCount — `ObeliskV6/Fusion/TermCount.lean` -/

/--
info: 'ObeliskV6.Fusion.TermCount.count_multiples_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.count_multiples_step

/--
info: ObeliskV6.Fusion.TermCount.count_multiples_step (q d : Nat) (hd : 0 < d) :
  (List.filter (fun (x : Nat) => x % d == 0) (List.range ((q + 1) * d))).length =
    (List.filter (fun (x : Nat) => x % d == 0) (List.range (q * d))).length + 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.count_multiples_step

/--
info: 'ObeliskV6.Fusion.TermCount.count_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.count_multiples

/--
info: ObeliskV6.Fusion.TermCount.count_multiples (q d : Nat) (hd : 0 < d) :
  (List.filter (fun (x : Nat) => x % d == 0) (List.range (q * d))).length = q
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.count_multiples

/--
info: 'ObeliskV6.Fusion.TermCount.homCount_eq_gcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.homCount_eq_gcd

/--
info: ObeliskV6.Fusion.TermCount.homCount_eq_gcd (m N : Nat) (_hm : 0 < m) (hN : 0 < N) :
  ObeliskV6.Fusion.TermCount.homCount m N = m.gcd N
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.homCount_eq_gcd

/--
info: 'ObeliskV6.Fusion.TermCount.foldl_mul_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.foldl_mul_eq

/--
info: ObeliskV6.Fusion.TermCount.foldl_mul_eq (acc : Nat) (l : List Nat) :
  List.foldl (fun (x1 x2 : Nat) => x1 * x2) acc l = acc * List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1 l
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.foldl_mul_eq

/--
info: 'ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff

/--
info: ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff (a b : Nat) : a * b = 1 ↔ a = 1 ∧ b = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff

/--
info: 'ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff

/--
info: ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff (l : List Nat) (hpos : ∀ (x : Nat), x ∈ l → 0 < x) :
  List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1 l = 1 ↔ ∀ (x : Nat), x ∈ l → x = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff

/--
info: 'ObeliskV6.Fusion.TermCount.one_term_iff_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.one_term_iff_all

/--
info: ObeliskV6.Fusion.TermCount.one_term_iff_all (N : Nat) (hN : 2 ≤ N) (H : Nat × List Nat)
  (ht : ∀ (t : Nat), t ∈ H.snd → 0 < t) :
  ObeliskV6.Fusion.TermCount.terms N H = 1 ↔ H.fst = 0 ∧ ∀ (t : Nat), t ∈ H.snd → t.gcd N = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.one_term_iff_all
