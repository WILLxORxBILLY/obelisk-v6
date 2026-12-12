import ObeliskV6.Bridges.RelationalCoordinateN

/-! # Guard entries for `ObeliskV6.Bridges.RelationalCoordinateN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.RelationalCoordinateN — `core/ObeliskV6/Bridges/RelationalCoordinateN.lean` -/

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.words : Nat → List (List Nat) :=
fun (x : Nat) => Nat.brecOn x ObeliskV6.Bridges.RelationalCoordinateN.words._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.words

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.yc : List Nat → Nat :=
fun (w : List Nat) => (List.filter (fun (a : Nat) => a == 3) w).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.yc

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.cnt : (List Nat → Bool) → List (List Nat) → Nat :=
fun (p : List Nat → Bool) (L : List (List Nat)) => (List.filter p L).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.cnt

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.cnt_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.cnt_append

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.cnt_append (p : List Nat → Bool) (L M : List (List Nat)) :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt p (L ++ M) =
    ObeliskV6.Bridges.RelationalCoordinateN.cnt p L + ObeliskV6.Bridges.RelationalCoordinateN.cnt p M
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.cnt_append

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.cnt_map_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.cnt_map_cons

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.cnt_map_cons (p : List Nat → Bool) (a : Nat) (L : List (List Nat)) :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt p (List.map (fun (w : List Nat) => a :: w) L) =
    ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => p (a :: w)) L
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.cnt_map_cons

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.words_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.words_succ

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.words_succ (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.words (n + 1) =
    List.map (fun (w : List Nat) => 0 :: w) (ObeliskV6.Bridges.RelationalCoordinateN.words n) ++
          List.map (fun (w : List Nat) => 1 :: w) (ObeliskV6.Bridges.RelationalCoordinateN.words n) ++
        List.map (fun (w : List Nat) => 2 :: w) (ObeliskV6.Bridges.RelationalCoordinateN.words n) ++
      List.map (fun (w : List Nat) => 3 :: w) (ObeliskV6.Bridges.RelationalCoordinateN.words n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.words_succ

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.cnt_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.cnt_succ

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.cnt_succ (p : List Nat → Bool) (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt p (ObeliskV6.Bridges.RelationalCoordinateN.words (n + 1)) =
    ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => p (0 :: w))
            (ObeliskV6.Bridges.RelationalCoordinateN.words n) +
          ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => p (1 :: w))
            (ObeliskV6.Bridges.RelationalCoordinateN.words n) +
        ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => p (2 :: w))
          (ObeliskV6.Bridges.RelationalCoordinateN.words n) +
      ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => p (3 :: w))
        (ObeliskV6.Bridges.RelationalCoordinateN.words n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.cnt_succ

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.words_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.words_length

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.words_length (n : Nat) :
  (ObeliskV6.Bridges.RelationalCoordinateN.words n).length = 4 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.words_length

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.yc_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.yc_cons

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.yc_cons (a : Nat) (w : List Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.yc (a :: w) =
    ObeliskV6.Bridges.RelationalCoordinateN.yc w + if a = 3 then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.yc_cons

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.local_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.local_count

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.local_count (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => ObeliskV6.Bridges.RelationalCoordinateN.yc w == 0)
      (ObeliskV6.Bridges.RelationalCoordinateN.words n) =
    3 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.local_count

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.ev : Nat → Nat :=
fun (n : Nat) =>
  ObeliskV6.Bridges.RelationalCoordinateN.cnt
    (fun (w : List Nat) => ObeliskV6.Bridges.RelationalCoordinateN.yc w % 2 == 0)
    (ObeliskV6.Bridges.RelationalCoordinateN.words n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.ev

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.od : Nat → Nat :=
fun (n : Nat) =>
  ObeliskV6.Bridges.RelationalCoordinateN.cnt
    (fun (w : List Nat) => ObeliskV6.Bridges.RelationalCoordinateN.yc w % 2 == 1)
    (ObeliskV6.Bridges.RelationalCoordinateN.words n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.od

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.cnt_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.cnt_split

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.cnt_split (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.ev n + ObeliskV6.Bridges.RelationalCoordinateN.od n = 4 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.cnt_split

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.ev_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.ev_succ

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.ev_succ (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.ev (n + 1) =
    3 * ObeliskV6.Bridges.RelationalCoordinateN.ev n + ObeliskV6.Bridges.RelationalCoordinateN.od n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.ev_succ

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.od_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.od_succ

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.od_succ (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.od (n + 1) =
    3 * ObeliskV6.Bridges.RelationalCoordinateN.od n + ObeliskV6.Bridges.RelationalCoordinateN.ev n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.od_succ

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.even_odd_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.even_odd_sum

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.even_odd_sum (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.ev n + ObeliskV6.Bridges.RelationalCoordinateN.od n = 4 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.even_odd_sum

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.even_odd_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.even_odd_diff

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.even_odd_diff (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.ev n = ObeliskV6.Bridges.RelationalCoordinateN.od n + 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.even_odd_diff

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.even_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.even_count

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.even_count (n : Nat) :
  2 * ObeliskV6.Bridges.RelationalCoordinateN.ev n = 4 ^ n + 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.even_count

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.even_count_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.even_count_pos

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.even_count_pos (n : Nat) :
  ObeliskV6.Bridges.RelationalCoordinateN.ev (n + 1) = 2 ^ n * (2 ^ (n + 1) + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.even_count_pos

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.cnt_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.cnt_mono

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.cnt_mono (p q : List Nat → Bool)
  (hpq : ∀ (w : List Nat), p w = true → q w = true) (L : List (List Nat)) :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt p L ≤ ObeliskV6.Bridges.RelationalCoordinateN.cnt q L
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.cnt_mono

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.local_le_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.local_le_even

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.local_le_even (n : Nat) : 3 ^ n ≤ ObeliskV6.Bridges.RelationalCoordinateN.ev n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.local_le_even

/--
info: def ObeliskV6.Bridges.RelationalCoordinateN.rel : Nat → Nat :=
fun (n : Nat) => ObeliskV6.Bridges.RelationalCoordinateN.ev n - 3 ^ n
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinateN.rel

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.relational_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.relational_count

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.relational_count (n : Nat) :
  2 * ObeliskV6.Bridges.RelationalCoordinateN.rel n + 2 * 3 ^ n = 4 ^ n + 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.relational_count

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.two_cells_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.two_cells_agree

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.two_cells_agree :
  ObeliskV6.Bridges.RelationalCoordinateN.cnt (fun (w : List Nat) => ObeliskV6.Bridges.RelationalCoordinateN.yc w == 0)
        (ObeliskV6.Bridges.RelationalCoordinateN.words 2) =
      (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s = 0))
          ObeliskV6.Bridges.RelationalCoordinate.strings2).length ∧
    ObeliskV6.Bridges.RelationalCoordinateN.ev 2 =
        (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s % 2 = 0))
            ObeliskV6.Bridges.RelationalCoordinate.strings2).length ∧
      ObeliskV6.Bridges.RelationalCoordinateN.rel 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.two_cells_agree

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.one_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.one_cell

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.one_cell : ObeliskV6.Bridges.RelationalCoordinateN.rel 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.one_cell

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.three_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.three_cells

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.three_cells : ObeliskV6.Bridges.RelationalCoordinateN.rel 3 = 9
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.three_cells

/--
info: 'ObeliskV6.Bridges.RelationalCoordinateN.relational_grows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinateN.relational_grows

/--
info: ObeliskV6.Bridges.RelationalCoordinateN.relational_grows (n : Nat) :
  n + 1 ≤ ObeliskV6.Bridges.RelationalCoordinateN.rel (n + 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinateN.relational_grows
