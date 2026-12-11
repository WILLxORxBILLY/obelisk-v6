import ObeliskV6.Bridges.KramersWannierSeamsN

/-! # Guard entries for `ObeliskV6.Bridges.KramersWannierSeamsN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.KramersWannierSeamsN — `core/ObeliskV6/Bridges/KramersWannierSeamsN.lean` -/

/--
info: def ObeliskV6.Bridges.KramersWannierSeamsN.sumN : Nat → (Nat → Nat) → Nat :=
fun (N : Nat) (f : Nat → Nat) => List.foldl (fun (acc j : Nat) => acc + f j) 0 (List.range N)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeamsN.sumN

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.sumN_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.sumN_succ

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.sumN_succ (N : Nat) (f : Nat → Nat) :
  ObeliskV6.Bridges.KramersWannierSeamsN.sumN (N + 1) f = ObeliskV6.Bridges.KramersWannierSeamsN.sumN N f + f N
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.sumN_succ

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.sumN_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.sumN_congr

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.sumN_congr (N : Nat) (g h : Nat → Nat) (hgh : ∀ (i : Nat), i < N → g i = h i) :
  ObeliskV6.Bridges.KramersWannierSeamsN.sumN N g = ObeliskV6.Bridges.KramersWannierSeamsN.sumN N h
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.sumN_congr

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.sumN_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.sumN_swap

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.sumN_swap (N j : Nat) (g h : Nat → Nat) (hj : j < N)
  (hgh : ∀ (i : Nat), i ≠ j → g i = h i) :
  ObeliskV6.Bridges.KramersWannierSeamsN.sumN N g + h j = ObeliskV6.Bridges.KramersWannierSeamsN.sumN N h + g j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.sumN_swap

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.bit_le_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.bit_le_one

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.bit_le_one (s j : Nat) : ObeliskV6.Fusion.KramersWannier.bit s j ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.bit_le_one

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_ne

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_ne (s j i : Nat) (h : i ≠ j) :
  ObeliskV6.Fusion.KramersWannier.bit (s ^^^ 2 ^ j) i = ObeliskV6.Fusion.KramersWannier.bit s i
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_ne

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_eq

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_eq (s j : Nat) :
  ObeliskV6.Fusion.KramersWannier.bit (s ^^^ 2 ^ j) j = 1 - ObeliskV6.Fusion.KramersWannier.bit s j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.bit_flip_eq

/--
info: def ObeliskV6.Bridges.KramersWannierSeamsN.wall : Nat → Nat → Nat → Nat :=
fun (N s j : Nat) => (ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeamsN.wall

/--
info: def ObeliskV6.Bridges.KramersWannierSeamsN.expo : Nat → Nat → Nat → Nat :=
fun (N s' s : Nat) =>
  ObeliskV6.Bridges.KramersWannierSeamsN.sumN N fun (j : Nat) =>
    ObeliskV6.Fusion.KramersWannier.bit s' j * ObeliskV6.Bridges.KramersWannierSeamsN.wall N s j
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeamsN.expo

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.D_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.D_eq

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.D_eq (N s' s : Nat) :
  ObeliskV6.Fusion.KramersWannier.D N s' s =
    if ObeliskV6.Bridges.KramersWannierSeamsN.expo N s' s % 2 = 0 then 1 else -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.D_eq

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.expo_flip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.expo_flip

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.expo_flip (N s' s j : Nat) (hj : j < N) :
  ObeliskV6.Bridges.KramersWannierSeamsN.expo N (s' ^^^ 2 ^ j) s % 2 =
    (ObeliskV6.Bridges.KramersWannierSeamsN.expo N s' s + ObeliskV6.Bridges.KramersWannierSeamsN.wall N s j) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.expo_flip

/--
info: def ObeliskV6.Bridges.KramersWannierSeamsN.wallSign : Nat → Nat → Nat → Int :=
fun (N s j : Nat) => if ObeliskV6.Bridges.KramersWannierSeamsN.wall N s j = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeamsN.wallSign

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.D_flip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.D_flip

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.D_flip (N s' s j : Nat) (hj : j < N) :
  ObeliskV6.Fusion.KramersWannier.D N (s' ^^^ 2 ^ j) s =
    ObeliskV6.Fusion.KramersWannier.D N s' s * ObeliskV6.Bridges.KramersWannierSeamsN.wallSign N s j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.D_flip

/--
info: def ObeliskV6.Bridges.KramersWannierSeamsN.sumZ : Nat → (Nat → Int) → Int :=
fun (M : Nat) (f : Nat → Int) => List.foldl (fun (acc : Int) (j : Nat) => acc + f j) 0 (List.range M)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeamsN.sumZ

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.foldl_int_shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.foldl_int_shift

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.foldl_int_shift (f : Nat → Int) (L : List Nat) (a : Int) :
  List.foldl (fun (acc : Int) (j : Nat) => acc + f j) a L = a + List.foldl (fun (acc : Int) (j : Nat) => acc + f j) 0 L
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.foldl_int_shift

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.sumZ_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.sumZ_single

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.sumZ_single (M t0 : Nat) (f : Nat → Int) (hf : ∀ (t : Nat), t ≠ t0 → f t = 0)
  (ht : t0 < M) : ObeliskV6.Bridges.KramersWannierSeamsN.sumZ M f = f t0
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.sumZ_single

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.mul_eq_sumZ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.mul_eq_sumZ

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.mul_eq_sumZ (M : Nat) (A B : Nat → Nat → Int) (i k : Nat) :
  ObeliskV6.Fusion.KramersWannier.mul M A B i k =
    ObeliskV6.Bridges.KramersWannierSeamsN.sumZ M fun (j : Nat) => A i j * B j k
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.mul_eq_sumZ

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.xor_flip_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.xor_flip_iff

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.xor_flip_iff (s' t j : Nat) : s' = t ^^^ 2 ^ j ↔ t = s' ^^^ 2 ^ j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.xor_flip_iff

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.Xop_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.Xop_mul

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.Xop_mul (N j s' s : Nat) (hj : j < N) (hs' : s' < 2 ^ N) :
  ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
      (ObeliskV6.Fusion.KramersWannier.D N) s' s =
    ObeliskV6.Fusion.KramersWannier.D N s' s * ObeliskV6.Bridges.KramersWannierSeamsN.wallSign N s j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.Xop_mul

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.mul_ZZop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.mul_ZZop

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.mul_ZZop (N j s' s : Nat) (hs : s < 2 ^ N) :
  ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
      (ObeliskV6.Bridges.KramersWannierSeams.ZZop N j) s' s =
    ObeliskV6.Fusion.KramersWannier.D N s' s * ObeliskV6.Bridges.KramersWannierSeamsN.wallSign N s j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.mul_ZZop

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.intertwine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.intertwine

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.intertwine (N j : Nat) (hj : j < N) :
  ObeliskV6.Fusion.KramersWannier.allEq (2 ^ N)
      (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
        (ObeliskV6.Fusion.KramersWannier.D N))
      (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
        (ObeliskV6.Bridges.KramersWannierSeams.ZZop N j)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.intertwine

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.intertwine_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.intertwine_all

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.intertwine_all (N : Nat) :
  ((List.range N).all fun (j : Nat) =>
      ObeliskV6.Fusion.KramersWannier.allEq (2 ^ N)
        (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
          (ObeliskV6.Fusion.KramersWannier.D N))
        (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
          (ObeliskV6.Bridges.KramersWannierSeams.ZZop N j))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.intertwine_all

/--
info: 'ObeliskV6.Bridges.KramersWannierSeamsN.three_four_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeamsN.three_four_recovered

/--
info: ObeliskV6.Bridges.KramersWannierSeamsN.three_four_recovered :
  ((List.range 3).all fun (j : Nat) =>
        ObeliskV6.Fusion.KramersWannier.allEq 8
          (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
            (ObeliskV6.Fusion.KramersWannier.D 3))
          (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
            (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j))) =
      true ∧
    ((List.range 4).all fun (j : Nat) =>
        ObeliskV6.Fusion.KramersWannier.allEq 16
          (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
            (ObeliskV6.Fusion.KramersWannier.D 4))
          (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
            (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j))) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeamsN.three_four_recovered
