import ObeliskV6.Bridges.DefectShadowAll

/-! # Guard entries for `ObeliskV6.Bridges.DefectShadowAll`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DefectShadowAll — `core/ObeliskV6/Bridges/DefectShadowAll.lean` -/

/--
info: def ObeliskV6.Bridges.DefectShadowAll.isum : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskV6.Bridges.DefectShadowAll.isum._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadowAll.isum

/--
info: def ObeliskV6.Bridges.DefectShadowAll.nsum : Nat → (Nat → Nat) → Nat :=
fun (x : Nat) (x_1 : Nat → Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Nat) → Nat) x ObeliskV6.Bridges.DefectShadowAll.nsum._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadowAll.nsum

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.foldl_isum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.foldl_isum

/--
info: ObeliskV6.Bridges.DefectShadowAll.foldl_isum (n : Nat) (f : Nat → Int) (c : Int) :
  List.foldl (fun (acc : Int) (j : Nat) => acc + f j) c (List.range n) = c + ObeliskV6.Bridges.DefectShadowAll.isum n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.foldl_isum

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.foldl_nsum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.foldl_nsum

/--
info: ObeliskV6.Bridges.DefectShadowAll.foldl_nsum (n : Nat) (f : Nat → Nat) (c : Nat) :
  List.foldl (fun (acc j : Nat) => acc + f j) c (List.range n) = c + ObeliskV6.Bridges.DefectShadowAll.nsum n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.foldl_nsum

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.isum_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.isum_congr

/--
info: ObeliskV6.Bridges.DefectShadowAll.isum_congr (n : Nat) (f g : Nat → Int) (h : ∀ (j : Nat), j < n → f j = g j) :
  ObeliskV6.Bridges.DefectShadowAll.isum n f = ObeliskV6.Bridges.DefectShadowAll.isum n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.isum_congr

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.nsum_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.nsum_congr

/--
info: ObeliskV6.Bridges.DefectShadowAll.nsum_congr (n : Nat) (f g : Nat → Nat) (h : ∀ (j : Nat), j < n → f j = g j) :
  ObeliskV6.Bridges.DefectShadowAll.nsum n f = ObeliskV6.Bridges.DefectShadowAll.nsum n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.nsum_congr

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.isum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.isum_add

/--
info: ObeliskV6.Bridges.DefectShadowAll.isum_add (a : Nat) (f : Nat → Int) :
  ObeliskV6.Bridges.DefectShadowAll.isum (a + a) f =
    ObeliskV6.Bridges.DefectShadowAll.isum a f + ObeliskV6.Bridges.DefectShadowAll.isum a fun (x : Nat) => f (x + a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.isum_add

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.isum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.isum_mul

/--
info: ObeliskV6.Bridges.DefectShadowAll.isum_mul (n : Nat) (c : Int) (f : Nat → Int) :
  (ObeliskV6.Bridges.DefectShadowAll.isum n fun (x : Nat) => c * f x) = c * ObeliskV6.Bridges.DefectShadowAll.isum n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.isum_mul

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.nsum_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.nsum_add

/--
info: ObeliskV6.Bridges.DefectShadowAll.nsum_add (n : Nat) (f g : Nat → Nat) :
  (ObeliskV6.Bridges.DefectShadowAll.nsum n fun (j : Nat) => f j + g j) =
    ObeliskV6.Bridges.DefectShadowAll.nsum n f + ObeliskV6.Bridges.DefectShadowAll.nsum n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.nsum_add

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.nsum_shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.nsum_shift

/--
info: ObeliskV6.Bridges.DefectShadowAll.nsum_shift (n : Nat) (g : Nat → Nat) :
  ObeliskV6.Bridges.DefectShadowAll.nsum (n + 1) g =
    g 0 + ObeliskV6.Bridges.DefectShadowAll.nsum n fun (j : Nat) => g (j + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.nsum_shift

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.rotate_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.rotate_sum

/--
info: ObeliskV6.Bridges.DefectShadowAll.rotate_sum (N : Nat) (hN : 1 ≤ N) (g : Nat → Nat) :
  (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) => g ((j + 1) % N)) =
    ObeliskV6.Bridges.DefectShadowAll.nsum N g
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.rotate_sum

/--
info: def ObeliskV6.Bridges.DefectShadowAll.sgn : Nat → Int :=
fun (e : Nat) => if e % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadowAll.sgn

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.sgn_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.sgn_add

/--
info: ObeliskV6.Bridges.DefectShadowAll.sgn_add (a b : Nat) :
  ObeliskV6.Bridges.DefectShadowAll.sgn (a + b) =
    ObeliskV6.Bridges.DefectShadowAll.sgn a * ObeliskV6.Bridges.DefectShadowAll.sgn b
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.sgn_add

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.sgn_mod' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.sgn_mod

/--
info: ObeliskV6.Bridges.DefectShadowAll.sgn_mod (a : Nat) :
  ObeliskV6.Bridges.DefectShadowAll.sgn (a % 2) = ObeliskV6.Bridges.DefectShadowAll.sgn a
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.sgn_mod

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.sgn_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.sgn_sq

/--
info: ObeliskV6.Bridges.DefectShadowAll.sgn_sq (a : Nat) :
  ObeliskV6.Bridges.DefectShadowAll.sgn a * ObeliskV6.Bridges.DefectShadowAll.sgn a = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.sgn_sq

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.bit_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.bit_le

/--
info: ObeliskV6.Bridges.DefectShadowAll.bit_le (s j : Nat) : ObeliskV6.Fusion.KramersWannier.bit s j ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.bit_le

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.bit_add_pow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.bit_add_pow

/--
info: ObeliskV6.Bridges.DefectShadowAll.bit_add_pow (N x j : Nat) (hx : x < 2 ^ N) :
  ObeliskV6.Fusion.KramersWannier.bit (x + 2 ^ N) j = if j = N then 1 else ObeliskV6.Fusion.KramersWannier.bit x j
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.bit_add_pow

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.char_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.char_sum

/--
info: ObeliskV6.Bridges.DefectShadowAll.char_sum (N : Nat) (w : Nat → Nat) :
  (ObeliskV6.Bridges.DefectShadowAll.isum (2 ^ N) fun (x : Nat) =>
      ObeliskV6.Bridges.DefectShadowAll.sgn
        (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) => ObeliskV6.Fusion.KramersWannier.bit x j * w j)) =
    if ∀ (j : Nat), j < N → w j % 2 = 0 then 2 ^ N else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.char_sum

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.D_sgn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.D_sgn

/--
info: ObeliskV6.Bridges.DefectShadowAll.D_sgn (N s' s : Nat) :
  ObeliskV6.Fusion.KramersWannier.D N s' s =
    ObeliskV6.Bridges.DefectShadowAll.sgn
      (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) =>
        ObeliskV6.Fusion.KramersWannier.bit s' j *
          ((ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2))
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.D_sgn

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.D_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.D_sq

/--
info: ObeliskV6.Bridges.DefectShadowAll.D_sq (N s' s : Nat) :
  ObeliskV6.Fusion.KramersWannier.D N s' s * ObeliskV6.Fusion.KramersWannier.D N s' s = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.D_sq

/--
info: def ObeliskV6.Bridges.DefectShadowAll.wt : Nat → Nat → Nat → Nat → Nat :=
fun (N s'' s j : Nat) =>
  ObeliskV6.Fusion.KramersWannier.bit s'' j + ObeliskV6.Fusion.KramersWannier.bit s'' ((j + N - 1) % N) +
      ObeliskV6.Fusion.KramersWannier.bit s j +
    ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadowAll.wt

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.nsum_mod2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.nsum_mod2

/--
info: ObeliskV6.Bridges.DefectShadowAll.nsum_mod2 (n : Nat) (f g : Nat → Nat) (h : ∀ (j : Nat), j < n → f j % 2 = g j % 2) :
  ObeliskV6.Bridges.DefectShadowAll.nsum n f % 2 = ObeliskV6.Bridges.DefectShadowAll.nsum n g % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.nsum_mod2

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.DD_term' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.DD_term

/--
info: ObeliskV6.Bridges.DefectShadowAll.DD_term (N : Nat) (hN : 1 ≤ N) (s'' s' s : Nat) :
  ObeliskV6.Fusion.KramersWannier.D N s'' s' * ObeliskV6.Fusion.KramersWannier.D N s' s =
    ObeliskV6.Bridges.DefectShadowAll.sgn
      (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) =>
        ObeliskV6.Fusion.KramersWannier.bit s' j * ObeliskV6.Bridges.DefectShadowAll.wt N s'' s j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.DD_term

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.DD_char' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.DD_char

/--
info: ObeliskV6.Bridges.DefectShadowAll.DD_char (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) :
  ObeliskV6.Bridges.DefectShadow.DD N s'' s =
    if ∀ (j : Nat), j < N → ObeliskV6.Bridges.DefectShadowAll.wt N s'' s j % 2 = 0 then 2 ^ N else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.DD_char

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.bit_cases' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.bit_cases

/--
info: ObeliskV6.Bridges.DefectShadowAll.bit_cases (s j : Nat) :
  ObeliskV6.Fusion.KramersWannier.bit s j = 0 ∨ ObeliskV6.Fusion.KramersWannier.bit s j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.bit_cases

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.bit_nsum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.bit_nsum

/--
info: ObeliskV6.Bridges.DefectShadowAll.bit_nsum (N : Nat) (b : Nat → Nat) (hb : ∀ (j : Nat), b j ≤ 1) (k : Nat) :
  (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) => b j * 2 ^ j) < 2 ^ N ∧
    ObeliskV6.Fusion.KramersWannier.bit (ObeliskV6.Bridges.DefectShadowAll.nsum N fun (j : Nat) => b j * 2 ^ j) k =
      if k < N then b k else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.bit_nsum

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shift_bits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shift_bits

/--
info: ObeliskV6.Bridges.DefectShadowAll.shift_bits (N s k : Nat) :
  ObeliskV6.Fusion.KramersWannier.shiftState N s < 2 ^ N ∧
    ObeliskV6.Fusion.KramersWannier.bit (ObeliskV6.Fusion.KramersWannier.shiftState N s) k =
      if k < N then ObeliskV6.Fusion.KramersWannier.bit s ((k + 1) % N) else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shift_bits

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.comp_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.comp_bits

/--
info: ObeliskV6.Bridges.DefectShadowAll.comp_bits (N x : Nat) (hx : x < 2 ^ N) (k : Nat) :
  2 ^ N - 1 ^^^ x < 2 ^ N ∧
    ObeliskV6.Fusion.KramersWannier.bit (2 ^ N - 1 ^^^ x) k =
      if k < N then 1 - ObeliskV6.Fusion.KramersWannier.bit x k else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.comp_bits

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.eq_of_bits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.eq_of_bits

/--
info: ObeliskV6.Bridges.DefectShadowAll.eq_of_bits (N x y : Nat) (hx : x < 2 ^ N) (hy : y < 2 ^ N)
  (h : ∀ (j : Nat), j < N → ObeliskV6.Fusion.KramersWannier.bit x j = ObeliskV6.Fusion.KramersWannier.bit y j) : x = y
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.eq_of_bits

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.wt_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.wt_even_iff

/--
info: ObeliskV6.Bridges.DefectShadowAll.wt_even_iff (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
  (∀ (j : Nat), j < N → ObeliskV6.Bridges.DefectShadowAll.wt N s'' s j % 2 = 0) ↔
    s'' = ObeliskV6.Fusion.KramersWannier.shiftState N s ∨
      s'' = 2 ^ N - 1 ^^^ ObeliskV6.Fusion.KramersWannier.shiftState N s
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.wt_even_iff

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.DD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.DD_eq

/--
info: ObeliskV6.Bridges.DefectShadowAll.DD_eq (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
  ObeliskV6.Bridges.DefectShadow.DD N s'' s =
    if
        s'' = ObeliskV6.Fusion.KramersWannier.shiftState N s ∨
          s'' = 2 ^ N - 1 ^^^ ObeliskV6.Fusion.KramersWannier.shiftState N s then
      2 ^ N
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.DD_eq

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shadow_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shadow_uniform

/--
info: ObeliskV6.Bridges.DefectShadowAll.shadow_uniform (N i j : Nat) : ObeliskV6.Bridges.DefectShadow.shadow N i j = (2 ^ N)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shadow_uniform

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shadow_stochastic_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shadow_stochastic_all

/--
info: ObeliskV6.Bridges.DefectShadowAll.shadow_stochastic_all (N : Nat) :
  Obelisk.Readings.Dynamics.Stochastic (2 ^ N) (ObeliskV6.Bridges.DefectShadow.shadow N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shadow_stochastic_all

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shadowTwice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shadowTwice_eq

/--
info: ObeliskV6.Bridges.DefectShadowAll.shadowTwice_eq (N : Nat) (hN : 1 ≤ N) (i j : Nat) (hi : i < 2 ^ N) :
  ObeliskV6.Bridges.DefectShadow.shadowTwice N i j =
    if
        i = ObeliskV6.Fusion.KramersWannier.shiftState N j ∨
          i = 2 ^ N - 1 ^^^ ObeliskV6.Fusion.KramersWannier.shiftState N j then
      1 / 2
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shadowTwice_eq

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shadowTwice_stochastic_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shadowTwice_stochastic_all

/--
info: ObeliskV6.Bridges.DefectShadowAll.shadowTwice_stochastic_all (N : Nat) (hN : 1 ≤ N) :
  Obelisk.Readings.Dynamics.Stochastic (2 ^ N) (ObeliskV6.Bridges.DefectShadow.shadowTwice N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shadowTwice_stochastic_all

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.shadowTwice_columns_differ_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.shadowTwice_columns_differ_all

/--
info: ObeliskV6.Bridges.DefectShadowAll.shadowTwice_columns_differ_all (N : Nat) (hN : 2 ≤ N) :
  ObeliskV6.Bridges.DefectShadow.shadowTwice N 0 0 ≠ ObeliskV6.Bridges.DefectShadow.shadowTwice N 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.shadowTwice_columns_differ_all

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.no_join_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.no_join_all

/--
info: ObeliskV6.Bridges.DefectShadowAll.no_join_all (N : Nat) (hN : 2 ≤ N) :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins (2 ^ N) K (ObeliskV6.Bridges.DefectShadow.shadow N)
        (ObeliskV6.Bridges.DefectShadow.shadowTwice N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.no_join_all

/--
info: 'ObeliskV6.Bridges.DefectShadowAll.defect_shadow_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadowAll.defect_shadow_indivisible

/--
info: ObeliskV6.Bridges.DefectShadowAll.defect_shadow_indivisible (N : Nat) (hN : 2 ≤ N) :
  Obelisk.Readings.Dynamics.Indivisible (2 ^ N) (ObeliskV6.Bridges.DefectShadow.shadowProcess N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadowAll.defect_shadow_indivisible
