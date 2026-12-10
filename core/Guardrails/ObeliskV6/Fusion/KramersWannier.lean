import ObeliskV6.Fusion.KramersWannier

/-! # Guard entries for `ObeliskV6.Fusion.KramersWannier`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `ObeliskV6/Fusion/KramersWannier.lean` -/

/--
info: def ObeliskV6.Fusion.KramersWannier.bit : Nat → Nat → Nat :=
fun (s j : Nat) => if s.testBit j = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.bit

/--
info: def ObeliskV6.Fusion.KramersWannier.D : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) =>
  have e :=
    List.foldl
      (fun (acc j : Nat) =>
        acc +
          ObeliskV6.Fusion.KramersWannier.bit s' j *
            ((ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2))
      0 (List.range N);
  if e % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.D

/--
info: def ObeliskV6.Fusion.KramersWannier.eta : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) => if s' = 2 ^ N - 1 ^^^ s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.eta

/--
info: def ObeliskV6.Fusion.KramersWannier.one : Nat → Nat → Int :=
fun (s' s : Nat) => if s' = s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.one

/--
info: def ObeliskV6.Fusion.KramersWannier.shiftState : Nat → Nat → Nat :=
fun (N s : Nat) =>
  List.foldl (fun (acc j : Nat) => acc + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N) * 2 ^ j) 0 (List.range N)
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.shiftState

/--
info: def ObeliskV6.Fusion.KramersWannier.T : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) => if s' = ObeliskV6.Fusion.KramersWannier.shiftState N s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.T

/--
info: def ObeliskV6.Fusion.KramersWannier.H : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) =>
  have zz :=
    List.foldl
      (fun (acc : Int) (j : Nat) =>
        acc +
          (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s j) : Int)) *
            (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) : Int)))
      0 (List.range N);
  have diag := if s' = s then -zz else 0;
  have flips := List.foldl (fun (acc : Int) (j : Nat) => acc + if s' = s ^^^ 2 ^ j then -1 else 0) 0 (List.range N);
  diag + flips
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.H

/--
info: def ObeliskV6.Fusion.KramersWannier.mul : Nat → (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (M : Nat) (A B : Nat → Nat → Int) (i k : Nat) =>
  List.foldl (fun (acc : Int) (j : Nat) => acc + A i j * B j k) 0 (List.range M)
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.mul

/--
info: def ObeliskV6.Fusion.KramersWannier.tr : (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A : Nat → Nat → Int) (i k : Nat) => A k i
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.tr

/--
info: def ObeliskV6.Fusion.KramersWannier.allEq : Nat → (Nat → Nat → Int) → (Nat → Nat → Int) → Bool :=
fun (M : Nat) (A B : Nat → Nat → Int) =>
  (List.range M).all fun (i : Nat) => (List.range M).all fun (k : Nat) => A i k == B i k
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.allEq

/--
info: 'ObeliskV6.Fusion.KramersWannier.dtd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.dtd_three

/--
info: ObeliskV6.Fusion.KramersWannier.dtd_three :
  (ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 3))
        (ObeliskV6.Fusion.KramersWannier.D 3))
      fun (i k : Nat) => 8 * (ObeliskV6.Fusion.KramersWannier.one i k + ObeliskV6.Fusion.KramersWannier.eta 3 i k)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.dtd_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.dtd_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.dtd_four

/--
info: ObeliskV6.Fusion.KramersWannier.dtd_four :
  (ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 4))
        (ObeliskV6.Fusion.KramersWannier.D 4))
      fun (i k : Nat) => 16 * (ObeliskV6.Fusion.KramersWannier.one i k + ObeliskV6.Fusion.KramersWannier.eta 4 i k)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.dtd_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.kills_odd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.kills_odd_three

/--
info: ObeliskV6.Fusion.KramersWannier.kills_odd_three :
  ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.eta 3))
      (ObeliskV6.Fusion.KramersWannier.D 3) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.kills_odd_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.kills_odd_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.kills_odd_four

/--
info: ObeliskV6.Fusion.KramersWannier.kills_odd_four :
  ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.eta 4))
      (ObeliskV6.Fusion.KramersWannier.D 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.kills_odd_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.square_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.square_three

/--
info: ObeliskV6.Fusion.KramersWannier.square_three :
  (ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.D 3))
      fun (i k : Nat) =>
      8 *
        ObeliskV6.Fusion.KramersWannier.mul 8
          (fun (a b : Nat) => ObeliskV6.Fusion.KramersWannier.one a b + ObeliskV6.Fusion.KramersWannier.eta 3 a b)
          (ObeliskV6.Fusion.KramersWannier.T 3) i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.square_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.square_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.square_four

/--
info: ObeliskV6.Fusion.KramersWannier.square_four :
  (ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.D 4))
      fun (i k : Nat) =>
      16 *
        ObeliskV6.Fusion.KramersWannier.mul 16
          (fun (a b : Nat) => ObeliskV6.Fusion.KramersWannier.one a b + ObeliskV6.Fusion.KramersWannier.eta 4 a b)
          (ObeliskV6.Fusion.KramersWannier.T 4) i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.square_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.commutes_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.commutes_three

/--
info: ObeliskV6.Fusion.KramersWannier.commutes_three :
  ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.H 3)
        (ObeliskV6.Fusion.KramersWannier.D 3))
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.H 3)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.commutes_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.commutes_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.commutes_four

/--
info: ObeliskV6.Fusion.KramersWannier.commutes_four :
  ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.H 4)
        (ObeliskV6.Fusion.KramersWannier.D 4))
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.H 4)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.commutes_four
