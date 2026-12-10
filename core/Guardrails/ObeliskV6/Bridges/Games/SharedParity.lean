import ObeliskV6.Bridges.Games.SharedParity

/-! # Guard entries for `ObeliskV6.Bridges.Games.SharedParity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.SharedParity — `core/ObeliskV6/Bridges/Games/SharedParity.lean` -/

/--
info: def ObeliskV6.Bridges.Games.SharedParity.par : List Bool → Bool :=
fun (x : List Bool) => List.brecOn x ObeliskV6.Bridges.Games.SharedParity.par._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.par

/--
info: def ObeliskV6.Bridges.Games.SharedParity.sq : Bool → Rat :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.sq

/--
info: def ObeliskV6.Bridges.Games.SharedParity.law : Rat → List Bool → Rat :=
fun (ρ : Rat) (s : List Bool) =>
  (1 + ρ * ObeliskV6.Bridges.Games.SharedParity.sq (ObeliskV6.Bridges.Games.SharedParity.par s)) / 2 ^ s.length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.law

/--
info: def ObeliskV6.Bridges.Games.SharedParity.flipAt : Nat → List Bool → List Bool :=
fun (x : Nat) (x_1 : List Bool) =>
  Nat.brecOn (motive := fun (x : Nat) => List Bool → List Bool) x ObeliskV6.Bridges.Games.SharedParity.flipAt._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.flipAt

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.flipAt_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.flipAt_length

/--
info: ObeliskV6.Bridges.Games.SharedParity.flipAt_length (k : Nat) (s : List Bool) :
  (ObeliskV6.Bridges.Games.SharedParity.flipAt k s).length = s.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.flipAt_length

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.par_flip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.par_flip

/--
info: ObeliskV6.Bridges.Games.SharedParity.par_flip (k : Nat) (s : List Bool) :
  k < s.length →
    ObeliskV6.Bridges.Games.SharedParity.par (ObeliskV6.Bridges.Games.SharedParity.flipAt k s) =
      !ObeliskV6.Bridges.Games.SharedParity.par s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.par_flip

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.two_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.two_pow_pos

/--
info: ObeliskV6.Bridges.Games.SharedParity.two_pow_pos (n : Nat) : 0 < 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.two_pow_pos

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.law_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.law_pair

/--
info: ObeliskV6.Bridges.Games.SharedParity.law_pair (ρ : Rat) (k : Nat) (s : List Bool) (h : k < s.length) :
  ObeliskV6.Bridges.Games.SharedParity.law ρ s +
      ObeliskV6.Bridges.Games.SharedParity.law ρ (ObeliskV6.Bridges.Games.SharedParity.flipAt k s) =
    2 / 2 ^ s.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.law_pair

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.law_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.law_nonneg

/--
info: ObeliskV6.Bridges.Games.SharedParity.law_nonneg (ρ : Rat) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) (s : List Bool) :
  0 ≤ ObeliskV6.Bridges.Games.SharedParity.law ρ s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.law_nonneg

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.par_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.par_append

/--
info: ObeliskV6.Bridges.Games.SharedParity.par_append (u : List Bool) (b : Bool) :
  ObeliskV6.Bridges.Games.SharedParity.par (u ++ [b]) = (ObeliskV6.Bridges.Games.SharedParity.par u ^^ b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.par_append

/--
info: def ObeliskV6.Bridges.Games.SharedParity.deliver : List Bool → Bool → List Bool :=
fun (u : List Bool) (e : Bool) => u ++ [e ^^ ObeliskV6.Bridges.Games.SharedParity.par u]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.deliver

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.deliver_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.deliver_iff

/--
info: ObeliskV6.Bridges.Games.SharedParity.deliver_iff (u : List Bool) (e : Bool) (v : List Bool) (b : Bool) :
  ObeliskV6.Bridges.Games.SharedParity.deliver u e = v ++ [b] ↔
    u = v ∧ e = (b ^^ ObeliskV6.Bridges.Games.SharedParity.par v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.deliver_iff

/--
info: def ObeliskV6.Bridges.Games.SharedParity.portBit : Rat → Bool → Rat :=
fun (ρ : Rat) (e : Bool) => (1 + ρ * ObeliskV6.Bridges.Games.SharedParity.sq e) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.portBit

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.port_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.port_law

/--
info: ObeliskV6.Bridges.Games.SharedParity.port_law (ρ : Rat) (u : List Bool) (b : Bool) :
  1 / 2 ^ u.length * ObeliskV6.Bridges.Games.SharedParity.portBit ρ (b ^^ ObeliskV6.Bridges.Games.SharedParity.par u) =
    ObeliskV6.Bridges.Games.SharedParity.law ρ (u ++ [b])
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.port_law

/--
info: def ObeliskV6.Bridges.Games.SharedParity.vk : List Int → List Int → List Int :=
fun (u v : List Int) => List.flatMap (fun (a : Int) => List.map (fun (x : Int) => a * x) v) u
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.vk

/--
info: def ObeliskV6.Bridges.Games.SharedParity.sgi : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.sgi

/--
info: def ObeliskV6.Bridges.Games.SharedParity.h3 : Bool → Bool → Bool → List Int :=
fun (s1 s2 s3 : Bool) =>
  ObeliskV6.Bridges.Games.SharedParity.vk
    (ObeliskV6.Bridges.Games.SharedParity.vk [1, ObeliskV6.Bridges.Games.SharedParity.sgi s1]
      [1, ObeliskV6.Bridges.Games.SharedParity.sgi s2])
    [1, ObeliskV6.Bridges.Games.SharedParity.sgi s3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.h3

/--
info: def ObeliskV6.Bridges.Games.SharedParity.dot : List Int → List Int → Int :=
fun (u v : List Int) => List.foldl (fun (x1 x2 : Int) => x1 + x2) 0 (List.zipWith (fun (x1 x2 : Int) => x1 * x2) u v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.dot

/--
info: def ObeliskV6.Bridges.Games.SharedParity.psi' : List Int :=
[-1, 1, 1, 1, -1, -1, -1, 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.SharedParity.psi'

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.norms' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.norms

/--
info: ObeliskV6.Bridges.Games.SharedParity.norms :
  ObeliskV6.Bridges.Games.SharedParity.dot ObeliskV6.Bridges.Games.GHZ.psi ObeliskV6.Bridges.Games.GHZ.psi = 8 ∧
    ObeliskV6.Bridges.Games.SharedParity.dot ObeliskV6.Bridges.Games.SharedParity.psi'
          ObeliskV6.Bridges.Games.SharedParity.psi' =
        8 ∧
      ∀ (s1 s2 s3 : Bool),
        ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
            (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3) =
          8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.norms

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.overlaps' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.overlaps

/--
info: ObeliskV6.Bridges.Games.SharedParity.overlaps (s1 s2 s3 : Bool) :
  (ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
          ObeliskV6.Bridges.Games.GHZ.psi ^
        2 =
      if ObeliskV6.Bridges.Games.SharedParity.par [s1, s2, s3] = true then 0 else 16) ∧
    ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
          ObeliskV6.Bridges.Games.SharedParity.psi' ^
        2 =
      if ObeliskV6.Bridges.Games.SharedParity.par [s1, s2, s3] = true then 16 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.overlaps

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.cells_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.cells_parity

/--
info: ObeliskV6.Bridges.Games.SharedParity.cells_parity (s1 s2 s3 : Bool) :
  (↑(ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
              ObeliskV6.Bridges.Games.GHZ.psi ^
            2) :
        Rat) /
      (8 * 8) =
    ObeliskV6.Bridges.Games.SharedParity.law 1 [s1, s2, s3]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.cells_parity

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.cells_noisy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.cells_noisy

/--
info: ObeliskV6.Bridges.Games.SharedParity.cells_noisy (ρ : Rat) (s1 s2 s3 : Bool) :
  (1 + ρ) / 2 *
        ((↑(ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
                  ObeliskV6.Bridges.Games.GHZ.psi ^
                2) :
            Rat) /
          64) +
      (1 - ρ) / 2 *
        ((↑(ObeliskV6.Bridges.Games.SharedParity.dot (ObeliskV6.Bridges.Games.SharedParity.h3 s1 s2 s3)
                  ObeliskV6.Bridges.Games.SharedParity.psi' ^
                2) :
            Rat) /
          64) =
    ObeliskV6.Bridges.Games.SharedParity.law ρ [s1, s2, s3]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.cells_noisy

/--
info: 'ObeliskV6.Bridges.Games.SharedParity.three_is_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.SharedParity.three_is_xor

/--
info: ObeliskV6.Bridges.Games.SharedParity.three_is_xor (a b c : Bool) :
  ObeliskV6.Bridges.Games.SharedParity.law 1 [a, b, c] = (↑(ObeliskV6.Cocycles.OrderThree.xorW a b c) : Rat) / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.SharedParity.three_is_xor
