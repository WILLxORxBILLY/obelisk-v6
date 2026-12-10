import ObeliskV6.Bridges.Games.CHSH

/-! # Guard entries for `ObeliskV6.Bridges.Games.CHSH`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.CHSH — `core/ObeliskV6/Bridges/Games/CHSH.lean` -/

/--
info: def ObeliskV6.Bridges.Games.CHSH.dot : Rat × Rat → Rat × Rat → Rat :=
fun (u v : Rat × Rat) => u.fst * v.fst + u.snd * v.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.dot

/--
info: def ObeliskV6.Bridges.Games.CHSH.crs : Rat × Rat → Rat × Rat → Rat :=
fun (u v : Rat × Rat) => u.fst * v.snd - u.snd * v.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.crs

/--
info: def ObeliskV6.Bridges.Games.CHSH.R : Rat × Rat → ObeliskV6.Bridges.Games.TwoCells.M2 Rat :=
fun (u : Rat × Rat) (i k : Bool) => if i = k then if i = true then -u.fst else u.fst else u.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.R

/--
info: 'ObeliskV6.Bridges.Games.CHSH.anticomm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.anticomm_iff

/--
info: ObeliskV6.Bridges.Games.CHSH.anticomm_iff (u u' : Rat × Rat) (i k : Bool) :
  ObeliskV6.Bridges.Games.TwoCells.mul2 (ObeliskV6.Bridges.Games.CHSH.R u) (ObeliskV6.Bridges.Games.CHSH.R u') i k +
      ObeliskV6.Bridges.Games.TwoCells.mul2 (ObeliskV6.Bridges.Games.CHSH.R u') (ObeliskV6.Bridges.Games.CHSH.R u) i k =
    2 * ObeliskV6.Bridges.Games.CHSH.dot u u' * ObeliskV6.Bridges.Games.TwoCells.I2 i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.anticomm_iff

/--
info: 'ObeliskV6.Bridges.Games.CHSH.comm_is_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.comm_is_J

/--
info: ObeliskV6.Bridges.Games.CHSH.comm_is_J (u u' : Rat × Rat) (i k : Bool) :
  ObeliskV6.Bridges.Games.TwoCells.mul2 (ObeliskV6.Bridges.Games.CHSH.R u) (ObeliskV6.Bridges.Games.CHSH.R u') i k -
      ObeliskV6.Bridges.Games.TwoCells.mul2 (ObeliskV6.Bridges.Games.CHSH.R u') (ObeliskV6.Bridges.Games.CHSH.R u) i k =
    -(2 * ObeliskV6.Bridges.Games.CHSH.crs u u') * ObeliskV6.Bridges.Games.TwoCells.J i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.comm_is_J

/--
info: 'ObeliskV6.Bridges.Games.CHSH.msn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.msn

/--
info: ObeliskV6.Bridges.Games.CHSH.msn (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.msn

/--
info: def ObeliskV6.Bridges.Games.CHSH.phi : Bool × Bool → Rat :=
fun (p : Bool × Bool) => if p.fst = p.snd then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.phi

/--
info: def ObeliskV6.Bridges.Games.CHSH.expect : (Bool × Bool → Rat) → ObeliskV6.Bridges.Games.TwoCells.M4 Rat → Rat :=
fun (ψ : Bool × Bool → Rat) (M : ObeliskV6.Bridges.Games.TwoCells.M4 Rat) =>
  ObeliskV6.Bridges.Games.TwoCells.sumB fun (i : Bool) =>
    ObeliskV6.Bridges.Games.TwoCells.sumB fun (j : Bool) =>
      ObeliskV6.Bridges.Games.TwoCells.sumB fun (k : Bool) =>
        ObeliskV6.Bridges.Games.TwoCells.sumB fun (l : Bool) => ψ (i, j) * M (i, j) (k, l) * ψ (k, l)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.expect

/--
info: 'ObeliskV6.Bridges.Games.CHSH.bell_correlation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.bell_correlation

/--
info: ObeliskV6.Bridges.Games.CHSH.bell_correlation (u v : Rat × Rat) :
  ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
      (ObeliskV6.Bridges.Games.TwoCells.kron (ObeliskV6.Bridges.Games.CHSH.R u) (ObeliskV6.Bridges.Games.CHSH.R v)) =
    2 * ObeliskV6.Bridges.Games.CHSH.dot u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.bell_correlation

/--
info: def ObeliskV6.Bridges.Games.CHSH.add4 : ObeliskV6.Bridges.Games.TwoCells.M4 Rat →
  ObeliskV6.Bridges.Games.TwoCells.M4 Rat → ObeliskV6.Bridges.Games.TwoCells.M4 Rat :=
fun (A B : ObeliskV6.Bridges.Games.TwoCells.M4 Rat) (p q : Bool × Bool) => A p q + B p q
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.add4

/--
info: def ObeliskV6.Bridges.Games.CHSH.add2 : ObeliskV6.Bridges.Games.TwoCells.M2 Rat →
  ObeliskV6.Bridges.Games.TwoCells.M2 Rat → ObeliskV6.Bridges.Games.TwoCells.M2 Rat :=
fun (A B : ObeliskV6.Bridges.Games.TwoCells.M2 Rat) (i k : Bool) => A i k + B i k
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.add2

/--
info: def ObeliskV6.Bridges.Games.CHSH.sub2 : ObeliskV6.Bridges.Games.TwoCells.M2 Rat →
  ObeliskV6.Bridges.Games.TwoCells.M2 Rat → ObeliskV6.Bridges.Games.TwoCells.M2 Rat :=
fun (A B : ObeliskV6.Bridges.Games.TwoCells.M2 Rat) (i k : Bool) => A i k - B i k
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.sub2

/--
info: def ObeliskV6.Bridges.Games.CHSH.C : ObeliskV6.Bridges.Games.TwoCells.M2 Rat →
  ObeliskV6.Bridges.Games.TwoCells.M2 Rat →
    ObeliskV6.Bridges.Games.TwoCells.M2 Rat →
      ObeliskV6.Bridges.Games.TwoCells.M2 Rat → ObeliskV6.Bridges.Games.TwoCells.M4 Rat :=
fun (A0 A1 B0 B1 : ObeliskV6.Bridges.Games.TwoCells.M2 Rat) =>
  ObeliskV6.Bridges.Games.CHSH.add4 (ObeliskV6.Bridges.Games.TwoCells.kron A0 (ObeliskV6.Bridges.Games.CHSH.add2 B0 B1))
    (ObeliskV6.Bridges.Games.TwoCells.kron A1 (ObeliskV6.Bridges.Games.CHSH.sub2 B0 B1))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CHSH.C

/--
info: 'ObeliskV6.Bridges.Games.CHSH.chsh_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.chsh_square

/--
info: ObeliskV6.Bridges.Games.CHSH.chsh_square (A0 A1 B0 B1 : ObeliskV6.Bridges.Games.TwoCells.M2 Rat)
  (h0 : ObeliskV6.Bridges.Games.TwoCells.mul2 A0 A0 = ObeliskV6.Bridges.Games.TwoCells.I2)
  (h1 : ObeliskV6.Bridges.Games.TwoCells.mul2 A1 A1 = ObeliskV6.Bridges.Games.TwoCells.I2)
  (k0 : ObeliskV6.Bridges.Games.TwoCells.mul2 B0 B0 = ObeliskV6.Bridges.Games.TwoCells.I2)
  (k1 : ObeliskV6.Bridges.Games.TwoCells.mul2 B1 B1 = ObeliskV6.Bridges.Games.TwoCells.I2) (p q : Bool × Bool) :
  ObeliskV6.Bridges.Games.TwoCells.mul4 (ObeliskV6.Bridges.Games.CHSH.C A0 A1 B0 B1)
      (ObeliskV6.Bridges.Games.CHSH.C A0 A1 B0 B1) p q =
    4 *
        ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.I2 ObeliskV6.Bridges.Games.TwoCells.I2 p
          q -
      ObeliskV6.Bridges.Games.TwoCells.kron
        (ObeliskV6.Bridges.Games.CHSH.sub2 (ObeliskV6.Bridges.Games.TwoCells.mul2 A0 A1)
          (ObeliskV6.Bridges.Games.TwoCells.mul2 A1 A0))
        (ObeliskV6.Bridges.Games.CHSH.sub2 (ObeliskV6.Bridges.Games.TwoCells.mul2 B0 B1)
          (ObeliskV6.Bridges.Games.TwoCells.mul2 B1 B0))
        p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.chsh_square

/--
info: 'ObeliskV6.Bridges.Games.CHSH.tsirelson_bell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.tsirelson_bell

/--
info: ObeliskV6.Bridges.Games.CHSH.tsirelson_bell (u0 u1 v0 v1 : Rat × Rat) (hu0 : ObeliskV6.Bridges.Games.CHSH.dot u0 u0 = 1)
  (hu1 : ObeliskV6.Bridges.Games.CHSH.dot u1 u1 = 1) (hv0 : ObeliskV6.Bridges.Games.CHSH.dot v0 v0 = 1)
  (hv1 : ObeliskV6.Bridges.Games.CHSH.dot v1 v1 = 1) :
  have s := (v0.fst + v1.fst, v0.snd + v1.snd);
  have d := (v0.fst - v1.fst, v0.snd - v1.snd);
  (ObeliskV6.Bridges.Games.CHSH.dot u0 s + ObeliskV6.Bridges.Games.CHSH.dot u1 d) *
      (ObeliskV6.Bridges.Games.CHSH.dot u0 s + ObeliskV6.Bridges.Games.CHSH.dot u1 d) ≤
    8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.tsirelson_bell

/--
info: 'ObeliskV6.Bridges.Games.CHSH.optimum_anticommute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.optimum_anticommute

/--
info: ObeliskV6.Bridges.Games.CHSH.optimum_anticommute (u0 u1 v0 v1 : Rat × Rat)
  (hu0 : ObeliskV6.Bridges.Games.CHSH.dot u0 u0 = 1) (hu1 : ObeliskV6.Bridges.Games.CHSH.dot u1 u1 = 1)
  (hv0 : ObeliskV6.Bridges.Games.CHSH.dot v0 v0 = 1) (hv1 : ObeliskV6.Bridges.Games.CHSH.dot v1 v1 = 1)
  (heq :
    (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
          ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) *
        (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
          ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) =
      8) :
  ObeliskV6.Bridges.Games.CHSH.dot v0 v1 = 0 ∧ ObeliskV6.Bridges.Games.CHSH.dot u0 u1 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.optimum_anticommute

/--
info: 'ObeliskV6.Bridges.Games.CHSH.sq_XpZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.sq_XpZ

/--
info: ObeliskV6.Bridges.Games.CHSH.sq_XpZ (i k : Bool) :
  ObeliskV6.Bridges.Games.TwoCells.mul2
        (ObeliskV6.Bridges.Games.CHSH.add2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z)
        (ObeliskV6.Bridges.Games.CHSH.add2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z) i k =
      2 * ObeliskV6.Bridges.Games.TwoCells.I2 i k ∧
    ObeliskV6.Bridges.Games.TwoCells.mul2
        (ObeliskV6.Bridges.Games.CHSH.sub2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z)
        (ObeliskV6.Bridges.Games.CHSH.sub2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z) i k =
      2 * ObeliskV6.Bridges.Games.TwoCells.I2 i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.sq_XpZ

/--
info: 'ObeliskV6.Bridges.Games.CHSH.value_at_derivation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.value_at_derivation

/--
info: ObeliskV6.Bridges.Games.CHSH.value_at_derivation :
  ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
      (ObeliskV6.Bridges.Games.CHSH.C ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z
        (ObeliskV6.Bridges.Games.CHSH.add2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z)
        (ObeliskV6.Bridges.Games.CHSH.sub2 ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z)) =
    8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.value_at_derivation

/--
info: 'ObeliskV6.Bridges.Games.CHSH.value_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.value_exact

/--
info: ObeliskV6.Bridges.Games.CHSH.value_exact : { a := 0, b := 1 }.mul { a := 0, b := 2 } = { a := 4, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.value_exact

/--
info: 'ObeliskV6.Bridges.Games.CHSH.bob_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.bob_half

/--
info: ObeliskV6.Bridges.Games.CHSH.bob_half :
  ObeliskV6.Bridges.Games.CHSH.dot (0, 1) (1, 1) * ObeliskV6.Bridges.Games.CHSH.dot (0, 1) (1, 1) /
      (ObeliskV6.Bridges.Games.CHSH.dot (0, 1) (0, 1) * ObeliskV6.Bridges.Games.CHSH.dot (1, 1) (1, 1)) =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.bob_half

/--
info: 'ObeliskV6.Bridges.Games.CHSH.chsh_game_classical' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.chsh_game_classical

/--
info: ObeliskV6.Bridges.Games.CHSH.chsh_game_classical (a0 a1 b0 b1 : Bool) :
  ((((if (a0 ^^ b0) = (false && false) then 1 else 0) + if (a0 ^^ b1) = (false && true) then 1 else 0) +
        if (a1 ^^ b0) = (true && false) then 1 else 0) +
      if (a1 ^^ b1) = (true && true) then 1 else 0) ≤
    3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.chsh_game_classical

/--
info: 'ObeliskV6.Bridges.Games.CHSH.chsh_game_quantum' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.chsh_game_quantum

/--
info: ObeliskV6.Bridges.Games.CHSH.chsh_game_quantum :
  { a := 2, b := 0 }.add { a := 0, b := 1 } = { a := 2, b := 1 } ∧
    { a := 8, b := 0 }.mul { a := 0, b := 1 } = { a := 4, b := 0 }.mul { a := 0, b := 2 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.chsh_game_quantum

/--
info: 'ObeliskV6.Bridges.Games.CHSH.cos_sq_pi_8' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.cos_sq_pi_8

/--
info: ObeliskV6.Bridges.Games.CHSH.cos_sq_pi_8 :
  { a := 0, b := 1 }.mul { a := 0, b := 1 } = { a := 2, b := 0 } ∧
    { a := 2, b := 0 }.add ({ a := 2, b := 0 }.mul { a := 0, b := 1 }) = { a := 2, b := 2 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.cos_sq_pi_8

/--
info: 'ObeliskV6.Bridges.Games.CHSH.bell_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSH.bell_lagrangian

/--
info: ObeliskV6.Bridges.Games.CHSH.bell_lagrangian (p : Bool × Bool) :
  (ObeliskV6.Bridges.Games.TwoCells.sumB fun (k : Bool) =>
        ObeliskV6.Bridges.Games.TwoCells.sumB fun (l : Bool) =>
          ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.X p
              (k, l) *
            ObeliskV6.Bridges.Games.CHSH.phi (k, l)) =
      ObeliskV6.Bridges.Games.CHSH.phi p ∧
    (ObeliskV6.Bridges.Games.TwoCells.sumB fun (k : Bool) =>
        ObeliskV6.Bridges.Games.TwoCells.sumB fun (l : Bool) =>
          ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.Z ObeliskV6.Bridges.Games.TwoCells.Z p
              (k, l) *
            ObeliskV6.Bridges.Games.CHSH.phi (k, l)) =
      ObeliskV6.Bridges.Games.CHSH.phi p
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSH.bell_lagrangian
