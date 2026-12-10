import ObeliskV6.Bridges.Games.CycleGame

/-! # Guard entries for `ObeliskV6.Bridges.Games.CycleGame`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.CycleGame — `core/ObeliskV6/Bridges/Games/CycleGame.lean` -/

/--
info: def ObeliskV6.Bridges.Games.CycleGame.term : Nat → Nat → Nat → Nat → Int :=
fun (n e a i : Nat) =>
  ObeliskV6.Forms.SignedCycle.sgnAt e i * ObeliskV6.Forms.SignedCycle.sgnAt a i *
    ObeliskV6.Forms.SignedCycle.sgnAt a ((i + 1) % n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CycleGame.term

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.sgnAt_pm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.sgnAt_pm

/--
info: ObeliskV6.Bridges.Games.CycleGame.sgnAt_pm (b i : Nat) :
  ObeliskV6.Forms.SignedCycle.sgnAt b i = 1 ∨ ObeliskV6.Forms.SignedCycle.sgnAt b i = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.sgnAt_pm

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.term_pm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.term_pm

/--
info: ObeliskV6.Bridges.Games.CycleGame.term_pm (n e a i : Nat) :
  ObeliskV6.Bridges.Games.CycleGame.term n e a i = 1 ∨ ObeliskV6.Bridges.Games.CycleGame.term n e a i = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.term_pm

/--
info: def ObeliskV6.Bridges.Games.CycleGame.wins : Nat → Nat → Nat → Nat :=
fun (n e a : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.Games.CycleGame.term n e a i == 1) (List.range n)).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CycleGame.wins

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.sum_pm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.sum_pm

/--
info: ObeliskV6.Bridges.Games.CycleGame.sum_pm (l : List Nat) (f : Nat → Int) (hf : ∀ (i : Nat), f i = 1 ∨ f i = -1) :
  (List.map f l).sum = 2 * (↑(List.filter (fun (i : Nat) => f i == 1) l).length : Int) - (↑l.length : Int)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.sum_pm

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.cycleSum_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.cycleSum_wins

/--
info: ObeliskV6.Bridges.Games.CycleGame.cycleSum_wins (n e a : Nat) :
  ObeliskV6.Forms.SignedCycle.cycleSum n e a = 2 * (↑(ObeliskV6.Bridges.Games.CycleGame.wins n e a) : Int) - (↑n : Int)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.cycleSum_wins

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.classical_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.classical_value

/--
info: ObeliskV6.Bridges.Games.CycleGame.classical_value :
  ([3, 4, 5, 6].all fun (n : Nat) =>
      (List.range (2 ^ n)).all fun (e : Nat) =>
        if (ObeliskV6.Forms.SignedCycle.signClass n e == 1) = true then
          (List.range (2 ^ n)).any fun (a : Nat) => ObeliskV6.Bridges.Games.CycleGame.wins n e a == n
        else
          ((List.range (2 ^ n)).all fun (a : Nat) => decide (ObeliskV6.Bridges.Games.CycleGame.wins n e a ≤ n - 1)) &&
            (List.range (2 ^ n)).any fun (a : Nat) => ObeliskV6.Bridges.Games.CycleGame.wins n e a == n - 1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.classical_value

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.value_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.value_of_sum

/--
info: ObeliskV6.Bridges.Games.CycleGame.value_of_sum (n : Nat) (hn : 0 < n) (S : Rat) :
  ((↑n : Rat) + S) / (2 * (↑n : Rat)) = 1 / 2 + S / (2 * (↑n : Rat))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.value_of_sum

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.triangle_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.triangle_value

/--
info: ObeliskV6.Bridges.Games.CycleGame.triangle_value : (3 + 3 / 2) / (2 * 3) = 3 / 4 ∧ (3 + 1) / (2 * 3) = 2 / 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.triangle_value

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.square_value' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.square_value

/--
info: ObeliskV6.Bridges.Games.CycleGame.square_value :
  { a := 4, b := 0 }.add { a := 0, b := 2 } = { a := 2, b := 0 }.mul { a := 2, b := 1 } ∧
    { a := 2, b := 1 } = { a := 2, b := 0 }.add { a := 0, b := 1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.square_value

/--
info: def ObeliskV6.Bridges.Games.CycleGame.chshWins : Bool → Bool → Bool → Bool → Nat :=
fun (a0 a1 b0 b1 : Bool) =>
  (((if (a0 ^^ b0) = (false && false) then 1 else 0) + if (a0 ^^ b1) = (false && true) then 1 else 0) +
      if (a1 ^^ b0) = (true && false) then 1 else 0) +
    if (a1 ^^ b1) = (true && true) then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CycleGame.chshWins

/--
info: def ObeliskV6.Bridges.Games.CycleGame.enc : Bool → Bool → Bool → Bool → Nat :=
fun (a0 b0 a1 b1 : Bool) => a0.toNat + 2 * b0.toNat + 4 * a1.toNat + 8 * b1.toNat
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CycleGame.enc

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.chsh_is_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.chsh_is_square

/--
info: ObeliskV6.Bridges.Games.CycleGame.chsh_is_square :
  ObeliskV6.Forms.SignedCycle.signClass 4 4 = -1 ∧
    ∀ (a0 a1 b0 b1 : Bool),
      ObeliskV6.Bridges.Games.CycleGame.chshWins a0 a1 b0 b1 =
        ObeliskV6.Bridges.Games.CycleGame.wins 4 4 (ObeliskV6.Bridges.Games.CycleGame.enc a0 b0 a1 b1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.chsh_is_square

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.chsh_win_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.chsh_win_count

/--
info: ObeliskV6.Bridges.Games.CycleGame.chsh_win_count (a0 a1 b0 b1 : Bool) :
  ObeliskV6.Bridges.Games.CycleGame.chshWins a0 a1 b0 b1 ≤ 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.chsh_win_count

/--
info: def ObeliskV6.Bridges.Games.CycleGame.sg : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CycleGame.sg

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.cycle_frustrated' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.cycle_frustrated

/--
info: ObeliskV6.Bridges.Games.CycleGame.cycle_frustrated (a1 a2 a3 : Bool) :
  ObeliskV6.Bridges.Games.CycleGame.sg a1 * ObeliskV6.Bridges.Games.CycleGame.sg a2 *
          (ObeliskV6.Bridges.Games.CycleGame.sg a2 * ObeliskV6.Bridges.Games.CycleGame.sg a3) *
        (ObeliskV6.Bridges.Games.CycleGame.sg a3 * ObeliskV6.Bridges.Games.CycleGame.sg a1) =
      1 ∧
    ¬(ObeliskV6.Bridges.Games.CycleGame.sg a1 * ObeliskV6.Bridges.Games.CycleGame.sg a2 = 1 ∧
        ObeliskV6.Bridges.Games.CycleGame.sg a2 * ObeliskV6.Bridges.Games.CycleGame.sg a3 = 1 ∧
          ObeliskV6.Bridges.Games.CycleGame.sg a3 * ObeliskV6.Bridges.Games.CycleGame.sg a1 = -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.cycle_frustrated

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.mermin_frustrated' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.mermin_frustrated

/--
info: ObeliskV6.Bridges.Games.CycleGame.mermin_frustrated (x1 z1 x2 z2 x3 z3 : Bool) :
  ObeliskV6.Bridges.Games.CycleGame.sg x1 * ObeliskV6.Bridges.Games.CycleGame.sg x2 *
              ObeliskV6.Bridges.Games.CycleGame.sg x3 *
            (ObeliskV6.Bridges.Games.CycleGame.sg x1 * ObeliskV6.Bridges.Games.CycleGame.sg z2 *
              ObeliskV6.Bridges.Games.CycleGame.sg z3) *
          (ObeliskV6.Bridges.Games.CycleGame.sg z1 * ObeliskV6.Bridges.Games.CycleGame.sg x2 *
            ObeliskV6.Bridges.Games.CycleGame.sg z3) *
        (ObeliskV6.Bridges.Games.CycleGame.sg z1 * ObeliskV6.Bridges.Games.CycleGame.sg z2 *
          ObeliskV6.Bridges.Games.CycleGame.sg x3) =
      1 ∧
    1 * -1 * -1 * -1 = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.mermin_frustrated

/--
info: 'ObeliskV6.Bridges.Games.CycleGame.square_frustrated' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CycleGame.square_frustrated

/--
info: ObeliskV6.Bridges.Games.CycleGame.square_frustrated (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool) :
  ObeliskV6.Bridges.Games.CycleGame.sg m0 * ObeliskV6.Bridges.Games.CycleGame.sg m1 *
              ObeliskV6.Bridges.Games.CycleGame.sg m2 *
            (ObeliskV6.Bridges.Games.CycleGame.sg m3 * ObeliskV6.Bridges.Games.CycleGame.sg m4 *
              ObeliskV6.Bridges.Games.CycleGame.sg m5) *
          (ObeliskV6.Bridges.Games.CycleGame.sg m6 * ObeliskV6.Bridges.Games.CycleGame.sg m7 *
            ObeliskV6.Bridges.Games.CycleGame.sg m8) *
        (ObeliskV6.Bridges.Games.CycleGame.sg m0 * ObeliskV6.Bridges.Games.CycleGame.sg m3 *
              ObeliskV6.Bridges.Games.CycleGame.sg m6 *
            (ObeliskV6.Bridges.Games.CycleGame.sg m1 * ObeliskV6.Bridges.Games.CycleGame.sg m4 *
              ObeliskV6.Bridges.Games.CycleGame.sg m7) *
          (ObeliskV6.Bridges.Games.CycleGame.sg m2 * ObeliskV6.Bridges.Games.CycleGame.sg m5 *
            ObeliskV6.Bridges.Games.CycleGame.sg m8)) =
      1 ∧
    1 * 1 * -1 * (1 * 1 * 1) = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CycleGame.square_frustrated
