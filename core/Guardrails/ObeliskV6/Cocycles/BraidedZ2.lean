import ObeliskV6.Cocycles.BraidedZ2

/-! # Guard entries for `ObeliskV6.Cocycles.BraidedZ2`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cocycles: the four braided structures on `Vec_ℤ₂` in the ansatz (Lemma 5) — `ObeliskV6/Cocycles/BraidedZ2.lean` -/

/--
info: def ObeliskV6.Cocycles.BraidedZ2.om : Nat → Nat → Nat → Nat → Int :=
fun (w a b c : Nat) => 4 * (↑w : Int) * (↑a : Int) * (↑b : Int) * (↑c : Int)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.om

/--
info: def ObeliskV6.Cocycles.BraidedZ2.br : Nat → Nat → Nat → Int :=
fun (t a b : Nat) => (↑t : Int) * (↑a : Int) * (↑b : Int)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.br

/--
info: def ObeliskV6.Cocycles.BraidedZ2.bits : List Nat :=
[0, 1]
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.bits

/--
info: def ObeliskV6.Cocycles.BraidedZ2.hexOK : Nat → Nat → Bool :=
fun (w t : Nat) =>
  ObeliskV6.Cocycles.BraidedZ2.bits.all fun (a : Nat) =>
    ObeliskV6.Cocycles.BraidedZ2.bits.all fun (b : Nat) =>
      ObeliskV6.Cocycles.BraidedZ2.bits.all fun (d : Nat) =>
        (ObeliskV6.Cocycles.BraidedZ2.om w b d a + ObeliskV6.Cocycles.BraidedZ2.br t a ((b + d) % 2) +
                  ObeliskV6.Cocycles.BraidedZ2.om w a b d -
                (ObeliskV6.Cocycles.BraidedZ2.br t a b + ObeliskV6.Cocycles.BraidedZ2.om w b a d +
                  ObeliskV6.Cocycles.BraidedZ2.br t a d)) %
              8 ==
            0 &&
          (-ObeliskV6.Cocycles.BraidedZ2.om w d a b + ObeliskV6.Cocycles.BraidedZ2.br t ((a + b) % 2) d -
                  ObeliskV6.Cocycles.BraidedZ2.om w a b d -
                (ObeliskV6.Cocycles.BraidedZ2.br t a d - ObeliskV6.Cocycles.BraidedZ2.om w a d b +
                  ObeliskV6.Cocycles.BraidedZ2.br t b d)) %
              8 ==
            0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.hexOK

/--
info: def ObeliskV6.Cocycles.BraidedZ2.candidates : List (Nat × Nat) :=
List.flatMap (fun (w : Nat) => List.map (fun (t : Nat) => (w, t)) (List.range 8)) (List.range 2)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.candidates

/--
info: def ObeliskV6.Cocycles.BraidedZ2.sols : List (Nat × Nat) :=
List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.BraidedZ2.hexOK p.fst p.snd)
  ObeliskV6.Cocycles.BraidedZ2.candidates
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.sols

/--
info: def ObeliskV6.Cocycles.BraidedZ2.plain : Nat × Nat → Bool :=
fun (p : Nat × Nat) => p.snd % 4 == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.plain

/--
info: def ObeliskV6.Cocycles.BraidedZ2.ω : Fin 2 → Fin 2 → Fin 2 → Int :=
fun (a b c : Fin 2) => (↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.ω

/--
info: def ObeliskV6.Cocycles.BraidedZ2.swap : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => ((p.fst + 1) % 2, (p.snd + 2) % 8)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.swap

/--
info: def ObeliskV6.Cocycles.BraidedZ2.swap6 : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => ((p.fst + 1) % 2, (p.snd + 6) % 8)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.swap6

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.braidings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.braidings

/--
info: ObeliskV6.Cocycles.BraidedZ2.braidings : ObeliskV6.Cocycles.BraidedZ2.sols = [(0, 0), (0, 4), (1, 2), (1, 6)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.braidings

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.twist_is_q_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.twist_is_q_sq

/--
info: ObeliskV6.Cocycles.BraidedZ2.twist_is_q_sq :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) => 4 * p.fst % 8 == 2 * p.snd % 8) = true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.twist_is_q_sq

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.two_plain_two_twisted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.two_plain_two_twisted

/--
info: ObeliskV6.Cocycles.BraidedZ2.two_plain_two_twisted :
  List.filter ObeliskV6.Cocycles.BraidedZ2.plain ObeliskV6.Cocycles.BraidedZ2.sols = [(0, 0), (0, 4)] ∧
    List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.BraidedZ2.plain p) ObeliskV6.Cocycles.BraidedZ2.sols =
        [(1, 2), (1, 6)] ∧
      ((List.filter ObeliskV6.Cocycles.BraidedZ2.plain ObeliskV6.Cocycles.BraidedZ2.sols).all fun (p : Nat × Nat) =>
            p.fst == 0) =
          true ∧
        ((List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.BraidedZ2.plain p)
                ObeliskV6.Cocycles.BraidedZ2.sols).all
            fun (p : Nat × Nat) => p.fst == 1) =
          true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.two_plain_two_twisted

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.omega_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.omega_cocycle

/--
info: ObeliskV6.Cocycles.BraidedZ2.omega_cocycle (a b c d : Fin 2) :
  (ObeliskV6.Cocycles.BraidedZ2.ω b c d - ObeliskV6.Cocycles.BraidedZ2.ω (a + b) c d +
            ObeliskV6.Cocycles.BraidedZ2.ω a (b + c) d -
          ObeliskV6.Cocycles.BraidedZ2.ω a b (c + d) +
        ObeliskV6.Cocycles.BraidedZ2.ω a b c) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.omega_cocycle

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.h_eq_neg_omega' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.h_eq_neg_omega

/--
info: ObeliskV6.Cocycles.BraidedZ2.h_eq_neg_omega (a b c : Fin 2) :
  ObeliskV6.Cocycles.Cyclic.h a b c = -ObeliskV6.Cocycles.BraidedZ2.ω a b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.h_eq_neg_omega

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary

/--
info: ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary :
  ¬∃ (β : Fin 2 → Fin 2 → Int),
      ∀ (a b c : Fin 2), (ObeliskV6.Cocycles.BraidedZ2.ω a b c - ObeliskV6.Cocycles.cob β a b c) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary_Q :
  ¬∃ (β : Fin 2 → Fin 2 → Rat),
      ∀ (a b c : Fin 2),
        ∃ (m : Int), (↑(ObeliskV6.Cocycles.BraidedZ2.ω a b c) : Rat) / 2 - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.omega_not_coboundary_Q

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.swap_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.swap_closed

/--
info: ObeliskV6.Cocycles.BraidedZ2.swap_closed :
  List.map ObeliskV6.Cocycles.BraidedZ2.swap ObeliskV6.Cocycles.BraidedZ2.sols = [(1, 2), (1, 6), (0, 4), (0, 0)] ∧
    ((List.map ObeliskV6.Cocycles.BraidedZ2.swap ObeliskV6.Cocycles.BraidedZ2.sols).all fun (p : Nat × Nat) =>
        ObeliskV6.Cocycles.BraidedZ2.sols.contains p) =
      true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.swap_closed

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.swap_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.swap_exchanges

/--
info: ObeliskV6.Cocycles.BraidedZ2.swap_exchanges :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.BraidedZ2.plain (ObeliskV6.Cocycles.BraidedZ2.swap p) ==
        !ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.swap_exchanges

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.swap_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.swap_twice

/--
info: ObeliskV6.Cocycles.BraidedZ2.swap_twice :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.BraidedZ2.plain (ObeliskV6.Cocycles.BraidedZ2.swap (ObeliskV6.Cocycles.BraidedZ2.swap p)) ==
        ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.swap_twice

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.swap_sq_not_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.swap_sq_not_id

/--
info: ObeliskV6.Cocycles.BraidedZ2.swap_sq_not_id :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.BraidedZ2.swap (ObeliskV6.Cocycles.BraidedZ2.swap p) != p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.swap_sq_not_id

/--
info: 'ObeliskV6.Cocycles.BraidedZ2.swap6_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.BraidedZ2.swap6_exchanges

/--
info: ObeliskV6.Cocycles.BraidedZ2.swap6_exchanges :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.BraidedZ2.sols.contains (ObeliskV6.Cocycles.BraidedZ2.swap6 p) &&
        ObeliskV6.Cocycles.BraidedZ2.plain (ObeliskV6.Cocycles.BraidedZ2.swap6 p) ==
          !ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.BraidedZ2.swap6_exchanges
