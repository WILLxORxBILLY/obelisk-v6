import ObeliskV6.Cocycles.Loop
import ObeliskV6.Cocycles.Cyclic
import ObeliskV6.Cocycles.Z3

/-! # Guardrails for the layer `Cocycles`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cocycles: the coboundary and the loop sum — `ObeliskV6/Cocycles/Loop.lean` -/

/--
info: def ObeliskV6.Cocycles.cob : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → (Fin n → Fin n → α) → Fin n → Fin n → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (β : Fin n → Fin n → α) (a b c : Fin n) =>
  β b c - β (a + b) c + β a (b + c) - β a b
-/
#guard_msgs in
#print ObeliskV6.Cocycles.cob

/--
info: def ObeliskV6.Cocycles.loop : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → (Fin n → Fin n → Fin n → α) → Fin n → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f : Fin n → Fin n → Fin n → α) (a c : Fin n) =>
  ObeliskV6.Sums.fsum n fun (b : Fin n) => f a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.loop

/--
info: 'ObeliskV6.Cocycles.loop_kills_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.loop_kills_coboundary

/--
info: ObeliskV6.Cocycles.loop_kills_coboundary {α : Type} [Lean.Grind.CommRing α] {n : Nat} (β : Fin n → Fin n → α)
  (a c : Fin n) : ObeliskV6.Cocycles.loop (ObeliskV6.Cocycles.cob β) a c = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.loop_kills_coboundary

/-! ## Cocycles: the 3-cocycle `h` on `ℤ/n` (Lemma 8) — `ObeliskV6/Cocycles/Cyclic.lean` -/

/--
info: def ObeliskV6.Cocycles.Cyclic.Q : Nat → Nat → Nat → Nat :=
fun (n x y : Nat) => (x + y) / n
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Cyclic.Q

/--
info: def ObeliskV6.Cocycles.Cyclic.h : {n : Nat} → Fin n → Fin n → Fin n → Int :=
fun {n : Nat} (a b c : Fin n) => -((↑(↑a : Nat) : Int) * (↑(ObeliskV6.Cocycles.Cyclic.Q n (↑b : Nat) (↑c : Nat)) : Int))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Cyclic.h

/--
info: 'ObeliskV6.Cocycles.Cyclic.count_wrap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.count_wrap

/--
info: ObeliskV6.Cocycles.Cyclic.count_wrap (n c : Nat) (hc : c ≤ n) (m : Nat) :
  (ObeliskV6.Sums.S m fun (i : Nat) => if n ≤ i + c then 1 else 0) = (↑(m + c - n) : Int)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.count_wrap

/--
info: 'ObeliskV6.Cocycles.Cyclic.loop_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.loop_value

/--
info: ObeliskV6.Cocycles.Cyclic.loop_value {n : Nat} (a c : Fin n) :
  ObeliskV6.Cocycles.loop ObeliskV6.Cocycles.Cyclic.h a c = -((↑(↑a : Nat) : Int) * (↑(↑c : Nat) : Int))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.loop_value

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_not_coboundary_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_not_coboundary_at

/--
info: ObeliskV6.Cocycles.Cyclic.h_not_coboundary_at {n : Nat} (a c : Fin n)
  (hac : ¬(↑n : Int) ∣ (↑(↑a : Nat) : Int) * (↑(↑c : Nat) : Int)) :
  ¬∃ (β : Fin n → Fin n → Int),
      ∀ (b : Fin n), (ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % (↑n : Int) = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_not_coboundary_at

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_not_coboundary

/--
info: ObeliskV6.Cocycles.Cyclic.h_not_coboundary {n : Nat} (hn : 2 ≤ n) :
  ¬∃ (β : Fin n → Fin n → Int),
      ∀ (a b c : Fin n), (ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % (↑n : Int) = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_not_coboundary

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.Cyclic.h_not_coboundary_Q {n : Nat} (hn : 2 ≤ n) :
  ¬∃ (β : Fin n → Fin n → Rat),
      ∀ (a b c : Fin n),
        ∃ (m : Int),
          (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / (↑n : Rat) - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_not_coboundary_Q

/--
info: 'ObeliskV6.Cocycles.Cyclic.q_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.q_assoc

/--
info: ObeliskV6.Cocycles.Cyclic.q_assoc (n b c d : Nat) (hn : 0 < n) :
  ObeliskV6.Cocycles.Cyclic.Q n b c + ObeliskV6.Cocycles.Cyclic.Q n ((b + c) % n) d =
    ObeliskV6.Cocycles.Cyclic.Q n c d + ObeliskV6.Cocycles.Cyclic.Q n b ((c + d) % n)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.q_assoc

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_pentagon_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_pentagon_exact

/--
info: ObeliskV6.Cocycles.Cyclic.h_pentagon_exact {n : Nat} (a b c d : Fin n) :
  ObeliskV6.Cocycles.Cyclic.h b c d - ObeliskV6.Cocycles.Cyclic.h (a + b) c d +
          ObeliskV6.Cocycles.Cyclic.h a (b + c) d -
        ObeliskV6.Cocycles.Cyclic.h a b (c + d) +
      ObeliskV6.Cocycles.Cyclic.h a b c =
    -((↑n : Int) * (↑(ObeliskV6.Cocycles.Cyclic.Q n (↑a : Nat) (↑b : Nat)) : Int) *
        (↑(ObeliskV6.Cocycles.Cyclic.Q n (↑c : Nat) (↑d : Nat)) : Int))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_pentagon_exact

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_pentagon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_pentagon

/--
info: ObeliskV6.Cocycles.Cyclic.h_pentagon {n : Nat} (a b c d : Fin n) :
  (ObeliskV6.Cocycles.Cyclic.h b c d - ObeliskV6.Cocycles.Cyclic.h (a + b) c d +
            ObeliskV6.Cocycles.Cyclic.h a (b + c) d -
          ObeliskV6.Cocycles.Cyclic.h a b (c + d) +
        ObeliskV6.Cocycles.Cyclic.h a b c) %
      (↑n : Int) =
    0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_pentagon

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma0_h' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma0_h

/--
info: ObeliskV6.Cocycles.Cyclic.lemma0_h (a b c : Fin 3) :
  ObeliskV6.Cocycles.Cyclic.h a b c = -((↑(↑a : Nat) : Int) * if (↑b : Nat) + (↑c : Nat) ≥ 3 then 1 else 0)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma0_h

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma0_pentagon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma0_pentagon

/--
info: ObeliskV6.Cocycles.Cyclic.lemma0_pentagon (a b c d : Fin 3) :
  (ObeliskV6.Cocycles.Cyclic.h b c d + ObeliskV6.Cocycles.Cyclic.h a (b + c) d + ObeliskV6.Cocycles.Cyclic.h a b c -
        (ObeliskV6.Cocycles.Cyclic.h (a + b) c d + ObeliskV6.Cocycles.Cyclic.h a b (c + d))) %
      3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma0_pentagon

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma0_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma0_loop

/--
info: ObeliskV6.Cocycles.Cyclic.lemma0_loop (a c : Fin 3) :
  (ObeliskV6.Cocycles.loop ObeliskV6.Cocycles.Cyclic.h a c + (↑(↑a : Nat) : Int) * (↑(↑c : Nat) : Int)) % 3 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma0_loop

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma0_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma0_not_coboundary

/--
info: ObeliskV6.Cocycles.Cyclic.lemma0_not_coboundary :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3), (ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma0_not_coboundary

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma5_h' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma5_h

/--
info: ObeliskV6.Cocycles.Cyclic.lemma5_h (a b c : Fin 2) :
  ObeliskV6.Cocycles.Cyclic.h a b c = -((↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma5_h

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma5_omega_mod2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma5_omega_mod2

/--
info: ObeliskV6.Cocycles.Cyclic.lemma5_omega_mod2 (a b c : Fin 2) :
  (ObeliskV6.Cocycles.Cyclic.h a b c - (↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int)) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma5_omega_mod2

/--
info: 'ObeliskV6.Cocycles.Cyclic.lemma5_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.lemma5_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.Cyclic.lemma5_not_coboundary_Q :
  ¬∃ (β : Fin 2 → Fin 2 → Rat),
      ∀ (a b c : Fin 2),
        ∃ (m : Int), (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / 2 - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.lemma5_not_coboundary_Q

/-! ## Cocycles: Lemma 0, the `ℤ/3` case — `ObeliskV6/Cocycles/Z3.lean` -/

/--
info: 'ObeliskV6.Cocycles.Z3.loop_explicit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.loop_explicit

/--
info: ObeliskV6.Cocycles.Z3.loop_explicit (f : Fin 3 → Fin 3 → Fin 3 → Int) (a c : Fin 3) :
  ObeliskV6.Cocycles.loop f a c = f a 0 c + f a 1 c + f a 2 c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.loop_explicit

/--
info: 'ObeliskV6.Cocycles.Z3.not_coboundary_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.not_coboundary_at

/--
info: ObeliskV6.Cocycles.Z3.not_coboundary_at (a c : Fin 3) (hac : (↑(↑a : Nat) : Int) * (↑(↑c : Nat) : Int) % 3 ≠ 0) :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (b : Fin 3), (ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.not_coboundary_at

/--
info: 'ObeliskV6.Cocycles.Z3.not_coboundary_QZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.not_coboundary_QZ

/--
info: ObeliskV6.Cocycles.Z3.not_coboundary_QZ :
  ¬∃ (β : Fin 3 → Fin 3 → Rat),
      ∀ (a b c : Fin 3),
        ∃ (z : Int), (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / 3 - ObeliskV6.Cocycles.cob β a b c = (↑z : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.not_coboundary_QZ
