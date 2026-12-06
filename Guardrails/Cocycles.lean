import ObeliskV6.Cocycles.Loop
import ObeliskV6.Cocycles.Cyclic
import ObeliskV6.Cocycles.Z3
import ObeliskV6.Cocycles.Z2xZ2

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

/-! ## Cocycles: a 4-cocycle on `ℤ/2 × ℤ/2` (Lemma 4) — `ObeliskV6/Cocycles/Z2xZ2.lean` -/

/--
info: @[reducible] def ObeliskV6.Cocycles.Z2xZ2.G : Type :=
Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.G

/--
info: def ObeliskV6.Cocycles.Z2xZ2.add : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (x y : ObeliskV6.Cocycles.Z2xZ2.G) => (x.fst ^^ y.fst, x.snd ^^ y.snd)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.add

/--
info: def ObeliskV6.Cocycles.Z2xZ2.zero : ObeliskV6.Cocycles.Z2xZ2.G :=
(false, false)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.zero

/--
info: def ObeliskV6.Cocycles.Z2xZ2.v : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.v

/--
info: def ObeliskV6.Cocycles.Z2xZ2.allG : List ObeliskV6.Cocycles.Z2xZ2.G :=
[(false, false), (false, true), (true, false), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.allG

/--
info: def ObeliskV6.Cocycles.Z2xZ2.pi : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.v a.fst * ObeliskV6.Cocycles.Z2xZ2.v b.snd * ObeliskV6.Cocycles.Z2xZ2.v c.snd *
    ObeliskV6.Cocycles.Z2xZ2.v d.snd
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.pi

/--
info: def ObeliskV6.Cocycles.Z2xZ2.d4 : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c d e - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e -
        f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e +
      f a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) -
    f a b c d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.d4

/--
info: def ObeliskV6.Cocycles.Z2xZ2.cob : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    β a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.cob

/--
info: def ObeliskV6.Cocycles.Z2xZ2.slant : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (g a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f g a b c - f a g b c + f a b g c - f a b c g
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.slant

/--
info: def ObeliskV6.Cocycles.Z2xZ2.J : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (g k : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.slant f g k ObeliskV6.Cocycles.Z2xZ2.zero k + ObeliskV6.Cocycles.Z2xZ2.slant f g k k k
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.J

/--
info: def ObeliskV6.Cocycles.Z2xZ2.cobQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    β a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.cobQ

/--
info: def ObeliskV6.Cocycles.Z2xZ2.slantQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (g a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f g a b c - f a g b c + f a b g c - f a b c g
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.slantQ

/--
info: def ObeliskV6.Cocycles.Z2xZ2.JQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (g k : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.slantQ f g k ObeliskV6.Cocycles.Z2xZ2.zero k + ObeliskV6.Cocycles.Z2xZ2.slantQ f g k k k
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.JQ

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_cocycle

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.d4 ObeliskV6.Cocycles.Z2xZ2.pi a b c d e % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_cocycle

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary
  (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) : ObeliskV6.Cocycles.Z2xZ2.J (ObeliskV6.Cocycles.Z2xZ2.cob β) g k = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_mod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_mod

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_mod
  (f f' :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) (h : ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G), (f a b c d - f' a b c d) % 2 = 0) :
  (ObeliskV6.Cocycles.Z2xZ2.J f g k - ObeliskV6.Cocycles.Z2xZ2.J f' g k) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_mod

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_pi' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_pi

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_pi :
  ObeliskV6.Cocycles.Z2xZ2.J ObeliskV6.Cocycles.Z2xZ2.pi (true, false) (false, true) % 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_pi

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        (ObeliskV6.Cocycles.Z2xZ2.pi a b c d - ObeliskV6.Cocycles.Z2xZ2.cob β a b c d) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary
  (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) : ObeliskV6.Cocycles.Z2xZ2.JQ (ObeliskV6.Cocycles.Z2xZ2.cobQ β) g k = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Cocycles.Z2xZ2.pi a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q
