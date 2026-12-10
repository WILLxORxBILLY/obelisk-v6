import ObeliskV6.Cocycles.Loop
import ObeliskV6.Cocycles.Cyclic
import ObeliskV6.Cocycles.Z3
import ObeliskV6.Cocycles.Z2xZ2
import ObeliskV6.Cocycles.BraidedZ2
import ObeliskV6.Cocycles.Hexagon
import ObeliskV6.Cocycles.SymmetricZ2
import ObeliskV6.Cocycles.OrderThree
import ObeliskV6.Cocycles.SpinRing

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

/--
info: def ObeliskV6.Cocycles.Z3.relabel : Fin 3 → (Fin 3 → Fin 3 → Fin 3 → Int) → Fin 3 → Fin 3 → Fin 3 → Int :=
fun (k : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → Int) (a b c : Fin 3) => f (k * a) (k * b) (k * c)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z3.relabel

/--
info: 'ObeliskV6.Cocycles.Z3.three_dvd_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: ObeliskV6.Cocycles.Z3.three_dvd_loop (g : Fin 3 → Fin 3 → Fin 3 → Int) (β : Fin 3 → Fin 3 → Int) (a c : Fin 3)
  (hβ : ∀ (b : Fin 3), (g a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0) : 3 ∣ ObeliskV6.Cocycles.loop g a c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_relabelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_relabelling (k : Fin 3) (hk : k ≠ 0) :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Z3.relabel k ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c -
              ObeliskV6.Cocycles.cob β a b c) %
            3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_cohomologous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_cohomologous

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_cohomologous :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_cohomologous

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

/-! ## Cocycles: `h` on `ℤ/3` admits no braiding (Lemma 10) — `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.w : Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (a b c : Fin 3) => (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / 3
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.w

/--
info: def ObeliskV6.Cocycles.Hexagon.H1 : (Fin 3 → Fin 3 → Rat) → Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) =>
  ObeliskV6.Cocycles.Hexagon.w b d a + c a (b + d) + ObeliskV6.Cocycles.Hexagon.w a b d - c a b -
      ObeliskV6.Cocycles.Hexagon.w b a d -
    c a d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H1

/--
info: def ObeliskV6.Cocycles.Hexagon.H2 : (Fin 3 → Fin 3 → Rat) → Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) =>
  -ObeliskV6.Cocycles.Hexagon.w d a b + c (a + b) d - ObeliskV6.Cocycles.Hexagon.w a b d - c a d +
      ObeliskV6.Cocycles.Hexagon.w a d b -
    c b d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H2

/--
info: def ObeliskV6.Cocycles.Hexagon.om2 : Fin 2 → Fin 2 → Fin 2 → Int :=
fun (a b c : Fin 2) => 4 * ((↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.om2

/--
info: def ObeliskV6.Cocycles.Hexagon.hex2 : Int → Bool :=
fun (t : Int) =>
  [0, 1].all fun (a : Fin 2) =>
    [0, 1].all fun (b : Fin 2) =>
      [0, 1].all fun (d : Fin 2) =>
        (ObeliskV6.Cocycles.Hexagon.om2 b d a + t * (↑(↑a : Nat) : Int) * (↑(↑(b + d) : Nat) : Int) +
                  ObeliskV6.Cocycles.Hexagon.om2 a b d -
                (t * (↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) + ObeliskV6.Cocycles.Hexagon.om2 b a d +
                  t * (↑(↑a : Nat) : Int) * (↑(↑d : Nat) : Int))) %
              8 ==
            0 &&
          (-ObeliskV6.Cocycles.Hexagon.om2 d a b + t * (↑(↑(a + b) : Nat) : Int) * (↑(↑d : Nat) : Int) -
                  ObeliskV6.Cocycles.Hexagon.om2 a b d -
                (t * (↑(↑a : Nat) : Int) * (↑(↑d : Nat) : Int) - ObeliskV6.Cocycles.Hexagon.om2 a d b +
                  t * (↑(↑b : Nat) : Int) * (↑(↑d : Nat) : Int))) %
              8 ==
            0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.hex2

/--
info: def ObeliskV6.Cocycles.Hexagon.omN : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n w a b c : Nat) => 2 * (↑n : Int) * (↑w : Int) * (↑a : Int) * if b + c ≥ n then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.omN

/--
info: def ObeliskV6.Cocycles.Hexagon.hexN : Nat → Nat → Nat → Bool :=
fun (n w t : Nat) =>
  have M := 2 * (↑n : Int) * (↑n : Int);
  (List.range n).all fun (a : Nat) =>
    (List.range n).all fun (b : Nat) =>
      (List.range n).all fun (d : Nat) =>
        (ObeliskV6.Cocycles.Hexagon.omN n w b d a + (↑t : Int) * (↑a : Int) * (((↑b : Int) + (↑d : Int)) % (↑n : Int)) +
                  ObeliskV6.Cocycles.Hexagon.omN n w a b d -
                ((↑t : Int) * (↑a : Int) * (↑b : Int) + ObeliskV6.Cocycles.Hexagon.omN n w b a d +
                  (↑t : Int) * (↑a : Int) * (↑d : Int))) %
              M ==
            0 &&
          (-ObeliskV6.Cocycles.Hexagon.omN n w d a b +
                    (↑t : Int) * (((↑a : Int) + (↑b : Int)) % (↑n : Int)) * (↑d : Int) -
                  ObeliskV6.Cocycles.Hexagon.omN n w a b d -
                ((↑t : Int) * (↑a : Int) * (↑d : Int) - ObeliskV6.Cocycles.Hexagon.omN n w a d b +
                  (↑t : Int) * (↑b : Int) * (↑d : Int))) %
              M ==
            0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.hexN

/--
info: def ObeliskV6.Cocycles.Hexagon.ansatz : Nat → List (Nat × Nat) :=
fun (n : Nat) =>
  List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.Hexagon.hexN n p.fst p.snd)
    (List.flatMap (fun (w : Nat) => List.map (fun (t : Nat) => (w, t)) (List.range (2 * n * n))) (List.range n))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.ansatz

/--
info: 'ObeliskV6.Cocycles.Hexagon.no_braiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.no_braiding

/--
info: ObeliskV6.Cocycles.Hexagon.no_braiding :
  ¬∃ (c : Fin 3 → Fin 3 → Rat),
      (∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1 c a b d = (↑m : Rat)) ∧
        ∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2 c a b d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.no_braiding

/--
info: 'ObeliskV6.Cocycles.Hexagon.z2_twisted_braids' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.z2_twisted_braids

/--
info: ObeliskV6.Cocycles.Hexagon.z2_twisted_braids :
  List.filter ObeliskV6.Cocycles.Hexagon.hex2 [0, 1, 2, 3, 4, 5, 6, 7] = [2, 6]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.z2_twisted_braids

/--
info: 'ObeliskV6.Cocycles.Hexagon.ansatz_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.ansatz_table

/--
info: ObeliskV6.Cocycles.Hexagon.ansatz_table :
  List.map (fun (n : Nat) => (ObeliskV6.Cocycles.Hexagon.ansatz n).length) [1, 2, 3, 4, 5] = [2, 4, 3, 8, 5] ∧
    ([1, 3, 5].all fun (n : Nat) => (ObeliskV6.Cocycles.Hexagon.ansatz n).all fun (p : Nat × Nat) => p.fst == 0) =
        true ∧
      (List.filter (fun (p : Nat × Nat) => p.fst == 2) (ObeliskV6.Cocycles.Hexagon.ansatz 4)).length = 4
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.ansatz_table

/-! ## `ObeliskV6/Cocycles/SymmetricZ2.lean` -/

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.bExp : Nat → Nat :=
fun (t : Nat) => (8 - 2 * t % 8) % 8
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.bExp

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.symmetric : Nat × Nat → Bool :=
fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.symmetric

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_two :
  List.filter ObeliskV6.Cocycles.SymmetricZ2.symmetric ObeliskV6.Cocycles.BraidedZ2.sols = [(0, 0), (0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two :
  List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p) ObeliskV6.Cocycles.BraidedZ2.sols =
    [(1, 2), (1, 6)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign :
  ((List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p)
          ObeliskV6.Cocycles.BraidedZ2.sols).all
      fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.SymmetricZ2.symmetric p == ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion :
  List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.symmetric p && p.snd % 8 == 4)
      ObeliskV6.Cocycles.BraidedZ2.sols =
    [(0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.kappa : Fin 2 → Fin 2 → Fin 2 :=
fun (a b : Fin 2) => a * b
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.kappa

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.cob1 : (Fin 2 → Fin 2) → Fin 2 → Fin 2 → Fin 2 :=
fun (c : Fin 2 → Fin 2) (a b : Fin 2) => c a + c b - c (a + b)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.cob1

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy (x y : Fin 2) :
  ¬∀ (a b : Fin 2),
      ObeliskV6.Cocycles.SymmetricZ2.cob1 (fun (g : Fin 2) => if g = 0 then x else y) a b =
        ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary (c : Fin 2 → Fin 2) :
  ¬∀ (a b : Fin 2), ObeliskV6.Cocycles.SymmetricZ2.cob1 c a b = ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary

/-! ## `ObeliskV6/Cocycles/Loop.lean` -/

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

/-! ## `ObeliskV6/Cocycles/Cyclic.lean` -/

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
info: 'ObeliskV6.Cocycles.Cyclic.div_ind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.div_ind

/--
info: ObeliskV6.Cocycles.Cyclic.div_ind (n x : Nat) (hn : 0 < n) (hx : x < 2 * n) : x / n = if n ≤ x then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.div_ind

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
info: 'ObeliskV6.Cocycles.Cyclic.pent_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.pent_alg

/--
info: ObeliskV6.Cocycles.Cyclic.pent_alg (a b n M Qab Qcd Qbc X1 X2 : Int) (h1 : Qbc + X1 = Qcd + X2)
  (h2 : M + n * Qab = a + b) : -(b * Qcd) - -(M * Qcd) + -(a * X1) - -(a * X2) + -(a * Qbc) = -(n * Qab * Qcd)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.pent_alg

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

/-! ## `ObeliskV6/Cocycles/Z3.lean` -/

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

/--
info: def ObeliskV6.Cocycles.Z3.relabel : Fin 3 → (Fin 3 → Fin 3 → Fin 3 → Int) → Fin 3 → Fin 3 → Fin 3 → Int :=
fun (k : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → Int) (a b c : Fin 3) => f (k * a) (k * b) (k * c)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z3.relabel

/--
info: 'ObeliskV6.Cocycles.Z3.three_dvd_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: ObeliskV6.Cocycles.Z3.three_dvd_loop (g : Fin 3 → Fin 3 → Fin 3 → Int) (β : Fin 3 → Fin 3 → Int) (a c : Fin 3)
  (hβ : ∀ (b : Fin 3), (g a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0) : 3 ∣ ObeliskV6.Cocycles.loop g a c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_relabelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_relabelling (k : Fin 3) (hk : k ≠ 0) :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Z3.relabel k ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c -
              ObeliskV6.Cocycles.cob β a b c) %
            3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_cohomologous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_cohomologous

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_cohomologous :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_cohomologous

/-! ## `ObeliskV6/Cocycles/Z2xZ2.lean` -/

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

/-! ## `ObeliskV6/Cocycles/BraidedZ2.lean` -/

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
info: def ObeliskV6.Cocycles.BraidedZ2.plain : Nat × Nat → Bool :=
fun (p : Nat × Nat) => p.snd % 4 == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.plain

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
info: def ObeliskV6.Cocycles.BraidedZ2.ω : Fin 2 → Fin 2 → Fin 2 → Int :=
fun (a b c : Fin 2) => (↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.ω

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
info: def ObeliskV6.Cocycles.BraidedZ2.swap : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => ((p.fst + 1) % 2, (p.snd + 2) % 8)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.swap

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
info: def ObeliskV6.Cocycles.BraidedZ2.swap6 : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => ((p.fst + 1) % 2, (p.snd + 6) % 8)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.BraidedZ2.swap6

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

/-! ## `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.w : Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (a b c : Fin 3) => (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / 3
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.w

/--
info: def ObeliskV6.Cocycles.Hexagon.H1 : (Fin 3 → Fin 3 → Rat) → Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) =>
  ObeliskV6.Cocycles.Hexagon.w b d a + c a (b + d) + ObeliskV6.Cocycles.Hexagon.w a b d - c a b -
      ObeliskV6.Cocycles.Hexagon.w b a d -
    c a d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H1

/--
info: def ObeliskV6.Cocycles.Hexagon.H2 : (Fin 3 → Fin 3 → Rat) → Fin 3 → Fin 3 → Fin 3 → Rat :=
fun (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) =>
  -ObeliskV6.Cocycles.Hexagon.w d a b + c (a + b) d - ObeliskV6.Cocycles.Hexagon.w a b d - c a d +
      ObeliskV6.Cocycles.Hexagon.w a d b -
    c b d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H2

/--
info: 'ObeliskV6.Cocycles.Hexagon.no_braiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.no_braiding

/--
info: ObeliskV6.Cocycles.Hexagon.no_braiding :
  ¬∃ (c : Fin 3 → Fin 3 → Rat),
      (∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1 c a b d = (↑m : Rat)) ∧
        ∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2 c a b d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.no_braiding

/--
info: def ObeliskV6.Cocycles.Hexagon.om2 : Fin 2 → Fin 2 → Fin 2 → Int :=
fun (a b c : Fin 2) => 4 * ((↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) * (↑(↑c : Nat) : Int))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.om2

/--
info: def ObeliskV6.Cocycles.Hexagon.hex2 : Int → Bool :=
fun (t : Int) =>
  [0, 1].all fun (a : Fin 2) =>
    [0, 1].all fun (b : Fin 2) =>
      [0, 1].all fun (d : Fin 2) =>
        (ObeliskV6.Cocycles.Hexagon.om2 b d a + t * (↑(↑a : Nat) : Int) * (↑(↑(b + d) : Nat) : Int) +
                  ObeliskV6.Cocycles.Hexagon.om2 a b d -
                (t * (↑(↑a : Nat) : Int) * (↑(↑b : Nat) : Int) + ObeliskV6.Cocycles.Hexagon.om2 b a d +
                  t * (↑(↑a : Nat) : Int) * (↑(↑d : Nat) : Int))) %
              8 ==
            0 &&
          (-ObeliskV6.Cocycles.Hexagon.om2 d a b + t * (↑(↑(a + b) : Nat) : Int) * (↑(↑d : Nat) : Int) -
                  ObeliskV6.Cocycles.Hexagon.om2 a b d -
                (t * (↑(↑a : Nat) : Int) * (↑(↑d : Nat) : Int) - ObeliskV6.Cocycles.Hexagon.om2 a d b +
                  t * (↑(↑b : Nat) : Int) * (↑(↑d : Nat) : Int))) %
              8 ==
            0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.hex2

/--
info: 'ObeliskV6.Cocycles.Hexagon.z2_twisted_braids' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.z2_twisted_braids

/--
info: ObeliskV6.Cocycles.Hexagon.z2_twisted_braids :
  List.filter ObeliskV6.Cocycles.Hexagon.hex2 [0, 1, 2, 3, 4, 5, 6, 7] = [2, 6]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.z2_twisted_braids

/--
info: def ObeliskV6.Cocycles.Hexagon.omN : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n w a b c : Nat) => 2 * (↑n : Int) * (↑w : Int) * (↑a : Int) * if b + c ≥ n then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.omN

/--
info: def ObeliskV6.Cocycles.Hexagon.hexN : Nat → Nat → Nat → Bool :=
fun (n w t : Nat) =>
  have M := 2 * (↑n : Int) * (↑n : Int);
  (List.range n).all fun (a : Nat) =>
    (List.range n).all fun (b : Nat) =>
      (List.range n).all fun (d : Nat) =>
        (ObeliskV6.Cocycles.Hexagon.omN n w b d a + (↑t : Int) * (↑a : Int) * (((↑b : Int) + (↑d : Int)) % (↑n : Int)) +
                  ObeliskV6.Cocycles.Hexagon.omN n w a b d -
                ((↑t : Int) * (↑a : Int) * (↑b : Int) + ObeliskV6.Cocycles.Hexagon.omN n w b a d +
                  (↑t : Int) * (↑a : Int) * (↑d : Int))) %
              M ==
            0 &&
          (-ObeliskV6.Cocycles.Hexagon.omN n w d a b +
                    (↑t : Int) * (((↑a : Int) + (↑b : Int)) % (↑n : Int)) * (↑d : Int) -
                  ObeliskV6.Cocycles.Hexagon.omN n w a b d -
                ((↑t : Int) * (↑a : Int) * (↑d : Int) - ObeliskV6.Cocycles.Hexagon.omN n w a d b +
                  (↑t : Int) * (↑b : Int) * (↑d : Int))) %
              M ==
            0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.hexN

/--
info: def ObeliskV6.Cocycles.Hexagon.ansatz : Nat → List (Nat × Nat) :=
fun (n : Nat) =>
  List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.Hexagon.hexN n p.fst p.snd)
    (List.flatMap (fun (w : Nat) => List.map (fun (t : Nat) => (w, t)) (List.range (2 * n * n))) (List.range n))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.ansatz

/--
info: 'ObeliskV6.Cocycles.Hexagon.ansatz_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.ansatz_table

/--
info: ObeliskV6.Cocycles.Hexagon.ansatz_table :
  List.map (fun (n : Nat) => (ObeliskV6.Cocycles.Hexagon.ansatz n).length) [1, 2, 3, 4, 5] = [2, 4, 3, 8, 5] ∧
    ([1, 3, 5].all fun (n : Nat) => (ObeliskV6.Cocycles.Hexagon.ansatz n).all fun (p : Nat × Nat) => p.fst == 0) =
        true ∧
      (List.filter (fun (p : Nat × Nat) => p.fst == 2) (ObeliskV6.Cocycles.Hexagon.ansatz 4)).length = 4
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.ansatz_table

/-! ## `ObeliskV6/Cocycles/SymmetricZ2.lean` -/

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.bExp : Nat → Nat :=
fun (t : Nat) => (8 - 2 * t % 8) % 8
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.bExp

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.symmetric : Nat × Nat → Bool :=
fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.symmetric

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_two :
  List.filter ObeliskV6.Cocycles.SymmetricZ2.symmetric ObeliskV6.Cocycles.BraidedZ2.sols = [(0, 0), (0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two :
  List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p) ObeliskV6.Cocycles.BraidedZ2.sols =
    [(1, 2), (1, 6)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_two

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign :
  ((List.filter (fun (p : Nat × Nat) => !ObeliskV6.Cocycles.SymmetricZ2.symmetric p)
          ObeliskV6.Cocycles.BraidedZ2.sols).all
      fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.bExp p.snd == 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.nondegenerate_sign

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain :
  (ObeliskV6.Cocycles.BraidedZ2.sols.all fun (p : Nat × Nat) =>
      ObeliskV6.Cocycles.SymmetricZ2.symmetric p == ObeliskV6.Cocycles.BraidedZ2.plain p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.symmetric_iff_plain

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion :
  List.filter (fun (p : Nat × Nat) => ObeliskV6.Cocycles.SymmetricZ2.symmetric p && p.snd % 8 == 4)
      ObeliskV6.Cocycles.BraidedZ2.sols =
    [(0, 4)]
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.one_symmetric_fermion

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.kappa : Fin 2 → Fin 2 → Fin 2 :=
fun (a b : Fin 2) => a * b
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.kappa

/--
info: def ObeliskV6.Cocycles.SymmetricZ2.cob1 : (Fin 2 → Fin 2) → Fin 2 → Fin 2 → Fin 2 :=
fun (c : Fin 2 → Fin 2) (a b : Fin 2) => c a + c b - c (a + b)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SymmetricZ2.cob1

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy (x y : Fin 2) :
  ¬∀ (a b : Fin 2),
      ObeliskV6.Cocycles.SymmetricZ2.cob1 (fun (g : Fin 2) => if g = 0 then x else y) a b =
        ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary_xy

/--
info: 'ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary

/--
info: ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary (c : Fin 2 → Fin 2) :
  ¬∀ (a b : Fin 2), ObeliskV6.Cocycles.SymmetricZ2.cob1 c a b = ObeliskV6.Cocycles.SymmetricZ2.kappa a b
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SymmetricZ2.kappa_not_coboundary

/-! ## `ObeliskV6/Cocycles/OrderThree.lean` -/

/--
info: def ObeliskV6.Cocycles.OrderThree.par : Bool → Bool → Bool → Int :=
fun (a b c : Bool) => if (a ^^ b ^^ c) = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.par

/--
info: 'ObeliskV6.Cocycles.OrderThree.pairwise_kernel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.pairwise_kernel

/--
info: ObeliskV6.Cocycles.OrderThree.pairwise_kernel (f : Bool → Bool → Bool → Int)
  (h12 : ∀ (a b : Bool), f a b false + f a b true = 0) (h13 : ∀ (a c : Bool), f a false c + f a true c = 0)
  (h23 : ∀ (b c : Bool), f false b c + f true b c = 0) (a b c : Bool) :
  f a b c = ObeliskV6.Cocycles.OrderThree.par a b c * f false false false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.pairwise_kernel

/--
info: 'ObeliskV6.Cocycles.OrderThree.parity_in_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.parity_in_kernel

/--
info: ObeliskV6.Cocycles.OrderThree.parity_in_kernel :
  (∀ (a b : Bool), ObeliskV6.Cocycles.OrderThree.par a b false + ObeliskV6.Cocycles.OrderThree.par a b true = 0) ∧
    (∀ (a c : Bool), ObeliskV6.Cocycles.OrderThree.par a false c + ObeliskV6.Cocycles.OrderThree.par a true c = 0) ∧
      ∀ (b c : Bool), ObeliskV6.Cocycles.OrderThree.par false b c + ObeliskV6.Cocycles.OrderThree.par true b c = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.parity_in_kernel

/--
info: def ObeliskV6.Cocycles.OrderThree.uniform : Bool → Bool → Bool → Nat :=
fun (x x_1 x_2 : Bool) => 1
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.uniform

/--
info: def ObeliskV6.Cocycles.OrderThree.xorW : Bool → Bool → Bool → Nat :=
fun (a b c : Bool) => if (c == (a ^^ b)) = true then 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.xorW

/--
info: 'ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind

/--
info: ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind :
  (∀ (a b : Bool),
      ObeliskV6.Cocycles.OrderThree.uniform a b false + ObeliskV6.Cocycles.OrderThree.uniform a b true =
        ObeliskV6.Cocycles.OrderThree.xorW a b false + ObeliskV6.Cocycles.OrderThree.xorW a b true) ∧
    (∀ (a c : Bool),
        ObeliskV6.Cocycles.OrderThree.uniform a false c + ObeliskV6.Cocycles.OrderThree.uniform a true c =
          ObeliskV6.Cocycles.OrderThree.xorW a false c + ObeliskV6.Cocycles.OrderThree.xorW a true c) ∧
      ∀ (b c : Bool),
        ObeliskV6.Cocycles.OrderThree.uniform false b c + ObeliskV6.Cocycles.OrderThree.uniform true b c =
          ObeliskV6.Cocycles.OrderThree.xorW false b c + ObeliskV6.Cocycles.OrderThree.xorW true b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind

/--
info: 'ObeliskV6.Cocycles.OrderThree.xor_triple_differs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.xor_triple_differs

/--
info: ObeliskV6.Cocycles.OrderThree.xor_triple_differs :
  ObeliskV6.Cocycles.OrderThree.uniform false false true ≠ ObeliskV6.Cocycles.OrderThree.xorW false false true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.xor_triple_differs

/--
info: def ObeliskV6.Cocycles.OrderThree.chi : Bool → Bool → Bool → Bool :=
fun (c12 c23 c31 : Bool) => c12 ^^ c23 ^^ c31
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.chi

/--
info: def ObeliskV6.Cocycles.OrderThree.flip : Bool → Bool → Bool → Bool :=
fun (gi gj c : Bool) => c ^^ gi ^^ gj
-/
#guard_msgs in
#print ObeliskV6.Cocycles.OrderThree.flip

/--
info: 'ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant

/--
info: ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant (g1 g2 g3 c12 c23 c31 : Bool) :
  ObeliskV6.Cocycles.OrderThree.chi (ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12)
      (ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23) (ObeliskV6.Cocycles.OrderThree.flip g3 g1 c31) =
    ObeliskV6.Cocycles.OrderThree.chi c12 c23 c31
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.chi_gauge_invariant

/--
info: 'ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial

/--
info: ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial (c12 c23 : Bool) :
  ∃ (g1 : Bool),
    ∃ (g2 : Bool),
      ∃ (g3 : Bool),
        ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12 = false ∧ ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23 = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.tree_gauges_trivial

/--
info: 'ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial

/--
info: ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial (c12 c23 c31 : Bool) :
  ObeliskV6.Cocycles.OrderThree.chi c12 c23 c31 = true →
    ¬∃ (g1 : Bool),
        ∃ (g2 : Bool),
          ∃ (g3 : Bool),
            ObeliskV6.Cocycles.OrderThree.flip g1 g2 c12 = false ∧
              ObeliskV6.Cocycles.OrderThree.flip g2 g3 c23 = false ∧
                ObeliskV6.Cocycles.OrderThree.flip g3 g1 c31 = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.OrderThree.frustrated_not_trivial

/-! ## ObeliskV6.Cocycles.Cyclic — `ObeliskV6/Cocycles/Cyclic.lean` -/

/--
info: def ObeliskV6.Cocycles.Cyclic.relabel : {n : Nat} → Nat → (Fin n → Fin n → Fin n → Int) → Fin n → Fin n → Fin n → Int :=
fun {n : Nat} (k : Nat) (f : Fin n → Fin n → Fin n → Int) (a b c : Fin n) =>
  have hn := ⋯;
  f ⟨k * (↑a : Nat) % n, ⋯⟩ ⟨k * (↑b : Nat) % n, ⋯⟩ ⟨k * (↑c : Nat) % n, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Cyclic.relabel

/--
info: def ObeliskV6.Cocycles.Cyclic.betaRelabel : {n : Nat} → Nat → Fin n → Fin n → Int :=
fun {n : Nat} (k : Nat) (x y : Fin n) => -((↑k : Int) * (↑(↑x : Nat) : Int) * (↑(k * (↑y : Nat) / n) : Int))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Cyclic.betaRelabel

/--
info: 'ObeliskV6.Cocycles.Cyclic.carry_mul_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.carry_mul_identity

/--
info: ObeliskV6.Cocycles.Cyclic.carry_mul_identity (n k b c : Nat) (hn : 0 < n) :
  ObeliskV6.Cocycles.Cyclic.Q n (k * b % n) (k * c % n) + k * b / n + k * c / n =
    k * ObeliskV6.Cocycles.Cyclic.Q n b c + k * ((b + c) % n) / n
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.carry_mul_identity

/--
info: 'ObeliskV6.Cocycles.Cyclic.relabel_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.relabel_alg

/--
info: ObeliskV6.Cocycles.Cyclic.relabel_alg (n k a b kaMod kaDiv abMod abDiv Qk Qbc kbDiv kcDiv kabDiv : Int)
  (hcarry : Qk + kbDiv + kcDiv = k * Qbc + kabDiv) (hka : kaMod + n * kaDiv = k * a) (hab : abMod + n * abDiv = a + b) :
  -(kaMod * Qk) -
      (k * k * -(a * Qbc) + (-(k * b * kcDiv) - -(k * abMod * kcDiv) + -(k * a * kabDiv) - -(k * a * kbDiv))) =
    n * (kaDiv * Qk + k * abDiv * kcDiv)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.relabel_alg

/--
info: 'ObeliskV6.Cocycles.Cyclic.relabel_h_cohomologous_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.relabel_h_cohomologous_sq

/--
info: ObeliskV6.Cocycles.Cyclic.relabel_h_cohomologous_sq {n : Nat} (k : Nat) (a b c : Fin n) :
  (ObeliskV6.Cocycles.Cyclic.relabel k ObeliskV6.Cocycles.Cyclic.h a b c -
        ((↑k : Int) * (↑k : Int) * ObeliskV6.Cocycles.Cyclic.h a b c +
          ObeliskV6.Cocycles.cob (ObeliskV6.Cocycles.Cyclic.betaRelabel k) a b c)) %
      (↑n : Int) =
    0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.relabel_h_cohomologous_sq

/--
info: 'ObeliskV6.Cocycles.Cyclic.h_order_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.h_order_exact

/--
info: ObeliskV6.Cocycles.Cyclic.h_order_exact {n : Nat} (hn : 0 < n) (m : Int) :
  (∃ (β : Fin n → Fin n → Int),
      ∀ (a b c : Fin n), (m * ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % (↑n : Int) = 0) ↔
    (↑n : Int) ∣ m
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.h_order_exact

/--
info: 'ObeliskV6.Cocycles.Cyclic.relabel_neg_h_iff_sq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.relabel_neg_h_iff_sq_neg_one

/--
info: ObeliskV6.Cocycles.Cyclic.relabel_neg_h_iff_sq_neg_one {n : Nat} (hn : 0 < n) (k : Nat) :
  (∃ (β : Fin n → Fin n → Int),
      ∀ (a b c : Fin n),
        (ObeliskV6.Cocycles.Cyclic.relabel k ObeliskV6.Cocycles.Cyclic.h a b c -
              (-ObeliskV6.Cocycles.Cyclic.h a b c + ObeliskV6.Cocycles.cob β a b c)) %
            (↑n : Int) =
          0) ↔
    (k * k + 1) % n = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.relabel_neg_h_iff_sq_neg_one

/--
info: 'ObeliskV6.Cocycles.Cyclic.chiral_iff_no_sqrt_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Cyclic.chiral_iff_no_sqrt_neg_one

/--
info: ObeliskV6.Cocycles.Cyclic.chiral_iff_no_sqrt_neg_one {n : Nat} (hn : 0 < n) :
  (∀ (k : Nat),
      ¬∃ (β : Fin n → Fin n → Int),
          ∀ (a b c : Fin n),
            (ObeliskV6.Cocycles.Cyclic.relabel k ObeliskV6.Cocycles.Cyclic.h a b c -
                  (-ObeliskV6.Cocycles.Cyclic.h a b c + ObeliskV6.Cocycles.cob β a b c)) %
                (↑n : Int) =
              0) ↔
    ∀ (k : Nat), k < n → (k * k + 1) % n ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Cyclic.chiral_iff_no_sqrt_neg_one

/-! ## ObeliskV6.Cocycles.Hexagon — `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.wN : {n : Nat} → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (a b c : Fin n) => (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.wN

/--
info: def ObeliskV6.Cocycles.Hexagon.H1N : {n : Nat} → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  ObeliskV6.Cocycles.Hexagon.wN b d a + c a (b + d) + ObeliskV6.Cocycles.Hexagon.wN a b d - c a b -
      ObeliskV6.Cocycles.Hexagon.wN b a d -
    c a d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H1N

/--
info: def ObeliskV6.Cocycles.Hexagon.H2N : {n : Nat} → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  -ObeliskV6.Cocycles.Hexagon.wN d a b + c (a + b) d - ObeliskV6.Cocycles.Hexagon.wN a b d - c a d +
      ObeliskV6.Cocycles.Hexagon.wN a d b -
    c b d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H2N

/--
info: 'ObeliskV6.Cocycles.Hexagon.wN_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.wN_eq

/--
info: ObeliskV6.Cocycles.Hexagon.wN_eq {n : Nat} (a b d : Fin n) :
  ObeliskV6.Cocycles.Hexagon.wN a b d = -((↑(↑a : Nat) : Rat) * (↑(((↑b : Nat) + (↑d : Nat)) / n) : Rat)) / (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.wN_eq

/--
info: 'ObeliskV6.Cocycles.Hexagon.fin_add_mk' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.fin_add_mk

/--
info: ObeliskV6.Cocycles.Hexagon.fin_add_mk {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) (hab : a + b < n) :
  ⟨a, ha⟩ + ⟨b, hb⟩ = ⟨a + b, hab⟩
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.fin_add_mk

/--
info: 'ObeliskV6.Cocycles.Hexagon.fin_add_wrap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.fin_add_wrap

/--
info: ObeliskV6.Cocycles.Hexagon.fin_add_wrap {n : Nat} (ha : n - 1 < n) (hb : 1 < n) : ⟨n - 1, ha⟩ + ⟨1, hb⟩ = ⟨0, ⋯⟩
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.fin_add_wrap

/--
info: 'ObeliskV6.Cocycles.Hexagon.two_ne_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.two_ne_mul

/--
info: ObeliskV6.Cocycles.Hexagon.two_ne_mul (n : Nat) (hn : 3 ≤ n) (K : Int) : 2 ≠ (↑n : Int) * K
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.two_ne_mul

/--
info: 'ObeliskV6.Cocycles.Hexagon.no_braiding_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.no_braiding_all

/--
info: ObeliskV6.Cocycles.Hexagon.no_braiding_all (n : Nat) (hn : 3 ≤ n) :
  ¬∃ (c : Fin n → Fin n → Rat),
      (∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1N c a b d = (↑m : Rat)) ∧
        ∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2N c a b d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.no_braiding_all

/--
info: 'ObeliskV6.Cocycles.Hexagon.wN_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.wN_three

/--
info: ObeliskV6.Cocycles.Hexagon.wN_three (a b c : Fin 3) :
  ObeliskV6.Cocycles.Hexagon.wN a b c = ObeliskV6.Cocycles.Hexagon.w a b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.wN_three

/--
info: 'ObeliskV6.Cocycles.Hexagon.no_braiding_from_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.no_braiding_from_all

/--
info: ObeliskV6.Cocycles.Hexagon.no_braiding_from_all :
  ¬∃ (c : Fin 3 → Fin 3 → Rat),
      (∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1 c a b d = (↑m : Rat)) ∧
        ∀ (a b d : Fin 3), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2 c a b d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.no_braiding_from_all

/-! ## ObeliskV6.Cocycles.Hexagon — `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.wK : {n : Nat} → Int → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (k : Int) (a b c : Fin n) => (↑(k * ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.wK

/--
info: def ObeliskV6.Cocycles.Hexagon.H1K : {n : Nat} → Int → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (k : Int) (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  ObeliskV6.Cocycles.Hexagon.wK k b d a + c a (b + d) + ObeliskV6.Cocycles.Hexagon.wK k a b d - c a b -
      ObeliskV6.Cocycles.Hexagon.wK k b a d -
    c a d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H1K

/--
info: def ObeliskV6.Cocycles.Hexagon.H2K : {n : Nat} → Int → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (k : Int) (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  -ObeliskV6.Cocycles.Hexagon.wK k d a b + c (a + b) d - ObeliskV6.Cocycles.Hexagon.wK k a b d - c a d +
      ObeliskV6.Cocycles.Hexagon.wK k a d b -
    c b d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H2K

/--
info: def ObeliskV6.Cocycles.Hexagon.Braids : Nat → Int → Prop :=
fun (n : Nat) (k : Int) =>
  ∃ (c : Fin n → Fin n → Rat),
    (∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1K k c a b d = (↑m : Rat)) ∧
      ∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2K k c a b d = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.Braids

/--
info: 'ObeliskV6.Cocycles.Hexagon.wK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.wK_eq

/--
info: ObeliskV6.Cocycles.Hexagon.wK_eq {n : Nat} (k : Int) (a b d : Fin n) :
  ObeliskV6.Cocycles.Hexagon.wK k a b d =
    -((↑k : Rat) * (↑(↑a : Nat) : Rat) * (↑(((↑b : Nat) + (↑d : Nat)) / n) : Rat)) / (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.wK_eq

/--
info: 'ObeliskV6.Cocycles.Hexagon.val_add_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.val_add_cast

/--
info: ObeliskV6.Cocycles.Hexagon.val_add_cast {n : Nat} (a b : Fin n) :
  (↑(↑(a + b) : Nat) : Rat) =
    (↑(↑a : Nat) : Rat) + (↑(↑b : Nat) : Rat) - (↑n : Rat) * (↑(((↑a : Nat) + (↑b : Nat)) / n) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.val_add_cast

/--
info: 'ObeliskV6.Cocycles.Hexagon.braids_only_if' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braids_only_if

/--
info: ObeliskV6.Cocycles.Hexagon.braids_only_if (n : Nat) (hn : 0 < n) (k : Int)
  (hb : ObeliskV6.Cocycles.Hexagon.Braids n k) : (↑n : Int) ∣ 2 * k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braids_only_if

/--
info: 'ObeliskV6.Cocycles.Hexagon.braids_if' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braids_if

/--
info: ObeliskV6.Cocycles.Hexagon.braids_if (n : Nat) (hn : 0 < n) (k : Int) (hd : (↑n : Int) ∣ 2 * k) :
  ObeliskV6.Cocycles.Hexagon.Braids n k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braids_if

/--
info: 'ObeliskV6.Cocycles.Hexagon.braids_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braids_iff

/--
info: ObeliskV6.Cocycles.Hexagon.braids_iff (n : Nat) (hn : 0 < n) (k : Int) :
  ObeliskV6.Cocycles.Hexagon.Braids n k ↔ (↑n : Int) ∣ 2 * k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braids_iff

/--
info: 'ObeliskV6.Cocycles.Hexagon.wK_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.wK_one

/--
info: ObeliskV6.Cocycles.Hexagon.wK_one {n : Nat} (a b c : Fin n) :
  ObeliskV6.Cocycles.Hexagon.wK 1 a b c = ObeliskV6.Cocycles.Hexagon.wN a b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.wK_one

/-! ## ObeliskV6.Cocycles.Hexagon — `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.H1G : {n : Nat} →
  (Fin n → Fin n → Fin n → Rat) → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  ω b d a + c a (b + d) + ω a b d - c a b - ω b a d - c a d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H1G

/--
info: def ObeliskV6.Cocycles.Hexagon.H2G : {n : Nat} →
  (Fin n → Fin n → Fin n → Rat) → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) (c : Fin n → Fin n → Rat) (a b d : Fin n) =>
  -ω d a b + c (a + b) d - ω a b d - c a d + ω a d b - c b d
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.H2G

/--
info: def ObeliskV6.Cocycles.Hexagon.BraidsG : {n : Nat} → (Fin n → Fin n → Fin n → Rat) → Prop :=
fun {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) =>
  ∃ (c : Fin n → Fin n → Rat),
    (∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H1G ω c a b d = (↑m : Rat)) ∧
      ∀ (a b d : Fin n), ∃ (m : Int), ObeliskV6.Cocycles.Hexagon.H2G ω c a b d = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.BraidsG

/--
info: 'ObeliskV6.Cocycles.Hexagon.fin_add_comm'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.fin_add_comm'

/--
info: ObeliskV6.Cocycles.Hexagon.fin_add_comm' {n : Nat} (a b : Fin n) : a + b = b + a
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.fin_add_comm'

/--
info: 'ObeliskV6.Cocycles.Hexagon.braidsG_of_cohomologous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braidsG_of_cohomologous

/--
info: ObeliskV6.Cocycles.Hexagon.braidsG_of_cohomologous {n : Nat} (ω ω' : Fin n → Fin n → Fin n → Rat)
  (β : Fin n → Fin n → Rat)
  (hβ : ∀ (a b c : Fin n), ∃ (m : Int), ω' a b c - ω a b c - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)) :
  ObeliskV6.Cocycles.Hexagon.BraidsG ω → ObeliskV6.Cocycles.Hexagon.BraidsG ω'
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braidsG_of_cohomologous

/--
info: 'ObeliskV6.Cocycles.Hexagon.braidsG_iff_of_cohomologous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braidsG_iff_of_cohomologous

/--
info: ObeliskV6.Cocycles.Hexagon.braidsG_iff_of_cohomologous {n : Nat} (ω ω' : Fin n → Fin n → Fin n → Rat)
  (β : Fin n → Fin n → Rat)
  (hβ : ∀ (a b c : Fin n), ∃ (m : Int), ω' a b c - ω a b c - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)) :
  ObeliskV6.Cocycles.Hexagon.BraidsG ω ↔ ObeliskV6.Cocycles.Hexagon.BraidsG ω'
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braidsG_iff_of_cohomologous

/--
info: 'ObeliskV6.Cocycles.Hexagon.braids_iff_braidsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braids_iff_braidsG

/--
info: ObeliskV6.Cocycles.Hexagon.braids_iff_braidsG (n : Nat) (k : Int) :
  ObeliskV6.Cocycles.Hexagon.Braids n k ↔
    ObeliskV6.Cocycles.Hexagon.BraidsG fun (a b c : Fin n) => ObeliskV6.Cocycles.Hexagon.wK k a b c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braids_iff_braidsG

/--
info: 'ObeliskV6.Cocycles.Hexagon.braidsG_iff_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.braidsG_iff_dvd

/--
info: ObeliskV6.Cocycles.Hexagon.braidsG_iff_dvd (n : Nat) (hn : 0 < n) (k : Int) (ω : Fin n → Fin n → Fin n → Rat)
  (β : Fin n → Fin n → Rat)
  (hβ :
    ∀ (a b c : Fin n),
      ∃ (m : Int), ω a b c - ObeliskV6.Cocycles.Hexagon.wK k a b c - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)) :
  ObeliskV6.Cocycles.Hexagon.BraidsG ω ↔ (↑n : Int) ∣ 2 * k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.braidsG_iff_dvd

/-! ## ObeliskV6.Cocycles.Hexagon — `ObeliskV6/Cocycles/Hexagon.lean` -/

/--
info: def ObeliskV6.Cocycles.Hexagon.finMod : (n : Nat) → 0 < n → Nat → Fin n :=
fun (n : Nat) (hn : 0 < n) (x : Nat) => ⟨x % n, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.finMod

/--
info: def ObeliskV6.Cocycles.Hexagon.rowSum : {n : Nat} → 0 < n → (Fin n → Fin n → Fin n → Rat) → Nat → Fin n → Rat :=
fun {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) (x : Nat) (x_1 : Fin n) =>
  Nat.brecOn (motive := fun (x : Nat) => Fin n → Rat) x (ObeliskV6.Cocycles.Hexagon.rowSum._f hn ω) x_1
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Hexagon.rowSum

/--
info: 'ObeliskV6.Cocycles.Hexagon.finMod_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.finMod_add

/--
info: ObeliskV6.Cocycles.Hexagon.finMod_add {n : Nat} (hn : 0 < n) (x y : Nat) :
  ObeliskV6.Cocycles.Hexagon.finMod n hn x + ObeliskV6.Cocycles.Hexagon.finMod n hn y =
    ObeliskV6.Cocycles.Hexagon.finMod n hn (x + y)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.finMod_add

/--
info: 'ObeliskV6.Cocycles.Hexagon.finMod_add_n' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.finMod_add_n

/--
info: ObeliskV6.Cocycles.Hexagon.finMod_add_n {n : Nat} (hn : 0 < n) (x : Nat) :
  ObeliskV6.Cocycles.Hexagon.finMod n hn (x + n) = ObeliskV6.Cocycles.Hexagon.finMod n hn x
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.finMod_add_n

/--
info: 'ObeliskV6.Cocycles.Hexagon.finMod_n' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.finMod_n

/--
info: ObeliskV6.Cocycles.Hexagon.finMod_n {n : Nat} (hn : 0 < n) :
  ObeliskV6.Cocycles.Hexagon.finMod n hn n = ObeliskV6.Cocycles.Hexagon.finMod n hn 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.finMod_n

/--
info: 'ObeliskV6.Cocycles.Hexagon.finMod_val' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.finMod_val

/--
info: ObeliskV6.Cocycles.Hexagon.finMod_val {n : Nat} (hn : 0 < n) (a : Fin n) :
  ObeliskV6.Cocycles.Hexagon.finMod n hn (↑a : Nat) = a
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.finMod_val

/--
info: 'ObeliskV6.Cocycles.Hexagon.finMod_add_fin' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.finMod_add_fin

/--
info: ObeliskV6.Cocycles.Hexagon.finMod_add_fin {n : Nat} (hn : 0 < n) (x : Nat) (b : Fin n) :
  ObeliskV6.Cocycles.Hexagon.finMod n hn x + b = ObeliskV6.Cocycles.Hexagon.finMod n hn (x + (↑b : Nat))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.finMod_add_fin

/--
info: 'ObeliskV6.Cocycles.Hexagon.rowSum_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.rowSum_period

/--
info: ObeliskV6.Cocycles.Hexagon.rowSum_period {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) (x : Nat)
  (c : Fin n) :
  ObeliskV6.Cocycles.Hexagon.rowSum hn ω (x + n) c =
    ObeliskV6.Cocycles.Hexagon.rowSum hn ω x c + ObeliskV6.Cocycles.Hexagon.rowSum hn ω n c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.rowSum_period

/--
info: 'ObeliskV6.Cocycles.Hexagon.rowSum_period_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.rowSum_period_mul

/--
info: ObeliskV6.Cocycles.Hexagon.rowSum_period_mul {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) (x q : Nat)
  (c : Fin n) :
  ObeliskV6.Cocycles.Hexagon.rowSum hn ω (x + n * q) c =
    ObeliskV6.Cocycles.Hexagon.rowSum hn ω x c + (↑q : Rat) * ObeliskV6.Cocycles.Hexagon.rowSum hn ω n c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.rowSum_period_mul

/--
info: 'ObeliskV6.Cocycles.Hexagon.cocycle_row_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.cocycle_row_nat

/--
info: ObeliskV6.Cocycles.Hexagon.cocycle_row_nat {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat))
  (a : Nat) (b c : Fin n) :
  ∃ (m : Int),
    ω (ObeliskV6.Cocycles.Hexagon.finMod n hn a) b c =
      ω (ObeliskV6.Cocycles.Hexagon.finMod n hn 0) b c + ObeliskV6.Cocycles.Hexagon.rowSum hn ω (a + (↑b : Nat)) c -
              ObeliskV6.Cocycles.Hexagon.rowSum hn ω (↑b : Nat) c -
            ObeliskV6.Cocycles.Hexagon.rowSum hn ω a (b + c) +
          ObeliskV6.Cocycles.Hexagon.rowSum hn ω a b +
        (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.cocycle_row_nat

/--
info: 'ObeliskV6.Cocycles.Hexagon.cocycle_row_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.cocycle_row_fin

/--
info: ObeliskV6.Cocycles.Hexagon.cocycle_row_fin {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat))
  (a b c : Fin n) :
  ∃ (m : Int),
    ω a b c =
      ω (ObeliskV6.Cocycles.Hexagon.finMod n hn 0) b c + ObeliskV6.Cocycles.Hexagon.rowSum hn ω (↑(a + b) : Nat) c +
                (↑(((↑a : Nat) + (↑b : Nat)) / n) : Rat) * ObeliskV6.Cocycles.Hexagon.rowSum hn ω n c -
              ObeliskV6.Cocycles.Hexagon.rowSum hn ω (↑b : Nat) c -
            ObeliskV6.Cocycles.Hexagon.rowSum hn ω (↑a : Nat) (b + c) +
          ObeliskV6.Cocycles.Hexagon.rowSum hn ω (↑a : Nat) b +
        (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.cocycle_row_fin

/--
info: 'ObeliskV6.Cocycles.Hexagon.rowTotal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.rowTotal_add

/--
info: ObeliskV6.Cocycles.Hexagon.rowTotal_add {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat))
  (b c : Fin n) :
  ∃ (m : Int),
    ObeliskV6.Cocycles.Hexagon.rowSum hn ω n (b + c) =
      ObeliskV6.Cocycles.Hexagon.rowSum hn ω n b + ObeliskV6.Cocycles.Hexagon.rowSum hn ω n c + (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.rowTotal_add

/--
info: 'ObeliskV6.Cocycles.Hexagon.rowTotal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.rowTotal_mul

/--
info: ObeliskV6.Cocycles.Hexagon.rowTotal_mul {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat))
  (j : Nat) :
  ∃ (m : Int),
    ObeliskV6.Cocycles.Hexagon.rowSum hn ω n (ObeliskV6.Cocycles.Hexagon.finMod n hn j) =
      (↑j : Rat) * ObeliskV6.Cocycles.Hexagon.rowSum hn ω n (ObeliskV6.Cocycles.Hexagon.finMod n hn 1) + (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.rowTotal_mul

/--
info: 'ObeliskV6.Cocycles.Hexagon.cocycle_is_multiple_of_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.cocycle_is_multiple_of_h

/--
info: ObeliskV6.Cocycles.Hexagon.cocycle_is_multiple_of_h {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat)) :
  ∃ (k : Int),
    ∃ (β : Fin n → Fin n → Rat),
      ∀ (a b c : Fin n),
        ∃ (m : Int), ω a b c - ObeliskV6.Cocycles.Hexagon.wK k a b c - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.cocycle_is_multiple_of_h

/--
info: 'ObeliskV6.Cocycles.Hexagon.cocycle_braids_iff_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Hexagon.cocycle_braids_iff_dvd

/--
info: ObeliskV6.Cocycles.Hexagon.cocycle_braids_iff_dvd {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
  (hω :
    ∀ (a b c d : Fin n), ∃ (m : Int), ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = (↑m : Rat)) :
  ∃ (k : Int),
    (∃ (β : Fin n → Fin n → Rat),
        ∀ (a b c : Fin n),
          ∃ (m : Int), ω a b c - ObeliskV6.Cocycles.Hexagon.wK k a b c - ObeliskV6.Cocycles.cob β a b c = (↑m : Rat)) ∧
      (ObeliskV6.Cocycles.Hexagon.BraidsG ω ↔ (↑n : Int) ∣ 2 * k)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Hexagon.cocycle_braids_iff_dvd

/-! ## ObeliskV6.Cocycles.SpinRing — `ObeliskV6/Cocycles/SpinRing.lean` -/

/--
info: def ObeliskV6.Cocycles.SpinRing.xorTo : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (x : Nat) => Nat.brecOn x (ObeliskV6.Cocycles.SpinRing.xorTo._f e)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.xorTo

/--
info: def ObeliskV6.Cocycles.SpinRing.prefixPot : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (i : Nat) => ObeliskV6.Cocycles.SpinRing.xorTo e i
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.prefixPot

/--
info: 'ObeliskV6.Cocycles.SpinRing.path_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.path_one

/--
info: ObeliskV6.Cocycles.SpinRing.path_one (e : Nat → Bool) (m : Nat) :
  ∃ (v : Nat → Bool), ∀ (i : Nat), i + 1 < m → e i = (v i ^^ v (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.path_one

/--
info: def ObeliskV6.Cocycles.SpinRing.holonomy : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (m : Nat) => ObeliskV6.Cocycles.SpinRing.xorTo e m
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.holonomy

/--
info: def ObeliskV6.Cocycles.SpinRing.RingCoboundary : (Nat → Bool) → Nat → Prop :=
fun (e : Nat → Bool) (m : Nat) => ∃ (v : Nat → Bool), ∀ (i : Nat), i < m → e i = (v i ^^ v ((i + 1) % m))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.RingCoboundary

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_telescope' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_telescope

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_telescope (v : Nat → Bool) (k : Nat) :
  ObeliskV6.Cocycles.SpinRing.xorTo (fun (i : Nat) => v i ^^ v (i + 1)) k = (v 0 ^^ v k)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_telescope

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_congr

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_congr (e f : Nat → Bool) (k : Nat) :
  (∀ (i : Nat), i < k → e i = f i) → ObeliskV6.Cocycles.SpinRing.xorTo e k = ObeliskV6.Cocycles.SpinRing.xorTo f k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_congr

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_xor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_xor

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_xor (e f : Nat → Bool) (k : Nat) :
  ObeliskV6.Cocycles.SpinRing.xorTo (fun (i : Nat) => e i ^^ f i) k =
    (ObeliskV6.Cocycles.SpinRing.xorTo e k ^^ ObeliskV6.Cocycles.SpinRing.xorTo f k)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_xor

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff

/--
info: ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff (e : Nat → Bool) (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.RingCoboundary e m ↔ ObeliskV6.Cocycles.SpinRing.holonomy e m = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_same_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_same_iff

/--
info: ObeliskV6.Cocycles.SpinRing.ring_same_iff (e f : Nat → Bool) (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.RingCoboundary (fun (i : Nat) => e i ^^ f i) m ↔
    ObeliskV6.Cocycles.SpinRing.holonomy e m = ObeliskV6.Cocycles.SpinRing.holonomy f m
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_same_iff

/--
info: def ObeliskV6.Cocycles.SpinRing.marked : Nat → Bool :=
fun (i : Nat) => i == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.marked

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_two

/--
info: ObeliskV6.Cocycles.SpinRing.ring_two (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.holonomy (fun (x : Nat) => false) m = false ∧
    ObeliskV6.Cocycles.SpinRing.holonomy ObeliskV6.Cocycles.SpinRing.marked m = true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_two

/--
info: 'ObeliskV6.Cocycles.SpinRing.sum_over_structures' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.sum_over_structures

/--
info: ObeliskV6.Cocycles.SpinRing.sum_over_structures (g : Bool → Int) (s : Bool) :
  g (false ^^ s) + g (true ^^ s) = g false + g true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.sum_over_structures
