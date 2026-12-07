import ObeliskV6.Cocycles.Loop
import ObeliskV6.Cocycles.Cyclic
import ObeliskV6.Cocycles.Z3
import ObeliskV6.Cocycles.Z2xZ2
import ObeliskV6.Cocycles.BraidedZ2
import ObeliskV6.Cocycles.Hexagon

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
