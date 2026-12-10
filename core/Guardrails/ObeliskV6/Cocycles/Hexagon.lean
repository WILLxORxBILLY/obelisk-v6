import ObeliskV6.Cocycles.Hexagon

/-! # Guard entries for `ObeliskV6.Cocycles.Hexagon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
