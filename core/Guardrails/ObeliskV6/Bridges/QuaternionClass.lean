import ObeliskV6.Bridges.QuaternionClass

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionClass — `core/ObeliskV6/Bridges/QuaternionClass.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionClass.δ2 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Int) → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int) (η : Fin n → Fin n → Rat) (g h k : Fin n) =>
  (↑(sg g) : Rat) * η h k - η (mul g h) k + η g (mul h k) - η g h
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.δ2

/--
info: def ObeliskV6.Bridges.QuaternionClass.pair3 : {n : Nat} →
  (Fin n → Fin n → Fin n → Rat) → List (Int × Fin n × Fin n × Fin n) → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n)) =>
  (List.map (fun (t : Int × Fin n × Fin n × Fin n) => (↑t.fst : Rat) * f t.snd.fst t.snd.snd.fst t.snd.snd.snd) c).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.pair3

/--
info: def ObeliskV6.Bridges.QuaternionClass.pair2 : {n : Nat} → (Fin n → Fin n → Rat) → List (Int × Fin n × Fin n) → Rat :=
fun {n : Nat} (η : Fin n → Fin n → Rat) (d : List (Int × Fin n × Fin n)) =>
  (List.map (fun (t : Int × Fin n × Fin n) => (↑t.fst : Rat) * η t.snd.fst t.snd.snd) d).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.pair2

/--
info: def ObeliskV6.Bridges.QuaternionClass.bd : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Int) → List (Int × Fin n × Fin n × Fin n) → List (Int × Fin n × Fin n) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int) (c : List (Int × Fin n × Fin n × Fin n)) =>
  List.flatMap
    (fun (t : Int × Fin n × Fin n × Fin n) =>
      [(t.fst * sg t.snd.fst, t.snd.snd.fst, t.snd.snd.snd), (-t.fst, mul t.snd.fst t.snd.snd.fst, t.snd.snd.snd),
        (t.fst, t.snd.fst, mul t.snd.snd.fst t.snd.snd.snd), (-t.fst, t.snd.fst, t.snd.snd.fst)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.bd

/--
info: 'ObeliskV6.Bridges.QuaternionClass.pair_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.pair_delta

/--
info: ObeliskV6.Bridges.QuaternionClass.pair_delta {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int)
  (η : Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 (ObeliskV6.Bridges.QuaternionClass.δ2 mul sg η) c =
    ObeliskV6.Bridges.QuaternionClass.pair2 η (ObeliskV6.Bridges.QuaternionClass.bd mul sg c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.pair_delta

/--
info: 'ObeliskV6.Bridges.QuaternionClass.pair2_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.pair2_perm

/--
info: ObeliskV6.Bridges.QuaternionClass.pair2_perm {n : Nat} (η : Fin n → Fin n → Rat) {d e : List (Int × Fin n × Fin n)}
  (h : d.Perm e) : ObeliskV6.Bridges.QuaternionClass.pair2 η d = ObeliskV6.Bridges.QuaternionClass.pair2 η e
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.pair2_perm

/--
info: def ObeliskV6.Bridges.QuaternionClass.negc : {n : Nat} → Int × Fin n × Fin n → Int × Fin n × Fin n :=
fun {n : Nat} (t : Int × Fin n × Fin n) => (-t.fst, t.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.negc

/--
info: 'ObeliskV6.Bridges.QuaternionClass.pair2_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.pair2_cancel

/--
info: ObeliskV6.Bridges.QuaternionClass.pair2_cancel {n : Nat} (η : Fin n → Fin n → Rat) (L : List (Int × Fin n × Fin n)) :
  ObeliskV6.Bridges.QuaternionClass.pair2 η (L ++ List.map ObeliskV6.Bridges.QuaternionClass.negc L) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.pair2_cancel

/--
info: 'ObeliskV6.Bridges.QuaternionClass.pair3_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.pair3_int

/--
info: ObeliskV6.Bridges.QuaternionClass.pair3_int {n : Nat} (f g : Fin n → Fin n → Fin n → Rat)
  (c : List (Int × Fin n × Fin n × Fin n)) (h : ∀ (a b d : Fin n), ∃ (m : Int), f a b d - g a b d = (↑m : Rat)) :
  ∃ (M : Int), ObeliskV6.Bridges.QuaternionClass.pair3 f c - ObeliskV6.Bridges.QuaternionClass.pair3 g c = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.pair3_int

/--
info: def ObeliskV6.Bridges.QuaternionClass.half : {n : Nat} → (Fin n → Fin n → Fin n → Nat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (c : Fin n → Fin n → Fin n → Nat) (g h k : Fin n) => (↑(c g h k) : Rat) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.half

/--
info: def ObeliskV6.Bridges.QuaternionClass.posPart : {n : Nat} → List (Int × Fin n × Fin n) → List (Int × Fin n × Fin n) :=
fun {n : Nat} (d : List (Int × Fin n × Fin n)) => List.filter (fun (t : Int × Fin n × Fin n) => decide (0 < t.fst)) d
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.posPart

/--
info: 'ObeliskV6.Bridges.QuaternionClass.not_coboundary_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.not_coboundary_of

/--
info: ObeliskV6.Bridges.QuaternionClass.not_coboundary_of {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int)
  (c : Fin n → Fin n → Fin n → Nat) (cyc : List (Int × Fin n × Fin n × Fin n))
  (hcl :
    (ObeliskV6.Bridges.QuaternionClass.bd mul sg cyc).Perm
      (ObeliskV6.Bridges.QuaternionClass.posPart (ObeliskV6.Bridges.QuaternionClass.bd mul sg cyc) ++
        List.map ObeliskV6.Bridges.QuaternionClass.negc
          (ObeliskV6.Bridges.QuaternionClass.posPart (ObeliskV6.Bridges.QuaternionClass.bd mul sg cyc))))
  (hodd :
    ∀ (M : Int), ObeliskV6.Bridges.QuaternionClass.pair3 (ObeliskV6.Bridges.QuaternionClass.half c) cyc ≠ (↑M : Rat)) :
  ¬∃ (η : Fin n → Fin n → Rat),
      ∀ (g h k : Fin n),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half c g h k - ObeliskV6.Bridges.QuaternionClass.δ2 mul sg η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.not_coboundary_of

/--
info: def ObeliskV6.Bridges.QuaternionClass.quarterTriv : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Int) → (Fin n → Fin n → Fin n → Nat) → (Fin n → Bool) → List Nat → Bool :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int) (c : Fin n → Fin n → Fin n → Nat) (M : Fin n → Bool)
    (e : List Nat) =>
  (List.finRange n).all fun (g : Fin n) =>
    (List.finRange n).all fun (h : Fin n) =>
      (List.finRange n).all fun (k : Fin n) =>
        !(M g && M h && M k) ||
          decide
            ((2 * (↑(c g h k) : Int) -
                  (sg g * (↑(e.getD (n * (↑h : Nat) + (↑k : Nat)) 0) : Int) -
                        (↑(e.getD (n * (↑(mul g h) : Nat) + (↑k : Nat)) 0) : Int) +
                      (↑(e.getD (n * (↑g : Nat) + (↑(mul h k) : Nat)) 0) : Int) -
                    (↑(e.getD (n * (↑g : Nat) + (↑h : Nat)) 0) : Int))) %
                4 =
              0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.quarterTriv

/--
info: 'ObeliskV6.Bridges.QuaternionClass.lift_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.lift_quarter

/--
info: ObeliskV6.Bridges.QuaternionClass.lift_quarter (c e1 e2 e3 e4 : Nat) (s : Int)
  (h : (2 * (↑c : Int) - (s * (↑e1 : Int) - (↑e2 : Int) + (↑e3 : Int) - (↑e4 : Int))) % 4 = 0) :
  ∃ (m : Int),
    (↑c : Rat) / 2 - ((↑s : Rat) * ((↑e1 : Rat) / 4) - (↑e2 : Rat) / 4 + (↑e3 : Rat) / 4 - (↑e4 : Rat) / 4) = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.lift_quarter

/--
info: 'ObeliskV6.Bridges.QuaternionClass.blind_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.blind_of_sub

/--
info: ObeliskV6.Bridges.QuaternionClass.blind_of_sub {n : Nat} (mul : Fin n → Fin n → Fin n) (sg : Fin n → Int)
  (c : Fin n → Fin n → Fin n → Nat) (M A : Fin n → Bool) (e : List Nat) (hA : ∀ (a : Fin n), A a = true → M a = true)
  (ht : ObeliskV6.Bridges.QuaternionClass.quarterTriv mul sg c M e = true) :
  ∃ (η : Fin n → Fin n → Rat),
    ∀ (g h k : Fin n),
      A g = true →
        A h = true →
          A k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half c g h k - ObeliskV6.Bridges.QuaternionClass.δ2 mul sg η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.blind_of_sub

/--
info: 'ObeliskV6.Bridges.QuaternionClass.in_one_of_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.in_one_of_three

/--
info: ObeliskV6.Bridges.QuaternionClass.in_one_of_three {n : Nat} (mul : Fin n → Fin n → Fin n) (M1 M2 M3 A : Fin n → Bool)
  (htri :
    ∀ (g h k : Fin n),
      mul g h = mul h g →
        mul h k = mul k h →
          mul g k = mul k g →
            (M1 g && M1 h && M1 k) = true ∨ (M2 g && M2 h && M2 k) = true ∨ (M3 g && M3 h && M3 k) = true)
  (hA : ∀ (a b : Fin n), A a = true → A b = true → mul a b = mul b a) :
  (∀ (a : Fin n), A a = true → M1 a = true) ∨
    (∀ (a : Fin n), A a = true → M2 a = true) ∨ ∀ (a : Fin n), A a = true → M3 a = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.in_one_of_three

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionClass.Q : Type :=
Fin 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Q

/--
info: def ObeliskV6.Bridges.QuaternionClass.umul : Nat → Nat → Nat × Nat :=
fun (x x_1 : Nat) =>
  match x, x_1 with
  | 0, u => (0, u)
  | u, 0 => (0, u)
  | 1, 1 => (1, 0)
  | 2, 2 => (1, 0)
  | 3, 3 => (1, 0)
  | 1, 2 => (0, 3)
  | 2, 3 => (0, 1)
  | 3, 1 => (0, 2)
  | 2, 1 => (1, 3)
  | 3, 2 => (1, 1)
  | 1, 3 => (1, 2)
  | x, x_2 => (0, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.umul

/--
info: def ObeliskV6.Bridges.QuaternionClass.mul : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (a b : ObeliskV6.Bridges.QuaternionClass.Q) =>
  let p := ObeliskV6.Bridges.QuaternionClass.umul ((↑a : Nat) % 4) ((↑b : Nat) % 4);
  ⟨(((↑a : Nat) / 4 + (↑b : Nat) / 4 + p.fst) % 2 * 4 + p.snd) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.mul

/--
info: 'ObeliskV6.Bridges.QuaternionClass.mul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.mul_assoc

/--
info: ObeliskV6.Bridges.QuaternionClass.mul_assoc (a b c : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionClass.mul a b) c =
    ObeliskV6.Bridges.QuaternionClass.mul a (ObeliskV6.Bridges.QuaternionClass.mul b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.mul_assoc

/--
info: 'ObeliskV6.Bridges.QuaternionClass.one_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.one_mul

/--
info: ObeliskV6.Bridges.QuaternionClass.one_mul (a : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul 0 a = a ∧ ObeliskV6.Bridges.QuaternionClass.mul a 0 = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.one_mul

/--
info: 'ObeliskV6.Bridges.QuaternionClass.has_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.has_inv

/--
info: ObeliskV6.Bridges.QuaternionClass.has_inv (a : ObeliskV6.Bridges.QuaternionClass.Q) :
  ∃ (b : ObeliskV6.Bridges.QuaternionClass.Q), ObeliskV6.Bridges.QuaternionClass.mul a b = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.has_inv

/--
info: 'ObeliskV6.Bridges.QuaternionClass.nonabelian' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.nonabelian

/--
info: ObeliskV6.Bridges.QuaternionClass.nonabelian :
  ObeliskV6.Bridges.QuaternionClass.mul 1 2 ≠ ObeliskV6.Bridges.QuaternionClass.mul 2 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.nonabelian

/--
info: def ObeliskV6.Bridges.QuaternionClass.x : ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => if (↑g : Nat) % 4 = 1 ∨ (↑g : Nat) % 4 = 3 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.x

/--
info: def ObeliskV6.Bridges.QuaternionClass.y : ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => if (↑g : Nat) % 4 = 2 ∨ (↑g : Nat) % 4 = 3 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.y

/--
info: 'ObeliskV6.Bridges.QuaternionClass.x_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.x_hom

/--
info: ObeliskV6.Bridges.QuaternionClass.x_hom (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.x (ObeliskV6.Bridges.QuaternionClass.mul a b) =
    (ObeliskV6.Bridges.QuaternionClass.x a + ObeliskV6.Bridges.QuaternionClass.x b) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.x_hom

/--
info: 'ObeliskV6.Bridges.QuaternionClass.y_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.y_hom

/--
info: ObeliskV6.Bridges.QuaternionClass.y_hom (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.y (ObeliskV6.Bridges.QuaternionClass.mul a b) =
    (ObeliskV6.Bridges.QuaternionClass.y a + ObeliskV6.Bridges.QuaternionClass.y b) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.y_hom

/--
info: def ObeliskV6.Bridges.QuaternionClass.c3 : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionClass.Q) =>
  ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.x h * ObeliskV6.Bridges.QuaternionClass.y k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.c3

/--
info: 'ObeliskV6.Bridges.QuaternionClass.c3_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.c3_cocycle

/--
info: ObeliskV6.Bridges.QuaternionClass.c3_cocycle (g h k l : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.QuaternionClass.c3 h k l +
              ObeliskV6.Bridges.QuaternionClass.c3 (ObeliskV6.Bridges.QuaternionClass.mul g h) k l +
            ObeliskV6.Bridges.QuaternionClass.c3 g (ObeliskV6.Bridges.QuaternionClass.mul h k) l +
          ObeliskV6.Bridges.QuaternionClass.c3 g h (ObeliskV6.Bridges.QuaternionClass.mul k l) +
        ObeliskV6.Bridges.QuaternionClass.c3 g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.c3_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionClass.one : ObeliskV6.Bridges.QuaternionClass.Q → Int :=
fun (x : ObeliskV6.Bridges.QuaternionClass.Q) => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.one

/--
info: def ObeliskV6.Bridges.QuaternionClass.cyc : List
  (Int ×
    ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) :=
[(-1, 0, 0, 2), (-1, 1, 0, 0), (-1, 1, 1, 2), (1, 1, 2, 1), (-1, 1, 2, 2), (-1, 1, 3, 2), (-1, 1, 4, 2), (-1, 1, 5, 2),
  (-1, 1, 6, 2), (1, 2, 1, 2), (1, 2, 3, 1)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.cyc

/--
info: 'ObeliskV6.Bridges.QuaternionClass.cyc_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.cyc_closed

/--
info: ObeliskV6.Bridges.QuaternionClass.cyc_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.mul ObeliskV6.Bridges.QuaternionClass.one
        ObeliskV6.Bridges.QuaternionClass.cyc).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.mul
          ObeliskV6.Bridges.QuaternionClass.one ObeliskV6.Bridges.QuaternionClass.cyc) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.mul
            ObeliskV6.Bridges.QuaternionClass.one ObeliskV6.Bridges.QuaternionClass.cyc)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.cyc_closed

/--
info: 'ObeliskV6.Bridges.QuaternionClass.cyc_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.cyc_pairing

/--
info: ObeliskV6.Bridges.QuaternionClass.cyc_pairing :
  ObeliskV6.Bridges.QuaternionClass.pair3 (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.c3)
      ObeliskV6.Bridges.QuaternionClass.cyc =
    -3 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.cyc_pairing

/--
info: 'ObeliskV6.Bridges.QuaternionClass.not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.not_coboundary

/--
info: ObeliskV6.Bridges.QuaternionClass.not_coboundary :
  ¬∃ (η : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.c3 g h k -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.mul
                ObeliskV6.Bridges.QuaternionClass.one η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.not_coboundary

/--
info: def ObeliskV6.Bridges.QuaternionClass.ci : ObeliskV6.Bridges.QuaternionClass.Q → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.ci

/--
info: def ObeliskV6.Bridges.QuaternionClass.cj : ObeliskV6.Bridges.QuaternionClass.Q → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.cj

/--
info: def ObeliskV6.Bridges.QuaternionClass.ck : ObeliskV6.Bridges.QuaternionClass.Q → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.ck

/--
info: 'ObeliskV6.Bridges.QuaternionClass.commuting_triples' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.commuting_triples

/--
info: ObeliskV6.Bridges.QuaternionClass.commuting_triples (g h k : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul g h = ObeliskV6.Bridges.QuaternionClass.mul h g →
    ObeliskV6.Bridges.QuaternionClass.mul h k = ObeliskV6.Bridges.QuaternionClass.mul k h →
      ObeliskV6.Bridges.QuaternionClass.mul g k = ObeliskV6.Bridges.QuaternionClass.mul k g →
        (ObeliskV6.Bridges.QuaternionClass.ci g && ObeliskV6.Bridges.QuaternionClass.ci h &&
              ObeliskV6.Bridges.QuaternionClass.ci k) =
            true ∨
          (ObeliskV6.Bridges.QuaternionClass.cj g && ObeliskV6.Bridges.QuaternionClass.cj h &&
                ObeliskV6.Bridges.QuaternionClass.cj k) =
              true ∨
            (ObeliskV6.Bridges.QuaternionClass.ck g && ObeliskV6.Bridges.QuaternionClass.ck h &&
                ObeliskV6.Bridges.QuaternionClass.ck k) =
              true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.commuting_triples

/--
info: def ObeliskV6.Bridges.QuaternionClass.ek : List Nat :=
List.map (fun (i : Nat) => 2 * (i / 8 / 4 * ObeliskV6.Bridges.QuaternionClass.x ⟨i % 8, ⋯⟩)) (List.range 64)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.ek

/--
info: 'ObeliskV6.Bridges.QuaternionClass.restrict_i' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.restrict_i

/--
info: ObeliskV6.Bridges.QuaternionClass.restrict_i :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.mul
      ObeliskV6.Bridges.QuaternionClass.one ObeliskV6.Bridges.QuaternionClass.c3 ObeliskV6.Bridges.QuaternionClass.ci
      [] =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.restrict_i

/--
info: 'ObeliskV6.Bridges.QuaternionClass.restrict_j' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.restrict_j

/--
info: ObeliskV6.Bridges.QuaternionClass.restrict_j :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.mul
      ObeliskV6.Bridges.QuaternionClass.one ObeliskV6.Bridges.QuaternionClass.c3 ObeliskV6.Bridges.QuaternionClass.cj
      [] =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.restrict_j

/--
info: 'ObeliskV6.Bridges.QuaternionClass.restrict_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.restrict_k

/--
info: ObeliskV6.Bridges.QuaternionClass.restrict_k :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.mul
      ObeliskV6.Bridges.QuaternionClass.one ObeliskV6.Bridges.QuaternionClass.c3 ObeliskV6.Bridges.QuaternionClass.ck
      ObeliskV6.Bridges.QuaternionClass.ek =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.restrict_k

/--
info: 'ObeliskV6.Bridges.QuaternionClass.abelian_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.abelian_blind

/--
info: ObeliskV6.Bridges.QuaternionClass.abelian_blind (A : ObeliskV6.Bridges.QuaternionClass.Q → Bool)
  (hA :
    ∀ (a b : ObeliskV6.Bridges.QuaternionClass.Q),
      A a = true → A b = true → ObeliskV6.Bridges.QuaternionClass.mul a b = ObeliskV6.Bridges.QuaternionClass.mul b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
      A g = true →
        A h = true →
          A k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.c3 g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.mul
                    ObeliskV6.Bridges.QuaternionClass.one η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.abelian_blind

/--
info: 'ObeliskV6.Bridges.QuaternionClass.torus_blind' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.torus_blind

/--
info: ObeliskV6.Bridges.QuaternionClass.torus_blind (g h k : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.mul g h = ObeliskV6.Bridges.QuaternionClass.mul h g →
    ObeliskV6.Bridges.QuaternionClass.mul h k = ObeliskV6.Bridges.QuaternionClass.mul k h →
      ObeliskV6.Bridges.QuaternionClass.mul g k = ObeliskV6.Bridges.QuaternionClass.mul k g →
        (ObeliskV6.Bridges.QuaternionClass.c3 g h k + ObeliskV6.Bridges.QuaternionClass.c3 h k g +
                    ObeliskV6.Bridges.QuaternionClass.c3 k g h +
                  ObeliskV6.Bridges.QuaternionClass.c3 h g k +
                ObeliskV6.Bridges.QuaternionClass.c3 g k h +
              ObeliskV6.Bridges.QuaternionClass.c3 k h g) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.torus_blind

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionClass.Twisted.E : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.E

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.emul : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ⟨(((↑g : Nat) % 4 + if (↑g : Nat) / 4 % 2 = 0 then (↑h : Nat) % 4 else 4 - (↑h : Nat) % 4) % 4 +
        4 * (((↑g : Nat) / 4 + (↑h : Nat) / 4) % 4)) %
      16,
    ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.emul

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.emul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.emul_assoc

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.emul_assoc (a b c : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b) c =
    ObeliskV6.Bridges.QuaternionClass.Twisted.emul a (ObeliskV6.Bridges.QuaternionClass.Twisted.emul b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.emul_assoc

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.has_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.has_inv

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.has_inv (a : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ∃ (b : ObeliskV6.Bridges.QuaternionClass.Twisted.E), ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.has_inv

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.nonabelian' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.nonabelian

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.nonabelian :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul 1 4 ≠ ObeliskV6.Bridges.QuaternionClass.Twisted.emul 4 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.nonabelian

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.toQ : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Q :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  List.foldl ObeliskV6.Bridges.QuaternionClass.mul 0
    (List.replicate ((↑g : Nat) % 4) 1 ++ List.replicate ((↑g : Nat) / 4) 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.toQ

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.toQ_hom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.toQ_hom

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.toQ_hom (a b : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.toQ (ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b) =
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionClass.Twisted.toQ a)
      (ObeliskV6.Bridges.QuaternionClass.Twisted.toQ b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.toQ_hom

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.α : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) % 4 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.α

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.α_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.α_hom

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.α_hom (a b : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.α (ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b) =
    (ObeliskV6.Bridges.QuaternionClass.Twisted.α a + ObeliskV6.Bridges.QuaternionClass.Twisted.α b) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.α_hom

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.ν : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  if (↑g : Nat) / 4 % 2 = 0 then if 4 ≤ (↑g : Nat) % 4 + (↑h : Nat) % 4 then 1 else 0
  else if (↑g : Nat) % 4 < (↑h : Nat) % 4 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.ν

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.ν_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.ν_cocycle

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.ν_cocycle (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.QuaternionClass.Twisted.ν h k +
            ObeliskV6.Bridges.QuaternionClass.Twisted.ν (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) k +
          ObeliskV6.Bridges.QuaternionClass.Twisted.ν g (ObeliskV6.Bridges.QuaternionClass.Twisted.emul h k) +
        ObeliskV6.Bridges.QuaternionClass.Twisted.ν g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.ν_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.c3 : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.QuaternionClass.Twisted.α g * ObeliskV6.Bridges.QuaternionClass.Twisted.ν h k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.c3

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.c3_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.c3_cocycle

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.c3_cocycle (g h k l : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.QuaternionClass.Twisted.c3 h k l +
              ObeliskV6.Bridges.QuaternionClass.Twisted.c3 (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) k l +
            ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g (ObeliskV6.Bridges.QuaternionClass.Twisted.emul h k) l +
          ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g h (ObeliskV6.Bridges.QuaternionClass.Twisted.emul k l) +
        ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.c3_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.sgα : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  if ObeliskV6.Bridges.QuaternionClass.Twisted.α g = 1 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.sgα

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.cyc : List
  (Int ×
    ObeliskV6.Bridges.QuaternionClass.Twisted.E ×
      ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(-1, 0, 0, 4), (1, 1, 0, 0), (1, 1, 1, 3), (-1, 1, 1, 4), (1, 1, 2, 4), (-1, 1, 3, 4), (-1, 1, 4, 2), (1, 1, 4, 3),
  (1, 1, 5, 2), (-1, 1, 5, 3), (-1, 1, 6, 2), (1, 4, 1, 2), (1, 4, 2, 3)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.cyc

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_closed

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.cyc).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.Twisted.emul
          ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.cyc) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.Twisted.emul
            ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.cyc)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_closed

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_pairing

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_pairing :
  ObeliskV6.Bridges.QuaternionClass.pair3
      (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.Twisted.c3)
      ObeliskV6.Bridges.QuaternionClass.Twisted.cyc =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.cyc_pairing

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.not_coboundary

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.not_coboundary :
  ¬∃ (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g h k -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                ObeliskV6.Bridges.QuaternionClass.Twisted.sgα η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.not_coboundary

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.m1 : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => decide ((↑g : Nat) % 2 = 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.m1

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.m2 : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => [0, 2, 5, 7, 8, 10, 13, 15].contains (↑g : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.m2

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.m3 : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => decide ((↑g : Nat) / 4 % 2 = 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.m3

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.commuting_triples' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.commuting_triples

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.commuting_triples (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h = ObeliskV6.Bridges.QuaternionClass.Twisted.emul h g →
    ObeliskV6.Bridges.QuaternionClass.Twisted.emul h k = ObeliskV6.Bridges.QuaternionClass.Twisted.emul k h →
      ObeliskV6.Bridges.QuaternionClass.Twisted.emul g k = ObeliskV6.Bridges.QuaternionClass.Twisted.emul k g →
        (ObeliskV6.Bridges.QuaternionClass.Twisted.m1 g && ObeliskV6.Bridges.QuaternionClass.Twisted.m1 h &&
              ObeliskV6.Bridges.QuaternionClass.Twisted.m1 k) =
            true ∨
          (ObeliskV6.Bridges.QuaternionClass.Twisted.m2 g && ObeliskV6.Bridges.QuaternionClass.Twisted.m2 h &&
                ObeliskV6.Bridges.QuaternionClass.Twisted.m2 k) =
              true ∨
            (ObeliskV6.Bridges.QuaternionClass.Twisted.m3 g && ObeliskV6.Bridges.QuaternionClass.Twisted.m3 h &&
                ObeliskV6.Bridges.QuaternionClass.Twisted.m3 k) =
              true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.commuting_triples

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.e2 : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        2 :: 0 :: 2 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 3 :: 0 :: 0 :: y;
        2 :: 0 :: 1 :: 0 :: y;
      have y := 0 :: 1 :: 0 :: 2 :: y;
      2 :: 0 :: 1 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 1 :: 0 :: 2 :: y;
      2 :: 0 :: 1 :: 0 :: y;
    have y := 0 :: 1 :: 0 :: 2 :: y;
    2 :: 0 :: 1 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 2 :: 0 :: 2 :: y;
  2 :: 0 :: 2 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        2 :: 0 :: 2 :: 0 :: y;
      have y := 0 :: 2 :: 0 :: 2 :: y;
      2 :: 0 :: 2 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 3 :: 0 :: 0 :: y;
      0 :: 0 :: 3 :: 0 :: y;
    have y := 0 :: 3 :: 0 :: 0 :: y;
    2 :: 0 :: 1 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 3 :: 0 :: 0 :: y;
    0 :: 0 :: 3 :: 0 :: y;
  have y := 0 :: 1 :: 0 :: 2 :: y;
  2 :: 0 :: 1 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 2 :: 0 :: 2 :: y;
  2 :: 0 :: 2 :: 0 :: y;
have y := 0 :: 2 :: 0 :: 2 :: y;
2 :: 0 :: 2 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.e2

/--
info: def ObeliskV6.Bridges.QuaternionClass.Twisted.e3 : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      1 :: 3 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      2 :: 1 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    3 :: 3 :: 1 :: 2 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 1 :: 1 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    1 :: 1 :: 1 :: 3 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    3 :: 2 :: 2 :: 2 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  3 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      2 :: 1 :: 2 :: 2 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    1 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 3 :: 1 :: 2 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  3 :: 3 :: 2 :: 2 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    2 :: 3 :: 3 :: 1 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  1 :: 1 :: 1 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  3 :: 3 :: 3 :: 3 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
3 :: 3 :: 3 :: 3 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionClass.Twisted.e3

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_1

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_1 :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.Twisted.emul
      ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.c3
      ObeliskV6.Bridges.QuaternionClass.Twisted.m1 [] =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_1

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_2

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_2 :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.Twisted.emul
      ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.c3
      ObeliskV6.Bridges.QuaternionClass.Twisted.m2 ObeliskV6.Bridges.QuaternionClass.Twisted.e2 =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_2

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_3

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_3 :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionClass.Twisted.emul
      ObeliskV6.Bridges.QuaternionClass.Twisted.sgα ObeliskV6.Bridges.QuaternionClass.Twisted.c3
      ObeliskV6.Bridges.QuaternionClass.Twisted.m3 ObeliskV6.Bridges.QuaternionClass.Twisted.e3 =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.restrict_3

/--
info: 'ObeliskV6.Bridges.QuaternionClass.Twisted.abelian_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionClass.Twisted.abelian_blind

/--
info: ObeliskV6.Bridges.QuaternionClass.Twisted.abelian_blind (A : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool)
  (hA :
    ∀ (a b : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      A a = true →
        A b = true →
          ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b = ObeliskV6.Bridges.QuaternionClass.Twisted.emul b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      A g = true →
        A h = true →
          A k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                    ObeliskV6.Bridges.QuaternionClass.Twisted.sgα η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionClass.Twisted.abelian_blind
