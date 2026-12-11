import ObeliskV6.Bridges.QuaternionFiveClass

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionFiveClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionFiveClass — `core/ObeliskV6/Bridges/QuaternionFiveClass.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionFiveClass.C5 : Nat → Type :=
fun (n : Nat) => Int × Fin n × Fin n × Fin n × Fin n × Fin n
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.C5

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionFiveClass.C4 : Nat → Type :=
fun (n : Nat) => Int × Fin n × Fin n × Fin n × Fin n
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.C4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.pair5 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Fin n → Rat) → List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Rat)
    (c : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n)) =>
  (List.map
      (fun (t : ObeliskV6.Bridges.QuaternionFiveClass.C5 n) =>
        (↑t.fst : Rat) * f t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd.fst t.snd.snd.snd.snd.snd)
      c).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.pair5

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.pair4 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Rat) → List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) → Rat :=
fun {n : Nat} (η : Fin n → Fin n → Fin n → Fin n → Rat) (d : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) =>
  (List.map
      (fun (t : ObeliskV6.Bridges.QuaternionFiveClass.C4 n) =>
        (↑t.fst : Rat) * η t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd)
      d).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.pair4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.δ4 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Fin n → Fin n → Rat) (g h k l m : Fin n) =>
  η h k l m - η (mul g h) k l m + η g (mul h k) l m - η g h (mul k l) m + η g h k (mul l m) - η g h k l
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.δ4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.bd5 : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) → List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n)) =>
  List.flatMap
    (fun (t : ObeliskV6.Bridges.QuaternionFiveClass.C5 n) =>
      have g := t.snd.fst;
      have h := t.snd.snd.fst;
      have k := t.snd.snd.snd.fst;
      have l := t.snd.snd.snd.snd.fst;
      have m := t.snd.snd.snd.snd.snd;
      [(t.fst, h, k, l, m), (-t.fst, mul g h, k, l, m), (t.fst, g, mul h k, l, m), (-t.fst, g, h, mul k l, m),
        (t.fst, g, h, k, mul l m), (-t.fst, g, h, k, l)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.bd5

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair5_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair5_delta

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair5_delta {n : Nat} (mul : Fin n → Fin n → Fin n)
  (η : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n)) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5 (ObeliskV6.Bridges.QuaternionFiveClass.δ4 mul η) c =
    ObeliskV6.Bridges.QuaternionFiveClass.pair4 η (ObeliskV6.Bridges.QuaternionFiveClass.bd5 mul c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair5_delta

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair4_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair4_perm

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair4_perm {n : Nat} (η : Fin n → Fin n → Fin n → Fin n → Rat)
  {d e : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)} (h : d.Perm e) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η d = ObeliskV6.Bridges.QuaternionFiveClass.pair4 η e
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair4_perm

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.neg4 : {n : Nat} →
  ObeliskV6.Bridges.QuaternionFiveClass.C4 n → ObeliskV6.Bridges.QuaternionFiveClass.C4 n :=
fun {n : Nat} (t : ObeliskV6.Bridges.QuaternionFiveClass.C4 n) => (-t.fst, t.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.neg4

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair4_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair4_cancel

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair4_cancel {n : Nat} (η : Fin n → Fin n → Fin n → Fin n → Rat)
  (L : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η (L ++ List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4 L) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair4_cancel

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair5_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair5_int

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair5_int {n : Nat} (f g : Fin n → Fin n → Fin n → Fin n → Fin n → Rat)
  (c : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n))
  (h : ∀ (a b d e k : Fin n), ∃ (m : Int), f a b d e k - g a b d e k = (↑m : Rat)) :
  ∃ (M : Int),
    ObeliskV6.Bridges.QuaternionFiveClass.pair5 f c - ObeliskV6.Bridges.QuaternionFiveClass.pair5 g c = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair5_int

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.posPart4 : {n : Nat} →
  List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) → List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) :=
fun {n : Nat} (d : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) =>
  List.filter (fun (t : ObeliskV6.Bridges.QuaternionFiveClass.C4 n) => decide (0 < t.fst)) d
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.posPart4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.half5 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Fin n → Nat) → Fin n → Fin n → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (c : Fin n → Fin n → Fin n → Fin n → Fin n → Nat) (g h k l m : Fin n) => (↑(c g h k l m) : Rat) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.half5

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair4_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair4_append

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair4_append {n : Nat} (η : Fin n → Fin n → Fin n → Fin n → Rat)
  (L M : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η (L ++ M) =
    ObeliskV6.Bridges.QuaternionFiveClass.pair4 η L + ObeliskV6.Bridges.QuaternionFiveClass.pair4 η M
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair4_append

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.bd_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.bd_of_pieces

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.bd_of_pieces {n : Nat} (mul : Fin n → Fin n → Fin n)
  (P :
    List
      (List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) ×
        List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)))
  (hp :
    ∀
      (p :
        List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) ×
          List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)),
      p ∈ P →
        (ObeliskV6.Bridges.QuaternionFiveClass.bd5 mul p.fst).Perm
          (p.snd.snd ++ (p.snd.fst ++ List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4 p.snd.fst)))
  (η : Fin n → Fin n → Fin n → Fin n → Rat) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η
      (ObeliskV6.Bridges.QuaternionFiveClass.bd5 mul
        (List.flatMap
          (fun
              (p :
                List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) ×
                  List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) ×
                    List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) =>
            p.fst)
          P)) =
    ObeliskV6.Bridges.QuaternionFiveClass.pair4 η
      (List.flatMap
        (fun
            (p :
              List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n) ×
                List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n) ×
                  List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)) =>
          p.snd.snd)
        P)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.bd_of_pieces

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge_pair

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge_pair {n : Nat} (η : Fin n → Fin n → Fin n → Fin n → Rat)
  {A B M C : List (ObeliskV6.Bridges.QuaternionFiveClass.C4 n)}
  (h : (A ++ B).Perm (M ++ (C ++ List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4 C))) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η A + ObeliskV6.Bridges.QuaternionFiveClass.pair4 η B =
    ObeliskV6.Bridges.QuaternionFiveClass.pair4 η M
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge_pair

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pair5_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pair5_append

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pair5_append {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Rat)
  (L M : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n)) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5 f (L ++ M) =
    ObeliskV6.Bridges.QuaternionFiveClass.pair5 f L + ObeliskV6.Bridges.QuaternionFiveClass.pair5 f M
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pair5_append

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.not_coboundary5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.not_coboundary5

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.not_coboundary5 {n : Nat} (mul : Fin n → Fin n → Fin n)
  (c : Fin n → Fin n → Fin n → Fin n → Fin n → Nat) (Z : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 n))
  (hcl :
    ∀ (η : Fin n → Fin n → Fin n → Fin n → Rat),
      ObeliskV6.Bridges.QuaternionFiveClass.pair4 η (ObeliskV6.Bridges.QuaternionFiveClass.bd5 mul Z) = 0)
  (hodd :
    ∀ (M : Int),
      ObeliskV6.Bridges.QuaternionFiveClass.pair5 (ObeliskV6.Bridges.QuaternionFiveClass.half5 c) Z ≠ (↑M : Rat)) :
  ¬∃ (η : Fin n → Fin n → Fin n → Fin n → Rat),
      ∀ (g h k l m : Fin n),
        ∃ (M : Int),
          ObeliskV6.Bridges.QuaternionFiveClass.half5 c g h k l m -
              ObeliskV6.Bridges.QuaternionFiveClass.δ4 mul η g h k l m =
            (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.not_coboundary5

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionFiveClass.G : Type :=
Fin 64
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.G

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.gq : ObeliskV6.Bridges.QuaternionFiveClass.G →
  ObeliskV6.Bridges.QuaternionClass.Q :=
fun (u : ObeliskV6.Bridges.QuaternionFiveClass.G) => ⟨(↑u : Nat) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.gq

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.gc : ObeliskV6.Bridges.QuaternionFiveClass.G → Nat :=
fun (u : ObeliskV6.Bridges.QuaternionFiveClass.G) => (↑u : Nat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.gc

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.gm : ObeliskV6.Bridges.QuaternionFiveClass.G →
  ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G :=
fun (u v : ObeliskV6.Bridges.QuaternionFiveClass.G) =>
  ⟨8 * ((ObeliskV6.Bridges.QuaternionFiveClass.gc u + ObeliskV6.Bridges.QuaternionFiveClass.gc v) % 8) +
      (↑(ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq u)
            (ObeliskV6.Bridges.QuaternionFiveClass.gq v)) :
        Nat),
    ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.gm

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.gq_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.gq_hom

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.gq_hom (u v : ObeliskV6.Bridges.QuaternionFiveClass.G) :
  ObeliskV6.Bridges.QuaternionFiveClass.gq (ObeliskV6.Bridges.QuaternionFiveClass.gm u v) =
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq u)
      (ObeliskV6.Bridges.QuaternionFiveClass.gq v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.gq_hom

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.gc_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.gc_hom

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.gc_hom (u v : ObeliskV6.Bridges.QuaternionFiveClass.G) :
  ObeliskV6.Bridges.QuaternionFiveClass.gc (ObeliskV6.Bridges.QuaternionFiveClass.gm u v) =
    (ObeliskV6.Bridges.QuaternionFiveClass.gc u + ObeliskV6.Bridges.QuaternionFiveClass.gc v) % 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.gc_hom

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.gc_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.gc_lt

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.gc_lt (u : ObeliskV6.Bridges.QuaternionFiveClass.G) :
  ObeliskV6.Bridges.QuaternionFiveClass.gc u < 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.gc_lt

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.t8 : Nat → Nat → Nat :=
fun (a b : Nat) => if 8 ≤ a + b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.t8

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.t8_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.t8_cocycle

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.t8_cocycle (a b c : Fin 8) :
  (ObeliskV6.Bridges.QuaternionFiveClass.t8 (↑b : Nat) (↑c : Nat) +
            ObeliskV6.Bridges.QuaternionFiveClass.t8 (((↑a : Nat) + (↑b : Nat)) % 8) (↑c : Nat) +
          ObeliskV6.Bridges.QuaternionFiveClass.t8 (↑a : Nat) (((↑b : Nat) + (↑c : Nat)) % 8) +
        ObeliskV6.Bridges.QuaternionFiveClass.t8 (↑a : Nat) (↑b : Nat)) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.t8_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.c3_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.c3_le

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.c3_le (p q r : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.c3 p q r ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.c3_le

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.t8_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.t8_le

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.t8_le (a b : Nat) : ObeliskV6.Bridges.QuaternionFiveClass.t8 a b ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.t8_le

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.om5 : ObeliskV6.Bridges.QuaternionFiveClass.G →
  ObeliskV6.Bridges.QuaternionFiveClass.G →
    ObeliskV6.Bridges.QuaternionFiveClass.G →
      ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G → Nat :=
fun (g h k l m : ObeliskV6.Bridges.QuaternionFiveClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.c3 (ObeliskV6.Bridges.QuaternionFiveClass.gq g)
      (ObeliskV6.Bridges.QuaternionFiveClass.gq h) (ObeliskV6.Bridges.QuaternionFiveClass.gq k) *
    ObeliskV6.Bridges.QuaternionFiveClass.t8 (ObeliskV6.Bridges.QuaternionFiveClass.gc l)
      (ObeliskV6.Bridges.QuaternionFiveClass.gc m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.om5

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.om5_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.om5_cocycle

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.om5_cocycle (g h k l m n : ObeliskV6.Bridges.QuaternionFiveClass.G) :
  (ObeliskV6.Bridges.QuaternionFiveClass.om5 h k l m n +
                  ObeliskV6.Bridges.QuaternionFiveClass.om5 (ObeliskV6.Bridges.QuaternionFiveClass.gm g h) k l m n +
                ObeliskV6.Bridges.QuaternionFiveClass.om5 g (ObeliskV6.Bridges.QuaternionFiveClass.gm h k) l m n +
              ObeliskV6.Bridges.QuaternionFiveClass.om5 g h (ObeliskV6.Bridges.QuaternionFiveClass.gm k l) m n +
            ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k (ObeliskV6.Bridges.QuaternionFiveClass.gm l m) n +
          ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k l (ObeliskV6.Bridges.QuaternionFiveClass.gm m n) +
        ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k l m) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.om5_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.unpack : Nat → ObeliskV6.Bridges.QuaternionFiveClass.C5 64 :=
fun (c : Nat) =>
  (if c % 2 = 1 then -1 else 1, ⟨c / 2 % 64, ⋯⟩, ⟨c / 128 % 64, ⋯⟩, ⟨c / 8192 % 64, ⋯⟩, ⟨c / 524288 % 64, ⋯⟩,
    ⟨c / 33554432 % 64, ⋯⟩)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.unpack

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.unpack4 : Nat → ObeliskV6.Bridges.QuaternionFiveClass.C4 64 :=
fun (c : Nat) =>
  (if c % 2 = 1 then -1 else 1, ⟨c / 2 % 64, ⋯⟩, ⟨c / 128 % 64, ⋯⟩, ⟨c / 8192 % 64, ⋯⟩, ⟨c / 524288 % 64, ⋯⟩)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.unpack4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.dec : List Nat × List Nat × List Nat →
  List (ObeliskV6.Bridges.QuaternionFiveClass.C5 64) ×
    List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64) :=
fun (p : List Nat × List Nat × List Nat) =>
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack p.fst,
    List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 p.snd.fst,
    List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 p.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.dec

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece0 : List Nat × List Nat × List Nat :=
([269492352, 71311489, 270024832, 104874113, 67698816, 101777536, 269500673, 71319808, 270033152, 104882433, 68223233,
    102301952, 67642369, 101721089, 68174848, 102253569, 67641360, 101720080, 68173841, 102252560],
  have y :=
    have y :=
      have y := [1581072, 1598468, 2114560, 1114372, 1589392, 1589392, 1663232];
      4219008 :: 4210818 :: 1582080 :: 4219268 :: 5251200 :: 1130752 :: y;
    have y := 533504 :: 1065216 :: 1057794 :: 4202624 :: 1597712 :: 1597712 :: 1590274 :: y;
    1057920 :: 2162944 :: 1638658 :: 1590400 :: 1065232 :: 1065232 :: y;
  have y :=
    have y := 1638528 :: 1056912 :: 1056912 :: 1114242 :: 5783680 :: 1654912 :: 5792000 :: y;
    1122432 :: 5259520 :: 1066240 :: 1065988 :: 4219138 :: 4211200 :: y;
  have y := 1082368 :: 589952 :: 4227328 :: 1589376 :: 4210948 :: 1597696 :: 1081360 :: y;
  2113552 :: 1598720 :: 1114624 :: 1638788 :: 532496 :: 1056896 :: y,
  [4210816, 1597457, 4219136, 1114241, 1590272, 1589265, 4210945, 1638657, 4219264, 1114368, 1057792, 1638785, 1056785,
    1065985, 1064976, 1598464])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece0

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece1 : List Nat × List Nat × List Nat :=
([269492354, 71311491, 270024834, 104874115, 67698818, 101777538, 269500675, 71319810, 270033154, 104882435, 68223235,
    102301954, 67642371, 101721091, 68174850, 102253571, 67641488, 101720208, 68173969, 102252688],
  have y :=
    have y :=
      have y := [4211202, 1654914, 1590402, 1598722, 5259522];
      1065218 :: 1597698 :: 5251202 :: 1066242 :: y;
    have y := 1582082 :: 1663234 :: 4202626 :: 1597714 :: 1057922 :: y;
    5783682 :: 5792002 :: 1589394 :: 2162946 :: y;
  have y :=
    have y := 1122434 :: 2113680 :: 1114626 :: 533506 :: 1130754 :: y;
    1056914 :: 4227330 :: 1581200 :: 1638530 :: y;
  have y := 589954 :: 2114562 :: 1065234 :: 1589378 :: 1081488 :: y;
  1082370 :: 1056898 :: 4219010 :: 532624 :: y,
  have y :=
    have y :=
      have y := [1598468, 1114372, 4210950, 1065987, 1589393, 1589393];
      1597585 :: 4219145 :: 4210818 :: 4210818 :: 4210825 :: 4219268 :: y;
    have y := 1057794 :: 1057794 :: 4210947 :: 1597713 :: 1590274 :: 1590274 :: y;
    1589776 :: 4219266 :: 1638659 :: 1638659 :: 1065104 :: 1065232 :: y;
  have y :=
    have y := 1065361 :: 1114243 :: 1114243 :: 1057296 :: 1638664 :: 1638790 :: y;
    1065989 :: 4219138 :: 4219138 :: 1056913 :: 1056913 :: 1590281 :: y;
  have y := 1114370 :: 4210949 :: 4219271 :: 1598471 :: 1057801 :: 1114248 :: y;
  1597840 :: 1638789 :: 1598466 :: 1114375 :: 1065990 :: 1638787 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece1

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece2 : List Nat × List Nat × List Nat :=
([269492356, 71311493, 270024836, 104874117, 67698820, 101777540, 269500677, 71319812, 270033156, 104882437, 68223237,
    102301956, 67642373, 101721093, 68174852, 102253573, 67641616, 101720336, 68174097, 102252816],
  have y :=
    have y :=
      have y := [4227332, 2113808, 1597700, 1056900, 4202628];
      1654916 :: 1081616 :: 1114628 :: 1065220 :: y;
    have y := 1056916 :: 1130756 :: 5259524 :: 1589396 :: 2114564 :: y;
    1066244 :: 1082372 :: 1597716 :: 1582084 :: y;
  have y :=
    have y := 533508 :: 1638532 :: 1065236 :: 1122436 :: 5783684 :: y;
    5251204 :: 4211204 :: 1590404 :: 1581328 :: y;
  have y := 5792004 :: 1589380 :: 1057924 :: 1663236 :: 2162948 :: y;
  1598724 :: 4219012 :: 532752 :: 589956 :: y,
  have y :=
    have y :=
      have y := [4219268, 1598468, 1598468, 1114372, 1114372, 1589393];
      4210831 :: 4210820 :: 1057807 :: 4210818 :: 1114245 :: 4219268 :: y;
    have y := 1598473 :: 1065489 :: 1597713 :: 1597713 :: 1638661 :: 1590274 :: y;
    1638659 :: 1065992 :: 1065232 :: 1065232 :: 1057680 :: 1057794 :: y;
  have y :=
    have y := 1065989 :: 1056913 :: 1590287 :: 1114243 :: 1589521 :: 4219140 :: y;
    4210949 :: 1597968 :: 1114254 :: 4219138 :: 1057041 :: 1065989 :: y;
  have y := 1114377 :: 1590160 :: 1590276 :: 1638670 :: 1638792 :: 4210949 :: y;
  1057796 :: 4210952 :: 1638789 :: 1638789 :: 4219151 :: 4219273 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece2

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece3 : List Nat × List Nat × List Nat :=
([269492358, 71311495, 270024838, 104874119, 67698822, 101777542, 269500679, 71319814, 270033158, 104882439, 68223239,
    102301958, 67642375, 101721095, 68174854, 102253575, 67641744, 101720464, 68174225, 102252944],
  have y :=
    have y :=
      have y := [1582086, 5251206, 532880, 1654918, 1589398];
      4202630 :: 1589382 :: 1663238 :: 1065238 :: y;
    have y := 1130758 :: 1066246 :: 2113936 :: 533510 :: 5792006 :: y;
    1057926 :: 1065222 :: 1597702 :: 1081744 :: y;
  have y :=
    have y := 2114566 :: 1122438 :: 1056918 :: 5783686 :: 1638534 :: y;
    4219014 :: 1082374 :: 589958 :: 2162950 :: y;
  have y := 1581456 :: 5259526 :: 1114630 :: 1598726 :: 1056902 :: y;
  1597718 :: 4211206 :: 4227334 :: 1590406 :: y,
  have y :=
    have y :=
      have y := [1598475, 1598468, 1114372, 4210951, 1589393, 1638663];
      4210821 :: 1589649 :: 4210818 :: 1114244 :: 4219268 :: 4219275 :: y;
    have y := 1065232 :: 1057794 :: 1598096 :: 1597713 :: 1638660 :: 1590274 :: y;
    1638794 :: 1638791 :: 1590278 :: 1065617 :: 4219141 :: 1638659 :: y;
  have y :=
    have y := 4210822 :: 1056913 :: 1065360 :: 1114243 :: 1057798 :: 1589520 :: y;
    4219270 :: 1598470 :: 1114379 :: 1057040 :: 4219138 :: 1065989 :: y;
  have y := 4219142 :: 1590277 :: 1057169 :: 1065994 :: 4210954 :: 4210949 :: y;
  1057797 :: 1597841 :: 1638789 :: 1114247 :: 1114374 :: 1065991 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece3

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece4 : List Nat × List Nat × List Nat :=
([269492360, 71311497, 270024840, 104874121, 67698824, 101777544, 269500681, 71319816, 270033160, 104882441, 68223241,
    102301960, 67642377, 101721097, 68174856, 102253577, 67641872, 101720592, 68174353, 102253072],
  have y :=
    have y :=
      have y := [2114568, 1589400, 5783688, 1663240, 2114064];
      1082376 :: 1081872 :: 4211208 :: 1598728 :: y;
    have y := 1597720 :: 1597704 :: 5251208 :: 1130760 :: 1066248 :: y;
    1065240 :: 1590408 :: 4202632 :: 4219016 :: y;
  have y :=
    have y := 1654920 :: 5792008 :: 1057928 :: 2162952 :: 1114632 :: y;
    1056920 :: 1122440 :: 5259528 :: 1581584 :: y;
  have y := 533008 :: 4227336 :: 1589384 :: 1582088 :: 1638536 :: y;
  1056904 :: 533512 :: 1065224 :: 589960 :: y,
  have y :=
    have y :=
      have y := [4219268, 1598468, 1114372, 4210956, 1589393, 4210827];
      1597713 :: 1590274 :: 4219144 :: 4210818 :: 4210824 :: 1589904 :: y;
    have y := 1590283 :: 1065232 :: 1057794 :: 1598472 :: 1638796 :: 1065488 :: y;
    1598224 :: 1638665 :: 1589777 :: 1638659 :: 1065993 :: 1114250 :: y;
  have y :=
    have y := 1056913 :: 1590280 :: 1114243 :: 1114381 :: 1057803 :: 1057297 :: y;
    1057800 :: 1597969 :: 1114249 :: 4219138 :: 1065989 :: 1065745 :: y;
  have y := 1065996 :: 1638666 :: 1057424 :: 1638793 :: 4210949 :: 1598477 :: y;
  4219277 :: 4219147 :: 4210953 :: 1638789 :: 4219272 :: 1114376 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece5 : List Nat × List Nat × List Nat :=
([269492362, 71311499, 270024842, 104874123, 67698826, 101777546, 269500683, 71319818, 270033162, 104882443, 68223243,
    102301962, 67642379, 101721099, 68174858, 102253579, 67642000, 101720720, 68174481, 102253200],
  have y :=
    have y :=
      have y := [589962, 5251210, 1065242, 533136, 1663242];
      1065226 :: 4219018 :: 1582090 :: 1082378 :: y;
    have y := 1114634 :: 1056906 :: 2114192 :: 4202634 :: 1598730 :: y;
    1581712 :: 1082000 :: 533514 :: 1056922 :: y;
  have y :=
    have y := 5792010 :: 2162954 :: 1066250 :: 4211210 :: 1590410 :: y;
    2114570 :: 5259530 :: 1597722 :: 1654922 :: y;
  have y := 4227338 :: 1589386 :: 1597706 :: 1122442 :: 1130762 :: y;
  1638538 :: 1057930 :: 1589402 :: 5783690 :: y,
  have y :=
    have y :=
      have y := [1598474, 1598468, 1114383, 1114372, 1589393, 4210826];
      1597713 :: 1590274 :: 4210818 :: 1589905 :: 4219274 :: 4219268 :: y;
    have y := 1114251 :: 1590282 :: 1065232 :: 1057794 :: 1598097 :: 4210958 :: y;
    1057793 :: 1638795 :: 1065616 :: 1056784 :: 1638659 :: 1065998 :: y;
  have y :=
    have y := 1065989 :: 4219138 :: 1056913 :: 1598352 :: 1114243 :: 1057802 :: y;
    1638798 :: 1065995 :: 4210955 :: 4210949 :: 1114378 :: 1065873 :: y;
  have y := 4219279 :: 1598479 :: 1589264 :: 1638667 :: 1638656 :: 1057425 :: y;
  4219146 :: 4210817 :: 4219137 :: 1638789 :: 1114240 :: 1590273 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece5

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece6 : List Nat × List Nat × List Nat :=
([269492364, 71311501, 270024844, 104874125, 67698828, 101777548, 269500685, 71319820, 270033164, 104882445, 68223245,
    102301964, 67642381, 101721101, 68174860, 102253581, 67642128, 101720848, 68174609, 102253328],
  have y :=
    have y :=
      have y := [533264, 1057932, 1082128, 1597708, 1581840];
      5792012 :: 2162956 :: 1663244 :: 4202636 :: y;
    have y := 533516 :: 1130764 :: 5783692 :: 1065244 :: 2114320 :: y;
    5251212 :: 1638540 :: 1122444 :: 1114636 :: y;
  have y :=
    have y := 2114572 :: 1589388 :: 1589404 :: 1065228 :: 4227340 :: y;
    1082380 :: 1056908 :: 4219020 :: 589964 :: y;
  have y := 1598732 :: 5259532 :: 1597724 :: 1056924 :: 1582092 :: y;
  1066252 :: 4211212 :: 1654924 :: 1590412 :: y,
  have y :=
    have y :=
      have y := [1598468, 1598465, 1114372, 4210957, 1589393, 1638662];
      1589648 :: 1064977 :: 1638669 :: 4210818 :: 4219268 :: 1057804 :: y;
    have y := 1114253 :: 1057794 :: 1638797 :: 1597713 :: 1065984 :: 1590274 :: y;
    1638784 :: 1590284 :: 1590279 :: 1638659 :: 4219148 :: 1065232 :: y;
  have y :=
    have y := 4210823 :: 1056913 :: 1114243 :: 1114380 :: 1057799 :: 1598225 :: y;
    4219265 :: 1598476 :: 1114369 :: 1065989 :: 4219138 :: 1065744 :: y;
  have y := 1065997 :: 4210944 :: 4219143 :: 1590033 :: 1057168 :: 4210949 :: y;
  4219276 :: 1597456 :: 4210828 :: 1638789 :: 1114246 :: 1057553 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece6

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece7 : List Nat × List Nat × List Nat :=
([269492366, 71311503, 270024846, 104874127, 67698830, 101777550, 269500687, 71319822, 270033166, 104882447, 68223247,
    102301966, 67642383, 101721103, 68174862, 102253583, 67642256, 101720976, 68174737, 102253456],
  have y :=
    have y :=
      have y := [5251214, 1589406, 2114574, 533392, 1598734];
      2114448 :: 1582094 :: 1597726 :: 1056926 :: y;
    have y := 533518 :: 1065246 :: 1082256 :: 1066254 :: 4202638 :: y;
    1590414 :: 1597710 :: 5259534 :: 1130766 :: y;
  have y :=
    have y := 5783694 :: 1654926 :: 1057934 :: 4227342 :: 4211214 :: y;
    1082382 :: 1638542 :: 1122446 :: 1065230 :: y;
  have y := 589966 :: 1663246 :: 5792014 :: 1589390 :: 2162958 :: y;
  1114638 :: 1056910 :: 1581968 :: 4219022 :: y,
  have y :=
    have y :=
      have y := [1057805, 1598468, 1114382, 1114372, 1065986, 1589393];
      1590274 :: 1597584 :: 1057806 :: 1638668 :: 4210818 :: 4219268 :: y;
    have y := 1057794 :: 1057681 :: 4210946 :: 4210959 :: 1597713 :: 4210830 :: y;
    1638659 :: 1065105 :: 1065999 :: 4219149 :: 1065232 :: 1114252 :: y;
  have y :=
    have y := 1590286 :: 1598353 :: 1056913 :: 1114243 :: 1590285 :: 4219267 :: y;
    1638799 :: 4210949 :: 1065872 :: 1114255 :: 4219138 :: 1065989 :: y;
  have y := 1057552 :: 1638786 :: 1590161 :: 1590032 :: 1114371 :: 1638671 :: y;
  4210829 :: 1638789 :: 4219150 :: 4219278 :: 1598467 :: 1598478 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece7

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece8 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [71303429, 268452101, 270008709, 104857988, 268460420];
      270032900 :: 104882181 :: 68222981 :: 102301700 :: 269484292 :: y;
    have y := 270008579 :: 104857858 :: 268460290 :: 269500421 :: 71319556 :: y;
    67698690 :: 101777410 :: 269484163 :: 71303298 :: 268451970 :: y;
  have y :=
    have y := 102253568 :: 269492226 :: 71311363 :: 270024706 :: 104873987 :: y;
    68223232 :: 102301953 :: 67642368 :: 101721088 :: 68174849 :: y;
  have y := 101777537 :: 269500672 :: 71319809 :: 270033153 :: 104882432 :: y;
  269492353 :: 71311488 :: 270024833 :: 104874112 :: 67698817 :: y,
  have y :=
    have y :=
      have y :=
        have y := [4219268, 5259268, 4218886, 1114372, 1114372, 1114372, 1589392];
        4210818 :: 4210818 :: 4210818 :: 4210818 :: 4219268 :: 4219268 :: 4219268 :: y;
      have y := 5767426 :: 1590400 :: 1638406 :: 4194690 :: 4227076 :: 4210692 :: 5251074 :: y;
      5783680 :: 1654912 :: 1057920 :: 4194568 :: 2162944 :: 4218882 :: 4202498 :: y;
    have y :=
      have y := 4219138 :: 4219138 :: 1638528 :: 1114242 :: 1114242 :: 1114242 :: 1057792 :: y;
      1122432 :: 1114368 :: 1066240 :: 1065988 :: 1065988 :: 4219138 :: 4219138 :: y;
    have y := 1638788 :: 1638788 :: 1638788 :: 1114120 :: 4194692 :: 589952 :: 4219264 :: y;
    1598464 :: 1114114 :: 4194694 :: 1663232 :: 4219136 :: 4218884 :: 2162692 :: y;
  have y :=
    have y :=
      have y := 1114116 :: 4210690 :: 5251200 :: 1130752 :: 1598468 :: 1598468 :: 2114560 :: y;
      1597712 :: 1065984 :: 1590274 :: 1590274 :: 4219008 :: 1582080 :: 1654786 :: y;
    have y := 4194562 :: 4194820 :: 1065232 :: 533504 :: 1057794 :: 1057794 :: 4202624 :: y;
    1638784 :: 5792000 :: 4210696 :: 1638658 :: 1638658 :: 1638658 :: 5767556 :: y;
  have y :=
    have y := 1130500 :: 5243140 :: 5783554 :: 4211200 :: 1056912 :: 1662980 :: 5243010 :: y;
    4194434 :: 4210948 :: 4210948 :: 4210948 :: 4210948 :: 1638402 :: 5259520 :: y;
  have y := 4210944 :: 1638656 :: 1638404 :: 4194564 :: 1122306 :: 1082368 :: 4227328 :: y;
  4210816 :: 1598720 :: 5791748 :: 1114624 :: 1114240 :: 1590272 :: 589826 :: y,
  [24835, 1056896, 1589376, 16515, 24965, 1064964, 1573122, 1056771, 1589251, 1597696, 1597445, 1573252, 16644, 1065217,
    1048837, 1048706])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece8

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece9 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102301969, 67642384, 101721104, 68174865, 102253584];
      269500688 :: 71319825 :: 270033169 :: 104882448 :: 68223248 :: y;
    have y := 71311504 :: 270024849 :: 104874128 :: 67698833 :: 101777553 :: y;
    270033924 :: 104883205 :: 68224005 :: 102302724 :: 269492369 :: y;
  have y :=
    have y := 272654724 :: 270074245 :: 104923524 :: 269501445 :: 71320580 :: y;
    67699714 :: 101778434 :: 272646405 :: 269549828 :: 71368965 :: y;
  have y := 104923394 :: 269493250 :: 71312387 :: 270025730 :: 104875011 :: y;
  272646274 :: 269549699 :: 71368834 :: 272654594 :: 270074115 :: y,
  have y :=
    have y :=
      have y :=
        have y := [4211972, 4211716, 5792016, 4276484, 4259970, 5784578];
        1638672 :: 4210964 :: 1590288 :: 5833092 :: 1115144 :: 1639428 :: y;
      have y := 5792772 :: 1114258 :: 4210832 :: 1115138 :: 1638544 :: 1057808 :: y;
      4228100 :: 4276354 :: 589968 :: 1638800 :: 1115396 :: 4220162 :: y;
    have y :=
      have y := 5832962 :: 1590416 :: 4219906 :: 4219154 :: 5259536 :: 5252098 :: y;
      1590290 :: 4260104 :: 4220292 :: 1663248 :: 1639430 :: 4227344 :: y;
    have y := 5783696 :: 4210960 :: 1654928 :: 4203522 :: 1057936 :: 4284674 :: y;
    1115266 :: 1582096 :: 4210834 :: 4284804 :: 5251216 :: 1598484 :: y;
  have y :=
    have y :=
      have y := 1114256 :: 4260226 :: 533520 :: 4202640 :: 1639426 :: 1057810 :: y;
      5308676 :: 1638804 :: 1639682 :: 4219280 :: 4260228 :: 1066256 :: y;
    have y := 1131524 :: 2162960 :: 2114576 :: 1598480 :: 4219908 :: 2163716 :: y;
    4211714 :: 4219024 :: 1082384 :: 1638674 :: 4211842 :: 1066004 :: y;
  have y :=
    have y := 1066000 :: 1598736 :: 1655810 :: 4219152 :: 1115140 :: 4260100 :: y;
    1130768 :: 1123330 :: 1114640 :: 1114388 :: 1114384 :: 1639812 :: y;
  have y := 1664004 :: 4260230 :: 4211216 :: 4260098 :: 4260356 :: 590850 :: y;
  4219910 :: 5260292 :: 1122448 :: 4219284 :: 4211720 :: 5308546 :: y,
  have y :=
    have y :=
      have y := [4219269, 4219269, 1114373, 1114373, 1589392, 1589392];
      1114242 :: 8405253 :: 1067013 :: 1704195 :: 4210819 :: 4210819 :: y;
    have y := 1179908 :: 1065988 :: 1065988 :: 4219139 :: 4219139 :: 1114242 :: y;
    1590275 :: 1598469 :: 1598469 :: 8405122 :: 1638788 :: 1638788 :: y;
  have y :=
    have y := 1179779 :: 1057795 :: 1057795 :: 1597712 :: 1597712 :: 1590275 :: y;
    1056912 :: 8413572 :: 1638658 :: 1638658 :: 1065233 :: 1065233 :: y;
  have y := 1704325 :: 4210948 :: 4210948 :: 1065248 :: 1597729 :: 1056912 :: y;
  1058818 :: 8413442 :: 1591298 :: 1056929 :: 1589409 :: 1599492 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece9

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece10 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102301985, 67642400, 101721120, 68174881, 102253600];
      269500704 :: 71319841 :: 270033185 :: 104882464 :: 68223264 :: y;
    have y := 71311520 :: 270024865 :: 104874144 :: 67698849 :: 101777569 :: y;
    270034948 :: 104884229 :: 68225029 :: 102303748 :: 269492385 :: y;
  have y :=
    have y := 276849028 :: 270139781 :: 104989060 :: 269502469 :: 71321604 :: y;
    67700738 :: 101779458 :: 276840709 :: 269615364 :: 71434501 :: y;
  have y := 104988930 :: 269494274 :: 71313411 :: 270026754 :: 104876035 :: y;
  276840578 :: 269615235 :: 71434370 :: 276848898 :: 270139651 :: y,
  have y :=
    have y :=
      have y :=
        have y := [4220932, 4325892, 1640836, 1114272, 4325764, 1590304];
        4219300 :: 1114274 :: 1654944 :: 4210848 :: 1665028 :: 4211232 :: y;
      have y := 1124354 :: 4325636 :: 4212996 :: 1656834 :: 1116164 :: 4212738 :: y;
      1638816 :: 5792032 :: 4342020 :: 591874 :: 1663264 :: 1130784 :: y;
    have y :=
      have y := 1057952 :: 5793796 :: 4212744 :: 5898628 :: 4325634 :: 4219170 :: y;
      1638560 :: 5374082 :: 4220934 :: 1057824 :: 5783712 :: 4210980 :: y;
    have y := 4325506 :: 5253122 :: 1122464 :: 5785602 :: 1638688 :: 4325766 :: y;
    4220930 :: 1598752 :: 1640452 :: 1114656 :: 589984 :: 4229124 :: y;
  have y :=
    have y :=
      have y := 4221186 :: 4227360 :: 1590432 :: 1638820 :: 1116162 :: 5259552 :: y;
      1598500 :: 2114592 :: 5261316 :: 1116420 :: 4210976 :: 4350210 :: y;
    have y := 1638690 :: 4210850 :: 1116290 :: 4350340 :: 5251232 :: 4221316 :: y;
    1066020 :: 2162976 :: 1066016 :: 4212740 :: 4341890 :: 1582112 :: y;
  have y :=
    have y := 4325762 :: 1640454 :: 533536 :: 1114404 :: 4202656 :: 1590306 :: y;
    2164740 :: 1114400 :: 1066272 :: 5898498 :: 4204546 :: 1116168 :: y;
  have y := 1598496 :: 1640450 :: 5374212 :: 1132548 :: 4219296 :: 4325640 :: y;
  1057826 :: 1640706 :: 4212866 :: 4219168 :: 4219040 :: 1082400 :: y,
  have y :=
    have y :=
      have y := [4210819, 1589425, 4219269, 1114373, 1769861, 1589392];
      8405252 :: 1067012 :: 1056945 :: 12599426 :: 12607876 :: 1704194 :: y;
    have y := 1179909 :: 12607746 :: 1065988 :: 4219139 :: 1114242 :: 1769731 :: y;
    1597712 :: 1590275 :: 1245444 :: 1598469 :: 8405123 :: 1638788 :: y;
  have y :=
    have y := 1638658 :: 1597745 :: 1065233 :: 1179778 :: 1057795 :: 12599557 :: y;
    1245315 :: 1600516 :: 1597728 :: 1056912 :: 1065264 :: 8413573 :: y;
  have y := 1589408 :: 1599493 :: 1704324 :: 1068037 :: 4210948 :: 1065249 :: y;
  1058819 :: 8413443 :: 1591299 :: 1056928 :: 1059842 :: 1592322 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece10

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece11 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102302001, 67642416, 101721136, 68174897, 102253616];
      269500720 :: 71319857 :: 270033201 :: 104882480 :: 68223280 :: y;
    have y := 71311536 :: 270024881 :: 104874160 :: 67698865 :: 101777585 :: y;
    270035972 :: 104885253 :: 68226053 :: 102304772 :: 269492401 :: y;
  have y :=
    have y := 281043332 :: 270205317 :: 105054596 :: 269503493 :: 71322628 :: y;
    67701762 :: 101780482 :: 281035013 :: 269680900 :: 71500037 :: y;
  have y := 105054466 :: 269495298 :: 71314435 :: 270027778 :: 104877059 :: y;
  281034882 :: 269680771 :: 71499906 :: 281043202 :: 270205187 :: y,
  have y :=
    have y :=
      have y :=
        have y := [1641474, 1590448, 1133572, 533552, 1638576, 1657858];
        1125378 :: 590000 :: 1638832 :: 5792048 :: 4213762 :: 4214020 :: y;
      have y := 1598512 :: 1057842 :: 592898 :: 1641730 :: 1057968 :: 1590322 :: y;
      4213768 :: 5794820 :: 1666052 :: 1066036 :: 4210996 :: 4391300 :: y;
    have y :=
      have y := 5439748 :: 1654960 :: 4221958 :: 1114290 :: 4210864 :: 4391176 :: y;
      1641476 :: 4391172 :: 5254146 :: 1638836 :: 4213890 :: 1114672 :: y;
    have y := 4391428 :: 4205570 :: 4219316 :: 4219186 :: 2114608 :: 5259568 :: y;
    5439618 :: 5783728 :: 1066032 :: 4210992 :: 4391302 :: 1082416 :: y;
  have y :=
    have y :=
      have y := 4211248 :: 4407426 :: 4222340 :: 1638704 :: 5262340 :: 4210866 :: y;
      4213764 :: 4407556 :: 4391042 :: 5251248 :: 5786626 :: 1122480 :: y;
    have y := 4202672 :: 4221954 :: 1598768 :: 4391298 :: 4219056 :: 1057840 :: y;
    5964164 :: 4391170 :: 1114288 :: 4219312 :: 1641860 :: 1114420 :: y;
  have y :=
    have y := 4222210 :: 1117314 :: 4415746 :: 1117186 :: 4227376 :: 2165764 :: y;
    4230148 :: 1638706 :: 1590320 :: 1117444 :: 4415876 :: 1117188 :: y;
  have y := 1130800 :: 1598516 :: 1117192 :: 2162992 :: 1663280 :: 4219184 :: y;
  4221956 :: 1114416 :: 1641478 :: 1066288 :: 1582128 :: 5964034 :: y,
  have y :=
    have y :=
      have y := [4219269, 1114373, 1769860, 16802050, 1589392, 1065280];
      1056944 :: 12599427 :: 12607877 :: 4210819 :: 1589424 :: 1069061 :: y;
    have y := 1310851 :: 1114242 :: 1769730 :: 1060866 :: 1593346 :: 1835397 :: y;
    1597761 :: 1638788 :: 12607747 :: 16793861 :: 1065988 :: 4219139 :: y;
  have y :=
    have y := 1597712 :: 1590275 :: 1245445 :: 16793730 :: 1598469 :: 16802180 :: y;
    1835267 :: 1638658 :: 1597744 :: 1065233 :: 1057795 :: 12599556 :: y;
  have y := 1056961 :: 1589441 :: 1056912 :: 1310980 :: 1601540 :: 1065265 :: y;
  1059843 :: 1592323 :: 1068036 :: 4210948 :: 1245314 :: 1600517 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece11

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece12 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102302017, 67642432, 101721152, 68174913, 102253632];
      269500736 :: 71319873 :: 270033217 :: 104882496 :: 68223296 :: y;
    have y := 71311552 :: 270024897 :: 104874176 :: 67698881 :: 101777601 :: y;
    270036996 :: 104886277 :: 68227077 :: 102305796 :: 269492417 :: y;
  have y :=
    have y := 285237636 :: 270270853 :: 105120132 :: 269504517 :: 71323652 :: y;
    67702786 :: 101781506 :: 285229317 :: 269746436 :: 71565573 :: y;
  have y := 105120002 :: 269496322 :: 71315459 :: 270028802 :: 104878083 :: y;
  285229186 :: 269746307 :: 71565442 :: 285237506 :: 270270723 :: y,
  have y :=
    have y :=
      have y :=
        have y := [1642754, 1057858, 1114436, 1638720, 1642884, 4456834];
        1066048 :: 4210882 :: 4219332 :: 1118468 :: 1118210 :: 1598528 :: y;
      have y := 1667076 :: 1598784 :: 4481282 :: 1582144 :: 1082432 :: 6029570 :: y;
      5251264 :: 533568 :: 4481412 :: 4222980 :: 1654976 :: 4214792 :: y;
    have y :=
      have y := 1642500 :: 4219202 :: 4202688 :: 1638848 :: 1066304 :: 4214914 :: y;
      2163008 :: 4456836 :: 4456712 :: 2114624 :: 4215044 :: 590016 :: y;
    have y := 1658882 :: 5259584 :: 1130816 :: 4214786 :: 1642498 :: 4211012 :: y;
    4222982 :: 1114432 :: 5783744 :: 1126402 :: 5505284 :: 5795844 :: y;
  have y :=
    have y :=
      have y := 4456708 :: 4211264 :: 4231172 :: 1638852 :: 593922 :: 5263364 :: y;
      1114304 :: 1642502 :: 4456964 :: 4219328 :: 4214788 :: 4219072 :: y;
    have y := 5505154 :: 5255170 :: 4223234 :: 1663296 :: 4219200 :: 4223364 :: y;
    4206594 :: 1590338 :: 1590464 :: 4472962 :: 1638722 :: 1590336 :: y;
  have y :=
    have y := 4222978 :: 4211008 :: 4473092 :: 4456578 :: 1114306 :: 1057984 :: y;
    4456838 :: 5792064 :: 6029700 :: 4456706 :: 1118216 :: 1057856 :: y;
  have y := 4210880 :: 1638592 :: 1114688 :: 1118338 :: 5787650 :: 2166788 :: y;
  4227392 :: 1118212 :: 1066052 :: 1122496 :: 1134596 :: 1598532 :: y,
  have y :=
    have y :=
      have y := [4210819, 1069060, 4219269, 1114373, 16802051, 1589392];
      20996484 :: 1594370 :: 1376516 :: 1602564 :: 1597777 :: 1065281 :: y;
    have y := 1114242 :: 1060867 :: 1593347 :: 1061890 :: 1835396 :: 1065296 :: y;
    1070085 :: 1376387 :: 16793860 :: 1065988 :: 4219139 :: 1310850 :: y;
  have y :=
    have y := 1598469 :: 1589457 :: 16802181 :: 1597760 :: 1638788 :: 20996354 :: y;
    1057795 :: 1597712 :: 1590275 :: 1900933 :: 16793731 :: 1900803 :: y;
  have y := 1310981 :: 1601541 :: 20988165 :: 1835266 :: 1638658 :: 1065233 :: y;
  20988034 :: 4210948 :: 1056977 :: 1056960 :: 1589440 :: 1056912 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece12

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece13 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102302033, 67642448, 101721168, 68174929, 102253648];
      269500752 :: 71319889 :: 270033233 :: 104882512 :: 68223312 :: y;
    have y := 71311568 :: 270024913 :: 104874192 :: 67698897 :: 101777617 :: y;
    270038020 :: 104887301 :: 68228101 :: 102306820 :: 269492433 :: y;
  have y :=
    have y := 289431940 :: 270336389 :: 105185668 :: 269505541 :: 71324676 :: y;
    67703810 :: 101782530 :: 289423621 :: 269811972 :: 71631109 :: y;
  have y := 105185538 :: 269497346 :: 71316483 :: 270029826 :: 104879107 :: y;
  289423490 :: 269811843 :: 71630978 :: 289431810 :: 270336259 :: y,
  have y :=
    have y :=
      have y :=
        have y := [4522374, 533584, 4546948, 5570690, 1638868, 1122512];
        4538628 :: 4522114 :: 1598548 :: 4538498 :: 1114320 :: 1119234 :: y;
      have y := 6095106 :: 4522370 :: 1119240 :: 4227408 :: 4215938 :: 1638864 :: y;
      5251280 :: 2114640 :: 4216068 :: 1598544 :: 1114452 :: 1638736 :: y;
    have y :=
      have y := 4219088 :: 1638738 :: 1082448 :: 4224004 :: 6095236 :: 2167812 :: y;
      1119236 :: 4215810 :: 4202704 :: 1066064 :: 4546818 :: 1598800 :: y;
    have y := 1114322 :: 1119492 :: 1066320 :: 4211280 :: 1114704 :: 1057874 :: y;
    2163024 :: 1663312 :: 4219216 :: 4215816 :: 1668100 :: 1643908 :: y;
  have y :=
    have y :=
      have y := 4219218 :: 1135620 :: 1130832 :: 5788674 :: 1659906 :: 1590354 :: y;
      1643524 :: 1127426 :: 1590352 :: 4219348 :: 1114448 :: 1643522 :: y;
    have y := 4522242 :: 4210896 :: 594946 :: 1638608 :: 1643778 :: 1057872 :: y;
    4224258 :: 590032 :: 5796868 :: 5792080 :: 4522372 :: 4219344 :: y;
  have y :=
    have y := 5570820 :: 4211028 :: 4224388 :: 5264388 :: 4224006 :: 4522248 :: y;
    1590480 :: 5256194 :: 1066068 :: 5259600 :: 4232196 :: 1119362 :: y;
  have y := 4211024 :: 1654992 :: 1058000 :: 4224002 :: 4522244 :: 4215812 :: y;
  1582160 :: 4522500 :: 4210898 :: 4207618 :: 1643526 :: 5783760 :: y,
  have y :=
    have y :=
      have y := [4210819, 1071109, 4219269, 1114373, 1603588, 1589392];
      20996485 :: 1594371 :: 1376517 :: 1062914 :: 1597776 :: 1602565 :: y;
    have y := 1597793 :: 1065988 :: 4219139 :: 1114242 :: 1061891 :: 1065297 :: y;
    1070084 :: 1376386 :: 1595394 :: 25182469 :: 1065312 :: 1442052 :: y;
  have y :=
    have y := 25190788 :: 1900802 :: 1598469 :: 1589456 :: 1638788 :: 20996355 :: y;
    1065233 :: 1057795 :: 1597712 :: 1590275 :: 25182338 :: 1900932 :: y;
  have y := 25190658 :: 1056912 :: 1966469 :: 1966339 :: 20988164 :: 1638658 :: y;
  20988035 :: 1056993 :: 4210948 :: 1056976 :: 1589473 :: 1441923 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece13

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece14 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102302049, 67642464, 101721184, 68174945, 102253664];
      269500768 :: 71319905 :: 270033249 :: 104882528 :: 68223328 :: y;
    have y := 71311584 :: 270024929 :: 104874208 :: 67698913 :: 101777633 :: y;
    270039044 :: 104888325 :: 68229125 :: 102307844 :: 269492449 :: y;
  have y :=
    have y := 293626244 :: 270401925 :: 105251204 :: 269506565 :: 71325700 :: y;
    67704834 :: 101783554 :: 293617925 :: 269877508 :: 71696645 :: y;
  have y := 105251074 :: 269498370 :: 71317507 :: 270030850 :: 104880131 :: y;
  293617794 :: 269877379 :: 71696514 :: 293626114 :: 270401795 :: y,
  have y :=
    have y :=
      have y :=
        have y := [4587780, 4227424, 4233220, 4219360, 5259616, 1655008];
        4219364 :: 4225026 :: 4211040 :: 1120264 :: 1644548 :: 4225030 :: y;
      have y := 4225028 :: 1120386 :: 4588036 :: 1638754 :: 2114656 :: 4210914 :: y;
      4612484 :: 1066080 :: 5636226 :: 2163040 :: 4225282 :: 1082464 :: y;
    have y :=
      have y := 1128450 :: 1114464 :: 1066336 :: 4604034 :: 1644546 :: 1130848 :: y;
      4225412 :: 1590370 :: 5251296 :: 1122528 :: 4604164 :: 4587650 :: y;
    have y := 2168836 :: 1669124 :: 1114468 :: 6160642 :: 4219104 :: 1057888 :: y;
    4587910 :: 1114336 :: 1066084 :: 4211044 :: 6160772 :: 5797892 :: y;
  have y :=
    have y :=
      have y := 4216962 :: 5783776 :: 1136644 :: 1120260 :: 1644550 :: 4219232 :: y;
      1114338 :: 4587906 :: 1590368 :: 1638884 :: 4216834 :: 5257218 :: y;
    have y := 1114720 :: 1120516 :: 1598564 :: 4208642 :: 595970 :: 1644802 :: y;
    5792096 :: 1663328 :: 4612354 :: 4216840 :: 1582176 :: 4202720 :: y;
  have y :=
    have y := 1638624 :: 1660930 :: 1590496 :: 1644932 :: 4219234 :: 5265412 :: y;
    4587778 :: 590048 :: 4216836 :: 1058016 :: 5789698 :: 533600 :: y;
  have y := 1598560 :: 4587908 :: 4211296 :: 1057890 :: 4217092 :: 1638752 :: y;
  4210912 :: 5636356 :: 1598816 :: 4587784 :: 1120258 :: 1638880 :: y,
  have y :=
    have y :=
      have y := [1596418, 1071108, 4219269, 1114373, 1589392, 29376642];
      1507459 :: 2032005 :: 1062915 :: 2031875 :: 1063938 :: 4210819 :: y;
    have y := 1597792 :: 1065988 :: 4219139 :: 1114242 :: 29385092 :: 1065328 :: y;
    1638788 :: 1072133 :: 1595395 :: 25182468 :: 1065313 :: 1442053 :: y;
  have y :=
    have y := 25182339 :: 1589489 :: 25190789 :: 1598469 :: 29384962 :: 1597809 :: y;
    1638658 :: 1065233 :: 1057795 :: 1604612 :: 1597712 :: 1590275 :: y;
  have y := 25190659 :: 1056912 :: 29376773 :: 1966468 :: 1507588 :: 1966338 :: y;
  1056992 :: 1057009 :: 1603589 :: 1589472 :: 4210948 :: 1441922 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece14

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.piece15 : List Nat × List Nat × List Nat :=
(have y :=
    have y :=
      have y := [102302065, 67642480, 101721200, 68174961, 102253680];
      269500784 :: 71319921 :: 270033265 :: 104882544 :: 68223344 :: y;
    have y := 71311600 :: 270024945 :: 104874224 :: 67698929 :: 101777649 :: y;
    270040068 :: 104889349 :: 68230149 :: 102308868 :: 269492465 :: y;
  have y :=
    have y := 297820548 :: 270467461 :: 105316740 :: 269507589 :: 71326724 :: y;
    67705858 :: 101784578 :: 297812229 :: 269943044 :: 71762181 :: y;
  have y := 105316610 :: 269499394 :: 71318531 :: 270031874 :: 104881155 :: y;
  297812098 :: 269942915 :: 71762050 :: 297820418 :: 270467331 :: y,
  have y :=
    have y :=
      have y :=
        have y := [1122544, 5266436, 5798916, 1638768, 1638640, 1066100];
        4219120 :: 1057904 :: 4210930 :: 590064 :: 1645574 :: 4218116 :: y;
      have y := 4669700 :: 4219376 :: 1114736 :: 4217860 :: 1598832 :: 1121410 :: y;
      1121540 :: 1129474 :: 4653314 :: 4227440 :: 1645570 :: 1645572 :: y;
    have y :=
      have y := 4653572 :: 1590384 :: 4653444 :: 596994 :: 1121288 :: 5251312 :: y;
      4202736 :: 1590386 :: 2163056 :: 4217864 :: 4653320 :: 1638770 :: y;
    have y := 1582192 :: 4217986 :: 4226054 :: 1130864 :: 4234244 :: 5701892 :: y;
    4217858 :: 5258242 :: 4653316 :: 1066352 :: 4211312 :: 4669570 :: y;
  have y :=
    have y :=
      have y := 4226306 :: 2169860 :: 533616 :: 1114354 :: 1661954 :: 1638900 :: y;
      4678020 :: 5701762 :: 1638896 :: 1663344 :: 4209666 :: 1137668 :: y;
    have y := 1114352 :: 1057906 :: 1114484 :: 1598576 :: 4219248 :: 4653446 :: y;
    4210928 :: 5790722 :: 1114480 :: 1598580 :: 4653186 :: 4226436 :: y;
  have y :=
    have y := 4219380 :: 4226052 :: 6226178 :: 1655024 :: 1670148 :: 4653442 :: y;
    1121284 :: 5792112 :: 4677890 :: 4226050 :: 1645956 :: 6226308 :: y;
  have y := 1082480 :: 1590512 :: 4219250 :: 2114672 :: 5259632 :: 1121282 :: y;
  5783792 :: 1066096 :: 4211056 :: 1058032 :: 4211060 :: 1645826 :: y,
  have y :=
    have y :=
      have y := [4210819, 1596419, 4219269, 1114373, 1589392, 29376643];
      1065216 :: 2032004 :: 1048836 :: 2031874 :: 1063939 :: 1048707 :: y;
    have y := 1573253 :: 1114242 :: 29385093 :: 1065329 :: 1507458 :: 16645 :: y;
    1072132 :: 1589250 :: 1597697 :: 1597444 :: 1065988 :: 4219139 :: y;
  have y :=
    have y := 1598469 :: 1573123 :: 1597808 :: 29384963 :: 1638788 :: 1056770 :: y;
    1057795 :: 1604613 :: 1064965 :: 1597712 :: 1590275 :: 1589488 :: y;
  have y := 29376772 :: 1507589 :: 1638658 :: 16514 :: 1065233 :: 24964 :: y;
  1057008 :: 24834 :: 1056897 :: 4210948 :: 1589377 :: 1056912 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.piece15

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.pieces : List
  (List (ObeliskV6.Bridges.QuaternionFiveClass.C5 64) ×
    List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64)) :=
List.map ObeliskV6.Bridges.QuaternionFiveClass.dec
  [ObeliskV6.Bridges.QuaternionFiveClass.piece0, ObeliskV6.Bridges.QuaternionFiveClass.piece1,
    ObeliskV6.Bridges.QuaternionFiveClass.piece2, ObeliskV6.Bridges.QuaternionFiveClass.piece3,
    ObeliskV6.Bridges.QuaternionFiveClass.piece4, ObeliskV6.Bridges.QuaternionFiveClass.piece5,
    ObeliskV6.Bridges.QuaternionFiveClass.piece6, ObeliskV6.Bridges.QuaternionFiveClass.piece7,
    ObeliskV6.Bridges.QuaternionFiveClass.piece8, ObeliskV6.Bridges.QuaternionFiveClass.piece9,
    ObeliskV6.Bridges.QuaternionFiveClass.piece10, ObeliskV6.Bridges.QuaternionFiveClass.piece11,
    ObeliskV6.Bridges.QuaternionFiveClass.piece12, ObeliskV6.Bridges.QuaternionFiveClass.piece13,
    ObeliskV6.Bridges.QuaternionFiveClass.piece14, ObeliskV6.Bridges.QuaternionFiveClass.piece15]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.pieces

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.Z : List (ObeliskV6.Bridges.QuaternionFiveClass.C5 64) :=
List.flatMap
  (fun
      (p :
        List (ObeliskV6.Bridges.QuaternionFiveClass.C5 64) ×
          List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64)) =>
    p.fst)
  ObeliskV6.Bridges.QuaternionFiveClass.pieces
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.Z

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece0_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece0_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece0_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece0_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece1_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece1_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece1_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece1_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece2_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece2_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece2_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece2_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece3_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece3_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece3_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece3_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece4_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece4_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece4_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece4_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece5_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece5_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece5_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece5_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece6_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece6_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece6_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece6_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece7_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece7_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece7_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece7_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece8_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece8_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece8_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece8_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece9_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece9_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece9_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece9_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece10_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece10_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece10_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece10_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece11_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece11_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece11_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece11_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece12_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece12_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece12_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece12_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece13_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece13_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece13_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece13_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece14_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece14_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece14_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece14_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.piece15_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.piece15_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.piece15_ok :
  (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).fst).Perm
    ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).snd.snd ++
      ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).snd.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.piece15_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pieces_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pieces_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pieces_ok
  (p :
    List (ObeliskV6.Bridges.QuaternionFiveClass.C5 64) ×
      List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64) × List (ObeliskV6.Bridges.QuaternionFiveClass.C4 64)) :
  p ∈ ObeliskV6.Bridges.QuaternionFiveClass.pieces →
    (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm p.fst).Perm
      (p.snd.snd ++ (p.snd.fst ++ List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4 p.snd.fst))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pieces_ok

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge0 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1065361, 1597840, 1057296, 1589776];
        1589393 :: 1597585 :: 1065232 :: 1597713 :: y;
      have y := 1056913 :: 1056913 :: 1065104 :: 1589393 :: y;
      1056785 :: 1064976 :: 1589265 :: 1597457 :: y;
    have y :=
      have y := 4219145 :: 1638664 :: 1057801 :: 1590281 :: y;
      1065990 :: 1598471 :: 4210825 :: 1114248 :: y;
    have y := 4210950 :: 1114375 :: 4219271 :: 1638790 :: y;
    4219268 :: 1638789 :: 1065989 :: 1598468 :: y;
  have y :=
    have y :=
      have y := 1590274 :: 1598466 :: 4210949 :: 1114372 :: y;
      1057794 :: 1057794 :: 1065987 :: 1590274 :: y;
    have y := 1638659 :: 1638659 :: 4219266 :: 1638787 :: y;
    4210947 :: 4219138 :: 4219138 :: 1114370 :: y;
  have y :=
    have y := 4210818 :: 4210818 :: 1114243 :: 1114243 :: y;
    1057792 :: 1065985 :: 1590272 :: 1598464 :: y;
  have y := 1114368 :: 1638657 :: 4219264 :: 1638785 :: y;
  4210816 :: 1114241 :: 4210945 :: 4219136 :: y,
  [])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge0

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge1 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1597968, 1065617, 1598096, 1057680, 1590160];
        1057169 :: 1065360 :: 1589649 :: 1597841 :: 1065489 :: y;
      have y := 1065232 :: 1065232 :: 1597713 :: 1597713 :: 1597713 :: y;
      1056913 :: 1056913 :: 1589393 :: 1589393 :: 1065232 :: y;
    have y :=
      have y := 1114254 :: 4219151 :: 1638670 :: 1057807 :: 1590287 :: y;
      4219275 :: 1638794 :: 1065994 :: 1598475 :: 4210831 :: y;
    have y := 1638792 :: 1065992 :: 1598473 :: 4210954 :: 1114379 :: y;
    1590278 :: 1598470 :: 4210952 :: 1114377 :: 4219273 :: y;
  have y :=
    have y :=
      have y := 1638663 :: 4219270 :: 1638791 :: 1057798 :: 1065991 :: y;
      4210822 :: 1114247 :: 4210951 :: 4219142 :: 1114374 :: y;
    have y := 1065989 :: 1065989 :: 1598468 :: 1598468 :: 1598468 :: y;
    4219268 :: 1638789 :: 1638789 :: 1638789 :: 1065989 :: y;
  have y :=
    have y := 1114372 :: 1114372 :: 1114372 :: 4219268 :: 4219268 :: y;
    1590274 :: 1590274 :: 4210949 :: 4210949 :: 4210949 :: y;
  have y := 4219138 :: 1638659 :: 1638659 :: 1057794 :: 1057794 :: y;
  4210818 :: 4210818 :: 1114243 :: 1114243 :: 4219138 :: y,
  [4210820, 1114244, 4219140, 1638660, 1057796, 1590276, 1057040, 1589520])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge1

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge2 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1598097, 1065745, 1598224, 1065873, 1598352];
        1057297 :: 1065488 :: 1589777 :: 1597969 :: 1065616 :: y;
      have y := 1589393 :: 1065232 :: 1065232 :: 1597713 :: 1597713 :: y;
      1056784 :: 1589264 :: 1056913 :: 1056913 :: 1589393 :: y;
    have y :=
      have y := 1114383 :: 4219279 :: 1638798 :: 1065998 :: 1598479 :: y;
      4219277 :: 1638796 :: 1065996 :: 1598477 :: 4210958 :: y;
    have y := 1638795 :: 1065995 :: 1598474 :: 4210956 :: 1114381 :: y;
    1590280 :: 1598472 :: 4210955 :: 1114378 :: 4219274 :: y;
  have y :=
    have y :=
      have y := 1638665 :: 4219272 :: 1638793 :: 1057800 :: 1065993 :: y;
      4210824 :: 1114249 :: 4210953 :: 4219144 :: 1114376 :: y;
    have y := 1638789 :: 1065989 :: 1065989 :: 1598468 :: 1598468 :: y;
    1114372 :: 1114372 :: 4219268 :: 4219268 :: 1638789 :: y;
  have y :=
    have y := 1057794 :: 1590274 :: 1590274 :: 4210949 :: 4210949 :: y;
    4219138 :: 4219138 :: 1638659 :: 1638659 :: 1057794 :: y;
  have y := 1590273 :: 4210818 :: 4210818 :: 1114243 :: 1114243 :: y;
  4210817 :: 1114240 :: 4219137 :: 1638656 :: 1057793 :: y,
  [4210826, 1114250, 4219146, 1638666, 1057802, 1590282, 1057424, 1589904])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge2

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge3 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1598225, 1057681, 1065872, 1590161, 1598353];
        1597713 :: 1597713 :: 1057168 :: 1589648 :: 1065744 :: y;
      have y := 1589393 :: 1589393 :: 1597584 :: 1065232 :: 1065232 :: y;
      1064977 :: 1597456 :: 1056913 :: 1056913 :: 1065105 :: y;
    have y :=
      have y := 1638799 :: 1057806 :: 1065999 :: 1590286 :: 1598478 :: y;
      4210959 :: 4219150 :: 1114382 :: 1638671 :: 4219278 :: y;
    have y := 1638797 :: 1065997 :: 1598476 :: 4210830 :: 1114255 :: y;
    1057799 :: 1590279 :: 4210957 :: 1114380 :: 4219276 :: y;
  have y :=
    have y :=
      have y := 1598468 :: 4210823 :: 1114246 :: 4219143 :: 1638662 :: y;
      1638789 :: 1638789 :: 1065989 :: 1065989 :: 1598468 :: y;
    have y := 4210949 :: 1114372 :: 1114372 :: 4219268 :: 4219268 :: y;
    1065986 :: 1590274 :: 1590274 :: 1598467 :: 4210949 :: y;
  have y :=
    have y := 1638659 :: 4219267 :: 1638786 :: 1057794 :: 1057794 :: y;
    4210946 :: 4219138 :: 4219138 :: 1114371 :: 1638659 :: y;
  have y := 1598465 :: 4210818 :: 4210818 :: 1114243 :: 1114243 :: y;
  4210944 :: 1114369 :: 4219265 :: 1638784 :: 1065984 :: y,
  [4210828, 1114252, 4219148, 1638668, 1057804, 1590284, 1057552, 1590032])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge3

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge4 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1056929, 1589409, 1065248, 1597729];
        1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      have y := 1056912 :: 1056912 :: 1589392 :: 1589392 :: y;
      1598469 :: 1598469 :: 1067013 :: 1599492 :: y;
    have y :=
      have y := 1638788 :: 1704325 :: 1065988 :: 1065988 :: y;
      4219269 :: 4219269 :: 8413572 :: 1638788 :: y;
    have y := 1114373 :: 1179908 :: 1573252 :: 24965 :: y;
    4210948 :: 4210948 :: 8405253 :: 1114373 :: y;
  have y :=
    have y :=
      have y := 1064964 :: 1597445 :: 1048837 :: 16644 :: y;
      1590275 :: 1590275 :: 1058818 :: 1591298 :: y;
    have y := 1638658 :: 1704195 :: 1057795 :: 1057795 :: y;
    4219139 :: 4219139 :: 8413442 :: 1638658 :: y;
  have y :=
    have y := 1114242 :: 1179779 :: 1573122 :: 24835 :: y;
    4210819 :: 4210819 :: 8405122 :: 1114242 :: y;
  have y := 1056771 :: 1589251 :: 1048706 :: 16515 :: y;
  1056896 :: 1589376 :: 1065217 :: 1597696 :: y,
  [])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge4

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge5 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1056961, 1589441, 1065280, 1597761];
        1056928 :: 1589408 :: 1065249 :: 1597728 :: y;
      have y := 1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      1056912 :: 1056912 :: 1589392 :: 1589392 :: y;
    have y :=
      have y := 1067012 :: 1599493 :: 1069061 :: 1601540 :: y;
      1065988 :: 1065988 :: 1598469 :: 1598469 :: y;
    have y := 1638788 :: 1638788 :: 1704324 :: 1835397 :: y;
    4219269 :: 4219269 :: 8413573 :: 16802180 :: y;
  have y :=
    have y :=
      have y := 1114373 :: 1114373 :: 1179909 :: 1310980 :: y;
      4210948 :: 4210948 :: 8405252 :: 16793861 :: y;
    have y := 1058819 :: 1591299 :: 1060866 :: 1593346 :: y;
    1057795 :: 1057795 :: 1590275 :: 1590275 :: y;
  have y :=
    have y := 1638658 :: 1638658 :: 1704194 :: 1835267 :: y;
    4219139 :: 4219139 :: 8413443 :: 16802050 :: y;
  have y := 1114242 :: 1114242 :: 1179778 :: 1310851 :: y;
  4210819 :: 4210819 :: 8405123 :: 16793730 :: y,
  [12599426, 1245314, 12607746, 1769730, 1059842, 1592322, 12599556, 1245444, 12607876, 1769860, 1068036, 1600516,
    1056944, 1589424, 1065264, 1597744])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge5

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge6 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1056993, 1589473, 1065312, 1597793];
        1056960 :: 1589440 :: 1065281 :: 1597760 :: y;
      have y := 1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      1056912 :: 1056912 :: 1589392 :: 1589392 :: y;
    have y :=
      have y := 1069060 :: 1601541 :: 1071109 :: 1603588 :: y;
      1065988 :: 1065988 :: 1598469 :: 1598469 :: y;
    have y := 1638788 :: 1638788 :: 1835396 :: 1966469 :: y;
    4219269 :: 4219269 :: 16802181 :: 25190788 :: y;
  have y :=
    have y :=
      have y := 1114373 :: 1114373 :: 1310981 :: 1442052 :: y;
      4210948 :: 4210948 :: 16793860 :: 25182469 :: y;
    have y := 1060867 :: 1593347 :: 1062914 :: 1595394 :: y;
    1057795 :: 1057795 :: 1590275 :: 1590275 :: y;
  have y :=
    have y := 1638658 :: 1638658 :: 1835266 :: 1966339 :: y;
    4219139 :: 4219139 :: 16802051 :: 25190658 :: y;
  have y := 1114242 :: 1114242 :: 1310850 :: 1441923 :: y;
  4210819 :: 4210819 :: 16793731 :: 25182338 :: y,
  [20988034, 1376386, 20996354, 1900802, 1061890, 1594370, 20988164, 1376516, 20996484, 1900932, 1070084, 1602564,
    1056976, 1589456, 1065296, 1597776])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge6

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge7 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1056992, 1589472, 1065313, 1597792];
        1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      have y := 1056912 :: 1056912 :: 1589392 :: 1589392 :: y;
      1598469 :: 1598469 :: 1071108 :: 1603589 :: y;
    have y :=
      have y := 1638788 :: 1966468 :: 1065988 :: 1065988 :: y;
      4219269 :: 4219269 :: 25190789 :: 1638788 :: y;
    have y := 1114373 :: 1442053 :: 1573253 :: 24964 :: y;
    4210948 :: 4210948 :: 25182468 :: 1114373 :: y;
  have y :=
    have y :=
      have y := 1064965 :: 1597444 :: 1048836 :: 16645 :: y;
      1590275 :: 1590275 :: 1062915 :: 1595395 :: y;
    have y := 1638658 :: 1966338 :: 1057795 :: 1057795 :: y;
    4219139 :: 4219139 :: 25190659 :: 1638658 :: y;
  have y :=
    have y := 1114242 :: 1441922 :: 1573123 :: 24834 :: y;
    4210819 :: 4210819 :: 25182339 :: 1114242 :: y;
  have y := 1056770 :: 1589250 :: 1048707 :: 16514 :: y;
  1056897 :: 1589377 :: 1065216 :: 1597697 :: y,
  [29376642, 1507458, 29384962, 2031874, 1063938, 1596418, 29376772, 1507588, 29385092, 2032004, 1072132, 1604612,
    1057008, 1589488, 1065328, 1597808])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge7

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge8 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y :=
          have y := [1065617, 1598096, 1057680, 1590160];
          1057296 :: 1065489 :: 1589776 :: 1597968 :: y;
        have y := 1597713 :: 1597713 :: 1057169 :: 1589649 :: y;
        1065232 :: 1065232 :: 1597713 :: 1597713 :: y;
      have y :=
        have y := 1589393 :: 1597585 :: 1065232 :: 1065232 :: y;
        1065104 :: 1589393 :: 1589393 :: 1589393 :: y;
      have y := 1056913 :: 1056913 :: 1056913 :: 1056913 :: y;
      1056785 :: 1064976 :: 1589265 :: 1597457 :: y;
    have y :=
      have y :=
        have y := 4219151 :: 1638670 :: 1057807 :: 1590287 :: y;
        1065994 :: 1598475 :: 4210831 :: 1114254 :: y;
      have y := 4210954 :: 1114379 :: 4219275 :: 1638794 :: y;
      1057801 :: 1065992 :: 1590281 :: 1598473 :: y;
    have y :=
      have y := 1114377 :: 1638664 :: 4219273 :: 1638792 :: y;
      4210825 :: 1114248 :: 4210952 :: 4219145 :: y;
    have y := 4219142 :: 1638663 :: 1057798 :: 1590278 :: y;
    1598468 :: 1598468 :: 4210822 :: 1114247 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1065989 :: 1065989 :: 1598468 :: 1598468 :: y;
        1638789 :: 1638789 :: 1065989 :: 1065989 :: y;
      have y := 4219268 :: 4219268 :: 1638789 :: 1638789 :: y;
      1114372 :: 1114372 :: 4219268 :: 4219268 :: y;
    have y :=
      have y := 4210949 :: 4210949 :: 1114372 :: 1114372 :: y;
      1590274 :: 1598466 :: 4210949 :: 4210949 :: y;
    have y := 1065987 :: 1590274 :: 1590274 :: 1590274 :: y;
    1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
  have y :=
    have y :=
      have y := 1638659 :: 1638659 :: 4219266 :: 1638787 :: y;
      4219138 :: 1114370 :: 1638659 :: 1638659 :: y;
    have y := 4210947 :: 4219138 :: 4219138 :: 4219138 :: y;
    1114243 :: 1114243 :: 1114243 :: 1114243 :: y;
  have y :=
    have y := 4210818 :: 4210818 :: 4210818 :: 4210818 :: y;
    1057792 :: 1065985 :: 1590272 :: 1598464 :: y;
  have y := 1114368 :: 1638657 :: 4219264 :: 1638785 :: y;
  4210816 :: 1114241 :: 4210945 :: 4219136 :: y,
  [4210950, 1114374, 4219270, 1638790, 1065990, 1598470, 1065360, 1597840])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge8

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge9 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y :=
          have y := [1065616, 1598097, 1057681, 1590161];
          1057297 :: 1065488 :: 1589777 :: 1597969 :: y;
        have y := 1597713 :: 1597713 :: 1057168 :: 1589648 :: y;
        1065232 :: 1065232 :: 1597713 :: 1597713 :: y;
      have y :=
        have y := 1589393 :: 1597584 :: 1065232 :: 1065232 :: y;
        1065105 :: 1589393 :: 1589393 :: 1589393 :: y;
      have y := 1056913 :: 1056913 :: 1056913 :: 1056913 :: y;
      1056784 :: 1064977 :: 1589264 :: 1597456 :: y;
    have y :=
      have y :=
        have y := 4219150 :: 1638671 :: 1057806 :: 1590286 :: y;
        1065995 :: 1598474 :: 4210830 :: 1114255 :: y;
      have y := 4210955 :: 1114378 :: 4219274 :: 1638795 :: y;
      1057800 :: 1065993 :: 1590280 :: 1598472 :: y;
    have y :=
      have y := 1114376 :: 1638665 :: 4219272 :: 1638793 :: y;
      4210824 :: 1114249 :: 4210953 :: 4219144 :: y;
    have y := 4219143 :: 1638662 :: 1057799 :: 1590279 :: y;
    1598468 :: 1598468 :: 4210823 :: 1114246 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1065989 :: 1065989 :: 1598468 :: 1598468 :: y;
        1638789 :: 1638789 :: 1065989 :: 1065989 :: y;
      have y := 4219268 :: 4219268 :: 1638789 :: 1638789 :: y;
      1114372 :: 1114372 :: 4219268 :: 4219268 :: y;
    have y :=
      have y := 4210949 :: 4210949 :: 1114372 :: 1114372 :: y;
      1590274 :: 1598467 :: 4210949 :: 4210949 :: y;
    have y := 1065986 :: 1590274 :: 1590274 :: 1590274 :: y;
    1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
  have y :=
    have y :=
      have y := 1638659 :: 1638659 :: 4219267 :: 1638786 :: y;
      4219138 :: 1114371 :: 1638659 :: 1638659 :: y;
    have y := 4210946 :: 4219138 :: 4219138 :: 4219138 :: y;
    1114243 :: 1114243 :: 1114243 :: 1114243 :: y;
  have y :=
    have y := 4210818 :: 4210818 :: 4210818 :: 4210818 :: y;
    1057793 :: 1065984 :: 1590273 :: 1598465 :: y;
  have y := 1114369 :: 1638656 :: 4219265 :: 1638784 :: y;
  4210817 :: 1114240 :: 4210944 :: 4219137 :: y,
  [4210956, 1114380, 4219276, 1638796, 1065996, 1598476, 4210958, 1114382, 4219278, 1638798, 1065998, 1598478, 1065744,
    1598224, 1065872, 1598352])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge9

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge10 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1597712, 1597712, 1056961, 1589441, 1065280, 1597761];
        1065233 :: 1065233 :: 1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      have y := 1056912 :: 1056912 :: 1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
      1598469 :: 1598469 :: 1069061 :: 1601540 :: 1056912 :: 1056912 :: y;
    have y :=
      have y := 1065988 :: 1065988 :: 1065988 :: 1065988 :: 1598469 :: 1598469 :: y;
      16802180 :: 1638788 :: 1638788 :: 1638788 :: 1638788 :: 1835397 :: y;
    have y := 1573252 :: 24965 :: 4219269 :: 4219269 :: 4219269 :: 4219269 :: y;
    16793861 :: 1114373 :: 1114373 :: 1114373 :: 1114373 :: 1310980 :: y;
  have y :=
    have y :=
      have y := 1048837 :: 16644 :: 4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
      1590275 :: 1590275 :: 1060866 :: 1593346 :: 1064964 :: 1597445 :: y;
    have y := 1057795 :: 1057795 :: 1057795 :: 1057795 :: 1590275 :: 1590275 :: y;
    16802050 :: 1638658 :: 1638658 :: 1638658 :: 1638658 :: 1835267 :: y;
  have y :=
    have y := 1573122 :: 24835 :: 4219139 :: 4219139 :: 4219139 :: 4219139 :: y;
    16793730 :: 1114242 :: 1114242 :: 1114242 :: 1114242 :: 1310851 :: y;
  have y := 1048706 :: 16515 :: 4210819 :: 4210819 :: 4210819 :: 4210819 :: y;
  1056896 :: 1589376 :: 1065217 :: 1597696 :: 1056771 :: 1589251 :: y,
  [8405122, 1179778, 8413442, 1704194, 1058818, 1591298, 8405252, 1179908, 8413572, 1704324, 1067012, 1599492, 1056928,
    1589408, 1065248, 1597728])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge10

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge11 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y := [1597712, 1597712, 1056960, 1589440, 1065281, 1597760];
        1065233 :: 1065233 :: 1065233 :: 1065233 :: 1597712 :: 1597712 :: y;
      have y := 1056912 :: 1056912 :: 1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
      1598469 :: 1598469 :: 1069060 :: 1601541 :: 1056912 :: 1056912 :: y;
    have y :=
      have y := 1065988 :: 1065988 :: 1065988 :: 1065988 :: 1598469 :: 1598469 :: y;
      16802181 :: 1638788 :: 1638788 :: 1638788 :: 1638788 :: 1835396 :: y;
    have y := 1573253 :: 24964 :: 4219269 :: 4219269 :: 4219269 :: 4219269 :: y;
    16793860 :: 1114373 :: 1114373 :: 1114373 :: 1114373 :: 1310981 :: y;
  have y :=
    have y :=
      have y := 1048836 :: 16645 :: 4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
      1590275 :: 1590275 :: 1060867 :: 1593347 :: 1064965 :: 1597444 :: y;
    have y := 1057795 :: 1057795 :: 1057795 :: 1057795 :: 1590275 :: 1590275 :: y;
    16802051 :: 1638658 :: 1638658 :: 1638658 :: 1638658 :: 1835266 :: y;
  have y :=
    have y := 1573123 :: 24834 :: 4219139 :: 4219139 :: 4219139 :: 4219139 :: y;
    16793731 :: 1114242 :: 1114242 :: 1114242 :: 1114242 :: 1310850 :: y;
  have y := 1048707 :: 16514 :: 4210819 :: 4210819 :: 4210819 :: 4210819 :: y;
  1056897 :: 1589377 :: 1065216 :: 1597697 :: 1056770 :: 1589250 :: y,
  [25182338, 1441922, 25190658, 1966338, 1062914, 1595394, 25182468, 1442052, 25190788, 1966468, 1071108, 1603588,
    1056992, 1589472, 1065312, 1597792])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge11

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge12 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y :=
          have y := [1597713, 1597713, 1597713, 1597713];
          1597713 :: 1597713 :: 1597713 :: 1597713 :: y;
        have y := 1065232 :: 1065232 :: 1065232 :: 1065232 :: y;
        1065232 :: 1065232 :: 1065232 :: 1065232 :: y;
      have y :=
        have y := 1589393 :: 1589393 :: 1589393 :: 1589393 :: y;
        1589393 :: 1589393 :: 1589393 :: 1589393 :: y;
      have y := 1056913 :: 1056913 :: 1056913 :: 1056913 :: y;
      1056913 :: 1056913 :: 1056913 :: 1056913 :: y;
    have y :=
      have y :=
        have y := 1598468 :: 1598468 :: 1598468 :: 1598468 :: y;
        1598468 :: 1598468 :: 1598468 :: 1598468 :: y;
      have y := 1065989 :: 1065989 :: 1065989 :: 1065989 :: y;
      1065989 :: 1065989 :: 1065989 :: 1065989 :: y;
    have y :=
      have y := 1638789 :: 1638789 :: 1638789 :: 1638789 :: y;
      1638789 :: 1638789 :: 1638789 :: 1638789 :: y;
    have y := 4219268 :: 4219268 :: 4219268 :: 4219268 :: y;
    4219268 :: 4219268 :: 4219268 :: 4219268 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1114372 :: 1114372 :: 1114372 :: 1114372 :: y;
        1114372 :: 1114372 :: 1114372 :: 1114372 :: y;
      have y := 4210949 :: 4210949 :: 4210949 :: 4210949 :: y;
      4210949 :: 4210949 :: 4210949 :: 4210949 :: y;
    have y :=
      have y := 1590274 :: 1590274 :: 1590274 :: 1590274 :: y;
      1590274 :: 1590274 :: 1590274 :: 1590274 :: y;
    have y := 1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
    1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
  have y :=
    have y :=
      have y := 1638659 :: 1638659 :: 1638659 :: 1638659 :: y;
      1638659 :: 1638659 :: 1638659 :: 1638659 :: y;
    have y := 4219138 :: 4219138 :: 4219138 :: 4219138 :: y;
    4219138 :: 4219138 :: 4219138 :: 4219138 :: y;
  have y :=
    have y := 1114243 :: 1114243 :: 1114243 :: 1114243 :: y;
    1114243 :: 1114243 :: 1114243 :: 1114243 :: y;
  have y := 4210818 :: 4210818 :: 4210818 :: 4210818 :: y;
  4210818 :: 4210818 :: 4210818 :: 4210818 :: y,
  have y :=
    have y :=
      have y :=
        have y := [1065616, 1598096, 1057680, 1590160];
        1057296 :: 1065488 :: 1589776 :: 1597968 :: y;
      have y := 1065104 :: 1597584 :: 1057168 :: 1589648 :: y;
      1056784 :: 1064976 :: 1589264 :: 1597456 :: y;
    have y :=
      have y := 4219150 :: 1638670 :: 1057806 :: 1590286 :: y;
      1065994 :: 1598474 :: 4210830 :: 1114254 :: y;
    have y := 4210954 :: 1114378 :: 4219274 :: 1638794 :: y;
    1057800 :: 1065992 :: 1590280 :: 1598472 :: y;
  have y :=
    have y :=
      have y := 1114376 :: 1638664 :: 4219272 :: 1638792 :: y;
      4210824 :: 1114248 :: 4210952 :: 4219144 :: y;
    have y := 4219142 :: 1638662 :: 1057798 :: 1590278 :: y;
    1065986 :: 1598466 :: 4210822 :: 1114246 :: y;
  have y :=
    have y := 4210946 :: 1114370 :: 4219266 :: 1638786 :: y;
    1057792 :: 1065984 :: 1590272 :: 1598464 :: y;
  have y := 1114368 :: 1638656 :: 4219264 :: 1638784 :: y;
  4210816 :: 1114240 :: 4210944 :: 4219136 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge12

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge13 : List Nat × List Nat :=
(have y :=
    have y :=
      have y :=
        have y :=
          have y := [1597712, 1597712, 1597712, 1597712];
          1597712 :: 1597712 :: 1597712 :: 1597712 :: y;
        have y := 1065233 :: 1065233 :: 1065233 :: 1065233 :: y;
        1065233 :: 1065233 :: 1065233 :: 1065233 :: y;
      have y :=
        have y := 1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
        1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
      have y := 1056912 :: 1056912 :: 1056912 :: 1056912 :: y;
      1056912 :: 1056912 :: 1056912 :: 1056912 :: y;
    have y :=
      have y :=
        have y := 1598469 :: 1598469 :: 1598469 :: 1598469 :: y;
        1598469 :: 1598469 :: 1598469 :: 1598469 :: y;
      have y := 1065988 :: 1065988 :: 1065988 :: 1065988 :: y;
      1065988 :: 1065988 :: 1065988 :: 1065988 :: y;
    have y :=
      have y := 1638788 :: 1638788 :: 1638788 :: 1638788 :: y;
      1638788 :: 1638788 :: 1638788 :: 1638788 :: y;
    have y := 4219269 :: 4219269 :: 4219269 :: 4219269 :: y;
    4219269 :: 4219269 :: 4219269 :: 4219269 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1114373 :: 1114373 :: 1114373 :: 1114373 :: y;
        1114373 :: 1114373 :: 1114373 :: 1114373 :: y;
      have y := 4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
      4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
    have y :=
      have y := 1590275 :: 1590275 :: 1590275 :: 1590275 :: y;
      1590275 :: 1590275 :: 1590275 :: 1590275 :: y;
    have y := 1057795 :: 1057795 :: 1057795 :: 1057795 :: y;
    1057795 :: 1057795 :: 1057795 :: 1057795 :: y;
  have y :=
    have y :=
      have y := 1638658 :: 1638658 :: 1638658 :: 1638658 :: y;
      1638658 :: 1638658 :: 1638658 :: 1638658 :: y;
    have y := 4219139 :: 4219139 :: 4219139 :: 4219139 :: y;
    4219139 :: 4219139 :: 4219139 :: 4219139 :: y;
  have y :=
    have y := 1114242 :: 1114242 :: 1114242 :: 1114242 :: y;
    1114242 :: 1114242 :: 1114242 :: 1114242 :: y;
  have y := 4210819 :: 4210819 :: 4210819 :: 4210819 :: y;
  4210819 :: 4210819 :: 4210819 :: 4210819 :: y,
  [1056896, 1589376, 1065216, 1597696, 1056770, 1589250, 1048706, 16514, 16793730, 1310850, 1573122, 24834, 16802050,
    1835266, 1060866, 1593346, 1064964, 1597444, 1048836, 16644, 16793860, 1310980, 1573252, 24964, 16802180, 1835396,
    1069060, 1601540, 1056960, 1589440, 1065280, 1597760])
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge13

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.merge14 : List Nat × List Nat :=
([],
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [1597712, 1597712, 1597712, 1597712];
          1597712 :: 1597712 :: 1597712 :: 1597712 :: y;
        have y := 1065232 :: 1065232 :: 1065232 :: 1065232 :: y;
        1065232 :: 1065232 :: 1065232 :: 1065232 :: y;
      have y :=
        have y := 1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
        1589392 :: 1589392 :: 1589392 :: 1589392 :: y;
      have y := 1056912 :: 1056912 :: 1056912 :: 1056912 :: y;
      1056912 :: 1056912 :: 1056912 :: 1056912 :: y;
    have y :=
      have y :=
        have y := 1598468 :: 1598468 :: 1598468 :: 1598468 :: y;
        1598468 :: 1598468 :: 1598468 :: 1598468 :: y;
      have y := 1065988 :: 1065988 :: 1065988 :: 1065988 :: y;
      1065988 :: 1065988 :: 1065988 :: 1065988 :: y;
    have y :=
      have y := 1638788 :: 1638788 :: 1638788 :: 1638788 :: y;
      1638788 :: 1638788 :: 1638788 :: 1638788 :: y;
    have y := 4219268 :: 4219268 :: 4219268 :: 4219268 :: y;
    4219268 :: 4219268 :: 4219268 :: 4219268 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1114372 :: 1114372 :: 1114372 :: 1114372 :: y;
        1114372 :: 1114372 :: 1114372 :: 1114372 :: y;
      have y := 4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
      4210948 :: 4210948 :: 4210948 :: 4210948 :: y;
    have y :=
      have y := 1590274 :: 1590274 :: 1590274 :: 1590274 :: y;
      1590274 :: 1590274 :: 1590274 :: 1590274 :: y;
    have y := 1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
    1057794 :: 1057794 :: 1057794 :: 1057794 :: y;
  have y :=
    have y :=
      have y := 1638658 :: 1638658 :: 1638658 :: 1638658 :: y;
      1638658 :: 1638658 :: 1638658 :: 1638658 :: y;
    have y := 4219138 :: 4219138 :: 4219138 :: 4219138 :: y;
    4219138 :: 4219138 :: 4219138 :: 4219138 :: y;
  have y :=
    have y := 1114242 :: 1114242 :: 1114242 :: 1114242 :: y;
    1114242 :: 1114242 :: 1114242 :: 1114242 :: y;
  have y := 4210818 :: 4210818 :: 4210818 :: 4210818 :: y;
  4210818 :: 4210818 :: 4210818 :: 4210818 :: y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.merge14

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge0_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge0_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge0_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge0.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge0.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge0.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge0_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge1_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge1_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge1_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge1.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge1.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge1.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge1_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge2_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge2_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge2_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge2.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge2.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge2.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge2_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge3_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge3_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge3_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge3.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge3.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge3.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge3_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge4_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge4_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge4_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge4.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge4.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge4.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge4_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge5_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge5_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge5_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge5.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge5.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge5.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge5_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge6_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge6_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge6_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge6.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge6.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge6.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge6_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge7_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge7_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge7_ok :
  ((ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).snd.snd ++
        (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).snd.snd).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge7.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge7.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge7.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge7_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge8_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge8_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge8_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge0.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge1.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge8.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge8.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge8.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge8_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge9_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge9_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge9_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge2.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge3.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge9.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge9.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge9.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge9_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge10_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge10_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge10_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge4.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge5.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge10.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge10.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge10.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge10_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge11_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge11_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge11_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge6.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge7.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge11.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge11.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge11.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge11_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge12_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge12_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge12_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge8.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge9.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge12.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge12.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge12.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge12_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge13_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge13_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge13_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge10.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge11.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge13.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge13.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge13.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge13_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.merge14_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.merge14_ok

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.merge14_ok :
  (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge12.fst ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge13.fst).Perm
    (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge14.fst ++
      (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge14.snd ++
        List.map ObeliskV6.Bridges.QuaternionFiveClass.neg4
          (List.map ObeliskV6.Bridges.QuaternionFiveClass.unpack4 ObeliskV6.Bridges.QuaternionFiveClass.merge14.snd)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.merge14_ok

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.Z_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.Z_closed

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.Z_closed
  (η :
    ObeliskV6.Bridges.QuaternionFiveClass.G →
      ObeliskV6.Bridges.QuaternionFiveClass.G →
        ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G → Rat) :
  ObeliskV6.Bridges.QuaternionFiveClass.pair4 η
      (ObeliskV6.Bridges.QuaternionFiveClass.bd5 ObeliskV6.Bridges.QuaternionFiveClass.gm
        ObeliskV6.Bridges.QuaternionFiveClass.Z) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.Z_closed

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv0

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv0 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece0).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv0

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv1

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv1 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece1).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv1

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv2

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv2 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece2).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv2

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv3

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv3 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece3).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv3

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv4

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv4 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece4).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv4

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv5

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv5 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece5).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv5

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv6

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv6 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece6).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv6

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv7

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv7 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece7).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv7

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv8

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv8 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece8).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv8

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv9

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv9 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece9).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv9

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv10

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv10 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece10).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv10

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv11

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv11 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece11).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv11

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv12

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv12 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece12).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv12

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv13

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv13 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece13).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv13

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv14

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv14 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece14).fst =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv14

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.pv15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.pv15

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.pv15 :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      (ObeliskV6.Bridges.QuaternionFiveClass.dec ObeliskV6.Bridges.QuaternionFiveClass.piece15).fst =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.pv15

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.Z_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.Z_pairing

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.Z_pairing :
  ObeliskV6.Bridges.QuaternionFiveClass.pair5
      (ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5)
      ObeliskV6.Bridges.QuaternionFiveClass.Z =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.Z_pairing

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.half_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.half_ne

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.half_ne (M : Int) : 1 / 2 ≠ (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.half_ne

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.om5_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.om5_nonzero

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.om5_nonzero :
  ¬∃ (η :
      ObeliskV6.Bridges.QuaternionFiveClass.G →
        ObeliskV6.Bridges.QuaternionFiveClass.G →
          ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G → Rat),
      ∀ (g h k l m : ObeliskV6.Bridges.QuaternionFiveClass.G),
        ∃ (M : Int),
          ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k l m -
              ObeliskV6.Bridges.QuaternionFiveClass.δ4 ObeliskV6.Bridges.QuaternionFiveClass.gm η g h k l m =
            (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.om5_nonzero

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.commute_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.commute_iff

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.commute_iff (u v : ObeliskV6.Bridges.QuaternionFiveClass.G) :
  ObeliskV6.Bridges.QuaternionFiveClass.gm u v = ObeliskV6.Bridges.QuaternionFiveClass.gm v u ↔
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq u)
        (ObeliskV6.Bridges.QuaternionFiveClass.gq v) =
      ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq v)
        (ObeliskV6.Bridges.QuaternionFiveClass.gq u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.commute_iff

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.θk : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (p q : ObeliskV6.Bridges.QuaternionClass.Q) => (↑p : Nat) / 4 * ObeliskV6.Bridges.QuaternionClass.x q
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.θk

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.theta_works' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.theta_works

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.theta_works (p q r : ObeliskV6.Bridges.QuaternionClass.Q) :
  ((ObeliskV6.Bridges.QuaternionClass.ci p && ObeliskV6.Bridges.QuaternionClass.ci q &&
          decide (ObeliskV6.Bridges.QuaternionClass.ci r = true)) =
        true →
      ObeliskV6.Bridges.QuaternionClass.c3 p q r = 0) ∧
    ((ObeliskV6.Bridges.QuaternionClass.cj p && ObeliskV6.Bridges.QuaternionClass.cj q &&
            decide (ObeliskV6.Bridges.QuaternionClass.cj r = true)) =
          true →
        ObeliskV6.Bridges.QuaternionClass.c3 p q r = 0) ∧
      ((ObeliskV6.Bridges.QuaternionClass.ck p && ObeliskV6.Bridges.QuaternionClass.ck q &&
            decide (ObeliskV6.Bridges.QuaternionClass.ck r = true)) =
          true →
        (ObeliskV6.Bridges.QuaternionClass.c3 p q r + ObeliskV6.Bridges.QuaternionFiveClass.θk q r +
                  ObeliskV6.Bridges.QuaternionFiveClass.θk (ObeliskV6.Bridges.QuaternionClass.mul p q) r +
                ObeliskV6.Bridges.QuaternionFiveClass.θk p (ObeliskV6.Bridges.QuaternionClass.mul q r) +
              ObeliskV6.Bridges.QuaternionFiveClass.θk p q) %
            2 =
          0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.theta_works

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.θk_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.θk_le

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.θk_le (p q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionFiveClass.θk p q ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.θk_le

/--
info: def ObeliskV6.Bridges.QuaternionFiveClass.thetaT : (ObeliskV6.Bridges.QuaternionClass.Q →
    ObeliskV6.Bridges.QuaternionClass.Q → Nat) →
  ObeliskV6.Bridges.QuaternionFiveClass.G →
    ObeliskV6.Bridges.QuaternionFiveClass.G →
      ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G → Nat :=
fun (θ : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat)
    (g h k l : ObeliskV6.Bridges.QuaternionFiveClass.G) =>
  θ (ObeliskV6.Bridges.QuaternionFiveClass.gq g) (ObeliskV6.Bridges.QuaternionFiveClass.gq h) *
    ObeliskV6.Bridges.QuaternionFiveClass.t8 (ObeliskV6.Bridges.QuaternionFiveClass.gc k)
      (ObeliskV6.Bridges.QuaternionFiveClass.gc l)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFiveClass.thetaT

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.blind_of_theta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.blind_of_theta

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.blind_of_theta
  (θ : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat)
  (hb : ∀ (p q : ObeliskV6.Bridges.QuaternionClass.Q), θ p q ≤ 1) (g h k l m : ObeliskV6.Bridges.QuaternionFiveClass.G)
  (hθ :
    (ObeliskV6.Bridges.QuaternionClass.c3 (ObeliskV6.Bridges.QuaternionFiveClass.gq g)
                  (ObeliskV6.Bridges.QuaternionFiveClass.gq h) (ObeliskV6.Bridges.QuaternionFiveClass.gq k) +
                θ (ObeliskV6.Bridges.QuaternionFiveClass.gq h) (ObeliskV6.Bridges.QuaternionFiveClass.gq k) +
              θ
                (ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq g)
                  (ObeliskV6.Bridges.QuaternionFiveClass.gq h))
                (ObeliskV6.Bridges.QuaternionFiveClass.gq k) +
            θ (ObeliskV6.Bridges.QuaternionFiveClass.gq g)
              (ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFiveClass.gq h)
                (ObeliskV6.Bridges.QuaternionFiveClass.gq k)) +
          θ (ObeliskV6.Bridges.QuaternionFiveClass.gq g) (ObeliskV6.Bridges.QuaternionFiveClass.gq h)) %
        2 =
      0) :
  (ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k l m + ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ h k l m +
                ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ (ObeliskV6.Bridges.QuaternionFiveClass.gm g h) k l m +
              ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ g (ObeliskV6.Bridges.QuaternionFiveClass.gm h k) l m +
            ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ g h (ObeliskV6.Bridges.QuaternionFiveClass.gm k l) m +
          ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ g h k (ObeliskV6.Bridges.QuaternionFiveClass.gm l m) +
        ObeliskV6.Bridges.QuaternionFiveClass.thetaT θ g h k l) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.blind_of_theta

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.lift_half6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.lift_half6

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.lift_half6 (c e1 e2 e3 e4 e5 e6 : Nat)
  (h : (c + e1 + e2 + e3 + e4 + e5 + e6) % 2 = 0) :
  ∃ (m : Int),
    (↑c : Rat) / 2 -
        ((↑e1 : Rat) / 2 - (↑e2 : Rat) / 2 + (↑e3 : Rat) / 2 - (↑e4 : Rat) / 2 + (↑e5 : Rat) / 2 - (↑e6 : Rat) / 2) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.lift_half6

/--
info: 'ObeliskV6.Bridges.QuaternionFiveClass.om5_abelian_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFiveClass.om5_abelian_blind

/--
info: ObeliskV6.Bridges.QuaternionFiveClass.om5_abelian_blind (A : ObeliskV6.Bridges.QuaternionFiveClass.G → Bool)
  (hA :
    ∀ (a b : ObeliskV6.Bridges.QuaternionFiveClass.G),
      A a = true →
        A b = true → ObeliskV6.Bridges.QuaternionFiveClass.gm a b = ObeliskV6.Bridges.QuaternionFiveClass.gm b a) :
  ∃ (η :
    ObeliskV6.Bridges.QuaternionFiveClass.G →
      ObeliskV6.Bridges.QuaternionFiveClass.G →
        ObeliskV6.Bridges.QuaternionFiveClass.G → ObeliskV6.Bridges.QuaternionFiveClass.G → Rat),
    ∀ (g h k l m : ObeliskV6.Bridges.QuaternionFiveClass.G),
      A g = true →
        A h = true →
          A k = true →
            A l = true →
              A m = true →
                ∃ (M : Int),
                  ObeliskV6.Bridges.QuaternionFiveClass.half5 ObeliskV6.Bridges.QuaternionFiveClass.om5 g h k l m -
                      ObeliskV6.Bridges.QuaternionFiveClass.δ4 ObeliskV6.Bridges.QuaternionFiveClass.gm η g h k l m =
                    (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFiveClass.om5_abelian_blind
