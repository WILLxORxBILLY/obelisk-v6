import ObeliskV6.Bridges.QuaternionFourClass

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionFourClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionFourClass — `core/ObeliskV6/Bridges/QuaternionFourClass.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.pair4 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Rat) → List (Int × Fin n × Fin n × Fin n × Fin n) → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) =>
  (List.map
      (fun (t : Int × Fin n × Fin n × Fin n × Fin n) =>
        (↑t.fst : Rat) * f t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd)
      c).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.pair4

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.bd4 : {n : Nat} →
  (Fin n → Fin n → Fin n) → List (Int × Fin n × Fin n × Fin n × Fin n) → List (Int × Fin n × Fin n × Fin n) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) =>
  List.flatMap
    (fun (t : Int × Fin n × Fin n × Fin n × Fin n) =>
      [(t.fst, t.snd.snd.fst, t.snd.snd.snd.fst, t.snd.snd.snd.snd),
        (-t.fst, mul t.snd.fst t.snd.snd.fst, t.snd.snd.snd.fst, t.snd.snd.snd.snd),
        (t.fst, t.snd.fst, mul t.snd.snd.fst t.snd.snd.snd.fst, t.snd.snd.snd.snd),
        (-t.fst, t.snd.fst, t.snd.snd.fst, mul t.snd.snd.snd.fst t.snd.snd.snd.snd),
        (t.fst, t.snd.fst, t.snd.snd.fst, t.snd.snd.snd.fst)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.bd4

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair_delta4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair_delta4

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair_delta4 {n : Nat} (mul : Fin n → Fin n → Fin n)
  (η : Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) :
  ObeliskV6.Bridges.QuaternionFourClass.pair4 (ObeliskV6.Cited.PointedMorita.cob3 mul η) c =
    ObeliskV6.Bridges.QuaternionClass.pair3 η (ObeliskV6.Bridges.QuaternionFourClass.bd4 mul c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair_delta4

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair3_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair3_perm

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair3_perm {n : Nat} (η : Fin n → Fin n → Fin n → Rat)
  {d e : List (Int × Fin n × Fin n × Fin n)} (h : d.Perm e) :
  ObeliskV6.Bridges.QuaternionClass.pair3 η d = ObeliskV6.Bridges.QuaternionClass.pair3 η e
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair3_perm

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.negc3 : {n : Nat} →
  Int × Fin n × Fin n × Fin n → Int × Fin n × Fin n × Fin n :=
fun {n : Nat} (t : Int × Fin n × Fin n × Fin n) => (-t.fst, t.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.negc3

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair3_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair3_cancel

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair3_cancel {n : Nat} (η : Fin n → Fin n → Fin n → Rat)
  (L : List (Int × Fin n × Fin n × Fin n)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 η (L ++ List.map ObeliskV6.Bridges.QuaternionFourClass.negc3 L) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair3_cancel

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.posPart3 : {n : Nat} →
  List (Int × Fin n × Fin n × Fin n) → List (Int × Fin n × Fin n × Fin n) :=
fun {n : Nat} (d : List (Int × Fin n × Fin n × Fin n)) =>
  List.filter (fun (t : Int × Fin n × Fin n × Fin n) => decide (0 < t.fst)) d
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.posPart3

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Closed4 : {n : Nat} →
  (Fin n → Fin n → Fin n) → List (Int × Fin n × Fin n × Fin n × Fin n) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) =>
  (ObeliskV6.Bridges.QuaternionFourClass.bd4 mul c).Perm
    (ObeliskV6.Bridges.QuaternionFourClass.posPart3 (ObeliskV6.Bridges.QuaternionFourClass.bd4 mul c) ++
      List.map ObeliskV6.Bridges.QuaternionFourClass.negc3
        (ObeliskV6.Bridges.QuaternionFourClass.posPart3 (ObeliskV6.Bridges.QuaternionFourClass.bd4 mul c)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Closed4

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.SupportedIn : {n : Nat} →
  (Fin n → Bool) → List (Int × Fin n × Fin n × Fin n × Fin n) → Prop :=
fun {n : Nat} (A : Fin n → Bool) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) =>
  ∀ (t : Int × Fin n × Fin n × Fin n × Fin n),
    t ∈ c → A t.snd.fst = true ∧ A t.snd.snd.fst = true ∧ A t.snd.snd.snd.fst = true ∧ A t.snd.snd.snd.snd = true
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.SupportedIn

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair4_int_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair4_int_on

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair4_int_on {n : Nat} (A : Fin n → Bool)
  (f g : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n))
  (hc : ObeliskV6.Bridges.QuaternionFourClass.SupportedIn A c)
  (h :
    ∀ (a b d e : Fin n),
      A a = true → A b = true → A d = true → A e = true → ∃ (m : Int), f a b d e - g a b d e = (↑m : Rat)) :
  ∃ (M : Int),
    ObeliskV6.Bridges.QuaternionFourClass.pair4 f c - ObeliskV6.Bridges.QuaternionFourClass.pair4 g c = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair4_int_on

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair_integral

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair_integral {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
  (f : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n))
  (hcl : ObeliskV6.Bridges.QuaternionFourClass.Closed4 mul c)
  (hs : ObeliskV6.Bridges.QuaternionFourClass.SupportedIn A c) (ht : ObeliskV6.Cited.PointedMorita.TrivialOn mul A f) :
  ∃ (M : Int), ObeliskV6.Bridges.QuaternionFourClass.pair4 f c = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair_integral

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.not_trivial_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.not_trivial_of

/--
info: ObeliskV6.Bridges.QuaternionFourClass.not_trivial_of {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
  (f : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n))
  (hcl : ObeliskV6.Bridges.QuaternionFourClass.Closed4 mul c)
  (hs : ObeliskV6.Bridges.QuaternionFourClass.SupportedIn A c)
  (hodd : ∀ (M : Int), ObeliskV6.Bridges.QuaternionFourClass.pair4 f c ≠ (↑M : Rat)) :
  ¬ObeliskV6.Cited.PointedMorita.TrivialOn mul A f
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.not_trivial_of

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.half4 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Nat) → Fin n → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (c : Fin n → Fin n → Fin n → Fin n → Nat) (g h k l : Fin n) => (↑(c g h k l) : Rat) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.half4

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.halfTriv : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (Fin n → Fin n → Fin n → Fin n → Nat) → (Fin n → Bool) → (Fin n → Fin n → Fin n → Nat) → Bool :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Fin n → Fin n → Nat) (M : Fin n → Bool)
    (e : Fin n → Fin n → Fin n → Nat) =>
  have L := List.filter M (List.finRange n);
  L.all fun (g : Fin n) =>
    L.all fun (h : Fin n) =>
      L.all fun (k : Fin n) =>
        L.all fun (l : Fin n) =>
          (c g h k l + e h k l + e (mul g h) k l + e g (mul h k) l + e g h (mul k l) + e g h k) % 2 == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.halfTriv

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.lift_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.lift_half

/--
info: ObeliskV6.Bridges.QuaternionFourClass.lift_half (c e1 e2 e3 e4 e5 : Nat) (h : (c + e1 + e2 + e3 + e4 + e5) % 2 = 0) :
  ∃ (m : Int),
    (↑c : Rat) / 2 - ((↑e1 : Rat) / 2 - (↑e2 : Rat) / 2 + (↑e3 : Rat) / 2 - (↑e4 : Rat) / 2 + (↑e5 : Rat) / 2) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.lift_half

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.trivial_of_halfTriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.trivial_of_halfTriv

/--
info: ObeliskV6.Bridges.QuaternionFourClass.trivial_of_halfTriv {n : Nat} (mul : Fin n → Fin n → Fin n)
  (c : Fin n → Fin n → Fin n → Fin n → Nat) (M A : Fin n → Bool) (e : Fin n → Fin n → Fin n → Nat)
  (hA : ∀ (a : Fin n), A a = true → M a = true) (ht : ObeliskV6.Bridges.QuaternionFourClass.halfTriv mul c M e = true) :
  ObeliskV6.Cited.PointedMorita.TrivialOn mul A (ObeliskV6.Bridges.QuaternionFourClass.half4 c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.trivial_of_halfTriv

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionFourClass.G : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.G

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.pq : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionClass.Q :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) => ⟨(↑g : Nat) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.pq

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.aa : ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) => (↑g : Nat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.aa

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.gmul : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (g h : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ⟨8 * (((↑g : Nat) / 8 + (↑h : Nat) / 8) % 2) +
      (↑(ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFourClass.pq g)
            (ObeliskV6.Bridges.QuaternionFourClass.pq h)) :
        Nat),
    ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.gmul

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.gmul_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.gmul_assoc

/--
info: ObeliskV6.Bridges.QuaternionFourClass.gmul_assoc (a b c : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionFourClass.gmul a b) c =
    ObeliskV6.Bridges.QuaternionFourClass.gmul a (ObeliskV6.Bridges.QuaternionFourClass.gmul b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.gmul_assoc

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pq_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pq_hom

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pq_hom (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.pq (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionFourClass.pq g)
      (ObeliskV6.Bridges.QuaternionFourClass.pq h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pq_hom

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.aa_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.aa_hom

/--
info: ObeliskV6.Bridges.QuaternionFourClass.aa_hom (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.aa (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
    (ObeliskV6.Bridges.QuaternionFourClass.aa g + ObeliskV6.Bridges.QuaternionFourClass.aa h) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.aa_hom

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.aa_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.aa_le

/--
info: ObeliskV6.Bridges.QuaternionFourClass.aa_le (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.aa g ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.aa_le

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.om : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k l : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.c3 (ObeliskV6.Bridges.QuaternionFourClass.pq g)
      (ObeliskV6.Bridges.QuaternionFourClass.pq h) (ObeliskV6.Bridges.QuaternionFourClass.pq k) *
    ObeliskV6.Bridges.QuaternionFourClass.aa l
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.om

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.om_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.om_cocycle

/--
info: ObeliskV6.Bridges.QuaternionFourClass.om_cocycle (g h k l m : ObeliskV6.Bridges.QuaternionFourClass.G) :
  (ObeliskV6.Bridges.QuaternionFourClass.om h k l m +
                ObeliskV6.Bridges.QuaternionFourClass.om (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) k l m +
              ObeliskV6.Bridges.QuaternionFourClass.om g (ObeliskV6.Bridges.QuaternionFourClass.gmul h k) l m +
            ObeliskV6.Bridges.QuaternionFourClass.om g h (ObeliskV6.Bridges.QuaternionFourClass.gmul k l) m +
          ObeliskV6.Bridges.QuaternionFourClass.om g h k (ObeliskV6.Bridges.QuaternionFourClass.gmul l m) +
        ObeliskV6.Bridges.QuaternionFourClass.om g h k l) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.om_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.ι : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) => ⟨(↑q : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.ι

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.tt : ObeliskV6.Bridges.QuaternionFourClass.G :=
8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.tt

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.cross : List
    (Int ×
      ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) →
  List
    (Int ×
      ObeliskV6.Bridges.QuaternionFourClass.G ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
fun
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionClass.Q ×
            ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)) =>
  List.flatMap
    (fun
        (s :
          Int ×
            ObeliskV6.Bridges.QuaternionClass.Q ×
              ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
      have g := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.fst;
      have h := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.snd.fst;
      have k := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.snd.snd;
      [(-s.fst, ObeliskV6.Bridges.QuaternionFourClass.tt, g, h, k),
        (s.fst, g, ObeliskV6.Bridges.QuaternionFourClass.tt, h, k),
        (-s.fst, g, h, ObeliskV6.Bridges.QuaternionFourClass.tt, k),
        (s.fst, g, h, k, ObeliskV6.Bridges.QuaternionFourClass.tt)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.cross

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.C4 : List
  (Int ×
    ObeliskV6.Bridges.QuaternionFourClass.G ×
      ObeliskV6.Bridges.QuaternionFourClass.G ×
        ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
ObeliskV6.Bridges.QuaternionFourClass.cross ObeliskV6.Bridges.QuaternionClass.cyc
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.C4

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.C4_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.C4_length

/--
info: ObeliskV6.Bridges.QuaternionFourClass.C4_length : ObeliskV6.Bridges.QuaternionFourClass.C4.length = 44
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.C4_length

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.C4_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.C4_closed

/--
info: ObeliskV6.Bridges.QuaternionFourClass.C4_closed :
  ObeliskV6.Bridges.QuaternionFourClass.Closed4 ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.C4
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.C4_closed

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.C4_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.C4_pairing

/--
info: ObeliskV6.Bridges.QuaternionFourClass.C4_pairing :
  ObeliskV6.Bridges.QuaternionFourClass.pair4
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      ObeliskV6.Bridges.QuaternionFourClass.C4 =
    -3 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.C4_pairing

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.univ : ObeliskV6.Bridges.QuaternionFourClass.G → Bool :=
fun (x : ObeliskV6.Bridges.QuaternionFourClass.G) => true
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.univ

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.not_coboundary

/--
info: ObeliskV6.Bridges.QuaternionFourClass.not_coboundary :
  ¬ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.not_coboundary

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Mi : ObeliskV6.Bridges.QuaternionFourClass.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.ci (ObeliskV6.Bridges.QuaternionFourClass.pq g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Mi

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Mj : ObeliskV6.Bridges.QuaternionFourClass.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.cj (ObeliskV6.Bridges.QuaternionFourClass.pq g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Mj

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Mk : ObeliskV6.Bridges.QuaternionFourClass.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.ck (ObeliskV6.Bridges.QuaternionFourClass.pq g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Mk

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.commuting_triples' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.commuting_triples

/--
info: ObeliskV6.Bridges.QuaternionFourClass.commuting_triples (g h k : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul g h = ObeliskV6.Bridges.QuaternionFourClass.gmul h g →
    ObeliskV6.Bridges.QuaternionFourClass.gmul h k = ObeliskV6.Bridges.QuaternionFourClass.gmul k h →
      ObeliskV6.Bridges.QuaternionFourClass.gmul g k = ObeliskV6.Bridges.QuaternionFourClass.gmul k g →
        (ObeliskV6.Bridges.QuaternionFourClass.Mi g && ObeliskV6.Bridges.QuaternionFourClass.Mi h &&
              ObeliskV6.Bridges.QuaternionFourClass.Mi k) =
            true ∨
          (ObeliskV6.Bridges.QuaternionFourClass.Mj g && ObeliskV6.Bridges.QuaternionFourClass.Mj h &&
                ObeliskV6.Bridges.QuaternionFourClass.Mj k) =
              true ∨
            (ObeliskV6.Bridges.QuaternionFourClass.Mk g && ObeliskV6.Bridges.QuaternionFourClass.Mk h &&
                ObeliskV6.Bridges.QuaternionFourClass.Mk k) =
              true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.commuting_triples

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.ek : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  (↑(ObeliskV6.Bridges.QuaternionFourClass.pq g) : Nat) / 4 *
      ObeliskV6.Bridges.QuaternionClass.x (ObeliskV6.Bridges.QuaternionFourClass.pq h) *
    ObeliskV6.Bridges.QuaternionFourClass.aa k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.ek

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.restrict_i' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.restrict_i

/--
info: ObeliskV6.Bridges.QuaternionFourClass.restrict_i :
  (ObeliskV6.Bridges.QuaternionFourClass.halfTriv ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.om ObeliskV6.Bridges.QuaternionFourClass.Mi fun (x x_1 x_2 : Fin 16) => 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.restrict_i

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.restrict_j' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.restrict_j

/--
info: ObeliskV6.Bridges.QuaternionFourClass.restrict_j :
  (ObeliskV6.Bridges.QuaternionFourClass.halfTriv ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.om ObeliskV6.Bridges.QuaternionFourClass.Mj fun (x x_1 x_2 : Fin 16) => 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.restrict_j

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.restrict_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.restrict_k

/--
info: ObeliskV6.Bridges.QuaternionFourClass.restrict_k :
  ObeliskV6.Bridges.QuaternionFourClass.halfTriv ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.om ObeliskV6.Bridges.QuaternionFourClass.Mk
      ObeliskV6.Bridges.QuaternionFourClass.ek =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.restrict_k

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.abelian_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.abelian_blind

/--
info: ObeliskV6.Bridges.QuaternionFourClass.abelian_blind (A : ObeliskV6.Bridges.QuaternionFourClass.G → Bool)
  (hA :
    ∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
      A a = true →
        A b = true → ObeliskV6.Bridges.QuaternionFourClass.gmul a b = ObeliskV6.Bridges.QuaternionFourClass.gmul b a) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul A
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.abelian_blind

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.xa3 : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k l : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.x (ObeliskV6.Bridges.QuaternionFourClass.pq g) *
        ObeliskV6.Bridges.QuaternionFourClass.aa h *
      ObeliskV6.Bridges.QuaternionFourClass.aa k *
    ObeliskV6.Bridges.QuaternionFourClass.aa l
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.xa3

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.ya3 : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k l : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.y (ObeliskV6.Bridges.QuaternionFourClass.pq g) *
        ObeliskV6.Bridges.QuaternionFourClass.aa h *
      ObeliskV6.Bridges.QuaternionFourClass.aa k *
    ObeliskV6.Bridges.QuaternionFourClass.aa l
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.ya3

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.L3 : List
  (Int ×
    ObeliskV6.Bridges.QuaternionFourClass.G ×
      ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
[(1, 8, 8, 8), (-1, 0, 8, 8), (-1, 8, 0, 8), (-1, 8, 8, 0), (1, 0, 0, 8), (-1, 0, 8, 0), (1, 8, 0, 0), (-1, 0, 0, 0)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.L3

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.crossL : ObeliskV6.Bridges.QuaternionFourClass.G →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) →
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)) =>
  List.flatMap
    (fun
        (s :
          Int ×
            ObeliskV6.Bridges.QuaternionFourClass.G ×
              ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
      [(s.fst, g, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd), (-s.fst, s.snd.fst, g, s.snd.snd.fst, s.snd.snd.snd),
        (s.fst, s.snd.fst, s.snd.snd.fst, g, s.snd.snd.snd), (-s.fst, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd, g)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.crossL

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Pi : List
  (Int ×
    ObeliskV6.Bridges.QuaternionFourClass.G ×
      ObeliskV6.Bridges.QuaternionFourClass.G ×
        ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
ObeliskV6.Bridges.QuaternionFourClass.crossL 1 ObeliskV6.Bridges.QuaternionFourClass.L3
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Pi

/--
info: def ObeliskV6.Bridges.QuaternionFourClass.Pj : List
  (Int ×
    ObeliskV6.Bridges.QuaternionFourClass.G ×
      ObeliskV6.Bridges.QuaternionFourClass.G ×
        ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
ObeliskV6.Bridges.QuaternionFourClass.crossL 2 ObeliskV6.Bridges.QuaternionFourClass.L3
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFourClass.Pj

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.Pi_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.Pi_closed

/--
info: ObeliskV6.Bridges.QuaternionFourClass.Pi_closed :
  ObeliskV6.Bridges.QuaternionFourClass.Closed4 ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.Pi
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.Pi_closed

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.Pj_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.Pj_closed

/--
info: ObeliskV6.Bridges.QuaternionFourClass.Pj_closed :
  ObeliskV6.Bridges.QuaternionFourClass.Closed4 ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.Pj
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.Pj_closed

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.Pi_supported' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.Pi_supported

/--
info: ObeliskV6.Bridges.QuaternionFourClass.Pi_supported :
  ObeliskV6.Bridges.QuaternionFourClass.SupportedIn ObeliskV6.Bridges.QuaternionFourClass.Mi
    ObeliskV6.Bridges.QuaternionFourClass.Pi
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.Pi_supported

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.Pj_supported' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.Pj_supported

/--
info: ObeliskV6.Bridges.QuaternionFourClass.Pj_supported :
  ObeliskV6.Bridges.QuaternionFourClass.SupportedIn ObeliskV6.Bridges.QuaternionFourClass.Mj
    ObeliskV6.Bridges.QuaternionFourClass.Pj
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.Pj_supported

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pairing_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pairing_matrix

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pairing_matrix :
  (ObeliskV6.Bridges.QuaternionFourClass.pair4
          (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
          ObeliskV6.Bridges.QuaternionFourClass.C4,
        ObeliskV6.Bridges.QuaternionFourClass.pair4
          (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
          ObeliskV6.Bridges.QuaternionFourClass.Pi,
        ObeliskV6.Bridges.QuaternionFourClass.pair4
          (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
          ObeliskV6.Bridges.QuaternionFourClass.Pj) =
      (-3 / 2, 0, 0) ∧
    (ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
            ObeliskV6.Bridges.QuaternionFourClass.C4,
          ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
            ObeliskV6.Bridges.QuaternionFourClass.Pi,
          ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
            ObeliskV6.Bridges.QuaternionFourClass.Pj) =
        (0, 1 / 2, 0) ∧
      (ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
            ObeliskV6.Bridges.QuaternionFourClass.C4,
          ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
            ObeliskV6.Bridges.QuaternionFourClass.Pi,
          ObeliskV6.Bridges.QuaternionFourClass.pair4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
            ObeliskV6.Bridges.QuaternionFourClass.Pj) =
        (0, 0, 1 / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pairing_matrix

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.control_detected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.control_detected

/--
info: ObeliskV6.Bridges.QuaternionFourClass.control_detected :
  ¬ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.control_detected

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.invisible_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.invisible_twist

/--
info: ObeliskV6.Bridges.QuaternionFourClass.invisible_twist
  (morita :
    (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) →
      (ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G →
            ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
        Prop)
  (hD :
    ∀ (A : Fin 16 → Bool),
      ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion ObeliskV6.Bridges.QuaternionFourClass.gmul A (morita A)) :
  ¬morita ObeliskV6.Bridges.QuaternionFourClass.univ
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om) ∧
    ∀ (A : ObeliskV6.Bridges.QuaternionFourClass.G → Bool),
      (∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
          A a = true →
            A b = true →
              ObeliskV6.Bridges.QuaternionFourClass.gmul a b = ObeliskV6.Bridges.QuaternionFourClass.gmul b a) →
        morita A (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.invisible_twist

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.centres_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.centres_differ

/--
info: ObeliskV6.Bridges.QuaternionFourClass.centres_differ
  (morita centreEquiv :
    (ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
      Prop)
  (hD :
    ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ morita)
  (hC : ObeliskV6.Cited.PointedMorita.CentreDetectsMorita centreEquiv morita) :
  ¬centreEquiv (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.centres_differ

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.pair4_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.pair4_lin

/--
info: ObeliskV6.Bridges.QuaternionFourClass.pair4_lin
  (f u v w :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (a b c : Rat)
  (P :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)) :
  ObeliskV6.Bridges.QuaternionFourClass.pair4
      (fun (g h k l : Fin 16) => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l) P =
    ObeliskV6.Bridges.QuaternionFourClass.pair4 f P - a * ObeliskV6.Bridges.QuaternionFourClass.pair4 u P -
        b * ObeliskV6.Bridges.QuaternionFourClass.pair4 v P -
      c * ObeliskV6.Bridges.QuaternionFourClass.pair4 w P
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.pair4_lin

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.sub_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.sub_zero'

/--
info: ObeliskV6.Bridges.QuaternionFourClass.sub_zero' (r : Rat) : r - 0 = r
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.sub_zero'

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.half_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.half_not_int

/--
info: ObeliskV6.Bridges.QuaternionFourClass.half_not_int (M : Int) (h : 1 / 2 = (↑M : Rat)) : False
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.half_not_int

/--
info: 'ObeliskV6.Bridges.QuaternionFourClass.only_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFourClass.only_blind

/--
info: ObeliskV6.Bridges.QuaternionFourClass.only_blind
  (hK :
    ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3))
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ f ∨
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
      f g h k l - ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFourClass.only_blind
