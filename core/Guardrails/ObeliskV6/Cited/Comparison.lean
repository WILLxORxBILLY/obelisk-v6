import ObeliskV6.Cited.Comparison

/-! # Guard entries for `ObeliskV6.Cited.Comparison`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.Comparison — `core/ObeliskV6/Cited/Comparison.lean` -/

/--
info: @[reducible] def ObeliskV6.Cited.Comparison.PChain : Nat → Type :=
fun (n : Nat) => List (Int × Fin n × Nat)
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.PChain

/--
info: @[reducible] def ObeliskV6.Cited.Comparison.BChain : Nat → Type :=
fun (n : Nat) => List (Int × Fin n × List (Fin n))
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.BChain

/--
info: def ObeliskV6.Cited.Comparison.evalP : {n : Nat} → (Fin n → Nat → Rat) → ObeliskV6.Cited.Comparison.PChain n → Rat :=
fun {n : Nat} (F : Fin n → Nat → Rat) (x : ObeliskV6.Cited.Comparison.PChain n) =>
  (List.map (fun (t : Int × Fin n × Nat) => (↑t.fst : Rat) * F t.snd.fst t.snd.snd) x).sum
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.evalP

/--
info: def ObeliskV6.Cited.Comparison.EqP : {n : Nat} →
  ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n → Prop :=
fun {n : Nat} (x y : ObeliskV6.Cited.Comparison.PChain n) =>
  ∀ (F : Fin n → Nat → Rat), ObeliskV6.Cited.Comparison.evalP F x = ObeliskV6.Cited.Comparison.evalP F y
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.EqP

/--
info: def ObeliskV6.Cited.Comparison.evalB : {n : Nat} →
  (Fin n → List (Fin n) → Rat) → ObeliskV6.Cited.Comparison.BChain n → Rat :=
fun {n : Nat} (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) =>
  (List.map (fun (t : Int × Fin n × List (Fin n)) => (↑t.fst : Rat) * F t.snd.fst t.snd.snd) x).sum
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.evalB

/--
info: def ObeliskV6.Cited.Comparison.EqB : {n : Nat} →
  ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n → Prop :=
fun {n : Nat} (x y : ObeliskV6.Cited.Comparison.BChain n) =>
  ∀ (F : Fin n → List (Fin n) → Rat), ObeliskV6.Cited.Comparison.evalB F x = ObeliskV6.Cited.Comparison.evalB F y
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.EqB

/--
info: def ObeliskV6.Cited.Comparison.actP : {n : Nat} →
  (Fin n → Fin n → Fin n) → Int → Fin n → ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n) (y : ObeliskV6.Cited.Comparison.PChain n) =>
  List.map (fun (s : Int × Fin n × Nat) => (c * s.fst, mul g s.snd.fst, s.snd.snd)) y
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.actP

/--
info: def ObeliskV6.Cited.Comparison.dP : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) →
      Nat → ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (k : Nat)
    (x : ObeliskV6.Cited.Comparison.PChain n) =>
  List.flatMap (fun (t : Int × Fin n × Nat) => ObeliskV6.Cited.Comparison.actP mul t.fst t.snd.fst (D k t.snd.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.dP

/--
info: def ObeliskV6.Cited.Comparison.sigP : {n : Nat} →
  (Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) →
    Nat → ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (k : Nat)
    (x : ObeliskV6.Cited.Comparison.PChain n) =>
  List.flatMap
    (fun (t : Int × Fin n × Nat) =>
      List.map (fun (s : Int × Fin n × Nat) => (t.fst * s.fst, s.snd)) (S k t.snd.fst t.snd.snd))
    x
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.sigP

/--
info: def ObeliskV6.Cited.Comparison.bdTail : {n : Nat} →
  (Fin n → Fin n → Fin n) → List (Fin n) → List (Int × List (Fin n)) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (x : List (Fin n)) =>
  List.brecOn x (ObeliskV6.Cited.Comparison.bdTail._f mul)
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.bdTail

/--
info: def ObeliskV6.Cited.Comparison.dB : {n : Nat} →
  (Fin n → Fin n → Fin n) → ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (x : ObeliskV6.Cited.Comparison.BChain n) =>
  List.flatMap
    (fun (t : Int × Fin n × List (Fin n)) =>
      match t.snd.snd with
      | [] => []
      | a :: rest =>
        (t.fst, mul t.snd.fst a, rest) ::
          List.map (fun (s : Int × List (Fin n)) => (t.fst * s.fst, t.snd.fst, s.snd))
            (ObeliskV6.Cited.Comparison.bdTail mul (a :: rest)))
    x
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.dB

/--
info: def ObeliskV6.Cited.Comparison.actB : {n : Nat} →
  (Fin n → Fin n → Fin n) → Int → Fin n → ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n) (y : ObeliskV6.Cited.Comparison.BChain n) =>
  List.map (fun (s : Int × Fin n × List (Fin n)) => (c * s.fst, mul g s.snd.fst, s.snd.snd)) y
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.actB

/--
info: def ObeliskV6.Cited.Comparison.phiP : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (Nat → ObeliskV6.Cited.Comparison.BChain n) →
      ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n)
    (x : ObeliskV6.Cited.Comparison.PChain n) =>
  List.flatMap (fun (t : Int × Fin n × Nat) => ObeliskV6.Cited.Comparison.actB mul t.fst t.snd.fst (Φk t.snd.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.phiP

/--
info: def ObeliskV6.Cited.Comparison.f4 : {n : Nat} → (Fin n → Fin n → Fin n → Fin n → Rat) → List (Fin n) → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Rat) (x : List (Fin n)) =>
  match x with
  | [a, b, c, d] => f a b c d
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.f4

/--
info: def ObeliskV6.Cited.Comparison.ev4 : {n : Nat} →
  (Fin n → Fin n → Fin n → Fin n → Rat) → ObeliskV6.Cited.Comparison.BChain n → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) =>
  ObeliskV6.Cited.Comparison.evalB (fun (x : Fin n) (t : List (Fin n)) => ObeliskV6.Cited.Comparison.f4 f t) x
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.ev4

/--
info: def ObeliskV6.Cited.Comparison.ComparisonH4 : {n : Nat} → (Fin n → Fin n → Fin n) → Fin n → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) =>
  ∀ (r : Nat → Nat) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
    (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n),
    (∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) →
      (∀ (a : Fin n), mul e a = a ∧ mul a e = a) →
        (∀ (a : Fin n), ∃ (b : Fin n), mul a b = e ∧ mul b a = e) →
          r 0 = 1 →
            (∀ (k j : Nat), j < r (k + 1) → ∀ (t : Int × Fin n × Nat), t ∈ D k j → t.snd.snd < r k) →
              (∀ (j : Nat), j < r 1 → ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (x_1 : Nat) => 1) (D 0 j) = 0) →
                (∀ (k j : Nat),
                    j < r (k + 2) →
                      ObeliskV6.Cited.Comparison.EqP (ObeliskV6.Cited.Comparison.dP mul D k (D (k + 1) j)) []) →
                  (∀ (k : Nat) (g : Fin n) (j : Nat),
                      j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1)) →
                    (∀ (g : Fin n),
                        ObeliskV6.Cited.Comparison.EqP (ObeliskV6.Cited.Comparison.dP mul D 0 (S 0 g 0) ++ [(1, e, 0)])
                          [(1, g, 0)]) →
                      (∀ (k : Nat) (g : Fin n) (j : Nat),
                          k < 3 →
                            j < r (k + 1) →
                              ObeliskV6.Cited.Comparison.EqP
                                (ObeliskV6.Cited.Comparison.dP mul D (k + 1) (S (k + 1) g j) ++
                                  ObeliskV6.Cited.Comparison.sigP S k
                                    (ObeliskV6.Cited.Comparison.dP mul D k [(1, g, j)]))
                                [(1, g, j)]) →
                        ObeliskV6.Cited.Comparison.EqB (Φ 0 0) [(1, e, [])] →
                          (∀ (k j : Nat),
                              j < r k → ∀ (t : Int × Fin n × List (Fin n)), t ∈ Φ k j → t.snd.snd.length = k) →
                            (∀ (k j : Nat),
                                k < 4 →
                                  j < r (k + 1) →
                                    ObeliskV6.Cited.Comparison.EqB (ObeliskV6.Cited.Comparison.dB mul (Φ (k + 1) j))
                                      (ObeliskV6.Cited.Comparison.phiP mul (Φ k) (D k j))) →
                              ∀ (f : Fin n → Fin n → Fin n → Fin n → Rat),
                                ObeliskV6.Cited.PointedMorita.CocycleQZ mul f →
                                  (∃ (η : Nat → Rat),
                                      ∀ (j : Nat),
                                        j < r 4 →
                                          ∃ (m : Int),
                                            ObeliskV6.Cited.Comparison.ev4 f (Φ 4 j) -
                                                ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (i : Nat) => η i)
                                                  (D 3 j) =
                                              (↑m : Rat)) →
                                    ObeliskV6.Cited.PointedMorita.TrivialOn mul (fun (x : Fin n) => true) f
-/
#guard_msgs in
#print ObeliskV6.Cited.Comparison.ComparisonH4
