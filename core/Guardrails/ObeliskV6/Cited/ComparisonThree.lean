import ObeliskV6.Cited.ComparisonThree

/-! # Guard entries for `ObeliskV6.Cited.ComparisonThree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.ComparisonThree — `core/ObeliskV6/Cited/ComparisonThree.lean` -/

/--
info: def ObeliskV6.Cited.ComparisonThree.f3 : {n : Nat} → (Fin n → Fin n → Fin n → Rat) → List (Fin n) → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Rat) (x : List (Fin n)) =>
  match x with
  | [a, b, c] => f a b c
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Cited.ComparisonThree.f3

/--
info: def ObeliskV6.Cited.ComparisonThree.ev3 : {n : Nat} →
  (Fin n → Fin n → Fin n → Rat) → ObeliskV6.Cited.Comparison.BChain n → Rat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) =>
  ObeliskV6.Cited.Comparison.evalB (fun (x : Fin n) (t : List (Fin n)) => ObeliskV6.Cited.ComparisonThree.f3 f t) x
-/
#guard_msgs in
#print ObeliskV6.Cited.ComparisonThree.ev3

/--
info: def ObeliskV6.Cited.ComparisonThree.cob2 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Rat) (g h k : Fin n) =>
  η h k - η (mul g h) k + η g (mul h k) - η g h
-/
#guard_msgs in
#print ObeliskV6.Cited.ComparisonThree.cob2

/--
info: def ObeliskV6.Cited.ComparisonThree.ComparisonH3 : {n : Nat} → (Fin n → Fin n → Fin n) → Fin n → Prop :=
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
                          k < 2 →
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
                                k < 3 →
                                  j < r (k + 1) →
                                    ObeliskV6.Cited.Comparison.EqB (ObeliskV6.Cited.Comparison.dB mul (Φ (k + 1) j))
                                      (ObeliskV6.Cited.Comparison.phiP mul (Φ k) (D k j))) →
                              ∀ (f : Fin n → Fin n → Fin n → Rat),
                                (∀ (g h k l : Fin n),
                                    ∃ (z : Int), ObeliskV6.Cited.PointedMorita.cob3 mul f g h k l = (↑z : Rat)) →
                                  (∃ (η : Nat → Rat),
                                      ∀ (j : Nat),
                                        j < r 3 →
                                          ∃ (m : Int),
                                            ObeliskV6.Cited.ComparisonThree.ev3 f (Φ 3 j) -
                                                ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (i : Nat) => η i)
                                                  (D 2 j) =
                                              (↑m : Rat)) →
                                    ∃ (η : Fin n → Fin n → Rat),
                                      ∀ (g h k : Fin n),
                                        ∃ (m : Int),
                                          f g h k - ObeliskV6.Cited.ComparisonThree.cob2 mul η g h k = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.ComparisonThree.ComparisonH3
