import ObeliskV6.Cocycles.Cyclic

/-! # Guard entries for `ObeliskV6.Cocycles.Cyclic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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

/-! ## `ObeliskV6/Cocycles/Cyclic.lean` -/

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
