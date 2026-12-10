import Obelisk.Readings.Pairing.Chain

/-! # Guard entries for `Obelisk.Readings.Pairing.Chain`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/Chain.lean` -/

/--
info: def ObeliskPairing.Chain.Chain.Adm : {L : Nat} → Fin L → Fin L → Prop :=
fun {L : Nat} (i y : Fin L) => (↑i : Nat) ≤ (↑y : Nat) + 1 ∧ (↑y : Nat) ≤ (↑i : Nat) + 1
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.Adm

/--
info: def ObeliskPairing.Chain.Chain.cv : {L : Nat} → (Fin L → Fin L) → Nat → Nat :=
fun {L : Nat} (c : Fin L → Fin L) (i : Nat) => if h : i < L then (↑(c ⟨i, h⟩) : Nat) else i
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.cv

/--
info: 'ObeliskPairing.Chain.Chain.cv_of' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.cv_of

/--
info: ObeliskPairing.Chain.Chain.cv_of {L : Nat} {c : Fin L → Fin L} {i : Nat} (h : i < L) :
  ObeliskPairing.Chain.Chain.cv c i = (↑(c ⟨i, h⟩) : Nat)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.cv_of

/--
info: 'ObeliskPairing.Chain.Chain.nlegal_of_legal' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.nlegal_of_legal

/--
info: ObeliskPairing.Chain.Chain.nlegal_of_legal {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c) :
  ObeliskPairing.Chain.Chain.NLegal L (ObeliskPairing.Chain.Chain.cv c)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.nlegal_of_legal

/--
info: 'ObeliskPairing.Chain.Chain.left_chain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.left_chain

/--
info: ObeliskPairing.Chain.Chain.left_chain {L : Nat} {g : Nat → Nat} (hg : ObeliskPairing.Chain.Chain.NLegal L g) (j : Nat) :
  j + 1 < L → g j = j + 1 → g (j + 1) = j + 2 → False
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.left_chain

/--
info: 'ObeliskPairing.Chain.Chain.right_chain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.right_chain

/--
info: ObeliskPairing.Chain.Chain.right_chain {L : Nat} {g : Nat → Nat} (hg : ObeliskPairing.Chain.Chain.NLegal L g)
  (m j : Nat) : j + m = L → j + 2 < L → g (j + 1) = j → g (j + 2) = j + 1 → False
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.right_chain

/--
info: 'ObeliskPairing.Chain.Chain.up_pairs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.up_pairs

/--
info: ObeliskPairing.Chain.Chain.up_pairs {L : Nat} {g : Nat → Nat} (hg : ObeliskPairing.Chain.Chain.NLegal L g) (i : Nat)
  (hi : i + 1 < L) (h : g i = i + 1) : g (i + 1) = i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.up_pairs

/--
info: 'ObeliskPairing.Chain.Chain.down_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.down_pairs

/--
info: ObeliskPairing.Chain.Chain.down_pairs {L : Nat} {g : Nat → Nat} (hg : ObeliskPairing.Chain.Chain.NLegal L g) (i : Nat)
  (hi : i + 1 < L) (h : g (i + 1) = i) : g i = i + 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.down_pairs

/--
info: def ObeliskPairing.Chain.Chain.ValidE : Nat → (Nat → Bool) → Prop :=
fun (L : Nat) (E : Nat → Bool) => (∀ (i : Nat), E i = true → i + 1 < L) ∧ ∀ (i : Nat), ¬(E i = true ∧ E (i + 1) = true)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.ValidE

/--
info: def ObeliskPairing.Chain.Chain.tN : (Nat → Bool) → Nat → Nat :=
fun (E : Nat → Bool) (i : Nat) => if E i = true then i + 1 else if 0 < i ∧ E (i - 1) = true then i - 1 else i
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.tN

/--
info: def ObeliskPairing.Chain.Chain.tc : (L : Nat) → (Nat → Bool) → Fin L → Fin L :=
fun (L : Nat) (E : Nat → Bool) (i : Fin L) => ⟨min (ObeliskPairing.Chain.Chain.tN E (↑i : Nat)) (L - 1), ⋯⟩
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.tc

/--
info: def ObeliskPairing.Chain.Chain.fc : {L : Nat} → (Fin L → Fin L) → Nat → Bool :=
fun {L : Nat} (c : Fin L → Fin L) (i : Nat) => decide (i + 1 < L ∧ ObeliskPairing.Chain.Chain.cv c i = i + 1)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.fc

/--
info: 'ObeliskPairing.Chain.Chain.fc_true' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.fc_true

/--
info: ObeliskPairing.Chain.Chain.fc_true {L : Nat} {c : Fin L → Fin L} {i : Nat} :
  ObeliskPairing.Chain.Chain.fc c i = true ↔ i + 1 < L ∧ ObeliskPairing.Chain.Chain.cv c i = i + 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.fc_true

/--
info: 'ObeliskPairing.Chain.Chain.fc_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.fc_false

/--
info: ObeliskPairing.Chain.Chain.fc_false {L : Nat} {c : Fin L → Fin L} {i : Nat} :
  ObeliskPairing.Chain.Chain.fc c i = false ↔ ¬(i + 1 < L ∧ ObeliskPairing.Chain.Chain.cv c i = i + 1)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.fc_false

/--
info: 'ObeliskPairing.Chain.Chain.tN_up' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_up

/--
info: ObeliskPairing.Chain.Chain.tN_up {E : Nat → Bool} {i : Nat} (h : E i = true) : ObeliskPairing.Chain.Chain.tN E i = i + 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_up

/--
info: 'ObeliskPairing.Chain.Chain.tN_down' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_down

/--
info: ObeliskPairing.Chain.Chain.tN_down {E : Nat → Bool} {i : Nat} (h0 : E (i + 1) = false) (h1 : E i = true) :
  ObeliskPairing.Chain.Chain.tN E (i + 1) = i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_down

/--
info: 'ObeliskPairing.Chain.Chain.tN_fix' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_fix

/--
info: ObeliskPairing.Chain.Chain.tN_fix {E : Nat → Bool} {i : Nat} (h0 : E i = false) (h1 : i = 0 ∨ E (i - 1) = false) :
  ObeliskPairing.Chain.Chain.tN E i = i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_fix

/--
info: 'ObeliskPairing.Chain.Chain.tN_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_le

/--
info: ObeliskPairing.Chain.Chain.tN_le {E : Nat → Bool} {i : Nat} (h : E i = false) : ObeliskPairing.Chain.Chain.tN E i ≤ i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_le

/--
info: 'ObeliskPairing.Chain.Chain.tN_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_adm

/--
info: ObeliskPairing.Chain.Chain.tN_adm (E : Nat → Bool) (i : Nat) :
  i ≤ ObeliskPairing.Chain.Chain.tN E i + 1 ∧ ObeliskPairing.Chain.Chain.tN E i ≤ i + 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_adm

/--
info: 'ObeliskPairing.Chain.Chain.tN_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_lt

/--
info: ObeliskPairing.Chain.Chain.tN_lt {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) {i : Nat}
  (hi : i < L) : ObeliskPairing.Chain.Chain.tN E i < L
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_lt

/--
info: 'ObeliskPairing.Chain.Chain.tN_invol' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_invol

/--
info: ObeliskPairing.Chain.Chain.tN_invol {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) (i : Nat) :
  ObeliskPairing.Chain.Chain.tN E (ObeliskPairing.Chain.Chain.tN E i) = i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_invol

/--
info: 'ObeliskPairing.Chain.Chain.tc_val' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tc_val

/--
info: ObeliskPairing.Chain.Chain.tc_val {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) (a : Fin L) :
  (↑(ObeliskPairing.Chain.Chain.tc L E a) : Nat) = ObeliskPairing.Chain.Chain.tN E (↑a : Nat)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tc_val

/--
info: 'ObeliskPairing.Chain.Chain.cv_tc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.cv_tc

/--
info: ObeliskPairing.Chain.Chain.cv_tc {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) {i : Nat}
  (hi : i < L) : ObeliskPairing.Chain.Chain.cv (ObeliskPairing.Chain.Chain.tc L E) i = ObeliskPairing.Chain.Chain.tN E i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.cv_tc

/--
info: 'ObeliskPairing.Chain.Chain.tc_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tc_legal

/--
info: ObeliskPairing.Chain.Chain.tc_legal {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) :
  ObeliskPairing.Chain.Chain.Legal (ObeliskPairing.Chain.Chain.tc L E)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tc_legal

/--
info: 'ObeliskPairing.Chain.Chain.fc_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.fc_valid

/--
info: ObeliskPairing.Chain.Chain.fc_valid {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c) :
  ObeliskPairing.Chain.Chain.ValidE L (ObeliskPairing.Chain.Chain.fc c)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.fc_valid

/--
info: 'ObeliskPairing.Chain.Chain.tN_fc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tN_fc

/--
info: ObeliskPairing.Chain.Chain.tN_fc {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c) (n : Nat)
  (hn : n < L) : ObeliskPairing.Chain.Chain.tN (ObeliskPairing.Chain.Chain.fc c) n = ObeliskPairing.Chain.Chain.cv c n
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tN_fc

/--
info: 'ObeliskPairing.Chain.Chain.tc_fc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tc_fc

/--
info: ObeliskPairing.Chain.Chain.tc_fc {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c) :
  ObeliskPairing.Chain.Chain.tc L (ObeliskPairing.Chain.Chain.fc c) = c
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tc_fc

/--
info: 'ObeliskPairing.Chain.Chain.fc_tc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.fc_tc

/--
info: ObeliskPairing.Chain.Chain.fc_tc {L : Nat} {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE L E) :
  ObeliskPairing.Chain.Chain.fc (ObeliskPairing.Chain.Chain.tc L E) = E
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.fc_tc

/--
info: def ObeliskPairing.Chain.Chain.tsw : {L : Nat} → Fin L → Fin L → Fin L → Fin L :=
fun {L : Nat} (i j k : Fin L) => if k = i then j else if k = j then i else k
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.tsw

/--
info: 'ObeliskPairing.Chain.Chain.tsw_invol' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tsw_invol

/--
info: ObeliskPairing.Chain.Chain.tsw_invol {L : Nat} (i j k : Fin L) :
  ObeliskPairing.Chain.Chain.tsw i j (ObeliskPairing.Chain.Chain.tsw i j k) = k
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tsw_invol

/--
info: def ObeliskPairing.Chain.Chain.exch : {L : Nat} → (Fin L → Fin L) → Fin L → Fin L → Fin L → Fin L :=
fun {L : Nat} (c : Fin L → Fin L) (i j k : Fin L) => c (ObeliskPairing.Chain.Chain.tsw i j k)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.exch

/--
info: 'ObeliskPairing.Chain.Chain.exch_i' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exch_i

/--
info: ObeliskPairing.Chain.Chain.exch_i {L : Nat} (c : Fin L → Fin L) (i j : Fin L) :
  ObeliskPairing.Chain.Chain.exch c i j i = c j
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exch_i

/--
info: 'ObeliskPairing.Chain.Chain.exch_j' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exch_j

/--
info: ObeliskPairing.Chain.Chain.exch_j {L : Nat} (c : Fin L → Fin L) {i j : Fin L} (hne : i ≠ j) :
  ObeliskPairing.Chain.Chain.exch c i j j = c i
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exch_j

/--
info: 'ObeliskPairing.Chain.Chain.exch_o' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exch_o

/--
info: ObeliskPairing.Chain.Chain.exch_o {L : Nat} (c : Fin L → Fin L) {i j k : Fin L} (h1 : k ≠ i) (h2 : k ≠ j) :
  ObeliskPairing.Chain.Chain.exch c i j k = c k
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exch_o

/--
info: 'ObeliskPairing.Chain.Chain.exch_legal' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exch_legal

/--
info: ObeliskPairing.Chain.Chain.exch_legal {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c)
  (i j : Fin L) (hi : ObeliskPairing.Chain.Chain.Adm i (c j)) (hj : ObeliskPairing.Chain.Chain.Adm j (c i)) :
  ObeliskPairing.Chain.Chain.Legal (ObeliskPairing.Chain.Chain.exch c i j)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exch_legal

/--
info: 'ObeliskPairing.Chain.Chain.exchange_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exchange_iff

/--
info: ObeliskPairing.Chain.Chain.exchange_iff {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c)
  (i j : Fin L) (hij : (↑i : Nat) < (↑j : Nat)) :
  ObeliskPairing.Chain.Chain.Legal (ObeliskPairing.Chain.Chain.exch c i j) ↔
    (↑j : Nat) = (↑i : Nat) + 1 ∧
      ((↑i : Nat) = 0 ∨ ObeliskPairing.Chain.Chain.fc c ((↑i : Nat) - 1) = false) ∧
        ObeliskPairing.Chain.Chain.fc c ((↑i : Nat) + 1) = false
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exchange_iff

/--
info: 'ObeliskPairing.Chain.Chain.exchange_toggles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exchange_toggles

/--
info: ObeliskPairing.Chain.Chain.exchange_toggles {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c)
  (i j : Fin L) (hj1 : (↑j : Nat) = (↑i : Nat) + 1)
  (hl : ObeliskPairing.Chain.Chain.Legal (ObeliskPairing.Chain.Chain.exch c i j)) :
  ObeliskPairing.Chain.Chain.fc (ObeliskPairing.Chain.Chain.exch c i j) = fun (k : Nat) =>
    if k = (↑i : Nat) then !ObeliskPairing.Chain.Chain.fc c k else ObeliskPairing.Chain.Chain.fc c k
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exchange_toggles

/--
info: def ObeliskPairing.Chain.Chain.dep : List Nat :=
[2, 3, 4, 5, 8, 9]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.dep

/--
info: def ObeliskPairing.Chain.Chain.lab : List Nat :=
[3, 4, 5, 8, 9, 11]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.lab

/--
info: def ObeliskPairing.Chain.Chain.admits : Nat → Nat → Prop :=
fun (d y : Nat) => d ≤ y ∧ y ≤ 2 * d
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.admits

/--
info: 'ObeliskPairing.Chain.Chain.instance_ranks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.instance_ranks

/--
info: ObeliskPairing.Chain.Chain.instance_ranks (i j : Fin 6) :
  ObeliskPairing.Chain.Chain.admits (ObeliskPairing.Chain.Chain.dep.getD (↑i : Nat) 0)
      (ObeliskPairing.Chain.Chain.lab.getD (↑j : Nat) 0) ↔
    ObeliskPairing.Chain.Chain.Adm i j
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.instance_ranks

/--
info: 'ObeliskPairing.Chain.Chain.ranks_list' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.ranks_list

/--
info: ObeliskPairing.Chain.Chain.ranks_list :
  List.map
      (fun (i : Fin 6) =>
        List.map Fin.val
          (List.filter
            (fun (j : Fin 6) =>
              decide
                (ObeliskPairing.Chain.Chain.admits (ObeliskPairing.Chain.Chain.dep.getD (↑i : Nat) 0)
                  (ObeliskPairing.Chain.Chain.lab.getD (↑j : Nat) 0)))
            (List.finRange 6)))
      (List.finRange 6) =
    [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5]]
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.ranks_list

/--
info: def ObeliskPairing.Chain.Chain.InstLegal : (Fin 6 → Fin 6) → Prop :=
fun (c : Fin 6 → Fin 6) =>
  (∀ (a b : Fin 6), c a = c b → a = b) ∧
    (∀ (y : Fin 6), ∃ (x : Fin 6), c x = y) ∧
      ∀ (i : Fin 6),
        ObeliskPairing.Chain.Chain.admits (ObeliskPairing.Chain.Chain.dep.getD (↑i : Nat) 0)
          (ObeliskPairing.Chain.Chain.lab.getD (↑(c i) : Nat) 0)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.InstLegal

/--
info: 'ObeliskPairing.Chain.Chain.inst_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_iff

/--
info: ObeliskPairing.Chain.Chain.inst_iff (c : Fin 6 → Fin 6) :
  ObeliskPairing.Chain.Chain.InstLegal c ↔ ObeliskPairing.Chain.Chain.Legal c
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_iff

/--
info: def ObeliskPairing.Chain.Chain.bools : Nat → List (List Bool) :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.bools._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.bools

/--
info: def ObeliskPairing.Chain.Chain.nonadjL : List Bool → Bool :=
fun (x : List Bool) => List.brecOn x ObeliskPairing.Chain.Chain.nonadjL._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.nonadjL

/--
info: def ObeliskPairing.Chain.Chain.good : List (List Bool) :=
List.filter ObeliskPairing.Chain.Chain.nonadjL (ObeliskPairing.Chain.Chain.bools 5)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.good

/--
info: def ObeliskPairing.Chain.Chain.tupleOf : (Nat → Bool) → List Bool :=
fun (E : Nat → Bool) => [E 0, E 1, E 2, E 3, E 4]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.tupleOf

/--
info: 'ObeliskPairing.Chain.Chain.valid6_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.valid6_iff

/--
info: ObeliskPairing.Chain.Chain.valid6_iff (E : Nat → Bool) :
  ObeliskPairing.Chain.Chain.ValidE 6 E ↔
    (∀ (k : Nat), 5 ≤ k → E k = false) ∧
      ObeliskPairing.Chain.Chain.nonadjL (ObeliskPairing.Chain.Chain.tupleOf E) = true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.valid6_iff

/--
info: 'ObeliskPairing.Chain.Chain.tuple_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tuple_inj

/--
info: ObeliskPairing.Chain.Chain.tuple_inj {E E' : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE 6 E)
  (hE' : ObeliskPairing.Chain.Chain.ValidE 6 E')
  (h : ObeliskPairing.Chain.Chain.tupleOf E = ObeliskPairing.Chain.Chain.tupleOf E') : E = E'
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tuple_inj

/--
info: 'ObeliskPairing.Chain.Chain.all_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.all_in

/--
info: ObeliskPairing.Chain.Chain.all_in (b0 b1 b2 b3 b4 : Bool) : [b0, b1, b2, b3, b4] ∈ ObeliskPairing.Chain.Chain.bools 5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.all_in

/--
info: 'ObeliskPairing.Chain.Chain.tuple_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tuple_mem

/--
info: ObeliskPairing.Chain.Chain.tuple_mem {E : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE 6 E) :
  ObeliskPairing.Chain.Chain.tupleOf E ∈ ObeliskPairing.Chain.Chain.good
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tuple_mem

/--
info: 'ObeliskPairing.Chain.Chain.bools_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.bools_len

/--
info: ObeliskPairing.Chain.Chain.bools_len (t : List Bool) : t ∈ ObeliskPairing.Chain.Chain.bools 5 → t.length = 5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.bools_len

/--
info: 'ObeliskPairing.Chain.Chain.tuple_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tuple_surj

/--
info: ObeliskPairing.Chain.Chain.tuple_surj (t : List Bool) (ht : t ∈ ObeliskPairing.Chain.Chain.good) :
  ∃ (E : Nat → Bool), ObeliskPairing.Chain.Chain.ValidE 6 E ∧ ObeliskPairing.Chain.Chain.tupleOf E = t
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tuple_surj

/--
info: 'ObeliskPairing.Chain.Chain.exactly_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.exactly_13

/--
info: ObeliskPairing.Chain.Chain.exactly_13 :
  ObeliskPairing.Chain.Chain.good.length = 13 ∧
    ObeliskPairing.Chain.Chain.good.Nodup ∧
      (∀ (c : Fin 6 → Fin 6),
          ObeliskPairing.Chain.Chain.InstLegal c →
            ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c) ∈ ObeliskPairing.Chain.Chain.good) ∧
        (∀ (c c' : Fin 6 → Fin 6),
            ObeliskPairing.Chain.Chain.InstLegal c →
              ObeliskPairing.Chain.Chain.InstLegal c' →
                ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c) =
                    ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c') →
                  c = c') ∧
          ∀ (t : List Bool),
            t ∈ ObeliskPairing.Chain.Chain.good →
              ∃ (c : Fin 6 → Fin 6),
                ObeliskPairing.Chain.Chain.InstLegal c ∧
                  ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c) = t
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.exactly_13

/--
info: @[reducible] def ObeliskPairing.Chain.Chain.Mat : Type :=
List (List Int)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.Mat

/--
info: def ObeliskPairing.Chain.Chain.states : Nat → List Nat :=
fun (Lk : Nat) => List.filter (fun (m : Nat) => m &&& m >>> 1 == 0) (List.range (2 ^ Lk))
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.states

/--
info: def ObeliskPairing.Chain.Chain.single1 : Nat → Bool :=
fun (x : Nat) => x != 0 && x &&& x - 1 == 0
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.single1

/--
info: def ObeliskPairing.Chain.Chain.Hm : Nat → ObeliskPairing.Chain.Chain.Mat :=
fun (Lk : Nat) =>
  List.map
    (fun (u : Nat) =>
      List.map (fun (v : Nat) => if ObeliskPairing.Chain.Chain.single1 (u ^^^ v) = true then 1 else 0)
        (ObeliskPairing.Chain.Chain.states Lk))
    (ObeliskPairing.Chain.Chain.states Lk)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.Hm

/--
info: def ObeliskPairing.Chain.Chain.Pm : Nat → ObeliskPairing.Chain.Chain.Mat :=
fun (Lk : Nat) =>
  List.map
    (fun (u : Nat) =>
      List.map (fun (v : Nat) => if (u == v && !u.testBit (Lk - 1)) = true then 1 else 0)
        (ObeliskPairing.Chain.Chain.states Lk))
    (ObeliskPairing.Chain.Chain.states Lk)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.Pm

/--
info: def ObeliskPairing.Chain.Chain.sumL : List Int → Int :=
fun (x : List Int) => List.brecOn x ObeliskPairing.Chain.Chain.sumL._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.sumL

/--
info: def ObeliskPairing.Chain.Chain.mmul : ObeliskPairing.Chain.Chain.Mat →
  ObeliskPairing.Chain.Chain.Mat → ObeliskPairing.Chain.Chain.Mat :=
fun (A B : ObeliskPairing.Chain.Chain.Mat) =>
  List.map
    (fun (r : List Int) =>
      List.map
        (fun (k : Nat) =>
          ObeliskPairing.Chain.Chain.sumL
            (List.zipWith (fun (x1 x2 : Int) => x1 * x2) r (List.map (fun (row : List Int) => row.getD k 0) B)))
        (List.range (List.headD B []).length))
    A
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.mmul

/--
info: def ObeliskPairing.Chain.Chain.msub : ObeliskPairing.Chain.Chain.Mat →
  ObeliskPairing.Chain.Chain.Mat → ObeliskPairing.Chain.Chain.Mat :=
fun (A B : ObeliskPairing.Chain.Chain.Mat) => List.zipWith (List.zipWith fun (x1 x2 : Int) => x1 - x2) A B
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.msub

/--
info: def ObeliskPairing.Chain.Chain.comm : ObeliskPairing.Chain.Chain.Mat →
  ObeliskPairing.Chain.Chain.Mat → ObeliskPairing.Chain.Chain.Mat :=
fun (H O : ObeliskPairing.Chain.Chain.Mat) =>
  ObeliskPairing.Chain.Chain.msub (ObeliskPairing.Chain.Chain.mmul H O) (ObeliskPairing.Chain.Chain.mmul O H)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.comm

/--
info: def ObeliskPairing.Chain.Chain.adPow : ObeliskPairing.Chain.Chain.Mat →
  ObeliskPairing.Chain.Chain.Mat → Nat → ObeliskPairing.Chain.Chain.Mat :=
fun (H O : ObeliskPairing.Chain.Chain.Mat) (x : Nat) => Nat.brecOn x (ObeliskPairing.Chain.Chain.adPow._f H O)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.adPow

/--
info: def ObeliskPairing.Chain.Chain.entry : ObeliskPairing.Chain.Chain.Mat → Nat → Nat → Int :=
fun (M : ObeliskPairing.Chain.Chain.Mat) (i j : Nat) => (List.getD M i []).getD j 0
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.entry

/--
info: def ObeliskPairing.Chain.Chain.dfact : Nat → Nat :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.dfact._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.dfact

/--
info: def ObeliskPairing.Chain.Chain.H1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 1], [1, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.H1

/--
info: 'ObeliskPairing.Chain.Chain.H1_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.H1_eq

/--
info: ObeliskPairing.Chain.Chain.H1_eq : ObeliskPairing.Chain.Chain.Hm 1 = ObeliskPairing.Chain.Chain.H1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.H1_eq

/--
info: def ObeliskPairing.Chain.Chain.M1_0 : ObeliskPairing.Chain.Chain.Mat :=
[[1, 0], [0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M1_0

/--
info: def ObeliskPairing.Chain.Chain.M1_1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, -1], [1, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M1_1

/--
info: 'ObeliskPairing.Chain.Chain.P1_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.P1_eq

/--
info: ObeliskPairing.Chain.Chain.P1_eq : ObeliskPairing.Chain.Chain.Pm 1 = ObeliskPairing.Chain.Chain.M1_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.P1_eq

/--
info: 'ObeliskPairing.Chain.Chain.s1_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s1_0

/--
info: ObeliskPairing.Chain.Chain.s1_0 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H1 ObeliskPairing.Chain.Chain.M1_0 =
    ObeliskPairing.Chain.Chain.M1_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s1_0

/--
info: 'ObeliskPairing.Chain.Chain.a1_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a1_0

/--
info: ObeliskPairing.Chain.Chain.a1_0 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H1 ObeliskPairing.Chain.Chain.M1_0 0 =
    ObeliskPairing.Chain.Chain.M1_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a1_0

/--
info: 'ObeliskPairing.Chain.Chain.a1_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a1_1

/--
info: ObeliskPairing.Chain.Chain.a1_1 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H1 ObeliskPairing.Chain.Chain.M1_0 1 =
    ObeliskPairing.Chain.Chain.M1_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a1_1

/--
info: 'ObeliskPairing.Chain.Chain.pxp_1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pxp_1

/--
info: ObeliskPairing.Chain.Chain.pxp_1 :
  (ObeliskPairing.Chain.Chain.states 1).length = 2 ∧
    List.take 2 (ObeliskPairing.Chain.Chain.states 1) = [0, 1] ∧
      (∀ (k : Nat),
          k < 1 →
            ObeliskPairing.Chain.Chain.entry
                (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 1) (ObeliskPairing.Chain.Chain.Pm 1) k)
                0 1 =
              0) ∧
        ObeliskPairing.Chain.Chain.entry
            (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 1) (ObeliskPairing.Chain.Chain.Pm 1) 1) 0
            1 =
          -(↑(ObeliskPairing.Chain.Chain.dfact 1) : Int)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pxp_1

/--
info: def ObeliskPairing.Chain.Chain.H2 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 1, 1], [1, 0, 0], [1, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.H2

/--
info: 'ObeliskPairing.Chain.Chain.H2_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.H2_eq

/--
info: ObeliskPairing.Chain.Chain.H2_eq : ObeliskPairing.Chain.Chain.Hm 2 = ObeliskPairing.Chain.Chain.H2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.H2_eq

/--
info: def ObeliskPairing.Chain.Chain.M2_0 : ObeliskPairing.Chain.Chain.Mat :=
[[1, 0, 0], [0, 1, 0], [0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M2_0

/--
info: def ObeliskPairing.Chain.Chain.M2_1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, -1], [0, 0, 0], [1, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M2_1

/--
info: def ObeliskPairing.Chain.Chain.M2_2 : ObeliskPairing.Chain.Chain.Mat :=
[[2, 0, 0], [0, 0, -1], [0, -1, -2]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M2_2

/--
info: def ObeliskPairing.Chain.Chain.M2_3 : ObeliskPairing.Chain.Chain.Mat :=
[[0, -3, -5], [3, 0, 0], [5, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M2_3

/--
info: 'ObeliskPairing.Chain.Chain.P2_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.P2_eq

/--
info: ObeliskPairing.Chain.Chain.P2_eq : ObeliskPairing.Chain.Chain.Pm 2 = ObeliskPairing.Chain.Chain.M2_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.P2_eq

/--
info: 'ObeliskPairing.Chain.Chain.s2_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s2_0

/--
info: ObeliskPairing.Chain.Chain.s2_0 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_0 =
    ObeliskPairing.Chain.Chain.M2_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s2_0

/--
info: 'ObeliskPairing.Chain.Chain.s2_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s2_1

/--
info: ObeliskPairing.Chain.Chain.s2_1 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_1 =
    ObeliskPairing.Chain.Chain.M2_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s2_1

/--
info: 'ObeliskPairing.Chain.Chain.s2_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s2_2

/--
info: ObeliskPairing.Chain.Chain.s2_2 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_2 =
    ObeliskPairing.Chain.Chain.M2_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s2_2

/--
info: 'ObeliskPairing.Chain.Chain.a2_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a2_0

/--
info: ObeliskPairing.Chain.Chain.a2_0 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_0 0 =
    ObeliskPairing.Chain.Chain.M2_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a2_0

/--
info: 'ObeliskPairing.Chain.Chain.a2_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a2_1

/--
info: ObeliskPairing.Chain.Chain.a2_1 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_0 1 =
    ObeliskPairing.Chain.Chain.M2_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a2_1

/--
info: 'ObeliskPairing.Chain.Chain.a2_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a2_2

/--
info: ObeliskPairing.Chain.Chain.a2_2 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_0 2 =
    ObeliskPairing.Chain.Chain.M2_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a2_2

/--
info: 'ObeliskPairing.Chain.Chain.a2_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a2_3

/--
info: ObeliskPairing.Chain.Chain.a2_3 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H2 ObeliskPairing.Chain.Chain.M2_0 3 =
    ObeliskPairing.Chain.Chain.M2_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a2_3

/--
info: 'ObeliskPairing.Chain.Chain.pxp_2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pxp_2

/--
info: ObeliskPairing.Chain.Chain.pxp_2 :
  (ObeliskPairing.Chain.Chain.states 2).length = 3 ∧
    List.take 2 (ObeliskPairing.Chain.Chain.states 2) = [0, 1] ∧
      (∀ (k : Nat),
          k < 3 →
            ObeliskPairing.Chain.Chain.entry
                (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 2) (ObeliskPairing.Chain.Chain.Pm 2) k)
                0 1 =
              0) ∧
        ObeliskPairing.Chain.Chain.entry
            (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 2) (ObeliskPairing.Chain.Chain.Pm 2) 3) 0
            1 =
          -(↑(ObeliskPairing.Chain.Chain.dfact 3) : Int)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pxp_2

/--
info: def ObeliskPairing.Chain.Chain.H3 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 1, 1, 1, 0], [1, 0, 0, 0, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 1], [0, 1, 0, 1, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.H3

/--
info: 'ObeliskPairing.Chain.Chain.H3_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.H3_eq

/--
info: ObeliskPairing.Chain.Chain.H3_eq : ObeliskPairing.Chain.Chain.Hm 3 = ObeliskPairing.Chain.Chain.H3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.H3_eq

/--
info: def ObeliskPairing.Chain.Chain.M3_0 : ObeliskPairing.Chain.Chain.Mat :=
[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_0

/--
info: def ObeliskPairing.Chain.Chain.M3_1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, -1, 0], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_1

/--
info: def ObeliskPairing.Chain.Chain.M3_2 : ObeliskPairing.Chain.Chain.Mat :=
[[2, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 0, -1, 0], [0, 0, -1, -2, 0], [0, 0, 0, 0, -2]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_2

/--
info: def ObeliskPairing.Chain.Chain.M3_3 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, -3, -5, 0], [0, 0, 0, 0, -4], [3, 0, 0, 0, 1], [5, 0, 0, 0, 0], [0, 4, -1, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_3

/--
info: def ObeliskPairing.Chain.Chain.M3_4 : ObeliskPairing.Chain.Chain.Mat :=
[[16, 0, 0, 0, 2], [0, 8, -4, -1, 0], [0, -4, -6, -9, 0], [0, -1, -9, -10, 0], [2, 0, 0, 0, -8]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_4

/--
info: def ObeliskPairing.Chain.Chain.M3_5 : ObeliskPairing.Chain.Chain.Mat :=
[[0, -15, -35, -38, 0], [15, 0, 0, 0, -13], [35, 0, 0, 0, 15], [38, 0, 0, 0, 5], [0, 13, -15, -5, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M3_5

/--
info: 'ObeliskPairing.Chain.Chain.P3_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.P3_eq

/--
info: ObeliskPairing.Chain.Chain.P3_eq : ObeliskPairing.Chain.Chain.Pm 3 = ObeliskPairing.Chain.Chain.M3_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.P3_eq

/--
info: 'ObeliskPairing.Chain.Chain.s3_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s3_0

/--
info: ObeliskPairing.Chain.Chain.s3_0 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 =
    ObeliskPairing.Chain.Chain.M3_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s3_0

/--
info: 'ObeliskPairing.Chain.Chain.s3_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s3_1

/--
info: ObeliskPairing.Chain.Chain.s3_1 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_1 =
    ObeliskPairing.Chain.Chain.M3_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s3_1

/--
info: 'ObeliskPairing.Chain.Chain.s3_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s3_2

/--
info: ObeliskPairing.Chain.Chain.s3_2 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_2 =
    ObeliskPairing.Chain.Chain.M3_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s3_2

/--
info: 'ObeliskPairing.Chain.Chain.s3_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s3_3

/--
info: ObeliskPairing.Chain.Chain.s3_3 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_3 =
    ObeliskPairing.Chain.Chain.M3_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s3_3

/--
info: 'ObeliskPairing.Chain.Chain.s3_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s3_4

/--
info: ObeliskPairing.Chain.Chain.s3_4 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_4 =
    ObeliskPairing.Chain.Chain.M3_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s3_4

/--
info: 'ObeliskPairing.Chain.Chain.a3_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_0

/--
info: ObeliskPairing.Chain.Chain.a3_0 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 0 =
    ObeliskPairing.Chain.Chain.M3_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_0

/--
info: 'ObeliskPairing.Chain.Chain.a3_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_1

/--
info: ObeliskPairing.Chain.Chain.a3_1 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 1 =
    ObeliskPairing.Chain.Chain.M3_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_1

/--
info: 'ObeliskPairing.Chain.Chain.a3_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_2

/--
info: ObeliskPairing.Chain.Chain.a3_2 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 2 =
    ObeliskPairing.Chain.Chain.M3_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_2

/--
info: 'ObeliskPairing.Chain.Chain.a3_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_3

/--
info: ObeliskPairing.Chain.Chain.a3_3 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 3 =
    ObeliskPairing.Chain.Chain.M3_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_3

/--
info: 'ObeliskPairing.Chain.Chain.a3_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_4

/--
info: ObeliskPairing.Chain.Chain.a3_4 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 4 =
    ObeliskPairing.Chain.Chain.M3_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_4

/--
info: 'ObeliskPairing.Chain.Chain.a3_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a3_5

/--
info: ObeliskPairing.Chain.Chain.a3_5 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H3 ObeliskPairing.Chain.Chain.M3_0 5 =
    ObeliskPairing.Chain.Chain.M3_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a3_5

/--
info: 'ObeliskPairing.Chain.Chain.pxp_3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pxp_3

/--
info: ObeliskPairing.Chain.Chain.pxp_3 :
  (ObeliskPairing.Chain.Chain.states 3).length = 5 ∧
    List.take 2 (ObeliskPairing.Chain.Chain.states 3) = [0, 1] ∧
      (∀ (k : Nat),
          k < 5 →
            ObeliskPairing.Chain.Chain.entry
                (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 3) (ObeliskPairing.Chain.Chain.Pm 3) k)
                0 1 =
              0) ∧
        ObeliskPairing.Chain.Chain.entry
            (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 3) (ObeliskPairing.Chain.Chain.Pm 3) 5) 0
            1 =
          -(↑(ObeliskPairing.Chain.Chain.dfact 5) : Int)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pxp_3

/--
info: def ObeliskPairing.Chain.Chain.H4 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 1, 1, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.H4

/--
info: 'ObeliskPairing.Chain.Chain.H4_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.H4_eq

/--
info: ObeliskPairing.Chain.Chain.H4_eq : ObeliskPairing.Chain.Chain.Hm 4 = ObeliskPairing.Chain.Chain.H4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.H4_eq

/--
info: def ObeliskPairing.Chain.Chain.M4_0 : ObeliskPairing.Chain.Chain.Mat :=
[[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_0

/--
info: def ObeliskPairing.Chain.Chain.M4_1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_1

/--
info: def ObeliskPairing.Chain.Chain.M4_2 : ObeliskPairing.Chain.Chain.Mat :=
[[2, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, -2, 0, 0], [0, 0, 0, 0, -1, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, -2]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_2

/--
info: def ObeliskPairing.Chain.Chain.M4_3 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, -3, 0, -5, 0, 0], [0, 0, 0, 0, -3, 0, -5, 0], [0, 0, 0, 0, 0, 0, 0, -4], [3, 0, 0, 0, 0, 0, 0, 1],
  [0, 3, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 0, 0], [0, 0, 4, -1, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_3

/--
info: def ObeliskPairing.Chain.Chain.M4_4 : ObeliskPairing.Chain.Chain.Mat :=
[[16, 0, 0, 0, 0, 0, 0, 2], [0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 8, -4, 0, -1, 0, 0], [0, 0, -4, -6, 0, -9, 0, 0],
  [0, 0, 0, 0, -6, 0, -8, 1], [0, 0, -1, -9, 0, -10, 0, 0], [0, 0, 0, 0, -8, 0, -10, 0], [2, 0, 0, 0, 1, 0, 0, -8]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_4

/--
info: def ObeliskPairing.Chain.Chain.M4_5 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, -15, -35, 0, -38, 0, 0], [0, 0, 0, 0, -30, 0, -34, 3], [15, 0, 0, 0, 5, 0, 1, -13], [35, 0, 0, 0, 0, 0, 1, 16],
  [0, 30, -5, 0, 0, -2, 0, 0], [38, 0, 0, 0, 2, 0, 0, 5], [0, 34, -1, -1, 0, 0, 0, 0], [0, -3, 13, -16, 0, -5, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_5

/--
info: def ObeliskPairing.Chain.Chain.M4_6 : ObeliskPairing.Chain.Chain.Mat :=
[[176, 0, 0, 0, 12, 0, 6, 64], [0, 128, -24, -6, 0, -9, 0, 0], [0, -24, -4, -71, 0, -46, 0, 0],
  [0, -6, -71, -70, 0, -92, 0, 0], [12, 0, 0, 0, -60, 0, -61, 26], [0, -9, -46, -92, 0, -86, 0, 0],
  [6, 0, 0, 0, -61, 0, -68, 9], [64, 0, 0, 0, 26, 0, 9, -16]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_6

/--
info: def ObeliskPairing.Chain.Chain.M4_7 : ObeliskPairing.Chain.Chain.Mat :=
[[0, -105, -385, -427, 0, -479, 0, 0], [105, 0, 0, 0, -231, 0, -242, 132], [385, 0, 0, 0, 133, 0, 85, 98],
  [427, 0, 0, 0, 28, 0, 43, 253], [0, 231, -133, -28, 0, -78, 0, 0], [479, 0, 0, 0, 78, 0, 42, 189],
  [0, 242, -85, -43, 0, -42, 0, 0], [0, -132, -98, -253, 0, -189, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M4_7

/--
info: 'ObeliskPairing.Chain.Chain.P4_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.P4_eq

/--
info: ObeliskPairing.Chain.Chain.P4_eq : ObeliskPairing.Chain.Chain.Pm 4 = ObeliskPairing.Chain.Chain.M4_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.P4_eq

/--
info: 'ObeliskPairing.Chain.Chain.s4_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_0

/--
info: ObeliskPairing.Chain.Chain.s4_0 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 =
    ObeliskPairing.Chain.Chain.M4_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_0

/--
info: 'ObeliskPairing.Chain.Chain.s4_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_1

/--
info: ObeliskPairing.Chain.Chain.s4_1 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_1 =
    ObeliskPairing.Chain.Chain.M4_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_1

/--
info: 'ObeliskPairing.Chain.Chain.s4_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_2

/--
info: ObeliskPairing.Chain.Chain.s4_2 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_2 =
    ObeliskPairing.Chain.Chain.M4_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_2

/--
info: 'ObeliskPairing.Chain.Chain.s4_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_3

/--
info: ObeliskPairing.Chain.Chain.s4_3 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_3 =
    ObeliskPairing.Chain.Chain.M4_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_3

/--
info: 'ObeliskPairing.Chain.Chain.s4_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_4

/--
info: ObeliskPairing.Chain.Chain.s4_4 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_4 =
    ObeliskPairing.Chain.Chain.M4_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_4

/--
info: 'ObeliskPairing.Chain.Chain.s4_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_5

/--
info: ObeliskPairing.Chain.Chain.s4_5 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_5 =
    ObeliskPairing.Chain.Chain.M4_6
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_5

/--
info: 'ObeliskPairing.Chain.Chain.s4_6' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s4_6

/--
info: ObeliskPairing.Chain.Chain.s4_6 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_6 =
    ObeliskPairing.Chain.Chain.M4_7
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s4_6

/--
info: 'ObeliskPairing.Chain.Chain.a4_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_0

/--
info: ObeliskPairing.Chain.Chain.a4_0 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 0 =
    ObeliskPairing.Chain.Chain.M4_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_0

/--
info: 'ObeliskPairing.Chain.Chain.a4_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_1

/--
info: ObeliskPairing.Chain.Chain.a4_1 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 1 =
    ObeliskPairing.Chain.Chain.M4_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_1

/--
info: 'ObeliskPairing.Chain.Chain.a4_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_2

/--
info: ObeliskPairing.Chain.Chain.a4_2 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 2 =
    ObeliskPairing.Chain.Chain.M4_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_2

/--
info: 'ObeliskPairing.Chain.Chain.a4_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_3

/--
info: ObeliskPairing.Chain.Chain.a4_3 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 3 =
    ObeliskPairing.Chain.Chain.M4_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_3

/--
info: 'ObeliskPairing.Chain.Chain.a4_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_4

/--
info: ObeliskPairing.Chain.Chain.a4_4 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 4 =
    ObeliskPairing.Chain.Chain.M4_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_4

/--
info: 'ObeliskPairing.Chain.Chain.a4_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_5

/--
info: ObeliskPairing.Chain.Chain.a4_5 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 5 =
    ObeliskPairing.Chain.Chain.M4_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_5

/--
info: 'ObeliskPairing.Chain.Chain.a4_6' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_6

/--
info: ObeliskPairing.Chain.Chain.a4_6 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 6 =
    ObeliskPairing.Chain.Chain.M4_6
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_6

/--
info: 'ObeliskPairing.Chain.Chain.a4_7' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a4_7

/--
info: ObeliskPairing.Chain.Chain.a4_7 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H4 ObeliskPairing.Chain.Chain.M4_0 7 =
    ObeliskPairing.Chain.Chain.M4_7
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a4_7

/--
info: 'ObeliskPairing.Chain.Chain.pxp_4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pxp_4

/--
info: ObeliskPairing.Chain.Chain.pxp_4 :
  (ObeliskPairing.Chain.Chain.states 4).length = 8 ∧
    List.take 2 (ObeliskPairing.Chain.Chain.states 4) = [0, 1] ∧
      (∀ (k : Nat),
          k < 7 →
            ObeliskPairing.Chain.Chain.entry
                (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 4) (ObeliskPairing.Chain.Chain.Pm 4) k)
                0 1 =
              0) ∧
        ObeliskPairing.Chain.Chain.entry
            (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 4) (ObeliskPairing.Chain.Chain.Pm 4) 7) 0
            1 =
          -(↑(ObeliskPairing.Chain.Chain.dfact 7) : Int)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pxp_4

/--
info: def ObeliskPairing.Chain.Chain.H5 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.H5

/--
info: 'ObeliskPairing.Chain.Chain.H5_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.H5_eq

/--
info: ObeliskPairing.Chain.Chain.H5_eq : ObeliskPairing.Chain.Chain.Hm 5 = ObeliskPairing.Chain.Chain.H5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.H5_eq

/--
info: def ObeliskPairing.Chain.Chain.M5_0 : ObeliskPairing.Chain.Chain.Mat :=
[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_0

/--
info: def ObeliskPairing.Chain.Chain.M5_1 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_1

/--
info: def ObeliskPairing.Chain.Chain.M5_2 : ObeliskPairing.Chain.Chain.Mat :=
[[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_2

/--
info: def ObeliskPairing.Chain.Chain.M5_3 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4], [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 4, 0, -1, 0, 0, 0, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_3

/--
info: def ObeliskPairing.Chain.Chain.M5_4 : ObeliskPairing.Chain.Chain.Mat :=
[[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 8, 0, -4, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 8, 0, -4, 0, 0, -1, 0, 0, 0], [0, 0, 0, -4, 0, -6, 0, 0, -9, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, -6, 0, 0, -9, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -8, 1, 0],
  [0, 0, 0, -1, 0, -9, 0, 0, -10, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, -9, 0, 0, -10, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, -10, 0, 0], [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -8, 0],
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_4

/--
info: def ObeliskPairing.Chain.Chain.M5_5 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, 0, -15, 0, -35, 0, 0, -38, 0, 0, 0, 0], [0, 0, 0, 0, -15, 0, -35, 0, 0, -38, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -30, 0, 0, -34, 3, 0], [15, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1, -13, 0],
  [0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13], [35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 0],
  [0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15], [0, 0, 30, -5, 0, 0, 0, 0, -2, 0, 0, 0, -1],
  [38, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5, 0], [0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5],
  [0, 0, 34, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -3, 13, 0, -16, 0, 0, -5, 0, 0, 0, 0],
  [0, 0, 0, 0, 13, 0, -15, 1, 0, -5, 0, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_5

/--
info: def ObeliskPairing.Chain.Chain.M5_6 : ObeliskPairing.Chain.Chain.Mat :=
[[176, 0, 0, 0, 0, 0, 0, 12, 0, 0, 6, 64, 0], [0, 176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60],
  [0, 0, 128, -24, 0, -6, 0, 0, -9, 0, 0, 0, -4], [0, 0, -24, -4, 0, -71, 0, 0, -46, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, -65, 6, 0, -45, 1, 0, 0], [0, 0, -6, -71, 0, -70, 0, 0, -92, 0, 0, 0, -2],
  [0, 0, 0, 0, -65, 0, -70, 0, 0, -88, 1, 1, 0], [12, 0, 0, 0, 6, 0, 0, -60, 0, 3, -61, 27, 0],
  [0, 0, -9, -46, 0, -92, 0, 0, -86, 0, 0, 0, 0], [0, 0, 0, 0, -45, 0, -88, 3, 0, -86, 0, 0, 0],
  [6, 0, 0, 0, 1, 0, 1, -61, 0, 0, -68, 9, 0], [64, 0, 0, 0, 0, 0, 1, 27, 0, 0, 9, -16, 0],
  [0, 60, -4, 0, 0, -2, 0, 0, 0, 0, 0, 0, -16]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_6

/--
info: def ObeliskPairing.Chain.Chain.M5_7 : ObeliskPairing.Chain.Chain.Mat :=
[[0, 0, -105, -385, 0, -427, 0, 0, -479, 0, 0, 0, -10], [0, 0, 0, 0, -350, 0, -399, 21, 0, -455, 8, 5, 0],
  [105, 0, 0, 0, 35, 0, 7, -231, 0, 16, -242, 137, 0], [385, 0, 0, 0, 0, 0, 7, 140, 0, 1, 86, 98, 0],
  [0, 350, -35, 0, 0, -14, 0, 0, -2, 0, 0, 0, 93], [427, 0, 0, 0, 14, 0, 0, 28, 0, 9, 44, 257, 0],
  [0, 399, -7, -7, 0, 0, 0, 0, -6, 0, 0, 0, 210], [0, -21, 231, -140, 0, -28, 0, 0, -82, 0, 0, 0, -42],
  [479, 0, 0, 0, 2, 0, 6, 82, 0, 0, 42, 189, 0], [0, 455, -16, -1, 0, -9, 0, 0, 0, 0, 0, 0, 175],
  [0, -8, 242, -86, 0, -44, 0, 0, -42, 0, 0, 0, -14], [0, -5, -137, -98, 0, -257, 0, 0, -189, 0, 0, 0, 0],
  [10, 0, 0, 0, -93, 0, -210, 42, 0, -175, 14, 0, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_7

/--
info: def ObeliskPairing.Chain.Chain.M5_8 : ObeliskPairing.Chain.Chain.Mat :=
[[2792, 0, 0, 0, 96, 0, 48, 572, 0, 60, 522, 1560, 0], [0, 2408, -192, -48, 0, -72, 0, 0, -45, 0, 0, 0, 1268],
  [0, -192, 736, -888, 0, -380, 0, 0, -619, 0, 0, 0, -254], [0, -48, -888, -966, 0, -1230, 0, 0, -1240, 0, 0, 0, -16],
  [96, 0, 0, 0, -886, 0, -938, 252, 0, -1070, 145, 12, 0], [0, -72, -380, -1230, 0, -910, 0, 0, -1304, 0, 0, 0, -122],
  [48, 0, 0, 0, -938, 0, -798, 56, 0, -1049, 65, 65, 0], [572, 0, 0, 0, 252, 0, 56, -406, 0, 170, -347, 658, 0],
  [0, -45, -619, -1240, 0, -1304, 0, 0, -1420, 0, 0, 0, -40], [60, 0, 0, 0, -1070, 0, -1049, 170, 0, -1260, 80, 20, 0],
  [522, 0, 0, 0, 145, 0, 65, -347, 0, 80, -400, 468, 0], [1560, 0, 0, 0, 12, 0, 65, 658, 0, 20, 468, 574, 0],
  [0, 1268, -254, -16, 0, -122, 0, 0, -40, 0, 0, 0, 536]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_8

/--
info: def ObeliskPairing.Chain.Chain.M5_9 : ObeliskPairing.Chain.Chain.Mat :=
[[0, -945, -5229, -8820, 0, -7308, 0, 0, -9562, 0, 0, 0, -880],
  [945, 0, 0, 0, -6426, 0, -5073, 1314, 0, -6950, 1049, 482, 0],
  [5229, 0, 0, 0, 1827, 0, 741, -537, 0, 1375, -342, 4447, 0],
  [8820, 0, 0, 0, 252, 0, 453, 3600, 0, 314, 3263, 4368, 0], [0, 6426, -1827, -252, 0, -834, 0, 0, -508, 0, 0, 0, 3732],
  [7308, 0, 0, 0, 834, 0, 288, 1512, 0, 679, 1924, 4939, 0], [0, 5073, -741, -453, 0, -288, 0, 0, -478, 0, 0, 0, 3068],
  [0, -1314, 537, -3600, 0, -1512, 0, 0, -2976, 0, 0, 0, -1456],
  [9562, 0, 0, 0, 508, 0, 478, 2976, 0, 405, 2709, 5322, 0], [0, 6950, -1375, -314, 0, -679, 0, 0, -405, 0, 0, 0, 4074],
  [0, -1049, 342, -3263, 0, -1924, 0, 0, -2709, 0, 0, 0, -987],
  [0, -482, -4447, -4368, 0, -4939, 0, 0, -5322, 0, 0, 0, -126],
  [880, 0, 0, 0, -3732, 0, -3068, 1456, 0, -4074, 987, 126, 0]]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.M5_9

/--
info: 'ObeliskPairing.Chain.Chain.P5_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.P5_eq

/--
info: ObeliskPairing.Chain.Chain.P5_eq : ObeliskPairing.Chain.Chain.Pm 5 = ObeliskPairing.Chain.Chain.M5_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.P5_eq

/--
info: 'ObeliskPairing.Chain.Chain.s5_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_0

/--
info: ObeliskPairing.Chain.Chain.s5_0 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 =
    ObeliskPairing.Chain.Chain.M5_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_0

/--
info: 'ObeliskPairing.Chain.Chain.s5_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_1

/--
info: ObeliskPairing.Chain.Chain.s5_1 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_1 =
    ObeliskPairing.Chain.Chain.M5_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_1

/--
info: 'ObeliskPairing.Chain.Chain.s5_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_2

/--
info: ObeliskPairing.Chain.Chain.s5_2 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_2 =
    ObeliskPairing.Chain.Chain.M5_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_2

/--
info: 'ObeliskPairing.Chain.Chain.s5_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_3

/--
info: ObeliskPairing.Chain.Chain.s5_3 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_3 =
    ObeliskPairing.Chain.Chain.M5_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_3

/--
info: 'ObeliskPairing.Chain.Chain.s5_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_4

/--
info: ObeliskPairing.Chain.Chain.s5_4 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_4 =
    ObeliskPairing.Chain.Chain.M5_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_4

/--
info: 'ObeliskPairing.Chain.Chain.s5_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_5

/--
info: ObeliskPairing.Chain.Chain.s5_5 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_5 =
    ObeliskPairing.Chain.Chain.M5_6
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_5

/--
info: 'ObeliskPairing.Chain.Chain.s5_6' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_6

/--
info: ObeliskPairing.Chain.Chain.s5_6 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_6 =
    ObeliskPairing.Chain.Chain.M5_7
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_6

/--
info: 'ObeliskPairing.Chain.Chain.s5_7' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_7

/--
info: ObeliskPairing.Chain.Chain.s5_7 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_7 =
    ObeliskPairing.Chain.Chain.M5_8
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_7

/--
info: 'ObeliskPairing.Chain.Chain.s5_8' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.s5_8

/--
info: ObeliskPairing.Chain.Chain.s5_8 :
  ObeliskPairing.Chain.Chain.comm ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_8 =
    ObeliskPairing.Chain.Chain.M5_9
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.s5_8

/--
info: 'ObeliskPairing.Chain.Chain.a5_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_0

/--
info: ObeliskPairing.Chain.Chain.a5_0 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 0 =
    ObeliskPairing.Chain.Chain.M5_0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_0

/--
info: 'ObeliskPairing.Chain.Chain.a5_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_1

/--
info: ObeliskPairing.Chain.Chain.a5_1 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 1 =
    ObeliskPairing.Chain.Chain.M5_1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_1

/--
info: 'ObeliskPairing.Chain.Chain.a5_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_2

/--
info: ObeliskPairing.Chain.Chain.a5_2 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 2 =
    ObeliskPairing.Chain.Chain.M5_2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_2

/--
info: 'ObeliskPairing.Chain.Chain.a5_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_3

/--
info: ObeliskPairing.Chain.Chain.a5_3 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 3 =
    ObeliskPairing.Chain.Chain.M5_3
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_3

/--
info: 'ObeliskPairing.Chain.Chain.a5_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_4

/--
info: ObeliskPairing.Chain.Chain.a5_4 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 4 =
    ObeliskPairing.Chain.Chain.M5_4
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_4

/--
info: 'ObeliskPairing.Chain.Chain.a5_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_5

/--
info: ObeliskPairing.Chain.Chain.a5_5 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 5 =
    ObeliskPairing.Chain.Chain.M5_5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_5

/--
info: 'ObeliskPairing.Chain.Chain.a5_6' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_6

/--
info: ObeliskPairing.Chain.Chain.a5_6 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 6 =
    ObeliskPairing.Chain.Chain.M5_6
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_6

/--
info: 'ObeliskPairing.Chain.Chain.a5_7' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_7

/--
info: ObeliskPairing.Chain.Chain.a5_7 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 7 =
    ObeliskPairing.Chain.Chain.M5_7
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_7

/--
info: 'ObeliskPairing.Chain.Chain.a5_8' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_8

/--
info: ObeliskPairing.Chain.Chain.a5_8 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 8 =
    ObeliskPairing.Chain.Chain.M5_8
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_8

/--
info: 'ObeliskPairing.Chain.Chain.a5_9' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.a5_9

/--
info: ObeliskPairing.Chain.Chain.a5_9 :
  ObeliskPairing.Chain.Chain.adPow ObeliskPairing.Chain.Chain.H5 ObeliskPairing.Chain.Chain.M5_0 9 =
    ObeliskPairing.Chain.Chain.M5_9
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.a5_9

/--
info: 'ObeliskPairing.Chain.Chain.pxp_5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pxp_5

/--
info: ObeliskPairing.Chain.Chain.pxp_5 :
  (ObeliskPairing.Chain.Chain.states 5).length = 13 ∧
    List.take 2 (ObeliskPairing.Chain.Chain.states 5) = [0, 1] ∧
      (∀ (k : Nat),
          k < 9 →
            ObeliskPairing.Chain.Chain.entry
                (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 5) (ObeliskPairing.Chain.Chain.Pm 5) k)
                0 1 =
              0) ∧
        ObeliskPairing.Chain.Chain.entry
            (ObeliskPairing.Chain.Chain.adPow (ObeliskPairing.Chain.Chain.Hm 5) (ObeliskPairing.Chain.Chain.Pm 5) 9) 0
            1 =
          -(↑(ObeliskPairing.Chain.Chain.dfact 9) : Int)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pxp_5

/--
info: def ObeliskPairing.Chain.Chain.xs : Nat → Nat → Nat → Nat → Nat :=
fun (a b n i : Nat) => a ^ i * b ^ (n - i)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.xs

/--
info: def ObeliskPairing.Chain.Chain.ys : Nat → Nat → Nat → Nat → Nat :=
fun (a b n j : Nat) => a ^ (j + 1) * b ^ (n - 1 - j)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.ys

/--
info: def ObeliskPairing.Chain.Chain.AdmR : Nat → Nat → Nat → Nat → Prop :=
fun (p q x y : Nat) => x ≤ y ∧ q * y ≤ p * x
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.AdmR

/--
info: 'ObeliskPairing.Chain.Chain.pw_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.pw_iff

/--
info: ObeliskPairing.Chain.Chain.pw_iff {a b p q : Nat} (hb : 0 < b) (hab : b < a) (h2 : q * a ^ 2 ≤ p * b ^ 2)
  (h3 : p * b ^ 3 < q * a ^ 3) (e : Nat) : q * a ^ e ≤ p * b ^ e ↔ e ≤ 2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.pw_iff

/--
info: 'ObeliskPairing.Chain.Chain.cancel3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.cancel3

/--
info: ObeliskPairing.Chain.Chain.cancel3 (p q A B C D : Nat) (hA : 0 < A) (hC : 0 < C) :
  q * (A * B * C) ≤ p * (A * (D * C)) ↔ q * B ≤ p * D
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.cancel3

/--
info: 'ObeliskPairing.Chain.Chain.construction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.construction

/--
info: ObeliskPairing.Chain.Chain.construction (a b p q n : Nat) (hb : 0 < b) (hab : b < a) (h2 : q * a ^ 2 ≤ p * b ^ 2)
  (h3 : p * b ^ 3 < q * a ^ 3) (i j : Nat) (hi : i < n) (hj : j < n) :
  ObeliskPairing.Chain.Chain.AdmR p q (ObeliskPairing.Chain.Chain.xs a b n i) (ObeliskPairing.Chain.Chain.ys a b n j) ↔
    i ≤ j + 1 ∧ j ≤ i + 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.construction

/--
info: 'ObeliskPairing.Chain.Chain.inst_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_values

/--
info: ObeliskPairing.Chain.Chain.inst_values :
  List.map (ObeliskPairing.Chain.Chain.xs 4 3 6) (List.range 6) = [729, 972, 1296, 1728, 2304, 3072] ∧
    List.map (ObeliskPairing.Chain.Chain.ys 4 3 6) (List.range 6) = [972, 1296, 1728, 2304, 3072, 4096]
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_values

/--
info: 'ObeliskPairing.Chain.Chain.inst_construction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_construction

/--
info: ObeliskPairing.Chain.Chain.inst_construction (i j : Fin 6) :
  ObeliskPairing.Chain.Chain.AdmR 2 1 (ObeliskPairing.Chain.Chain.xs 4 3 6 (↑i : Nat))
      (ObeliskPairing.Chain.Chain.ys 4 3 6 (↑j : Nat)) ↔
    ObeliskPairing.Chain.Chain.Adm i j
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_construction

/--
info: 'ObeliskPairing.Chain.Chain.inst_construction_ranks' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_construction_ranks

/--
info: ObeliskPairing.Chain.Chain.inst_construction_ranks :
  List.map
      (fun (i : Fin 6) =>
        List.map Fin.val
          (List.filter
            (fun (j : Fin 6) =>
              decide
                (ObeliskPairing.Chain.Chain.AdmR 2 1 (ObeliskPairing.Chain.Chain.xs 4 3 6 (↑i : Nat))
                  (ObeliskPairing.Chain.Chain.ys 4 3 6 (↑j : Nat))))
            (List.finRange 6)))
      (List.finRange 6) =
    [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5]]
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_construction_ranks

/--
info: def ObeliskPairing.Chain.Chain.OneExchange : {L : Nat} → (Fin L → Fin L) → (Fin L → Fin L) → Prop :=
fun {L : Nat} (c c' : Fin L → Fin L) =>
  ∃ (i : Fin L),
    ∃ (j : Fin L),
      (↑i : Nat) < (↑j : Nat) ∧
        ObeliskPairing.Chain.Chain.Legal (ObeliskPairing.Chain.Chain.exch c i j) ∧
          c' = ObeliskPairing.Chain.Chain.exch c i j
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.OneExchange

/--
info: def ObeliskPairing.Chain.Chain.OneBit : (Nat → Bool) → (Nat → Bool) → Prop :=
fun (E E' : Nat → Bool) => ∃ (i : Nat), ∀ (k : Nat), E' k = if k = i then !E k else E k
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.OneBit

/--
info: 'ObeliskPairing.Chain.Chain.one_exchange_iff_one_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.one_exchange_iff_one_bit

/--
info: ObeliskPairing.Chain.Chain.one_exchange_iff_one_bit {L : Nat} {c c' : Fin L → Fin L}
  (hc : ObeliskPairing.Chain.Chain.Legal c) (hc' : ObeliskPairing.Chain.Chain.Legal c') :
  ObeliskPairing.Chain.Chain.OneExchange c c' ↔
    ObeliskPairing.Chain.Chain.OneBit (ObeliskPairing.Chain.Chain.fc c) (ObeliskPairing.Chain.Chain.fc c')
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.one_exchange_iff_one_bit

/--
info: def ObeliskPairing.Chain.Chain.maskT : List Bool → Nat :=
fun (t : List Bool) => List.foldr (fun (b : Bool) (acc : Nat) => (if b = true then 1 else 0) + 2 * acc) 0 t
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.maskT

/--
info: def ObeliskPairing.Chain.Chain.oneBitT : List Bool → List Bool → Bool :=
fun (t t' : List Bool) =>
  (List.range 5).any fun (i : Nat) =>
    (List.range 5).all fun (k : Nat) => t'.getD k false == if k = i then !t.getD k false else t.getD k false
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.oneBitT

/--
info: 'ObeliskPairing.Chain.Chain.tuple_getD' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.tuple_getD

/--
info: ObeliskPairing.Chain.Chain.tuple_getD (E : Nat → Bool) (k : Nat) :
  k < 5 → (ObeliskPairing.Chain.Chain.tupleOf E).getD k false = E k
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.tuple_getD

/--
info: 'ObeliskPairing.Chain.Chain.onebit_iff_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.onebit_iff_T

/--
info: ObeliskPairing.Chain.Chain.onebit_iff_T {E E' : Nat → Bool} (hE : ObeliskPairing.Chain.Chain.ValidE 6 E)
  (hE' : ObeliskPairing.Chain.Chain.ValidE 6 E') :
  ObeliskPairing.Chain.Chain.OneBit E E' ↔
    ObeliskPairing.Chain.Chain.oneBitT (ObeliskPairing.Chain.Chain.tupleOf E) (ObeliskPairing.Chain.Chain.tupleOf E') =
      true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.onebit_iff_T

/--
info: 'ObeliskPairing.Chain.Chain.flip_table' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.flip_table

/--
info: ObeliskPairing.Chain.Chain.flip_table :
  (ObeliskPairing.Chain.Chain.good.all fun (t : List Bool) =>
      ObeliskPairing.Chain.Chain.good.all fun (t' : List Bool) =>
        ObeliskPairing.Chain.Chain.single1
            (ObeliskPairing.Chain.Chain.maskT t ^^^ ObeliskPairing.Chain.Chain.maskT t') ==
          ObeliskPairing.Chain.Chain.oneBitT t t') =
    true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.flip_table

/--
info: 'ObeliskPairing.Chain.Chain.good_masks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.good_masks

/--
info: ObeliskPairing.Chain.Chain.good_masks :
  List.map ObeliskPairing.Chain.Chain.maskT ObeliskPairing.Chain.Chain.good = ObeliskPairing.Chain.Chain.states 5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.good_masks

/--
info: 'ObeliskPairing.Chain.Chain.inst_mask_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_mask_mem

/--
info: ObeliskPairing.Chain.Chain.inst_mask_mem {c : Fin 6 → Fin 6} (h : ObeliskPairing.Chain.Chain.InstLegal c) :
  ObeliskPairing.Chain.Chain.maskT (ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c)) ∈
    ObeliskPairing.Chain.Chain.states 5
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_mask_mem

/--
info: 'ObeliskPairing.Chain.Chain.inst_adjacency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.inst_adjacency

/--
info: ObeliskPairing.Chain.Chain.inst_adjacency {c c' : Fin 6 → Fin 6} (h : ObeliskPairing.Chain.Chain.InstLegal c)
  (h' : ObeliskPairing.Chain.Chain.InstLegal c') :
  ObeliskPairing.Chain.Chain.OneExchange c c' ↔
    ObeliskPairing.Chain.Chain.single1
        (ObeliskPairing.Chain.Chain.maskT (ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c)) ^^^
          ObeliskPairing.Chain.Chain.maskT (ObeliskPairing.Chain.Chain.tupleOf (ObeliskPairing.Chain.Chain.fc c'))) =
      true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.inst_adjacency

/-! ## Obelisk.Readings.Pairing.Chain — `Obelisk/Readings/Pairing/Chain.lean` -/

/--
info: @[reducible] def ObeliskPairing.Chain.Chain.EndResponse.Cfg : Type :=
List Bool
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.Cfg

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.cfgs : Nat → List ObeliskPairing.Chain.Chain.EndResponse.Cfg :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.EndResponse.cfgs._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.cfgs

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.ok : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Bool :=
fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => List.brecOn x ObeliskPairing.Chain.Chain.EndResponse.ok._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.ok

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.fib : Nat → Nat :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.EndResponse.fib._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.fib

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.cfgs_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.cfgs_length

/--
info: ObeliskPairing.Chain.Chain.EndResponse.cfgs_length (L : Nat) :
  (ObeliskPairing.Chain.Chain.EndResponse.cfgs L).length = ObeliskPairing.Chain.Chain.EndResponse.fib (L + 2)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.cfgs_length

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.ok_tail' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.ok_tail

/--
info: ObeliskPairing.Chain.Chain.EndResponse.ok_tail (x : Bool) (t : ObeliskPairing.Chain.Chain.EndResponse.Cfg) :
  ObeliskPairing.Chain.Chain.EndResponse.ok (x :: t) = true → ObeliskPairing.Chain.Chain.EndResponse.ok t = true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.ok_tail

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.ok_false_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.ok_false_cons

/--
info: ObeliskPairing.Chain.Chain.EndResponse.ok_false_cons (t : ObeliskPairing.Chain.Chain.EndResponse.Cfg) :
  ObeliskPairing.Chain.Chain.EndResponse.ok t = true → ObeliskPairing.Chain.Chain.EndResponse.ok (false :: t) = true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.ok_false_cons

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.mem_cfgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.mem_cfgs

/--
info: ObeliskPairing.Chain.Chain.EndResponse.mem_cfgs (L : Nat) (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) :
  c ∈ ObeliskPairing.Chain.Chain.EndResponse.cfgs L ↔
    List.length c = L ∧ ObeliskPairing.Chain.Chain.EndResponse.ok c = true
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.mem_cfgs

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.dec : Nat → ObeliskPairing.Chain.Chain.EndResponse.Cfg → List Nat :=
fun (x : Nat) (x_1 : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
  List.brecOn (motive := fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => Nat → List Nat) x_1
    ObeliskPairing.Chain.Chain.EndResponse.dec._f x
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.dec

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.pop : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Nat :=
fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => List.brecOn x ObeliskPairing.Chain.Chain.EndResponse.pop._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.pop

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.diff : ObeliskPairing.Chain.Chain.EndResponse.Cfg →
  ObeliskPairing.Chain.Chain.EndResponse.Cfg → Nat :=
fun (x x_1 : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
  List.brecOn (motive := fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
    ObeliskPairing.Chain.Chain.EndResponse.Cfg → Nat) x ObeliskPairing.Chain.Chain.EndResponse.diff._f x_1
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.diff

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.adj : ObeliskPairing.Chain.Chain.EndResponse.Cfg →
  ObeliskPairing.Chain.Chain.EndResponse.Cfg → Bool :=
fun (c d : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => ObeliskPairing.Chain.Chain.EndResponse.diff c d == 1
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.adj

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.diff_parity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.diff_parity

/--
info: ObeliskPairing.Chain.Chain.EndResponse.diff_parity (c d : ObeliskPairing.Chain.Chain.EndResponse.Cfg) :
  2 ≤ ObeliskPairing.Chain.Chain.EndResponse.diff c d ∨
    (ObeliskPairing.Chain.Chain.EndResponse.pop c + ObeliskPairing.Chain.Chain.EndResponse.pop d +
          ObeliskPairing.Chain.Chain.EndResponse.diff c d) %
        2 =
      0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.diff_parity

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.adj_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.adj_parity

/--
info: ObeliskPairing.Chain.Chain.EndResponse.adj_parity {c d : ObeliskPairing.Chain.Chain.EndResponse.Cfg}
  (h : ObeliskPairing.Chain.Chain.EndResponse.adj c d = true) :
  ObeliskPairing.Chain.Chain.EndResponse.pop d % 2 = (ObeliskPairing.Chain.Chain.EndResponse.pop c + 1) % 2
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.adj_parity

/--
info: @[reducible] def ObeliskPairing.Chain.Chain.EndResponse.St : Type :=
List (ObeliskPairing.Chain.Chain.EndResponse.Cfg × Int)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.St

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.init : Nat →
  ObeliskPairing.Chain.Chain.EndResponse.Cfg → ObeliskPairing.Chain.Chain.EndResponse.St :=
fun (L : Nat) (a : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
  List.map (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => (c, if c = a then 1 else 0))
    (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.init

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.step : Nat →
  ObeliskPairing.Chain.Chain.EndResponse.St → ObeliskPairing.Chain.Chain.EndResponse.St :=
fun (L : Nat) (s : ObeliskPairing.Chain.Chain.EndResponse.St) =>
  List.map
    (fun (d : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
      (d,
        (List.map
            (fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg × Int) =>
              if ObeliskPairing.Chain.Chain.EndResponse.adj x.fst d = true then x.snd else 0)
            s).sum))
    (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.step

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.walks : Nat →
  ObeliskPairing.Chain.Chain.EndResponse.Cfg → Nat → ObeliskPairing.Chain.Chain.EndResponse.St :=
fun (L : Nat) (a : ObeliskPairing.Chain.Chain.EndResponse.Cfg) (x : Nat) =>
  Nat.brecOn x (ObeliskPairing.Chain.Chain.EndResponse.walks._f L a)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.walks

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.recv : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Bool :=
fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => List.getLast? c != some true
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.recv

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.pair : ObeliskPairing.Chain.Chain.EndResponse.St →
  ObeliskPairing.Chain.Chain.EndResponse.St → Int :=
fun (A B : ObeliskPairing.Chain.Chain.EndResponse.St) =>
  (List.zipWith
      (fun (x y : ObeliskPairing.Chain.Chain.EndResponse.Cfg × Int) =>
        if ObeliskPairing.Chain.Chain.EndResponse.recv x.fst = true then x.snd * y.snd else 0)
      A B).sum
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.pair

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.pascal : Nat → List Int :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.EndResponse.pascal._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.pascal

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.a : Nat → ObeliskPairing.Chain.Chain.EndResponse.Cfg :=
fun (L : Nat) => List.replicate L false
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.a

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.b : Nat → ObeliskPairing.Chain.Chain.EndResponse.Cfg :=
fun (L : Nat) => true :: List.replicate (L - 1) false
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.b

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.entry : Nat → Nat → Int :=
fun (L k : Nat) =>
  (List.map
      (fun (r : Nat) =>
        (if (k - r) % 2 = 0 then 1 else -1) * (ObeliskPairing.Chain.Chain.EndResponse.pascal k).getD r 0 *
          ObeliskPairing.Chain.Chain.EndResponse.pair
            (ObeliskPairing.Chain.Chain.EndResponse.walks L (ObeliskPairing.Chain.Chain.EndResponse.a L) r)
            (ObeliskPairing.Chain.Chain.EndResponse.walks L (ObeliskPairing.Chain.Chain.EndResponse.b L) (k - r)))
      (List.range (k + 1))).sum
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.entry

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.sum_eq_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.sum_eq_zero

/--
info: ObeliskPairing.Chain.Chain.EndResponse.sum_eq_zero (l : List Int) : (∀ (x : Int), x ∈ l → x = 0) → l.sum = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.sum_eq_zero

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.exists_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.exists_ne_zero

/--
info: ObeliskPairing.Chain.Chain.EndResponse.exists_ne_zero {l : List Int} (h : l.sum ≠ 0) : ∃ (x : Int), x ∈ l ∧ x ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.exists_ne_zero

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.Par : Nat → ObeliskPairing.Chain.Chain.EndResponse.St → Prop :=
fun (p : Nat) (s : ObeliskPairing.Chain.Chain.EndResponse.St) =>
  ∀ (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg × Int),
    x ∈ s → x.snd ≠ 0 → ObeliskPairing.Chain.Chain.EndResponse.pop x.fst % 2 = p % 2
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.Par

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.par_init' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.par_init

/--
info: ObeliskPairing.Chain.Chain.EndResponse.par_init (L : Nat) (a : ObeliskPairing.Chain.Chain.EndResponse.Cfg) :
  ObeliskPairing.Chain.Chain.EndResponse.Par (ObeliskPairing.Chain.Chain.EndResponse.pop a)
    (ObeliskPairing.Chain.Chain.EndResponse.init L a)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.par_init

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.par_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.par_step

/--
info: ObeliskPairing.Chain.Chain.EndResponse.par_step {L p : Nat} {s : ObeliskPairing.Chain.Chain.EndResponse.St}
  (h : ObeliskPairing.Chain.Chain.EndResponse.Par p s) :
  ObeliskPairing.Chain.Chain.EndResponse.Par (p + 1) (ObeliskPairing.Chain.Chain.EndResponse.step L s)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.par_step

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.par_walks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.par_walks

/--
info: ObeliskPairing.Chain.Chain.EndResponse.par_walks (L : Nat) (a : ObeliskPairing.Chain.Chain.EndResponse.Cfg) (r : Nat) :
  ObeliskPairing.Chain.Chain.EndResponse.Par (ObeliskPairing.Chain.Chain.EndResponse.pop a + r)
    (ObeliskPairing.Chain.Chain.EndResponse.walks L a r)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.par_walks

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.walks_form' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.walks_form

/--
info: ObeliskPairing.Chain.Chain.EndResponse.walks_form (L : Nat) (a : ObeliskPairing.Chain.Chain.EndResponse.Cfg) (r : Nat) :
  ∃ (w : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Int),
    ObeliskPairing.Chain.Chain.EndResponse.walks L a r =
      List.map (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => (c, w c))
        (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.walks_form

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.zipWith_map_same' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.zipWith_map_same

/--
info: ObeliskPairing.Chain.Chain.EndResponse.zipWith_map_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ)
  (l : List α) : List.zipWith f (List.map g l) (List.map h l) = List.map (fun (c : α) => f (g c) (h c)) l
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.zipWith_map_same

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.pair_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.pair_zero

/--
info: ObeliskPairing.Chain.Chain.EndResponse.pair_zero {L p q : Nat} {A B : ObeliskPairing.Chain.Chain.EndResponse.St}
  (hA : ObeliskPairing.Chain.Chain.EndResponse.Par p A) (hB : ObeliskPairing.Chain.Chain.EndResponse.Par q B)
  (hpq : (p + q) % 2 = 1)
  (fA :
    ∃ (w : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Int),
      A =
        List.map (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => (c, w c))
          (ObeliskPairing.Chain.Chain.EndResponse.cfgs L))
  (fB :
    ∃ (w : ObeliskPairing.Chain.Chain.EndResponse.Cfg → Int),
      B =
        List.map (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) => (c, w c))
          (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)) :
  ObeliskPairing.Chain.Chain.EndResponse.pair A B = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.pair_zero

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.pop_replicate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.pop_replicate

/--
info: ObeliskPairing.Chain.Chain.EndResponse.pop_replicate (n : Nat) :
  ObeliskPairing.Chain.Chain.EndResponse.pop (List.replicate n false) = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.pop_replicate

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.pop_a' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.pop_a

/--
info: ObeliskPairing.Chain.Chain.EndResponse.pop_a (L : Nat) :
  ObeliskPairing.Chain.Chain.EndResponse.pop (ObeliskPairing.Chain.Chain.EndResponse.a L) = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.pop_a

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.pop_b' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.pop_b

/--
info: ObeliskPairing.Chain.Chain.EndResponse.pop_b (L : Nat) :
  ObeliskPairing.Chain.Chain.EndResponse.pop (ObeliskPairing.Chain.Chain.EndResponse.b L) = 1
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.pop_b

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.even_orders_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.even_orders_vanish

/--
info: ObeliskPairing.Chain.Chain.EndResponse.even_orders_vanish (L k : Nat) (hk : k % 2 = 0) :
  ObeliskPairing.Chain.Chain.EndResponse.entry L k = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.even_orders_vanish

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.dfact : Nat → Int :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.EndResponse.dfact._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.dfact

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.below_first_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.below_first_order

/--
info: ObeliskPairing.Chain.Chain.EndResponse.below_first_order (L : Nat) :
  L ∈ [1, 2, 3, 4, 5, 6, 7] →
    ∀ (k : Nat), k ∈ List.range (2 * L - 1) → ObeliskPairing.Chain.Chain.EndResponse.entry L k = 0
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.below_first_order

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.first_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.first_order

/--
info: ObeliskPairing.Chain.Chain.EndResponse.first_order (L : Nat) :
  L ∈ [1, 2, 3, 4, 5, 6, 7] →
    ObeliskPairing.Chain.Chain.EndResponse.entry L (2 * L - 1) =
      -ObeliskPairing.Chain.Chain.EndResponse.dfact (2 * L - 1)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.first_order

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.secondVals : List Int :=
[-4, -30, -350, -4914, -78804, -1414842, -28102230]
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.secondVals

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.second_order_values' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.second_order_values

/--
info: ObeliskPairing.Chain.Chain.EndResponse.second_order_values :
  List.map (fun (i : Nat) => ObeliskPairing.Chain.Chain.EndResponse.entry (i + 1) (2 * i + 3)) (List.range 7) =
    ObeliskPairing.Chain.Chain.EndResponse.secondVals
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.second_order_values

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.oddHarm : Nat → Int × Int :=
fun (x : Nat) => Nat.brecOn x ObeliskPairing.Chain.Chain.EndResponse.oddHarm._f
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.oddHarm

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.second_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.second_order

/--
info: ObeliskPairing.Chain.Chain.EndResponse.second_order (L : Nat) :
  L ∈ [1, 2, 3, 4, 5, 6, 7] →
    12 * (ObeliskPairing.Chain.Chain.EndResponse.oddHarm (L - 1)).snd *
        ObeliskPairing.Chain.Chain.EndResponse.secondVals.getD (L - 1) 0 =
      -ObeliskPairing.Chain.Chain.EndResponse.dfact (2 * L + 1) *
        ((3 * (↑L : Int) * (↑L : Int) + 2 * (↑L : Int) + 11) *
            (ObeliskPairing.Chain.Chain.EndResponse.oddHarm (L - 1)).snd -
          3 * (ObeliskPairing.Chain.Chain.EndResponse.oddHarm (L - 1)).fst)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.second_order

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.third_order_values' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.third_order_values

/--
info: ObeliskPairing.Chain.Chain.EndResponse.third_order_values :
  List.map (fun (i : Nat) => ObeliskPairing.Chain.Chain.EndResponse.entry (i + 1) (2 * i + 5)) (List.range 6) =
    [-16, -252, -6615, -169290, -4516941, -125968440]
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.third_order_values

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.fourth_order_values' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.fourth_order_values

/--
info: ObeliskPairing.Chain.Chain.EndResponse.fourth_order_values :
  List.map (fun (i : Nat) => ObeliskPairing.Chain.Chain.EndResponse.entry (i + 1) (2 * i + 7)) (List.range 6) =
    [-64, -2040, -120450, -5274984, -224695276, -9404409724]
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.fourth_order_values

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.diffN : List Nat → List Nat → Nat :=
fun (x x_1 : List Nat) =>
  List.brecOn (motive := fun (x : List Nat) => List Nat → Nat) x ObeliskPairing.Chain.Chain.EndResponse.diffN._f x_1
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.diffN

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.exchange_is_flip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.exchange_is_flip

/--
info: ObeliskPairing.Chain.Chain.EndResponse.exchange_is_flip (L : Nat) :
  L ∈ List.range 8 →
    ∀ (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg),
      c ∈ ObeliskPairing.Chain.Chain.EndResponse.cfgs L →
        ∀ (d : ObeliskPairing.Chain.Chain.EndResponse.Cfg),
          d ∈ ObeliskPairing.Chain.Chain.EndResponse.cfgs L →
            ObeliskPairing.Chain.Chain.EndResponse.adj c d =
              (ObeliskPairing.Chain.Chain.EndResponse.diffN (ObeliskPairing.Chain.Chain.EndResponse.dec 0 c)
                  (ObeliskPairing.Chain.Chain.EndResponse.dec 0 d) ==
                2)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.exchange_is_flip

/--
info: @[reducible] def ObeliskPairing.Chain.Chain.EndResponse.Mat : Type :=
List (List Int)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.Mat

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.Hm : Nat → ObeliskPairing.Chain.Chain.EndResponse.Mat :=
fun (L : Nat) =>
  List.map
    (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
      List.map
        (fun (d : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
          if ObeliskPairing.Chain.Chain.EndResponse.adj c d = true then 1 else 0)
        (ObeliskPairing.Chain.Chain.EndResponse.cfgs L))
    (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.Hm

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.Pm : Nat → ObeliskPairing.Chain.Chain.EndResponse.Mat :=
fun (L : Nat) =>
  List.map
    (fun (c : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
      List.map
        (fun (d : ObeliskPairing.Chain.Chain.EndResponse.Cfg) =>
          if c = d ∧ ObeliskPairing.Chain.Chain.EndResponse.recv c = true then 1 else 0)
        (ObeliskPairing.Chain.Chain.EndResponse.cfgs L))
    (ObeliskPairing.Chain.Chain.EndResponse.cfgs L)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.Pm

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.mmul : ObeliskPairing.Chain.Chain.EndResponse.Mat →
  ObeliskPairing.Chain.Chain.EndResponse.Mat → ObeliskPairing.Chain.Chain.EndResponse.Mat :=
fun (A B : ObeliskPairing.Chain.Chain.EndResponse.Mat) =>
  List.map
    (fun (row : List Int) =>
      List.foldl
        (fun (acc : List Int) (x : Int × List Int) =>
          List.zipWith (fun (x1 x2 : Int) => x1 + x2) acc (List.map (fun (x_1 : Int) => x.fst * x_1) x.snd))
        (List.replicate (List.length A) 0) (row.zip B))
    A
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.mmul

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.comm : ObeliskPairing.Chain.Chain.EndResponse.Mat →
  ObeliskPairing.Chain.Chain.EndResponse.Mat → ObeliskPairing.Chain.Chain.EndResponse.Mat :=
fun (H X : ObeliskPairing.Chain.Chain.EndResponse.Mat) =>
  List.zipWith (List.zipWith fun (x1 x2 : Int) => x1 - x2) (ObeliskPairing.Chain.Chain.EndResponse.mmul H X)
    (ObeliskPairing.Chain.Chain.EndResponse.mmul X H)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.comm

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.adk : Nat → Nat → ObeliskPairing.Chain.Chain.EndResponse.Mat :=
fun (L x : Nat) => Nat.brecOn x (ObeliskPairing.Chain.Chain.EndResponse.adk._f L)
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.adk

/--
info: def ObeliskPairing.Chain.Chain.EndResponse.entryC : Nat → Nat → Int :=
fun (L k : Nat) =>
  (List.map
      (fun (x : ObeliskPairing.Chain.Chain.EndResponse.Cfg × Int) =>
        if x.fst = ObeliskPairing.Chain.Chain.EndResponse.b L then x.snd else 0)
      ((ObeliskPairing.Chain.Chain.EndResponse.cfgs L).zip
        (List.headD (ObeliskPairing.Chain.Chain.EndResponse.adk L k) []))).sum
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.EndResponse.entryC

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.a_is_first' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.a_is_first

/--
info: ObeliskPairing.Chain.Chain.EndResponse.a_is_first (L : Nat) :
  L ∈ List.range 9 →
    (ObeliskPairing.Chain.Chain.EndResponse.cfgs L).head? = some (ObeliskPairing.Chain.Chain.EndResponse.a L)
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.a_is_first

/--
info: 'ObeliskPairing.Chain.Chain.EndResponse.entry_is_commutator' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Chain.Chain.EndResponse.entry_is_commutator

/--
info: ObeliskPairing.Chain.Chain.EndResponse.entry_is_commutator (L : Nat) :
  L ∈ [1, 2, 3, 4] →
    ∀ (k : Nat),
      k ∈ List.range (2 * L + 6) →
        ObeliskPairing.Chain.Chain.EndResponse.entryC L k = ObeliskPairing.Chain.Chain.EndResponse.entry L k
-/
#guard_msgs in
#check ObeliskPairing.Chain.Chain.EndResponse.entry_is_commutator

/-! ## Obelisk.Readings.Pairing.Chain — `Obelisk/Readings/Pairing/Chain.lean` -/

/--
info: structure ObeliskPairing.Chain.Chain.Legal {L : Nat} (c : Fin L → Fin L) : Prop
number of parameters: 2
fields:
  ObeliskPairing.Chain.Chain.Legal.inj : ∀ (a b : Fin L), c a = c b → a = b
  ObeliskPairing.Chain.Chain.Legal.surj : ∀ (y : Fin L), ∃ (x : Fin L), c x = y
  ObeliskPairing.Chain.Chain.Legal.adm : ∀ (i : Fin L), ObeliskPairing.Chain.Chain.Adm i (c i)
constructor:
  ObeliskPairing.Chain.Chain.Legal.mk {L : Nat} {c : Fin L → Fin L} (inj : ∀ (a b : Fin L), c a = c b → a = b)
    (surj : ∀ (y : Fin L), ∃ (x : Fin L), c x = y) (adm : ∀ (i : Fin L), ObeliskPairing.Chain.Chain.Adm i (c i)) :
    ObeliskPairing.Chain.Chain.Legal c
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.Legal

/--
info: structure ObeliskPairing.Chain.Chain.NLegal (L : Nat) (g : Nat → Nat) : Prop
number of parameters: 2
fields:
  ObeliskPairing.Chain.Chain.NLegal.lt : ∀ (i : Nat), i < L → g i < L
  ObeliskPairing.Chain.Chain.NLegal.inj : ∀ (i j : Nat), i < L → j < L → g i = g j → i = j
  ObeliskPairing.Chain.Chain.NLegal.surj : ∀ (y : Nat), y < L → ∃ (k : Nat), k < L ∧ g k = y
  ObeliskPairing.Chain.Chain.NLegal.adm : ∀ (i : Nat), i < L → i ≤ g i + 1 ∧ g i ≤ i + 1
constructor:
  ObeliskPairing.Chain.Chain.NLegal.mk {L : Nat} {g : Nat → Nat} (lt : ∀ (i : Nat), i < L → g i < L)
    (inj : ∀ (i j : Nat), i < L → j < L → g i = g j → i = j) (surj : ∀ (y : Nat), y < L → ∃ (k : Nat), k < L ∧ g k = y)
    (adm : ∀ (i : Nat), i < L → i ≤ g i + 1 ∧ g i ≤ i + 1) : ObeliskPairing.Chain.Chain.NLegal L g
-/
#guard_msgs in
#print ObeliskPairing.Chain.Chain.NLegal
