import ObeliskV6.Tables

/-! # Guardrails for the layer `Tables`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Tables: the totals part and the hidden part (Lemma 1) — `ObeliskV6/Tables.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Tables.S.eq_1 : ∀ (x : Nat → Int), ObeliskV6.Tables.S 0 x = 0
@[backward_defeq] theorem ObeliskV6.Tables.S.eq_2 : ∀ (x : Nat → Int) (k : Nat),
  ObeliskV6.Tables.S k.succ x = ObeliskV6.Tables.S k x + x k
-/
#guard_msgs in
#print equations ObeliskV6.Tables.S

/--
info: def ObeliskV6.Tables.rowSum : Nat → (Nat → Nat → Int) → Nat → Int :=
fun (n : Nat) (t : Nat → Nat → Int) (a : Nat) => ObeliskV6.Tables.S n fun (b : Nat) => t a b
-/
#guard_msgs in
#print ObeliskV6.Tables.rowSum

/--
info: def ObeliskV6.Tables.colSum : Nat → (Nat → Nat → Int) → Nat → Int :=
fun (n : Nat) (t : Nat → Nat → Int) (b : Nat) => ObeliskV6.Tables.S n fun (a : Nat) => t a b
-/
#guard_msgs in
#print ObeliskV6.Tables.colSum

/--
info: def ObeliskV6.Tables.Hidden : Nat → (Nat → Nat → Int) → Prop :=
fun (n : Nat) (t : Nat → Nat → Int) =>
  (∀ (a : Nat), a < n → ObeliskV6.Tables.rowSum n t a = 0) ∧ ∀ (b : Nat), b < n → ObeliskV6.Tables.colSum n t b = 0
-/
#guard_msgs in
#print ObeliskV6.Tables.Hidden

/--
info: def ObeliskV6.Tables.ind : (p : Prop) → [Decidable p] → Int :=
fun (p : Prop) [Decidable p] => if p then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Tables.ind

/--
info: def ObeliskV6.Tables.sq : Nat → Nat → Nat → Nat → Nat → Int :=
fun (m i j a b : Nat) =>
  ObeliskV6.Tables.ind (a = i) * ObeliskV6.Tables.ind (b = j) -
        ObeliskV6.Tables.ind (a = i) * ObeliskV6.Tables.ind (b = m) -
      ObeliskV6.Tables.ind (a = m) * ObeliskV6.Tables.ind (b = j) +
    ObeliskV6.Tables.ind (a = m) * ObeliskV6.Tables.ind (b = m)
-/
#guard_msgs in
#print ObeliskV6.Tables.sq

/--
info: def ObeliskV6.Tables.comb : Nat → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (m : Nat) (c : Nat → Nat → Int) (a b : Nat) =>
  ObeliskV6.Tables.S m fun (i : Nat) => ObeliskV6.Tables.S m fun (j : Nat) => c i j * ObeliskV6.Tables.sq m i j a b
-/
#guard_msgs in
#print ObeliskV6.Tables.comb

/--
info: def ObeliskV6.Tables.totals : (Nat → Int) → (Nat → Int) → Nat → Nat → Int :=
fun (r s : Nat → Int) (a b : Nat) => r a + s b
-/
#guard_msgs in
#print ObeliskV6.Tables.totals

/--
info: def ObeliskV6.Tables.Q : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (t : Nat → Nat → Int) =>
  ObeliskV6.Tables.S n fun (i : Nat) =>
    ObeliskV6.Tables.S n fun (k : Nat) =>
      if i < k then
        ObeliskV6.Tables.S n fun (j : Nat) =>
          ObeliskV6.Tables.S n fun (l : Nat) => if j < l then t i j * t k l + t i l * t k j else 0
      else 0
-/
#guard_msgs in
#print ObeliskV6.Tables.Q

/--
info: def ObeliskV6.Tables.sumSq : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (t : Nat → Nat → Int) =>
  ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.S n fun (b : Nat) => t a b * t a b
-/
#guard_msgs in
#print ObeliskV6.Tables.sumSq

/--
info: def ObeliskV6.Tables.total : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (t : Nat → Nat → Int) => ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.rowSum n t a
-/
#guard_msgs in
#print ObeliskV6.Tables.total

/--
info: def ObeliskV6.Tables.QFormula : Nat → (Nat → Nat → Int) → Prop :=
fun (n : Nat) (t : Nat → Nat → Int) =>
  2 * ObeliskV6.Tables.Q n t =
    ((ObeliskV6.Tables.total n t * ObeliskV6.Tables.total n t -
          ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.rowSum n t a * ObeliskV6.Tables.rowSum n t a) -
        ObeliskV6.Tables.S n fun (b : Nat) => ObeliskV6.Tables.colSum n t b * ObeliskV6.Tables.colSum n t b) +
      ObeliskV6.Tables.sumSq n t
-/
#guard_msgs in
#print ObeliskV6.Tables.QFormula

/--
info: def ObeliskV6.Tables.B : Nat → (Nat → Nat → Int) → (Nat → Nat → Int) → Int :=
fun (n : Nat) (t u : Nat → Nat → Int) =>
  (ObeliskV6.Tables.Q n fun (a b : Nat) => t a b + u a b) - ObeliskV6.Tables.Q n t - ObeliskV6.Tables.Q n u
-/
#guard_msgs in
#print ObeliskV6.Tables.B

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Tables.permAux.eq_1 : ∀ (t : Nat → Nat → Int) (x : Nat) (x_1 : List Nat),
  ObeliskV6.Tables.permAux t 0 x x_1 = 1
@[backward_defeq] theorem ObeliskV6.Tables.permAux.eq_2 : ∀ (t : Nat → Nat → Int) (x : Nat) (x_1 : List Nat) (k : Nat),
  ObeliskV6.Tables.permAux t k.succ x x_1 =
    List.foldr (fun (c : Nat) (acc : Int) => t x c * ObeliskV6.Tables.permAux t k (x + 1) (x_1.erase c) + acc) 0 x_1
-/
#guard_msgs in
#print equations ObeliskV6.Tables.permAux

/--
info: def ObeliskV6.Tables.perm : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (t : Nat → Nat → Int) => ObeliskV6.Tables.permAux t n 0 (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Tables.perm

/--
info: def ObeliskV6.Tables.onesPlusSquare : Int → Nat → Nat → Int :=
fun (s : Int) (a b : Nat) =>
  (1 + if a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 1 then s else 0) - if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then s else 0
-/
#guard_msgs in
#print ObeliskV6.Tables.onesPlusSquare

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Tables.fact.eq_1 : ObeliskV6.Tables.fact 0 = 1
@[backward_defeq] theorem ObeliskV6.Tables.fact.eq_2 : ∀ (k : Nat),
  ObeliskV6.Tables.fact k.succ = (k + 1) * ObeliskV6.Tables.fact k
-/
#guard_msgs in
#print equations ObeliskV6.Tables.fact

/--
info: def ObeliskV6.Tables.lsum : List Nat → (Nat → Int) → Int :=
fun (l : List Nat) (g : Nat → Int) => List.foldr (fun (c : Nat) (acc : Int) => g c + acc) 0 l
-/
#guard_msgs in
#print ObeliskV6.Tables.lsum

/--
info: 'ObeliskV6.Tables.S_eq_Sums' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_eq_Sums

/--
info: ObeliskV6.Tables.S_eq_Sums (k : Nat) (f : Nat → Int) : ObeliskV6.Tables.S k f = ObeliskV6.Sums.S k f
-/
#guard_msgs in
#check ObeliskV6.Tables.S_eq_Sums

/--
info: 'ObeliskV6.Tables.comb_eval_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.comb_eval_inner

/--
info: ObeliskV6.Tables.comb_eval_inner (m : Nat) (c : Nat → Nat → Int) (a b : Nat) (ha : a < m) (hb : b < m) :
  ObeliskV6.Tables.comb m c a b = c a b
-/
#guard_msgs in
#check ObeliskV6.Tables.comb_eval_inner

/--
info: 'ObeliskV6.Tables.sq_hidden' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.sq_hidden

/--
info: ObeliskV6.Tables.sq_hidden (m i j : Nat) (hi : i < m) (hj : j < m) :
  ObeliskV6.Tables.Hidden (m + 1) (ObeliskV6.Tables.sq m i j)
-/
#guard_msgs in
#check ObeliskV6.Tables.sq_hidden

/--
info: 'ObeliskV6.Tables.hidden_spanned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.hidden_spanned

/--
info: ObeliskV6.Tables.hidden_spanned (m : Nat) (t : Nat → Nat → Int) (ht : ObeliskV6.Tables.Hidden (m + 1) t) (a b : Nat)
  (ha : a ≤ m) (hb : b ≤ m) : ObeliskV6.Tables.comb m t a b = t a b
-/
#guard_msgs in
#check ObeliskV6.Tables.hidden_spanned

/--
info: 'ObeliskV6.Tables.split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.split

/--
info: ObeliskV6.Tables.split (n : Nat) (t : Nat → Nat → Int)
  (h0 : (ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.rowSum n t a) = 0) :
  ObeliskV6.Tables.Hidden n fun (a b : Nat) =>
    (↑n : Int) * t a b - ObeliskV6.Tables.totals (ObeliskV6.Tables.rowSum n t) (ObeliskV6.Tables.colSum n t) a b
-/
#guard_msgs in
#check ObeliskV6.Tables.split

/--
info: 'ObeliskV6.Tables.totals_meet_hidden' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.totals_meet_hidden

/--
info: ObeliskV6.Tables.totals_meet_hidden (n : Nat) (hn : 0 < n) (r s : Nat → Int)
  (h : ObeliskV6.Tables.Hidden n (ObeliskV6.Tables.totals r s)) (a b : Nat) (ha : a < n) (hb : b < n) :
  ObeliskV6.Tables.totals r s a b = 0
-/
#guard_msgs in
#check ObeliskV6.Tables.totals_meet_hidden

/--
info: 'ObeliskV6.Tables.Q_formula' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.Q_formula

/--
info: ObeliskV6.Tables.Q_formula (n : Nat) (t : Nat → Nat → Int) : ObeliskV6.Tables.QFormula n t
-/
#guard_msgs in
#check ObeliskV6.Tables.Q_formula

/--
info: 'ObeliskV6.Tables.Q_hidden' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.Q_hidden

/--
info: ObeliskV6.Tables.Q_hidden (n : Nat) (t : Nat → Nat → Int) (hf : ObeliskV6.Tables.QFormula n t)
  (ht : ObeliskV6.Tables.Hidden n t) : 2 * ObeliskV6.Tables.Q n t = ObeliskV6.Tables.sumSq n t
-/
#guard_msgs in
#check ObeliskV6.Tables.Q_hidden

/--
info: 'ObeliskV6.Tables.cross_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.cross_zero

/--
info: ObeliskV6.Tables.cross_zero (n : Nat) (h : Nat → Nat → Int) (hh : ObeliskV6.Tables.Hidden n h) (r s : Nat → Int) :
  ObeliskV6.Tables.B n h (ObeliskV6.Tables.totals r s) = 0
-/
#guard_msgs in
#check ObeliskV6.Tables.cross_zero

/--
info: 'ObeliskV6.Tables.Q_hidden_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.Q_hidden_all

/--
info: ObeliskV6.Tables.Q_hidden_all (n : Nat) (t : Nat → Nat → Int) (ht : ObeliskV6.Tables.Hidden n t) :
  2 * ObeliskV6.Tables.Q n t = ObeliskV6.Tables.sumSq n t ∧ 0 ≤ ObeliskV6.Tables.Q n t
-/
#guard_msgs in
#check ObeliskV6.Tables.Q_hidden_all

/--
info: 'ObeliskV6.Tables.Q_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.Q_totals

/--
info: ObeliskV6.Tables.Q_totals (n : Nat) (r s : Nat → Int) (h0 : ObeliskV6.Tables.S n r + ObeliskV6.Tables.S n s = 0) :
  2 * ObeliskV6.Tables.Q n (ObeliskV6.Tables.totals r s) =
    -((↑n : Int) - 1) *
      ((((↑n : Int) * ObeliskV6.Tables.S n fun (i : Nat) => r i * r i) +
          (↑n : Int) * ObeliskV6.Tables.S n fun (i : Nat) => s i * s i) -
        2 * (ObeliskV6.Tables.S n r * ObeliskV6.Tables.S n r))
-/
#guard_msgs in
#check ObeliskV6.Tables.Q_totals

/--
info: 'ObeliskV6.Tables.cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.cauchy

/--
info: ObeliskV6.Tables.cauchy (k : Nat) (f : Nat → Int) :
  ObeliskV6.Tables.S k f * ObeliskV6.Tables.S k f ≤ (↑k : Int) * ObeliskV6.Tables.S k fun (i : Nat) => f i * f i
-/
#guard_msgs in
#check ObeliskV6.Tables.cauchy

/--
info: 'ObeliskV6.Tables.Q_totals_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.Q_totals_nonpos

/--
info: ObeliskV6.Tables.Q_totals_nonpos (n : Nat) (hn : 0 < n) (r s : Nat → Int)
  (h0 : ObeliskV6.Tables.S n r + ObeliskV6.Tables.S n s = 0) : ObeliskV6.Tables.Q n (ObeliskV6.Tables.totals r s) ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Tables.Q_totals_nonpos

/--
info: 'ObeliskV6.Tables.perm_square_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.perm_square_2

/--
info: ObeliskV6.Tables.perm_square_2 (s : Int) :
  ObeliskV6.Tables.perm 2 (ObeliskV6.Tables.onesPlusSquare s) = 2 + 2 * 1 * s * s
-/
#guard_msgs in
#check ObeliskV6.Tables.perm_square_2

/--
info: 'ObeliskV6.Tables.perm_square_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.perm_square_3

/--
info: ObeliskV6.Tables.perm_square_3 (s : Int) :
  ObeliskV6.Tables.perm 3 (ObeliskV6.Tables.onesPlusSquare s) = 6 + 2 * 1 * s * s
-/
#guard_msgs in
#check ObeliskV6.Tables.perm_square_3

/--
info: 'ObeliskV6.Tables.perm_square_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.perm_square_4

/--
info: ObeliskV6.Tables.perm_square_4 (s : Int) :
  ObeliskV6.Tables.perm 4 (ObeliskV6.Tables.onesPlusSquare s) = 24 + 2 * 2 * s * s
-/
#guard_msgs in
#check ObeliskV6.Tables.perm_square_4

/--
info: 'ObeliskV6.Tables.perm_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.perm_square

/--
info: ObeliskV6.Tables.perm_square (n : Nat) (hn : 2 ≤ n) (s : Int) :
  ObeliskV6.Tables.perm n (ObeliskV6.Tables.onesPlusSquare s) =
    (↑(ObeliskV6.Tables.fact n) : Int) + 2 * (↑(ObeliskV6.Tables.fact (n - 2)) : Int) * s * s
-/
#guard_msgs in
#check ObeliskV6.Tables.perm_square

/--
info: 'ObeliskV6.Tables.write_pair_is_square' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.write_pair_is_square

/--
info: ObeliskV6.Tables.write_pair_is_square (a b : Fin 2) :
  ((if (↑a : Nat) = 0 ∧ (↑b : Nat) = 0 ∨ (↑a : Nat) = 1 ∧ (↑b : Nat) = 1 then 1 else 0) -
      if (↑a : Nat) = 0 ∧ (↑b : Nat) = 1 ∨ (↑a : Nat) = 1 ∧ (↑b : Nat) = 0 then 1 else 0) =
    ObeliskV6.Tables.sq 1 0 0 (↑a : Nat) (↑b : Nat)
-/
#guard_msgs in
#check ObeliskV6.Tables.write_pair_is_square

/--
info: 'ObeliskV6.Tables.ones_positive' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.ones_positive

/--
info: ObeliskV6.Tables.ones_positive :
  ObeliskV6.Tables.Q 3 (ObeliskV6.Tables.totals (fun (x : Nat) => 1) fun (x : Nat) => 0) = 18
-/
#guard_msgs in
#check ObeliskV6.Tables.ones_positive
