import ObeliskV6.Tables

/-! # Guard entries for `ObeliskV6.Tables`. See `Guardrails.lean` for the rules. -/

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

/-! ## ObeliskV6.Tables — `ObeliskV6/Tables.lean` -/

/--
info: def ObeliskV6.Tables.S : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) => Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskV6.Tables.S._f x_1
-/
#guard_msgs in
#print ObeliskV6.Tables.S

/--
info: 'ObeliskV6.Tables.S_ext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_ext

/--
info: ObeliskV6.Tables.S_ext {k : Nat} {f g : Nat → Int} (h : ∀ (i : Nat), i < k → f i = g i) :
  ObeliskV6.Tables.S k f = ObeliskV6.Tables.S k g
-/
#guard_msgs in
#check ObeliskV6.Tables.S_ext

/--
info: 'ObeliskV6.Tables.S_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_add

/--
info: ObeliskV6.Tables.S_add (k : Nat) (f g : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => f i + g i) = ObeliskV6.Tables.S k f + ObeliskV6.Tables.S k g
-/
#guard_msgs in
#check ObeliskV6.Tables.S_add

/--
info: 'ObeliskV6.Tables.S_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_neg

/--
info: ObeliskV6.Tables.S_neg (k : Nat) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => -f i) = -ObeliskV6.Tables.S k f
-/
#guard_msgs in
#check ObeliskV6.Tables.S_neg

/--
info: 'ObeliskV6.Tables.S_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_sub

/--
info: ObeliskV6.Tables.S_sub (k : Nat) (f g : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => f i - g i) = ObeliskV6.Tables.S k f - ObeliskV6.Tables.S k g
-/
#guard_msgs in
#check ObeliskV6.Tables.S_sub

/--
info: 'ObeliskV6.Tables.S_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_mul

/--
info: ObeliskV6.Tables.S_mul (k : Nat) (c : Int) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => c * f i) = c * ObeliskV6.Tables.S k f
-/
#guard_msgs in
#check ObeliskV6.Tables.S_mul

/--
info: 'ObeliskV6.Tables.S_mul_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_mul_right

/--
info: ObeliskV6.Tables.S_mul_right (k : Nat) (c : Int) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => f i * c) = ObeliskV6.Tables.S k f * c
-/
#guard_msgs in
#check ObeliskV6.Tables.S_mul_right

/--
info: 'ObeliskV6.Tables.S_ind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_ind

/--
info: ObeliskV6.Tables.S_ind (k j : Nat) :
  (ObeliskV6.Tables.S k fun (b : Nat) => if b = j then 1 else 0) = if j < k then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Tables.S_ind

/--
info: 'ObeliskV6.Tables.S_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_const

/--
info: ObeliskV6.Tables.S_const (k : Nat) (c : Int) : (ObeliskV6.Tables.S k fun (x : Nat) => c) = (↑k : Int) * c
-/
#guard_msgs in
#check ObeliskV6.Tables.S_const

/--
info: 'ObeliskV6.Tables.S_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_zero

/--
info: ObeliskV6.Tables.S_zero (k : Nat) : (ObeliskV6.Tables.S k fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Tables.S_zero

/--
info: 'ObeliskV6.Tables.S_pick' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_pick

/--
info: ObeliskV6.Tables.S_pick (k a : Nat) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => (if a = i then 1 else 0) * f i) = if a < k then f a else 0
-/
#guard_msgs in
#check ObeliskV6.Tables.S_pick

/--
info: 'ObeliskV6.Tables.S_pick'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_pick'

/--
info: ObeliskV6.Tables.S_pick' (k a : Nat) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => f i * if a = i then 1 else 0) = if a < k then f a else 0
-/
#guard_msgs in
#check ObeliskV6.Tables.S_pick'

/--
info: 'ObeliskV6.Tables.S_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_swap

/--
info: ObeliskV6.Tables.S_swap (k l : Nat) (f : Nat → Nat → Int) :
  (ObeliskV6.Tables.S k fun (b : Nat) => ObeliskV6.Tables.S l fun (i : Nat) => f i b) =
    ObeliskV6.Tables.S l fun (i : Nat) => ObeliskV6.Tables.S k fun (b : Nat) => f i b
-/
#guard_msgs in
#check ObeliskV6.Tables.S_swap

/--
info: 'ObeliskV6.Tables.comb_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.comb_eval

/--
info: ObeliskV6.Tables.comb_eval (m : Nat) (c : Nat → Nat → Int) (a b : Nat) :
  ObeliskV6.Tables.comb m c a b =
    ((ObeliskV6.Tables.ind (a < m) * ObeliskV6.Tables.ind (b < m) * c a b -
          ObeliskV6.Tables.ind (a < m) * ObeliskV6.Tables.ind (b = m) * ObeliskV6.Tables.S m fun (j : Nat) => c a j) -
        ObeliskV6.Tables.ind (a = m) * ObeliskV6.Tables.ind (b < m) * ObeliskV6.Tables.S m fun (i : Nat) => c i b) +
      ObeliskV6.Tables.ind (a = m) * ObeliskV6.Tables.ind (b = m) *
        ObeliskV6.Tables.S m fun (i : Nat) => ObeliskV6.Tables.S m fun (j : Nat) => c i j
-/
#guard_msgs in
#check ObeliskV6.Tables.comb_eval

/--
info: 'ObeliskV6.Tables.S_dprod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_dprod

/--
info: ObeliskV6.Tables.S_dprod (n m : Nat) (a b : Nat → Int) :
  (ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S m fun (k : Nat) => a i * b k) =
    ObeliskV6.Tables.S n a * ObeliskV6.Tables.S m b
-/
#guard_msgs in
#check ObeliskV6.Tables.S_dprod

/--
info: 'ObeliskV6.Tables.S_diag' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_diag

/--
info: ObeliskV6.Tables.S_diag (n : Nat) (g : Nat → Nat → Int) :
  (ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => if i = k then g i k else 0) =
    ObeliskV6.Tables.S n fun (i : Nat) => g i i
-/
#guard_msgs in
#check ObeliskV6.Tables.S_diag

/--
info: 'ObeliskV6.Tables.S_tri' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_tri

/--
info: ObeliskV6.Tables.S_tri (n : Nat) (g : Nat → Nat → Int) :
  (ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => g i k) =
    ((ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => if i < k then g i k else 0) +
        ObeliskV6.Tables.S n fun (i : Nat) => g i i) +
      ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => if i < k then g k i else 0
-/
#guard_msgs in
#check ObeliskV6.Tables.S_tri

/--
info: 'ObeliskV6.Tables.S_pairs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_pairs

/--
info: ObeliskV6.Tables.S_pairs (n : Nat) (g : Nat → Nat → Int) :
  (ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => if i < k then g i k + g k i else 0) =
    (ObeliskV6.Tables.S n fun (i : Nat) => ObeliskV6.Tables.S n fun (k : Nat) => g i k) -
      ObeliskV6.Tables.S n fun (i : Nat) => g i i
-/
#guard_msgs in
#check ObeliskV6.Tables.S_pairs

/--
info: 'ObeliskV6.Tables.sq_nonneg'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.sq_nonneg'

/--
info: ObeliskV6.Tables.sq_nonneg' (x : Int) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Tables.sq_nonneg'

/--
info: 'ObeliskV6.Tables.S_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_nonneg

/--
info: ObeliskV6.Tables.S_nonneg {k : Nat} {f : Nat → Int} (h : ∀ (i : Nat), i < k → 0 ≤ f i) : 0 ≤ ObeliskV6.Tables.S k f
-/
#guard_msgs in
#check ObeliskV6.Tables.S_nonneg

/--
info: 'ObeliskV6.Tables.S_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_sq_add

/--
info: ObeliskV6.Tables.S_sq_add (k : Nat) (x y : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => (x i + y i) * (x i + y i)) =
    ((ObeliskV6.Tables.S k fun (i : Nat) => x i * x i) + 2 * ObeliskV6.Tables.S k fun (i : Nat) => x i * y i) +
      ObeliskV6.Tables.S k fun (i : Nat) => y i * y i
-/
#guard_msgs in
#check ObeliskV6.Tables.S_sq_add

/--
info: 'ObeliskV6.Tables.S_add3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_add3

/--
info: ObeliskV6.Tables.S_add3 (k : Nat) (f g h : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => f i + 2 * g i + h i) =
    ObeliskV6.Tables.S k f + 2 * ObeliskV6.Tables.S k g + ObeliskV6.Tables.S k h
-/
#guard_msgs in
#check ObeliskV6.Tables.S_add3

/--
info: 'ObeliskV6.Tables.B_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.B_formula

/--
info: ObeliskV6.Tables.B_formula (n : Nat) (t u : Nat → Nat → Int) :
  2 * ObeliskV6.Tables.B n t u =
    ((2 * (ObeliskV6.Tables.total n t * ObeliskV6.Tables.total n u) -
          2 * ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.rowSum n t a * ObeliskV6.Tables.rowSum n u a) -
        2 * ObeliskV6.Tables.S n fun (b : Nat) => ObeliskV6.Tables.colSum n t b * ObeliskV6.Tables.colSum n u b) +
      2 * ObeliskV6.Tables.S n fun (a : Nat) => ObeliskV6.Tables.S n fun (b : Nat) => t a b * u a b
-/
#guard_msgs in
#check ObeliskV6.Tables.B_formula

/--
info: 'ObeliskV6.Tables.S_row_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_row_tot

/--
info: ObeliskV6.Tables.S_row_tot (n : Nat) (x : Int) (s : Nat → Int) :
  (ObeliskV6.Tables.S n fun (b : Nat) => x + s b) = (↑n : Int) * x + ObeliskV6.Tables.S n s
-/
#guard_msgs in
#check ObeliskV6.Tables.S_row_tot

/--
info: 'ObeliskV6.Tables.S_col_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_col_tot

/--
info: ObeliskV6.Tables.S_col_tot (n : Nat) (r : Nat → Int) (y : Int) :
  (ObeliskV6.Tables.S n fun (a : Nat) => r a + y) = ObeliskV6.Tables.S n r + (↑n : Int) * y
-/
#guard_msgs in
#check ObeliskV6.Tables.S_col_tot

/--
info: 'ObeliskV6.Tables.S_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_aff

/--
info: ObeliskV6.Tables.S_aff (k : Nat) (c d : Int) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => c * f i + d) = c * ObeliskV6.Tables.S k f + (↑k : Int) * d
-/
#guard_msgs in
#check ObeliskV6.Tables.S_aff

/--
info: 'ObeliskV6.Tables.S_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_quad

/--
info: ObeliskV6.Tables.S_quad (k : Nat) (c d : Int) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => (c * f i + d) * (c * f i + d)) =
    (c * c * ObeliskV6.Tables.S k fun (i : Nat) => f i * f i) + 2 * c * d * ObeliskV6.Tables.S k f + (↑k : Int) * d * d
-/
#guard_msgs in
#check ObeliskV6.Tables.S_quad

/--
info: 'ObeliskV6.Tables.S_quad'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_quad'

/--
info: ObeliskV6.Tables.S_quad' (k : Nat) (c d : Int) (f : Nat → Int) :
  (ObeliskV6.Tables.S k fun (i : Nat) => (d + c * f i) * (d + c * f i)) =
    (c * c * ObeliskV6.Tables.S k fun (i : Nat) => f i * f i) + 2 * c * d * ObeliskV6.Tables.S k f + (↑k : Int) * d * d
-/
#guard_msgs in
#check ObeliskV6.Tables.S_quad'

/--
info: 'ObeliskV6.Tables.S_inner_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_inner_sq

/--
info: ObeliskV6.Tables.S_inner_sq (k : Nat) (x : Int) (s : Nat → Int) :
  (ObeliskV6.Tables.S k fun (b : Nat) => (x + s b) * (x + s b)) =
    (ObeliskV6.Tables.S k fun (b : Nat) => s b * s b) + 2 * x * ObeliskV6.Tables.S k s + (↑k : Int) * x * x
-/
#guard_msgs in
#check ObeliskV6.Tables.S_inner_sq

/--
info: 'ObeliskV6.Tables.S_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_outer

/--
info: ObeliskV6.Tables.S_outer {n' : Int} (k : Nat) (A B : Int) (r : Nat → Int) :
  (ObeliskV6.Tables.S k fun (a : Nat) => A + 2 * r a * B + n' * r a * r a) =
    (↑k : Int) * A + 2 * B * ObeliskV6.Tables.S k r + n' * ObeliskV6.Tables.S k fun (a : Nat) => r a * r a
-/
#guard_msgs in
#check ObeliskV6.Tables.S_outer

/--
info: def ObeliskV6.Tables.permAux : (Nat → Nat → Int) → Nat → Nat → List Nat → Int :=
fun (t : Nat → Nat → Int) (x x_1 : Nat) (x_2 : List Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → List Nat → Int) x (ObeliskV6.Tables.permAux._f t) x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Tables.permAux

/--
info: def ObeliskV6.Tables.fact : Nat → Nat :=
fun (x : Nat) => Nat.brecOn x ObeliskV6.Tables.fact._f
-/
#guard_msgs in
#print ObeliskV6.Tables.fact

/--
info: 'ObeliskV6.Tables.lsum_cons' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_cons

/--
info: ObeliskV6.Tables.lsum_cons (x : Nat) (l : List Nat) (g : Nat → Int) :
  ObeliskV6.Tables.lsum (x :: l) g = g x + ObeliskV6.Tables.lsum l g
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_cons

/--
info: 'ObeliskV6.Tables.lsum_congr' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_congr

/--
info: ObeliskV6.Tables.lsum_congr {l : List Nat} {f g : Nat → Int} (h : ∀ (c : Nat), c ∈ l → f c = g c) :
  ObeliskV6.Tables.lsum l f = ObeliskV6.Tables.lsum l g
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_congr

/--
info: 'ObeliskV6.Tables.lsum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_const

/--
info: ObeliskV6.Tables.lsum_const (l : List Nat) (v : Int) :
  (ObeliskV6.Tables.lsum l fun (x : Nat) => v) = (↑l.length : Int) * v
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_const

/--
info: 'ObeliskV6.Tables.lsum_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_mul_right

/--
info: ObeliskV6.Tables.lsum_mul_right (l : List Nat) (g : Nat → Int) (k : Int) :
  (ObeliskV6.Tables.lsum l fun (c : Nat) => g c * k) = ObeliskV6.Tables.lsum l g * k
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_mul_right

/--
info: 'ObeliskV6.Tables.lsum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_erase

/--
info: ObeliskV6.Tables.lsum_erase {l : List Nat} {c : Nat} (g : Nat → Int) (hc : c ∈ l) :
  ObeliskV6.Tables.lsum l g = g c + ObeliskV6.Tables.lsum (l.erase c) g
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_erase

/--
info: 'ObeliskV6.Tables.lsum_append1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_append1

/--
info: ObeliskV6.Tables.lsum_append1 (l : List Nat) (x : Nat) (g : Nat → Int) :
  ObeliskV6.Tables.lsum (l ++ [x]) g = ObeliskV6.Tables.lsum l g + g x
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_append1

/--
info: 'ObeliskV6.Tables.lsum_range' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_range

/--
info: ObeliskV6.Tables.lsum_range (n : Nat) (g : Nat → Int) : ObeliskV6.Tables.lsum (List.range n) g = ObeliskV6.Tables.S n g
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_range

/--
info: 'ObeliskV6.Tables.lsum_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.lsum_pairs

/--
info: ObeliskV6.Tables.lsum_pairs (l : List Nat) (f g : Nat → Int) (k B : Int) :
  (ObeliskV6.Tables.lsum l fun (c : Nat) => f c * (k * (B - g c))) =
    k * (ObeliskV6.Tables.lsum l f * B - ObeliskV6.Tables.lsum l fun (c : Nat) => f c * g c)
-/
#guard_msgs in
#check ObeliskV6.Tables.lsum_pairs

/--
info: 'ObeliskV6.Tables.ones_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.ones_perm

/--
info: ObeliskV6.Tables.ones_perm (t : Nat → Nat → Int) (k row : Nat) (cols : List Nat) :
  (∀ (r c : Nat), row ≤ r → t r c = 1) →
    cols.length = k → ObeliskV6.Tables.permAux t k row cols = (↑(ObeliskV6.Tables.fact k) : Int)
-/
#guard_msgs in
#check ObeliskV6.Tables.ones_perm

/--
info: 'ObeliskV6.Tables.perm_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.perm_two_rows

/--
info: ObeliskV6.Tables.perm_two_rows (m : Nat) (t : Nat → Nat → Int) (ht : ∀ (r c : Nat), 2 ≤ r → t r c = 1) :
  ObeliskV6.Tables.perm (m + 2) t =
    (↑(ObeliskV6.Tables.fact m) : Int) *
      (ObeliskV6.Tables.lsum (List.range (m + 2)) (t 0) * ObeliskV6.Tables.lsum (List.range (m + 2)) (t 1) -
        ObeliskV6.Tables.lsum (List.range (m + 2)) fun (c : Nat) => t 0 c * t 1 c)
-/
#guard_msgs in
#check ObeliskV6.Tables.perm_two_rows

/--
info: 'ObeliskV6.Tables.S_tail2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.S_tail2

/--
info: ObeliskV6.Tables.S_tail2 (m : Nat) (f : Nat → Int) (h : ∀ (j : Nat), 2 ≤ j → f j = 1) :
  ObeliskV6.Tables.S (m + 2) f = f 0 + f 1 + (↑m : Int)
-/
#guard_msgs in
#check ObeliskV6.Tables.S_tail2

/--
info: 'ObeliskV6.Tables.ops_far' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Tables.ops_far

/--
info: ObeliskV6.Tables.ops_far (s : Int) (r c : Nat) (h : 2 ≤ r ∨ 2 ≤ c) : ObeliskV6.Tables.onesPlusSquare s r c = 1
-/
#guard_msgs in
#check ObeliskV6.Tables.ops_far
