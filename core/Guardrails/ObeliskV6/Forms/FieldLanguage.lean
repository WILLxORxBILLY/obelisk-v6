import ObeliskV6.Forms.FieldLanguage

/-! # Guard entries for `ObeliskV6.Forms.FieldLanguage`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.FieldLanguage — `core/ObeliskV6/Forms/FieldLanguage.lean` -/

/--
info: inductive ObeliskV6.Forms.FieldLanguage.Term : Type
number of parameters: 0
constructors:
ObeliskV6.Forms.FieldLanguage.Term.var : Nat → ObeliskV6.Forms.FieldLanguage.Term
ObeliskV6.Forms.FieldLanguage.Term.zero : ObeliskV6.Forms.FieldLanguage.Term
ObeliskV6.Forms.FieldLanguage.Term.one : ObeliskV6.Forms.FieldLanguage.Term
ObeliskV6.Forms.FieldLanguage.Term.add : ObeliskV6.Forms.FieldLanguage.Term →
  ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Term
ObeliskV6.Forms.FieldLanguage.Term.mul : ObeliskV6.Forms.FieldLanguage.Term →
  ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Term
ObeliskV6.Forms.FieldLanguage.Term.neg : ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Term
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.Term

/--
info: inductive ObeliskV6.Forms.FieldLanguage.Formula : Type
number of parameters: 0
constructors:
ObeliskV6.Forms.FieldLanguage.Formula.eq : ObeliskV6.Forms.FieldLanguage.Term →
  ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.not : ObeliskV6.Forms.FieldLanguage.Formula →
  ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.and : ObeliskV6.Forms.FieldLanguage.Formula →
  ObeliskV6.Forms.FieldLanguage.Formula → ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.or : ObeliskV6.Forms.FieldLanguage.Formula →
  ObeliskV6.Forms.FieldLanguage.Formula → ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.imp : ObeliskV6.Forms.FieldLanguage.Formula →
  ObeliskV6.Forms.FieldLanguage.Formula → ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.ex : Nat →
  ObeliskV6.Forms.FieldLanguage.Formula → ObeliskV6.Forms.FieldLanguage.Formula
ObeliskV6.Forms.FieldLanguage.Formula.all : Nat →
  ObeliskV6.Forms.FieldLanguage.Formula → ObeliskV6.Forms.FieldLanguage.Formula
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.Formula

/--
info: def ObeliskV6.Forms.FieldLanguage.update : (Nat → Rat) → Nat → Rat → Nat → Rat :=
fun (v : Nat → Rat) (n : Nat) (x : Rat) (k : Nat) => if k = n then x else v k
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.update

/--
info: def ObeliskV6.Forms.FieldLanguage.Term.eval : (Nat → Rat) → ObeliskV6.Forms.FieldLanguage.Term → Rat :=
fun (v : Nat → Rat) (x : ObeliskV6.Forms.FieldLanguage.Term) =>
  ObeliskV6.Forms.FieldLanguage.Term.brecOn x (ObeliskV6.Forms.FieldLanguage.Term.eval._f v)
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.Term.eval

/--
info: def ObeliskV6.Forms.FieldLanguage.Formula.eval : (Nat → Rat) → ObeliskV6.Forms.FieldLanguage.Formula → Prop :=
fun (x : Nat → Rat) (x_1 : ObeliskV6.Forms.FieldLanguage.Formula) =>
  ObeliskV6.Forms.FieldLanguage.Formula.brecOn (motive := fun (x : ObeliskV6.Forms.FieldLanguage.Formula) =>
    (Nat → Rat) → Prop) x_1 ObeliskV6.Forms.FieldLanguage.Formula.eval._f x
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.Formula.eval

/--
info: def ObeliskV6.Forms.FieldLanguage.sub : ObeliskV6.Forms.FieldLanguage.Term →
  ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Term :=
fun (s t : ObeliskV6.Forms.FieldLanguage.Term) => s.add t.neg
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.sub

/--
info: def ObeliskV6.Forms.FieldLanguage.two : ObeliskV6.Forms.FieldLanguage.Term :=
ObeliskV6.Forms.FieldLanguage.Term.one.add ObeliskV6.Forms.FieldLanguage.Term.one
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.two

/--
info: def ObeliskV6.Forms.FieldLanguage.squareF : ObeliskV6.Forms.FieldLanguage.Formula :=
ObeliskV6.Forms.FieldLanguage.Formula.ex 1
  (ObeliskV6.Forms.FieldLanguage.Formula.eq (ObeliskV6.Forms.FieldLanguage.Term.var 0)
    ((ObeliskV6.Forms.FieldLanguage.Term.var 1).mul (ObeliskV6.Forms.FieldLanguage.Term.var 1)))
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.squareF

/--
info: 'ObeliskV6.Forms.FieldLanguage.eval_squareF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.eval_squareF

/--
info: ObeliskV6.Forms.FieldLanguage.eval_squareF (v : Nat → Rat) :
  ObeliskV6.Forms.FieldLanguage.Formula.eval v ObeliskV6.Forms.FieldLanguage.squareF ↔
    ObeliskV6.Forms.SquareClass.IsSquare (v 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.eval_squareF

/--
info: def ObeliskV6.Forms.FieldLanguage.portF : ObeliskV6.Forms.FieldLanguage.Formula :=
ObeliskV6.Forms.FieldLanguage.Formula.ex 3
  (ObeliskV6.Forms.FieldLanguage.Formula.ex 4
    (((ObeliskV6.Forms.FieldLanguage.Formula.eq (ObeliskV6.Forms.FieldLanguage.Term.var 3)
                ObeliskV6.Forms.FieldLanguage.Term.zero).not.or
          (ObeliskV6.Forms.FieldLanguage.Formula.eq (ObeliskV6.Forms.FieldLanguage.Term.var 4)
              ObeliskV6.Forms.FieldLanguage.Term.zero).not).and
      (ObeliskV6.Forms.FieldLanguage.Formula.eq
        (ObeliskV6.Forms.FieldLanguage.sub
          (ObeliskV6.Forms.FieldLanguage.sub
            ((ObeliskV6.Forms.FieldLanguage.Term.var 2).mul
              ((ObeliskV6.Forms.FieldLanguage.Term.var 3).mul (ObeliskV6.Forms.FieldLanguage.Term.var 3)))
            ((ObeliskV6.Forms.FieldLanguage.two.mul (ObeliskV6.Forms.FieldLanguage.Term.var 0)).mul
              ((ObeliskV6.Forms.FieldLanguage.Term.var 3).mul (ObeliskV6.Forms.FieldLanguage.Term.var 4))))
          ((ObeliskV6.Forms.FieldLanguage.Term.var 1).mul
            ((ObeliskV6.Forms.FieldLanguage.Term.var 4).mul (ObeliskV6.Forms.FieldLanguage.Term.var 4))))
        ObeliskV6.Forms.FieldLanguage.Term.zero)))
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.portF

/--
info: 'ObeliskV6.Forms.FieldLanguage.eval_portF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.eval_portF

/--
info: ObeliskV6.Forms.FieldLanguage.eval_portF (v : Nat → Rat) :
  ObeliskV6.Forms.FieldLanguage.Formula.eval v ObeliskV6.Forms.FieldLanguage.portF ↔
    ∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort { a := v 0, b := v 1, c := v 2 } u w
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.eval_portF

/--
info: def ObeliskV6.Forms.FieldLanguage.phiF : ObeliskV6.Forms.FieldLanguage.Term →
  ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Term → ObeliskV6.Forms.FieldLanguage.Formula :=
fun (A B K : ObeliskV6.Forms.FieldLanguage.Term) =>
  ObeliskV6.Forms.FieldLanguage.Formula.ex 4
    (ObeliskV6.Forms.FieldLanguage.Formula.ex 5
      (ObeliskV6.Forms.FieldLanguage.Formula.ex 6
        (ObeliskV6.Forms.FieldLanguage.Formula.eq
          ((ObeliskV6.Forms.FieldLanguage.two.add ((A.mul B).mul (K.mul K))).add
            (B.mul ((ObeliskV6.Forms.FieldLanguage.Term.var 6).mul (ObeliskV6.Forms.FieldLanguage.Term.var 6))))
          (((ObeliskV6.Forms.FieldLanguage.Term.var 4).mul (ObeliskV6.Forms.FieldLanguage.Term.var 4)).add
            (A.mul ((ObeliskV6.Forms.FieldLanguage.Term.var 5).mul (ObeliskV6.Forms.FieldLanguage.Term.var 5)))))))
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.phiF

/--
info: def ObeliskV6.Forms.FieldLanguage.robinsonF : ObeliskV6.Forms.FieldLanguage.Formula :=
ObeliskV6.Forms.FieldLanguage.Formula.all 1
  (ObeliskV6.Forms.FieldLanguage.Formula.all 2
    (((ObeliskV6.Forms.FieldLanguage.phiF (ObeliskV6.Forms.FieldLanguage.Term.var 1)
              (ObeliskV6.Forms.FieldLanguage.Term.var 2) ObeliskV6.Forms.FieldLanguage.Term.zero).and
          (ObeliskV6.Forms.FieldLanguage.Formula.all 3
            ((ObeliskV6.Forms.FieldLanguage.phiF (ObeliskV6.Forms.FieldLanguage.Term.var 1)
                  (ObeliskV6.Forms.FieldLanguage.Term.var 2) (ObeliskV6.Forms.FieldLanguage.Term.var 3)).imp
              (ObeliskV6.Forms.FieldLanguage.phiF (ObeliskV6.Forms.FieldLanguage.Term.var 1)
                (ObeliskV6.Forms.FieldLanguage.Term.var 2)
                ((ObeliskV6.Forms.FieldLanguage.Term.var 3).add ObeliskV6.Forms.FieldLanguage.Term.one))))).imp
      (ObeliskV6.Forms.FieldLanguage.phiF (ObeliskV6.Forms.FieldLanguage.Term.var 1)
        (ObeliskV6.Forms.FieldLanguage.Term.var 2) (ObeliskV6.Forms.FieldLanguage.Term.var 0))))
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.robinsonF

/--
info: def ObeliskV6.Forms.FieldLanguage.Term.Low : ObeliskV6.Forms.FieldLanguage.Term → Prop :=
fun (x : ObeliskV6.Forms.FieldLanguage.Term) =>
  ObeliskV6.Forms.FieldLanguage.Term.brecOn x ObeliskV6.Forms.FieldLanguage.Term.Low._f
-/
#guard_msgs in
#print ObeliskV6.Forms.FieldLanguage.Term.Low

/--
info: 'ObeliskV6.Forms.FieldLanguage.Term.eval_update_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.Term.eval_update_low

/--
info: ObeliskV6.Forms.FieldLanguage.Term.eval_update_low (t : ObeliskV6.Forms.FieldLanguage.Term) (h : t.Low) (v : Nat → Rat)
  (n : Nat) (hn : 4 ≤ n) (x : Rat) :
  ObeliskV6.Forms.FieldLanguage.Term.eval (ObeliskV6.Forms.FieldLanguage.update v n x) t =
    ObeliskV6.Forms.FieldLanguage.Term.eval v t
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.Term.eval_update_low

/--
info: 'ObeliskV6.Forms.FieldLanguage.eval_phiF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.eval_phiF

/--
info: ObeliskV6.Forms.FieldLanguage.eval_phiF (A B K : ObeliskV6.Forms.FieldLanguage.Term) (hA : A.Low) (hB : B.Low)
  (hK : K.Low) (v : Nat → Rat) :
  ObeliskV6.Forms.FieldLanguage.Formula.eval v (ObeliskV6.Forms.FieldLanguage.phiF A B K) ↔
    ObeliskV6.Forms.GodelBridge.phi (ObeliskV6.Forms.FieldLanguage.Term.eval v A)
      (ObeliskV6.Forms.FieldLanguage.Term.eval v B) (ObeliskV6.Forms.FieldLanguage.Term.eval v K)
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.eval_phiF

/--
info: 'ObeliskV6.Forms.FieldLanguage.eval_robinsonF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.eval_robinsonF

/--
info: ObeliskV6.Forms.FieldLanguage.eval_robinsonF (v : Nat → Rat) :
  ObeliskV6.Forms.FieldLanguage.Formula.eval v ObeliskV6.Forms.FieldLanguage.robinsonF ↔
    ObeliskV6.Forms.GodelBridge.RobinsonSet (v 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.eval_robinsonF

/--
info: 'ObeliskV6.Forms.FieldLanguage.robinsonF_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.robinsonF_int

/--
info: ObeliskV6.Forms.FieldLanguage.robinsonF_int (v : Nat → Rat) (n : Int) (h : v 0 = (↑n : Rat)) :
  ObeliskV6.Forms.FieldLanguage.Formula.eval v ObeliskV6.Forms.FieldLanguage.robinsonF
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.robinsonF_int

/--
info: 'ObeliskV6.Forms.FieldLanguage.Z_definable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.FieldLanguage.Z_definable

/--
info: ObeliskV6.Forms.FieldLanguage.Z_definable (hR : ObeliskV6.Forms.GodelBridge.RobinsonHard) :
  ∃ (φ : ObeliskV6.Forms.FieldLanguage.Formula),
    ∀ (v : Nat → Rat), ObeliskV6.Forms.FieldLanguage.Formula.eval v φ ↔ ∃ (n : Int), v 0 = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.FieldLanguage.Z_definable
