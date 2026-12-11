import Obelisk.Readings.Pairing.PairingIsingPathMaps

/-!
# Reading: planar cup and cap relations in every charge sector

Lean core only. **This file adds nothing beyond `PairingIsingPathMaps`:** it proves planar loop,
snake, and disjoint-interchange identities for the positioned `A₃` path operators declared there.
The relations below are actual equalities of the concrete `A₃` path maps.
They include loops, both snake cancellations, and every disjoint interchange.
Thus they can be used to interpret a syntactically presented planar diagram
category without defining its diagram relations by equality of operators.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.PathRelations

open Scalar Charges PathMaps

private theorem castAdd2_zero (n : Nat) :
    (0 : Fin (n + 1)).castAdd 2 = 0 := rfl

theorem cup_zeroVec {n : Nat} {a b : Charge} (i : Fin (n + 1)) :
    cup i (zeroVec : Vec n a b) = zeroVec := by
  have h := cup_scale i (0 : Scalar) (zeroVec : Vec n a b)
  have hz : scaleVec (0 : Scalar) (zeroVec : Vec n a b) = zeroVec := by
    funext p
    simp only [scaleVec, zeroVec]
    grind
  rw [hz] at h
  rw [h]
  funext p
  simp only [scaleVec, zeroVec]
  grind

theorem cap_zeroVec {n : Nat} {a b : Charge} (i : Fin (n + 1)) :
    cap i (zeroVec : Vec (n + 2) a b) = zeroVec := by
  have h := cap_scale i (0 : Scalar) (zeroVec : Vec (n + 2) a b)
  have hz : scaleVec (0 : Scalar) (zeroVec : Vec (n + 2) a b) = zeroVec := by
    funext p
    simp only [scaleVec, zeroVec]
    grind
  rw [hz] at h
  rw [h]
  funext p
  simp only [scaleVec, zeroVec]
  grind

theorem cup_neighborSum {n : Nat} {a b c : Charge} (i : Fin (n + 1))
    (f : (d : Charge) → Edge a d → Vec n b c) :
    cup i (fun p => neighborSum a (fun d h => f d h p)) =
      fun p => neighborSum a (fun d h => cup i (f d h) p) := by
  cases a
  · rfl
  · exact cup_add i _ _
  · rfl

theorem cap_neighborSum {n : Nat} {a b c : Charge} (i : Fin (n + 1))
    (f : (d : Charge) → Edge a d → Vec (n + 2) b c) :
    cap i (fun p => neighborSum a (fun d h => f d h p)) =
      fun p => neighborSum a (fun d h => cap i (f d h) p) := by
  cases a
  · rfl
  · exact cap_add i _ _
  · rfl

theorem cup_cupHead {n : Nat} {a b : Charge} (j : Fin (n + 1))
    (f : Vec n a b) :
    cup j.succ.succ (cupHead f) = cupHead (cup j f) := by
  funext p
  cases p with
  | cons h p =>
    cases p with
    | cons k p =>
      simp only [cup_succ, cupHead_cons2]
      rename_i c d
      by_cases he : d = a
      · subst d
        simp only [dite_true]
        exact congrFun (cup_scale j (cupWeight a) f) p
      · simp only [dite_false, he]
        exact congrFun (cup_zeroVec j) p

theorem cap_cupHead {n : Nat} {a b : Charge} (j : Fin (n + 1))
    (f : Vec (n + 2) a b) :
    cap j.succ.succ (cupHead f) = cupHead (cap j f) := by
  funext p
  cases p with
  | cons h p =>
    cases p with
    | cons k p =>
      simp only [cap_succ, cupHead_cons2]
      rename_i c d
      by_cases he : d = a
      · subst d
        simp only [dite_true]
        exact congrFun (cap_scale j (cupWeight a) f) p
      · simp only [dite_false, he]
        exact congrFun (cap_zeroVec j) p

theorem capHead_cup {n : Nat} {a b : Charge} (j : Fin (n + 1))
    (f : Vec (n + 2) a b) :
    capHead (cup j.succ.succ f) = cup j (capHead f) := by
  funext p
  simp only [capHead_apply, cup_succ]
  have h := congrFun
    (cup_scale j (capWeight a)
      (fun q => neighborSum a (fun c h => f (.cons h (.cons h.symm q))))) p
  change _ = cup j (scaleVec (capWeight a)
    (fun q => neighborSum a (fun c h => f (.cons h (.cons h.symm q))))) p
  rw [h, cup_neighborSum]
  rfl

theorem capHead_cap {n : Nat} {a b : Charge} (j : Fin (n + 1))
    (f : Vec (n + 4) a b) :
    capHead (cap j.succ.succ f) = cap j (capHead f) := by
  funext p
  simp only [capHead_apply, cap_succ]
  have h := congrFun
    (cap_scale j (capWeight a)
      (fun q => neighborSum a (fun c h => f (.cons h (.cons h.symm q))))) p
  change _ = cap j (scaleVec (capWeight a)
    (fun q => neighborSum a (fun c h => f (.cons h (.cons h.symm q))))) p
  rw [h, cap_neighborSum]
  rfl

theorem snakeHead_right {n : Nat} {a b : Charge} (f : Vec (n + 1) a b) :
    cap (0 : Fin (n + 1)).succ (cupHead f) = f := by
  funext p
  cases p with
  | cons h p =>
    rw [cap_succ, cap_zero]
    cases h <;> simp only [capHead, neighborSum, cupHead_cons2,
      capWeight, cupWeight]
    all_goals
      simp only [dite_true, dite_false, reduceCtorEq]
      have hd := delta_inv
      grind

theorem snakeHead_left {n : Nat} {a b : Charge} (f : Vec (n + 1) a b) :
    capHead (cup (0 : Fin (n + 1)).succ f) = f := by
  funext p
  cases p with
  | cons h p =>
    cases h <;> simp only [capHead, neighborSum, cup_succ, cup_zero,
      cupHead_cons2, capWeight, cupWeight]
    all_goals
      simp only [dite_true, dite_false, reduceCtorEq]
      have hd := delta_inv
      grind

theorem bubble {n : Nat} {a b : Charge} (i : Fin (n + 1)) (f : Vec n a b) :
    cap i (cup i f) = scaleVec delta f := by
  induction n generalizing a b with
  | zero => exact capHead_cupHead f
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [cup_zero, cap_zero] using capHead_cupHead f
    · funext p
      cases p with
      | cons h p =>
        simp only [cap_succ, cup_succ]
        exact congrFun (ih i (fun q => f (.cons h q))) p

theorem snake_right {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f : Vec (n + 1) a b) :
    cap i.succ (cup i.castSucc f) = f := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [Fin.castSucc_zero, cup_zero] using snakeHead_right f
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.castSucc_zero, cup_zero] using snakeHead_right f
    · funext p
      cases p with
      | cons h p =>
        exact congrFun (ih i (fun q => f (.cons h q))) p

theorem snake_left {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f : Vec (n + 1) a b) :
    cap i.castSucc (cup i.succ f) = f := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [Fin.castSucc_zero, cap_zero] using snakeHead_left f
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.castSucc_zero, cap_zero] using snakeHead_left f
    · funext p
      cases p with
      | cons h p =>
        exact congrFun (ih i (fun q => f (.cons h q))) p

theorem cup_cup {n : Nat} {a b : Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
    (f : Vec n a b) :
    cup (i.castAdd 2) (cup j f) = cup j.succ.succ (cup i f) := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [castAdd2_zero, cup_zero] using (cup_cupHead j f).symm
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      simpa only [castAdd2_zero, cup_zero] using (cup_cupHead j f).symm
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hij
        omega
      · intro hij
        funext p
        cases p with
        | cons h p =>
          exact congrFun (ih i j (Fin.succ_le_succ_iff.mp hij) (fun q => f (.cons h q))) p

theorem cap_cap {n : Nat} {a b : Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
    (f : Vec (n + 4) a b) :
    cap i (cap j.succ.succ f) = cap j (cap (i.castAdd 2) f) := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [castAdd2_zero, cap_zero] using capHead_cap j f
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      simpa only [castAdd2_zero, cap_zero] using capHead_cap j f
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hij
        omega
      · intro hij
        funext p
        cases p with
        | cons h p =>
          exact congrFun (ih i j (Fin.succ_le_succ_iff.mp hij) (fun q => f (.cons h q))) p

theorem cap_cup_far_right {n : Nat} {a b : Charge}
    (i j : Fin (n + 1)) (hij : i ≤ j) (f : Vec (n + 2) a b) :
    cap j.succ.succ (cup (i.castAdd 2) f) = cup i (cap j f) := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [castAdd2_zero, cup_zero] using cap_cupHead j f
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      simpa only [castAdd2_zero, cup_zero] using cap_cupHead j f
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hij
        omega
      · intro hij
        funext p
        cases p with
        | cons h p =>
          exact congrFun (ih i j (Fin.succ_le_succ_iff.mp hij) (fun q => f (.cons h q))) p

theorem cap_cup_far_left {n : Nat} {a b : Charge}
    (i j : Fin (n + 1)) (hij : i ≤ j) (f : Vec (n + 2) a b) :
    cap (i.castAdd 2) (cup j.succ.succ f) = cup j (cap i f) := by
  induction n generalizing a b with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simpa only [castAdd2_zero, cap_zero] using capHead_cup j f
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      simpa only [castAdd2_zero, cap_zero] using capHead_cup j f
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hij
        omega
      · intro hij
        funext p
        cases p with
        | cons h p =>
          exact congrFun (ih i j (Fin.succ_le_succ_iff.mp hij) (fun q => f (.cons h q))) p

end Obelisk.Readings.Pairing.PairingIsing.PathRelations
