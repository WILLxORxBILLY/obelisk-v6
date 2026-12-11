import Obelisk.Readings.Pairing.PairingIsingDiagramEvaluation
import Obelisk.Readings.Pairing.PairingIsingPathRelations

/-!
# Reading: composition-preserving action of planar diagrams in every charge sector

Lean core only. **This file adds nothing beyond `PairingIsingDiagramSyntax` and
`PairingIsingDiagramEvaluation`:** it proves that the added linear evaluation map on `A₃`
charge-sector path vectors descends to the syntactic planar cup-cap quotient.
The positioned path maps satisfy every generator of the syntactic relation
in PairingIsingDiagramSyntax. Evaluation therefore descends to its quotient,
independently of the chosen cup-cap expression, and preserves identity,
vertical composition, addition, and exact scalar multiplication.

This is a representation of the stated linear cup-cap presentation. It does
not assume operator equality in that presentation's definition. Identification
with a separate raw rectangle-matching normalization, faithfulness, and a
horizontal tensor product over matching intermediate charges are separate
claims, not hypotheses or conclusions of this module.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Diagrams

open Charges PathMaps

/-- All syntactically generated planar and linear relations preserve evaluation. -/
theorem eval_related {n m : Nat} {d e : Term n m} (h : Related d e)
    {a b : Charge} (v : Vec n a b) : eval d v = eval e v := by
  induction h with
  | refl d => rfl
  | symm h ih => exact (ih v).symm
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)
  | comp_congr hd he ihd ihe => simp only [eval, ihe, ihd]
  | add_congr hd he ihd ihe => simp only [eval, ihd, ihe]
  | scale_congr z h ih => simp only [eval, ih]
  | comp_assoc d e f => rfl
  | identity_left d => rfl
  | identity_right d => rfl
  | add_assoc d e f =>
    funext p
    simp only [eval, addVec]
    grind
  | add_comm d e =>
    funext p
    simp only [eval, addVec]
    grind
  | zero_add d =>
    funext p
    simp only [eval, addVec, zeroVec]
    grind
  | scale_one d =>
    funext p
    simp only [eval, scaleVec]
    grind
  | scale_zero d =>
    funext p
    simp only [eval, scaleVec, zeroVec]
    grind
  | scale_zero_term z =>
    funext p
    simp only [eval, scaleVec, zeroVec]
    grind
  | scale_scale z w d =>
    funext p
    simp only [eval, scaleVec]
    grind
  | scale_add z d e =>
    funext p
    simp only [eval, scaleVec, addVec]
    grind
  | add_scale z w d =>
    funext p
    simp only [eval, scaleVec, addVec]
    grind
  | comp_add_left d e f => rfl
  | comp_add_right d e f => exact eval_addVec d (eval e v) (eval f v)
  | comp_scale_left z d e => rfl
  | comp_scale_right z d e => exact eval_scaleVec d z (eval e v)
  | comp_zero_left d => rfl
  | comp_zero_right d => exact eval_zeroVec d
  | bubble n i => exact PathRelations.bubble i v
  | snake_right n i => exact PathRelations.snake_right i v
  | snake_left n i => exact PathRelations.snake_left i v
  | cup_cup n i j hij => exact PathRelations.cup_cup i j hij v
  | cap_cap n i j hij => exact (PathRelations.cap_cap i j hij v).symm
  | mixed_right n i j hij => exact PathRelations.cap_cup_far_right i j hij v
  | mixed_left n i j hij => exact PathRelations.cap_cup_far_left i j hij v

/-- The action is well-defined on the diagram quotient in every external sector. -/
def act {n m : Nat} (d : Diagram n m) {a b : Charge} : Vec n a b → Vec m a b :=
  Quotient.liftOn d (fun e => eval e)
    (fun _ _ h => funext (fun v => eval_related h v))

theorem act_ofTerm {n m : Nat} (d : Term n m) {a b : Charge} (v : Vec n a b) :
    act (ofTerm d) v = eval d v := rfl

theorem act_identity (n : Nat) {a b : Charge} (v : Vec n a b) :
    act (identityDiagram n) v = v := rfl

/-- Stacking diagrams agrees with composition of their concrete charge-sector maps. -/
theorem act_compose {n m k : Nat} (d : Diagram m k) (e : Diagram n m)
    {a b : Charge} (v : Vec n a b) :
    act (compose d e) v = act d (act e v) := by
  refine Quotient.inductionOn₂ d e ?_
  intro d e
  rfl

theorem act_addDiagram {n m : Nat} (d e : Diagram n m)
    {a b : Charge} (v : Vec n a b) :
    act (addDiagram d e) v = addVec (act d v) (act e v) := by
  refine Quotient.inductionOn₂ d e ?_
  intro d e
  rfl

theorem act_scaleDiagram {n m : Nat} (z : Scalar) (d : Diagram n m)
    {a b : Charge} (v : Vec n a b) :
    act (scaleDiagram z d) v = scaleVec z (act d v) := by
  refine Quotient.inductionOn d ?_
  intro d
  rfl

theorem act_addVec {n m : Nat} (d : Diagram n m)
    {a b : Charge} (u v : Vec n a b) :
    act d (addVec u v) = addVec (act d u) (act d v) := by
  refine Quotient.inductionOn d ?_
  intro d
  exact eval_addVec d u v

theorem act_scaleVec {n m : Nat} (d : Diagram n m)
    {a b : Charge} (z : Scalar) (v : Vec n a b) :
    act d (scaleVec z v) = scaleVec z (act d v) := by
  refine Quotient.inductionOn d ?_
  intro d
  exact eval_scaleVec d z v

theorem act_zeroVec {n m : Nat} (d : Diagram n m) {a b : Charge} :
    act d (zeroVec : Vec n a b) = zeroVec := by
  refine Quotient.inductionOn d ?_
  intro d
  exact eval_zeroVec d

theorem act_bubble (n : Nat) (i : Fin (n + 1)) {a b : Charge} (v : Vec n a b) :
    act (compose (ofTerm (.cap n i)) (ofTerm (.cup n i))) v =
      scaleVec Scalar.delta v := by
  rw [diagram_bubble, act_scaleDiagram, act_identity]

theorem act_snake_right (n : Nat) (i : Fin (n + 1))
    {a b : Charge} (v : Vec (n + 1) a b) :
    act (compose (ofTerm (.cap (n + 1) i.succ))
      (ofTerm (.cup (n + 1) i.castSucc))) v = v := by
  rw [diagram_snake_right, act_identity]

theorem act_snake_left (n : Nat) (i : Fin (n + 1))
    {a b : Charge} (v : Vec (n + 1) a b) :
    act (compose (ofTerm (.cap (n + 1) i.castSucc))
      (ofTerm (.cup (n + 1) i.succ))) v = v := by
  rw [diagram_snake_left, act_identity]

/-- A relation remains sound inside every composable upper and lower context. -/
theorem eval_related_in_context {n m k l : Nat} {d e : Term n m}
    (h : Related d e) (above : Term m k) (below : Term l n)
    {a b : Charge} (v : Vec l a b) :
    eval (.comp above (.comp d below)) v =
      eval (.comp above (.comp e below)) v := by
  exact eval_related
    (Related.comp_congr (Related.refl above)
      (Related.comp_congr h (Related.refl below))) v

end Obelisk.Readings.Pairing.PairingIsing.Diagrams
