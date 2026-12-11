import Obelisk.Readings.Pairing.PairingIsingDiagramSyntax
import Obelisk.Readings.Pairing.PairingIsingPathMaps

/-!
# Reading: exact evaluation of diagram expressions on charge-sector paths

Lean core only. **This file adds one thing the invariants do not give:** the linear evaluation map
sending syntactic planar cup-cap diagram expressions (`PairingIsingDiagramSyntax`) to operators on
`A₃` charge-sector path vectors (`PairingIsingPathMaps`). Every term `n -> m` acts on paths from `a`
to `b`, for all external charges `a, b`.
Evaluation uses the concrete positioned cups and caps and is linear in the
input vector. Soundness for the syntactic planar relations is a separate
theorem in PairingIsingDiagramAction.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Diagrams

open Charges PathMaps

def eval : {n m : Nat} → Term n m → {a b : Charge} → Vec n a b → Vec m a b
  | _, _, .identity _, _, _, f => f
  | _, _, .cup _ i, _, _, f => PathMaps.cup i f
  | _, _, .cap _ i, _, _, f => PathMaps.cap i f
  | _, _, .comp d e, _, _, f => eval d (eval e f)
  | _, _, .zero _ _, _, _, _ => zeroVec
  | _, _, .add d e, _, _, f => addVec (eval d f) (eval e f)
  | _, _, .scale z d, _, _, f => scaleVec z (eval d f)

theorem eval_identity (n : Nat) {a b : Charge} (f : Vec n a b) :
    eval (.identity n) f = f := rfl

theorem eval_cup (n : Nat) (i : Fin (n + 1)) {a b : Charge} (f : Vec n a b) :
    eval (.cup n i) f = PathMaps.cup i f := rfl

theorem eval_cap (n : Nat) (i : Fin (n + 1)) {a b : Charge}
    (f : Vec (n + 2) a b) :
    eval (.cap n i) f = PathMaps.cap i f := rfl

theorem eval_comp {n m k : Nat} (d : Term m k) (e : Term n m)
    {a b : Charge} (f : Vec n a b) :
    eval (.comp d e) f = eval d (eval e f) := rfl

theorem eval_add {n m : Nat} (d e : Term n m) {a b : Charge} (f : Vec n a b) :
    eval (.add d e) f = addVec (eval d f) (eval e f) := rfl

theorem eval_scale {n m : Nat} (z : Scalar) (d : Term n m)
    {a b : Charge} (f : Vec n a b) :
    eval (.scale z d) f = scaleVec z (eval d f) := rfl

/-- Every diagram expression is additive as an operator, including rectangular ones. -/
theorem eval_addVec {n m : Nat} (d : Term n m)
    {a b : Charge} (f g : Vec n a b) :
    eval d (addVec f g) = addVec (eval d f) (eval d g) := by
  induction d with
  | identity n => rfl
  | cup n i => exact cup_add i f g
  | cap n i => exact cap_add i f g
  | comp d e ihd ihe =>
    simp only [eval, ihe, ihd]
  | zero n m =>
    funext p
    change (0 : Scalar) = 0 + 0
    grind
  | add d e ihd ihe =>
    simp only [eval, ihd, ihe]
    funext p
    simp only [addVec]
    grind
  | scale z d ih =>
    simp only [eval, ih]
    funext p
    simp only [addVec, scaleVec]
    grind

/-- Every diagram expression respects the existing exact scalar algebra. -/
theorem eval_scaleVec {n m : Nat} (d : Term n m)
    {a b : Charge} (z : Scalar) (f : Vec n a b) :
    eval d (scaleVec z f) = scaleVec z (eval d f) := by
  induction d with
  | identity n => rfl
  | cup n i => exact cup_scale i z f
  | cap n i => exact cap_scale i z f
  | comp d e ihd ihe =>
    simp only [eval, ihe, ihd]
  | zero n m =>
    funext p
    change (0 : Scalar) = z * 0
    grind
  | add d e ihd ihe =>
    simp only [eval, ihd, ihe]
    funext p
    simp only [addVec, scaleVec]
    grind
  | scale w d ih =>
    simp only [eval, ih]
    funext p
    simp only [scaleVec]
    grind

theorem eval_zeroVec {n m : Nat} (d : Term n m) {a b : Charge} :
    eval d (zeroVec : Vec n a b) = zeroVec := by
  have hz : scaleVec 0 (zeroVec : Vec n a b) = zeroVec := by
    funext p
    simp only [scaleVec, zeroVec]
    grind
  have h := eval_scaleVec d 0 (zeroVec : Vec n a b)
  rw [hz] at h
  rw [h]
  funext p
  simp only [scaleVec, zeroVec]
  grind

end Obelisk.Readings.Pairing.PairingIsing.Diagrams
