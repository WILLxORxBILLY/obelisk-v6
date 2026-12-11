import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-!
# Adding an exterior identity strand

Lean core only. **Stated choice:** left and right exterior identity-strand padding endofunctors on `PairingIsingDiagramSyntax`.

Left and right padding are defined on the independent cup-cap syntax. Both
preserve its defining relations. Left padding also agrees with restriction
to each initial edge of the concrete charge-path action.
-/

namespace ObeliskV6.Bridges.PairingDiagramShift

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams

def shift : {n m : Nat} → Term n m → Term (n + 1) (m + 1)
  | _, _, .identity n => .identity (n + 1)
  | _, _, .cup n i => .cup (n + 1) i.succ
  | _, _, .cap n i => .cap (n + 1) i.succ
  | _, _, .comp d e => .comp (shift d) (shift e)
  | _, _, .zero n m => .zero (n + 1) (m + 1)
  | _, _, .add d e => .add (shift d) (shift e)
  | _, _, .scale z d => .scale z (shift d)

def rightShift : {n m : Nat} → Term n m → Term (n + 1) (m + 1)
  | _, _, .identity n => .identity (n + 1)
  | _, _, .cup n i => .cup (n + 1) i.castSucc
  | _, _, .cap n i => .cap (n + 1) i.castSucc
  | _, _, .comp d e => .comp (rightShift d) (rightShift e)
  | _, _, .zero n m => .zero (n + 1) (m + 1)
  | _, _, .add d e => .add (rightShift d) (rightShift e)
  | _, _, .scale z d => .scale z (rightShift d)

theorem shift_related {n m : Nat} {d e : Term n m} (h : Related d e) :
    Related (shift d) (shift e) := by
  induction h with
  | refl d => exact Related.refl _
  | symm h ih => exact Related.symm ih
  | trans h k ih ik => exact Related.trans ih ik
  | comp_congr h k ih ik => exact Related.comp_congr ih ik
  | add_congr h k ih ik => exact Related.add_congr ih ik
  | scale_congr z h ih => exact Related.scale_congr z ih
  | comp_assoc d e f => exact Related.comp_assoc _ _ _
  | identity_left d => exact Related.identity_left _
  | identity_right d => exact Related.identity_right _
  | add_assoc d e f => exact Related.add_assoc _ _ _
  | add_comm d e => exact Related.add_comm _ _
  | zero_add d => exact Related.zero_add _
  | scale_one d => exact Related.scale_one _
  | scale_zero d => exact Related.scale_zero _
  | scale_zero_term z => exact Related.scale_zero_term z
  | scale_scale z w d => exact Related.scale_scale z w _
  | scale_add z d e => exact Related.scale_add z _ _
  | add_scale z w d => exact Related.add_scale z w _
  | comp_add_left d e f => exact Related.comp_add_left _ _ _
  | comp_add_right d e f => exact Related.comp_add_right _ _ _
  | comp_scale_left z d e => exact Related.comp_scale_left z _ _
  | comp_scale_right z d e => exact Related.comp_scale_right z _ _
  | comp_zero_left d => exact Related.comp_zero_left _
  | comp_zero_right d => exact Related.comp_zero_right _
  | bubble n i => exact Related.bubble (n + 1) i.succ
  | snake_right n i => exact Related.snake_right (n + 1) i.succ
  | snake_left n i => exact Related.snake_left (n + 1) i.succ
  | cup_cup n i j hij => exact Related.cup_cup (n + 1) i.succ j.succ (Nat.succ_le_succ hij)
  | cap_cap n i j hij => exact Related.cap_cap (n + 1) i.succ j.succ (Nat.succ_le_succ hij)
  | mixed_right n i j hij => exact Related.mixed_right (n + 1) i.succ j.succ (Nat.succ_le_succ hij)
  | mixed_left n i j hij => exact Related.mixed_left (n + 1) i.succ j.succ (Nat.succ_le_succ hij)

theorem rightShift_related {n m : Nat} {d e : Term n m} (h : Related d e) :
    Related (rightShift d) (rightShift e) := by
  induction h with
  | refl d => exact Related.refl _
  | symm h ih => exact Related.symm ih
  | trans h k ih ik => exact Related.trans ih ik
  | comp_congr h k ih ik => exact Related.comp_congr ih ik
  | add_congr h k ih ik => exact Related.add_congr ih ik
  | scale_congr z h ih => exact Related.scale_congr z ih
  | comp_assoc d e f => exact Related.comp_assoc _ _ _
  | identity_left d => exact Related.identity_left _
  | identity_right d => exact Related.identity_right _
  | add_assoc d e f => exact Related.add_assoc _ _ _
  | add_comm d e => exact Related.add_comm _ _
  | zero_add d => exact Related.zero_add _
  | scale_one d => exact Related.scale_one _
  | scale_zero d => exact Related.scale_zero _
  | scale_zero_term z => exact Related.scale_zero_term z
  | scale_scale z w d => exact Related.scale_scale z w _
  | scale_add z d e => exact Related.scale_add z _ _
  | add_scale z w d => exact Related.add_scale z w _
  | comp_add_left d e f => exact Related.comp_add_left _ _ _
  | comp_add_right d e f => exact Related.comp_add_right _ _ _
  | comp_scale_left z d e => exact Related.comp_scale_left z _ _
  | comp_scale_right z d e => exact Related.comp_scale_right z _ _
  | comp_zero_left d => exact Related.comp_zero_left _
  | comp_zero_right d => exact Related.comp_zero_right _
  | bubble n i => exact Related.bubble (n + 1) i.castSucc
  | snake_right n i => exact Related.snake_right (n + 1) i.castSucc
  | snake_left n i => exact Related.snake_left (n + 1) i.castSucc
  | cup_cup n i j hij => exact Related.cup_cup (n + 1) i.castSucc j.castSucc hij
  | cap_cap n i j hij => exact Related.cap_cap (n + 1) i.castSucc j.castSucc hij
  | mixed_right n i j hij => exact Related.mixed_right (n + 1) i.castSucc j.castSucc hij
  | mixed_left n i j hij => exact Related.mixed_left (n + 1) i.castSucc j.castSucc hij

theorem shift_eval_cons {n m : Nat} (d : Term n m)
    {a b c : Charge} (f : Vec (n + 1) a c) (h : Edge a b) (p : Path m b c) :
    eval (shift d) f (.cons h p) = eval d (fun q => f (.cons h q)) p := by
  induction d generalizing a b c with
  | identity n => rfl
  | cup n i => exact cup_succ i f h p
  | cap n i => exact cap_succ i f h p
  | comp d e ihd ihe =>
    simp only [shift, eval]
    rw [ihd]
    have he : (fun q => eval (shift e) f (.cons h q)) =
        eval e (fun q => f (.cons h q)) := by
      funext q
      exact ihe f h q
    rw [he]
  | zero n m => rfl
  | add d e ihd ihe =>
    simp only [shift, eval, addVec, ihd, ihe]
  | scale z d ih =>
    simp only [shift, eval, scaleVec, ih]

theorem shift_eval_zero {n m : Nat} (d : Term n m)
    (h : ∀ (a b : Charge) (f : Vec n a b), eval d f = zeroVec)
    {a b : Charge} (f : Vec (n + 1) a b) : eval (shift d) f = zeroVec := by
  funext p
  cases p with
  | cons e p =>
    rw [shift_eval_cons]
    exact congrFun (h _ _ _) p

end ObeliskV6.Bridges.PairingDiagramShift
