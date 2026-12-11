import Obelisk.Readings.Pairing.PairingIsingCharges

/-!
# Reading: cups and caps on every endpoint-charge sector

Lean core only. **This file adds one thing the invariants do not give:** positioned cup and cap
linear operators over `Scalar` acting on finite `A₃` charge-sector path vectors with both endpoint
charges retained. Vectors are exact `Scalar`-valued functions on finite `A₃` paths with both endpoint
charges retained. A cup inserts a two-step return at any path vertex; a cap
sums over its intermediate charge. The coefficients depend on the anchor
charge and use only delta and its exact inverse. These maps preserve both
external charges, including the sectors needed when diagrams are composed.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.PathMaps

open Scalar
open Charges

def zeroVec {n : Nat} {a b : Charge} : Vec n a b := fun _ => 0

def addVec {n : Nat} {a b : Charge} (f g : Vec n a b) : Vec n a b :=
  fun p => f p + g p

def scaleVec {n : Nat} {a b : Charge} (z : Scalar) (f : Vec n a b) : Vec n a b :=
  fun p => z * f p

/-- Insert a return at the initial charge; a nonreturning path has coefficient zero. -/
def cupHead {n : Nat} {a b : Charge} (f : Vec n a b) : Vec (n + 2) a b :=
  fun
  | .cons (b := _c) _ (.cons (b := d) _ p) =>
    if h : d = a then cupWeight a * f (h ▸ p) else 0

/-- Sum every possible initial two-step return, with its exact cap coefficient. -/
def capHead {n : Nat} {a b : Charge} (f : Vec (n + 2) a b) : Vec n a b :=
  fun p => capWeight a * neighborSum a
    (fun _c h => f (.cons h (.cons h.symm p)))

theorem cupHead_cons2 {n : Nat} {a b c d : Charge} (f : Vec n a d)
    (h : Edge a b) (k : Edge b c) (p : Path n c d) :
    cupHead f (.cons h (.cons k p)) =
      if heq : c = a then cupWeight a * f (heq ▸ p) else 0 := rfl

theorem capHead_apply {n : Nat} {a b : Charge} (f : Vec (n + 2) a b)
    (p : Path n a b) :
    capHead f p = capWeight a * neighborSum a
      (fun _c h => f (.cons h (.cons h.symm p))) := rfl

def cup : {n : Nat} → {a b : Charge} → Fin (n + 1) → Vec n a b → Vec (n + 2) a b
  | 0, _, _, _, f => cupHead f
  | _n + 1, _, _, i, f =>
    Fin.cases (cupHead f)
      (fun j p => match p with
        | .cons h q => cup j (fun r => f (.cons h r)) q) i

def cap : {n : Nat} → {a b : Charge} → Fin (n + 1) → Vec (n + 2) a b → Vec n a b
  | 0, _, _, _, f => capHead f
  | _n + 1, _, _, i, f =>
    Fin.cases (capHead f)
      (fun j p => match p with
        | .cons h q => cap j (fun r => f (.cons h r)) q) i

@[simp] theorem cup_zero {n : Nat} {a b : Charge} (f : Vec n a b) :
    cup (0 : Fin (n + 1)) f = cupHead f := by cases n <;> rfl

@[simp] theorem cap_zero {n : Nat} {a b : Charge} (f : Vec (n + 2) a b) :
    cap (0 : Fin (n + 1)) f = capHead f := by cases n <;> rfl

@[simp] theorem cup_succ {n : Nat} {a b c : Charge} (i : Fin (n + 1))
    (f : Vec (n + 1) a c) (h : Edge a b) (p : Path (n + 2) b c) :
    cup i.succ f (.cons h p) = cup i (fun q => f (.cons h q)) p := rfl

@[simp] theorem cap_succ {n : Nat} {a b c : Charge} (i : Fin (n + 1))
    (f : Vec (n + 3) a c) (h : Edge a b) (p : Path n b c) :
    cap i.succ f (.cons h p) = cap i (fun q => f (.cons h q)) p := rfl

@[simp] theorem cupHead_return {n : Nat} {a b c : Charge}
    (f : Vec n a c) (h : Edge a b) (p : Path n a c) :
    cupHead f (.cons h (.cons h.symm p)) = cupWeight a * f p := by
  simp [cupHead]

theorem cupHead_add {n : Nat} {a b : Charge} (f g : Vec n a b) :
    cupHead (addVec f g) = addVec (cupHead f) (cupHead g) := by
  funext p
  cases p with
  | cons h p =>
    cases p with
    | cons h' p =>
      simp only [cupHead, addVec]
      split <;> grind

theorem cupHead_scale {n : Nat} {a b : Charge} (z : Scalar) (f : Vec n a b) :
    cupHead (scaleVec z f) = scaleVec z (cupHead f) := by
  funext p
  cases p with
  | cons h p =>
    cases p with
    | cons h' p =>
      simp only [cupHead, scaleVec]
      split <;> grind

theorem capHead_add {n : Nat} {a b : Charge} (f g : Vec (n + 2) a b) :
    capHead (addVec f g) = addVec (capHead f) (capHead g) := by
  funext p
  simp only [capHead, addVec, neighborSum_add]
  grind

theorem capHead_scale {n : Nat} {a b : Charge} (z : Scalar)
    (f : Vec (n + 2) a b) :
    capHead (scaleVec z f) = scaleVec z (capHead f) := by
  funext p
  simp only [capHead, scaleVec, neighborSum_smul]
  grind

/-- Removing an inserted return produces exactly one loop factor. -/
theorem capHead_cupHead {n : Nat} {a b : Charge} (f : Vec n a b) :
    capHead (cupHead f) = scaleVec delta f := by
  funext p
  cases a <;> simp only [capHead, neighborSum, cupHead_return, capWeight, cupWeight,
    scaleVec]
  all_goals
    have hd := Scalar.inv_delta
    have ht := Scalar.twice_invDelta
    grind

theorem cup_add {n : Nat} {a b : Charge} (i : Fin (n + 1)) (f g : Vec n a b) :
    cup i (addVec f g) = addVec (cup i f) (cup i g) := by
  induction n generalizing a b with
  | zero =>
    exact cupHead_add f g
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact cupHead_add f g
    · funext p
      cases p with
      | cons h p =>
        exact congrFun
          (ih j (fun q => f (.cons h q)) (fun q => g (.cons h q))) p

theorem cup_scale {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (z : Scalar) (f : Vec n a b) :
    cup i (scaleVec z f) = scaleVec z (cup i f) := by
  induction n generalizing a b with
  | zero =>
    exact cupHead_scale z f
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact cupHead_scale z f
    · funext p
      cases p with
      | cons h p =>
        exact congrFun
          (ih j (fun q => f (.cons h q))) p

theorem cap_add {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f g : Vec (n + 2) a b) :
    cap i (addVec f g) = addVec (cap i f) (cap i g) := by
  induction n generalizing a b with
  | zero =>
    exact capHead_add f g
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact capHead_add f g
    · funext p
      cases p with
      | cons h p =>
        exact congrFun
          (ih j (fun q => f (.cons h q)) (fun q => g (.cons h q))) p

theorem cap_scale {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (z : Scalar) (f : Vec (n + 2) a b) :
    cap i (scaleVec z f) = scaleVec z (cap i f) := by
  induction n generalizing a b with
  | zero =>
    exact capHead_scale z f
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact capHead_scale z f
    · funext p
      cases p with
      | cons h p =>
        exact congrFun
          (ih j (fun q => f (.cons h q))) p

theorem cup_zeroVec {n : Nat} {a b : Charge} (i : Fin (n + 1)) :
    cup i (zeroVec : Vec n a b) = zeroVec := by
  have hz : scaleVec 0 (zeroVec : Vec n a b) = zeroVec := by
    funext p
    simp only [scaleVec, zeroVec]
    grind
  have h := cup_scale i 0 (zeroVec : Vec n a b)
  rw [hz] at h
  rw [h]
  funext p
  simp only [scaleVec, zeroVec]
  grind

theorem cap_zeroVec {n : Nat} {a b : Charge} (i : Fin (n + 1)) :
    cap i (zeroVec : Vec (n + 2) a b) = zeroVec := by
  have hz : scaleVec 0 (zeroVec : Vec (n + 2) a b) = zeroVec := by
    funext p
    simp only [scaleVec, zeroVec]
    grind
  have h := cap_scale i 0 (zeroVec : Vec (n + 2) a b)
  rw [hz] at h
  rw [h]
  funext p
  simp only [scaleVec, zeroVec]
  grind

end Obelisk.Readings.Pairing.PairingIsing.PathMaps
