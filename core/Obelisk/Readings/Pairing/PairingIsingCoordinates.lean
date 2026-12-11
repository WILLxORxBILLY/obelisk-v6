import Obelisk.Readings.Pairing.PairingIsingEndpoints

/-!
# Reading: arbitrary-coordinate insertion and the exact Boolean-cube sum

Lean core only. **This file adds one thing the invariants do not give:** arbitrary-slot bit
insertion and finite summation (`cubeSum`) on the ordered Boolean-cube state space of
`PairingIsing`. The coordinate convention is the ordered Boolean cube already used in
PairingIsing. Insertion leaves earlier coordinates fixed and shifts later
coordinates by one. The finite sum is the existing Endpoint.cubeSum.
No reindexing or finite-sum identity is assumed.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Coordinates

open Endpoint

variable {n : Nat}

/-- Insert a bit at the specified position in the ordered cube. -/
def insert (i : Fin (n + 1)) (b : Bool) (x : Cube n) : Cube (n + 1) :=
  fun j =>
    if hlt : j.val < i.val then
      x ⟨j.val, by have _hi := i.isLt; omega⟩
    else if heq : j.val = i.val then b
    else x ⟨j.val - 1, by have _hj := j.isLt; omega⟩

/-- Read the coordinate that insertion creates. -/
def read (i : Fin (n + 1)) (y : Cube (n + 1)) : Bool := y i

/-- Remove a coordinate and close the one-coordinate gap. -/
def remove (i : Fin (n + 1)) (y : Cube (n + 1)) : Cube n :=
  fun j =>
    if hlt : j.val < i.val then
      y ⟨j.val, by have _hj := j.isLt; omega⟩
    else y ⟨j.val + 1, by have _hj := j.isLt; omega⟩

theorem insert_apply (i : Fin (n + 1)) (b : Bool) (x : Cube n)
    (j : Fin (n + 1)) :
    insert i b x j =
      if hlt : j.val < i.val then
        x ⟨j.val, by have _hi := i.isLt; omega⟩
      else if heq : j.val = i.val then b
      else x ⟨j.val - 1, by have _hj := j.isLt; omega⟩ := rfl

theorem insert_before (i : Fin (n + 1)) (b : Bool) (x : Cube n)
    (j : Fin (n + 1)) (h : j.val < i.val) :
    insert i b x j = x ⟨j.val, by have _hi := i.isLt; omega⟩ := by
  simp only [insert, dite_eq_left h]

@[simp] theorem insert_at (i : Fin (n + 1)) (b : Bool) (x : Cube n) :
    insert i b x i = b := by
  simp [insert]

theorem insert_after (i : Fin (n + 1)) (b : Bool) (x : Cube n)
    (j : Fin (n + 1)) (h : i.val < j.val) :
    insert i b x j = x ⟨j.val - 1, by have _hj := j.isLt; omega⟩ := by
  have hlt : ¬ j.val < i.val := by omega
  have heq : j.val ≠ i.val := by omega
  simp only [insert, dite_eq_right hlt, dite_eq_right heq]

@[simp] theorem read_insert (i : Fin (n + 1)) (b : Bool) (x : Cube n) :
    read i (insert i b x) = b := by
  exact insert_at i b x

@[simp] theorem remove_insert (i : Fin (n + 1)) (b : Bool) (x : Cube n) :
    remove i (insert i b x) = x := by
  funext j
  by_cases hlt : j.val < i.val
  · simp [remove, insert, hlt]
  · have hnext : ¬ j.val + 1 < i.val := by omega
    have hne : j.val + 1 ≠ i.val := by omega
    simp [remove, insert, hlt, hnext, hne]

theorem insert_read_remove (i : Fin (n + 1)) (y : Cube (n + 1)) :
    insert i (read i y) (remove i y) = y := by
  funext j
  by_cases hlt : j.val < i.val
  · simp [insert, remove, hlt]
  · by_cases heq : j.val = i.val
    · have hji : j = i := Fin.ext heq
      subst j
      simp [read]
    · have hafter : ¬ j.val - 1 < i.val := by omega
      have hback : j.val - 1 + 1 = j.val := by omega
      simp [insert, remove, hlt, heq, hafter, hback]

theorem prepend_apply (b : Bool) (x : Cube n) (j : Fin (n + 1)) :
    prepend b x j =
      if hz : j.val = 0 then b
      else x ⟨j.val - 1, by have _hj := j.isLt; omega⟩ := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [prepend]
  · simp [prepend, Fin.val_succ]

@[simp] theorem insert_zero (b : Bool) (x : Cube n) :
    insert (0 : Fin (n + 1)) b x = prepend b x := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [insert, prepend]
  · simp [insert, prepend, Fin.val_succ]

/-- Inserting after a leading bit commutes with prepending that bit. -/
theorem insert_succ_prepend (i : Fin (n + 1)) (b a : Bool) (x : Cube n) :
    insert i.succ b (prepend a x) = prepend a (insert i b x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hpos : 0 < i.val + 1 := by omega
    simp [insert, prepend, Fin.val_succ, hpos]
  · simp only [prepend, Fin.cases_succ]
    by_cases hlt : k.val < i.val
    · have hlt' : k.val + 1 < i.val + 1 := by omega
      simp only [insert, Fin.val_succ, dite_eq_left hlt, dite_eq_left hlt']
      rfl
    · have hlt' : ¬ k.val + 1 < i.val + 1 := by omega
      by_cases heq : k.val = i.val
      · have heq' : k.val + 1 = i.val + 1 := by omega
        simp only [insert, Fin.val_succ, dite_eq_right hlt, dite_eq_right hlt',
          dite_eq_left heq, dite_eq_left heq']
      · have heq' : k.val + 1 ≠ i.val + 1 := by omega
        have hkpos : k.val ≠ 0 := by omega
        simp only [insert, Fin.val_succ, dite_eq_right hlt, dite_eq_right hlt',
          dite_eq_right heq, dite_eq_right heq', Nat.add_sub_cancel]
        change prepend a x ⟨k.val, _⟩ = _
        rw [prepend_apply]
        simp only [dite_eq_right hkpos]

/-- Exact decomposition of the existing sum into either value of any coordinate. -/
theorem cubeSum_insert (i : Fin (n + 1)) (f : QState (n + 1)) :
    cubeSum (n + 1) f =
      cubeSum n (fun x => f (insert i false x)) +
      cubeSum n (fun x => f (insert i true x)) := by
  induction n with
  | zero =>
    have hi : i = 0 := by
      apply Fin.ext
      have h := i.isLt
      omega
    subst i
    simp only [insert_zero, cubeSum]
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [insert_zero, cubeSum]
    · have hfalse := ih k (fun y => f (prepend false y))
      have htrue := ih k (fun y => f (prepend true y))
      change cubeSum (n + 1) (fun y => f (prepend false y)) +
        cubeSum (n + 1) (fun y => f (prepend true y)) = _
      rw [hfalse, htrue]
      simp only [cubeSum, insert_succ_prepend]
      grind

end Obelisk.Readings.Pairing.PairingIsing.Coordinates
