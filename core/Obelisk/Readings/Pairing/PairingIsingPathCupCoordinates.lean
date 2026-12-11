import Obelisk.Readings.Pairing.PairingIsingPathMaps
import Obelisk.Readings.Pairing.PairingIsingPathCoordinates
import Obelisk.Readings.Pairing.PairingIsingCoordinates

/-!
# Reading: every cup position in the Boolean path coordinates

Lean core only. **This file adds nothing beyond `PairingIsingPathMaps` and
`PairingIsingPathCoordinates`:** it expresses every positioned `A₃` charge-sector cup in the
Boolean path coordinates declared there. The endpoint charges are arbitrary outer charges. Odd cups insert a free bit;
even cups repeat the outer charge at their anchor and multiply by delta.
The terminal even cup repeats the fixed right endpoint charge.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates

open Scalar Charges PathMaps PathCoordinates Coordinates

def outerPath (n : Nat) (a c : Bool) (x : Cube n) :
    Path (2 * (n + 1)) (outer a) (outer c) :=
  evenFrom n a c (Basis.ofCube n x)

def anchor {n : Nat} (a : Bool) (x : Cube n) (i : Fin (n + 1)) : Bool :=
  Fin.cases a x i

theorem outerPath_prepend (n : Nat) (a b c : Bool) (x : Cube n) :
    outerPath (n + 1) a c (Endpoint.prepend b x) =
      Path.cons (outerSigma a) (Path.cons (sigmaOuter b) (outerPath n b c x)) := by
  simp only [outerPath, Basis.ofCube, Endpoint.head_prepend, Endpoint.tail_prepend]
  rfl

theorem outerPath_head (n : Nat) (a c : Bool) (x : Cube n) :
    outerPath n a c x = Path.cons (outerSigma a) (evenTail n c (Basis.ofCube n x)) :=
  evenFrom_eq_cons n a c (Basis.ofCube n x)

theorem cup_even_zero (n : Nat) (a b c : Bool) (x : Cube n)
    (f : Vec (2 * (n + 1)) (outer a) (outer c)) :
    cup (0 : Fin (2 * (n + 1) + 1)) f
        (outerPath (n + 1) a c (Endpoint.prepend b x)) =
      if b = a then delta * f (outerPath n a c x) else 0 := by
  rw [outerPath_prepend, cup_zero]
  cases a <;> cases b <;> rfl

theorem cup_odd_zero (n : Nat) (a b c : Bool) (x : Cube n)
    (f : Vec (2 * (n + 1)) (outer a) (outer c)) :
    cup (⟨1, by omega⟩ : Fin (2 * (n + 1) + 1)) f
        (outerPath (n + 1) a c (Endpoint.prepend b x)) = f (outerPath n a c x) := by
  rw [outerPath_prepend, outerPath_head n b c x]
  change 1 * f (Path.cons (outerSigma a) (evenTail n c (Basis.ofCube n x))) =
    f (outerPath n a c x)
  have hf := congrArg f (outerPath_head n a c x)
  rw [hf]
  grind

/-- Every odd cup inserts an unconstrained internal outer charge. -/
theorem cup_odd_insert (n : Nat) (a c : Bool) (i : Fin (n + 1))
    (b : Bool) (x : Cube n) (f : Vec (2 * (n + 1)) (outer a) (outer c)) :
    cup (⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ : Fin (2 * (n + 1) + 1)) f
        (outerPath (n + 1) a c (insert i b x)) = f (outerPath n a c x) := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; have h := i.isLt; omega
    subst i
    simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, insert_zero] using
      cup_odd_zero 0 a b c x f
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, insert_zero] using
        cup_odd_zero (n + 1) a b c x f
    · have hx := Endpoint.prepend_head_tail x
      rw [← hx, insert_succ_prepend, outerPath_prepend, outerPath_prepend]
      change cup (⟨2 * j.val + 1, by have hj := j.isLt; omega⟩ :
          Fin (2 * (n + 1) + 1))
          (fun p => f (Path.cons (outerSigma a)
            (Path.cons (sigmaOuter (Endpoint.head x)) p)))
          (outerPath (n + 1) (Endpoint.head x) c (insert j b (Endpoint.tail x))) =
        f (Path.cons (outerSigma a) (Path.cons (sigmaOuter (Endpoint.head x))
          (outerPath n (Endpoint.head x) c (Endpoint.tail x))))
      exact ih (Endpoint.head x) j (Endpoint.tail x) _

/-- Every interior even cup repeats its preceding outer charge. -/
theorem cup_even_insert (n : Nat) (a c : Bool) (i : Fin (n + 1))
    (b : Bool) (x : Cube n) (f : Vec (2 * (n + 1)) (outer a) (outer c)) :
    cup (⟨2 * i.val, by have hi := i.isLt; omega⟩ : Fin (2 * (n + 1) + 1)) f
        (outerPath (n + 1) a c (insert i b x)) =
      if b = anchor a x i then delta * f (outerPath n a c x) else 0 := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; have h := i.isLt; omega
    subst i
    change cup (0 : Fin 3) f (outerPath 1 a c (insert (0 : Fin 1) b x)) =
      if b = a then delta * f (outerPath 0 a c x) else 0
    rw [insert_zero]
    exact cup_even_zero 0 a b c x f
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change cup (0 : Fin (2 * (n + 2) + 1)) f
        (outerPath (n + 2) a c (insert (0 : Fin (n + 2)) b x)) =
        if b = a then delta * f (outerPath (n + 1) a c x) else 0
      rw [insert_zero]
      exact cup_even_zero (n + 1) a b c x f
    · have hx := Endpoint.prepend_head_tail x
      rw [← hx, insert_succ_prepend, outerPath_prepend, outerPath_prepend]
      change cup (⟨2 * j.val, by have hj := j.isLt; omega⟩ :
          Fin (2 * (n + 1) + 1))
          (fun p => f (Path.cons (outerSigma a)
            (Path.cons (sigmaOuter (Endpoint.head x)) p)))
          (outerPath (n + 1) (Endpoint.head x) c (insert j b (Endpoint.tail x))) =
        if b = anchor (Endpoint.head x) (Endpoint.tail x) j then
          delta * f (Path.cons (outerSigma a) (Path.cons (sigmaOuter (Endpoint.head x))
            (outerPath n (Endpoint.head x) c (Endpoint.tail x)))) else 0
      exact ih (Endpoint.head x) j (Endpoint.tail x) _

/-- The final even cup repeats the fixed right endpoint charge. -/
theorem cup_last_insert (n : Nat) (a b c : Bool) (x : Cube n)
    (f : Vec (2 * (n + 1)) (outer a) (outer c)) :
    cup (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 1)) f
        (outerPath (n + 1) a c (insert (⟨n, by omega⟩ : Fin (n + 1)) b x)) =
      if b = c then delta * f (outerPath n a c x) else 0 := by
  induction n generalizing a with
  | zero =>
    change cup (⟨2, by decide⟩ : Fin 3) f
      (outerPath 1 a c (insert (0 : Fin 1) b x)) =
      if b = c then delta * f (outerPath 0 a c x) else 0
    rw [insert_zero, outerPath_prepend]
    cases a <;> cases b <;> cases c <;> rfl
  | succ n ih =>
    have hx := Endpoint.prepend_head_tail x
    rw [← hx]
    have hi : (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) =
        (⟨n, by omega⟩ : Fin (n + 1)).succ := rfl
    rw [hi, insert_succ_prepend, outerPath_prepend, outerPath_prepend]
    change cup (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 1))
        (fun p => f (Path.cons (outerSigma a)
          (Path.cons (sigmaOuter (Endpoint.head x)) p)))
        (outerPath (n + 1) (Endpoint.head x) c
          (insert (⟨n, by omega⟩ : Fin (n + 1)) b (Endpoint.tail x))) =
      if b = c then delta * f (Path.cons (outerSigma a)
        (Path.cons (sigmaOuter (Endpoint.head x))
          (outerPath n (Endpoint.head x) c (Endpoint.tail x)))) else 0
    exact ih (Endpoint.head x) (Endpoint.tail x) _

end Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates
