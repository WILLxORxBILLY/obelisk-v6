import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-!
# Temperley-Lieb generators on all charge-sector path spaces

Lean core only. **Stated choice:** packages the positioned `A₃` cup-cap compositions `e_i = cup_i ∘ cap_i` (`PairingIsingPathMaps`) as Temperley–Lieb generators at loop weight `δ`.

The generators are the existing positioned cup-cap operators. Their quadratic,
adjacent, and distant relations follow from the previously proved bubble,
snake, and disjoint-interchange identities, at every strand count.
-/

namespace ObeliskV6.Bridges.PairingTemperleyLieb

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams

def eTerm (n : Nat) (i : Fin (n + 1)) : Term (n + 2) (n + 2) :=
  .comp (.cup n i) (.cap n i)

def e {n : Nat} {a b : Charge} (i : Fin (n + 1)) (f : Vec (n + 2) a b) :
    Vec (n + 2) a b := cup i (cap i f)

theorem eval_eTerm (n : Nat) (i : Fin (n + 1)) {a b : Charge}
    (f : Vec (n + 2) a b) : eval (eTerm n i) f = e i f := rfl

theorem e_add {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f g : Vec (n + 2) a b) : e i (addVec f g) = addVec (e i f) (e i g) :=
  eval_addVec (eTerm n i) f g

theorem e_scale {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (z : Scalar) (f : Vec (n + 2) a b) : e i (scaleVec z f) = scaleVec z (e i f) :=
  eval_scaleVec (eTerm n i) z f

/-- The unnormalized TL generators satisfy e_i squared = delta e_i. -/
theorem e_square {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f : Vec (n + 2) a b) : e i (e i f) = scaleVec delta (e i f) := by
  simp only [e, PathRelations.bubble, cup_scale]

theorem e_adjacent_left {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f : Vec (n + 3) a b) :
    e i.castSucc (e i.succ (e i.castSucc f)) = e i.castSucc f := by
  simp only [e, PathRelations.snake_right, PathRelations.snake_left]

theorem e_adjacent_right {n : Nat} {a b : Charge} (i : Fin (n + 1))
    (f : Vec (n + 3) a b) :
    e i.succ (e i.castSucc (e i.succ f)) = e i.succ f := by
  simp only [e, PathRelations.snake_right, PathRelations.snake_left]

/-- Distant interchange in the cup-removal indexing chart. -/
theorem e_distant_chart {n : Nat} {a b : Charge} (i j : Fin (n + 1))
    (hij : i ≤ j) (f : Vec (n + 4) a b) :
    e (i.castAdd 2) (e j.succ.succ f) = e j.succ.succ (e (i.castAdd 2) f) := by
  simp only [e]
  rw [PathRelations.cap_cup_far_left i j hij,
    PathRelations.cup_cup i j hij,
    PathRelations.cap_cap i j hij,
    ← PathRelations.cap_cup_far_right i j hij]

/-- Every ordered pair of positions separated by at least one strand commutes. -/
theorem e_distant {n : Nat} {a b : Charge} (i j : Fin (n + 1))
    (hij : i.val + 2 ≤ j.val) (f : Vec (n + 2) a b) : e i (e j f) = e j (e i f) := by
  cases n with
  | zero => have hj := j.isLt; omega
  | succ n =>
    cases n with
    | zero => have hj := j.isLt; omega
    | succ n =>
      let i' : Fin (n + 1) := ⟨i.val, by have hj := j.isLt; omega⟩
      let j' : Fin (n + 1) := ⟨j.val - 2, by have hj := j.isLt; omega⟩
      have hi : i = i'.castAdd 2 := Fin.ext rfl
      have hj : j = j'.succ.succ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        dsimp [j']
        omega
      have hle : i' ≤ j' := by change i.val ≤ j.val - 2; omega
      rw [hi, hj]
      exact e_distant_chart i' j' hle f

end ObeliskV6.Bridges.PairingTemperleyLieb
