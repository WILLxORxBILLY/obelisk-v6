import Obelisk.Readings.Pairing.PairingIsing
import Obelisk.Readings.Pairing.PairingIsingScalar

/-!
# Reading: exact normalization at delta squared equal to two

Lean core only. **This file adds one thing the invariants do not give:** the normalized
`Scalar`-valued Ising Temperley–Lieb generators (`e_i² = δ e_i`, `e_i e_{i±1} e_i = e_i`) acting
on `Scalar`-valued functions on the concrete Boolean cube, at every finite size.
No Gram, positivity, faithfulness, or operational reconstruction conclusion is
assumed in their definitions or in the proofs of the local composition laws.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Exact

open Scalar

abbrev State (n : Nat) := Cube n → Scalar
abbrev Operator (n : Nat) := State n → State n

def smul {n : Nat} (a : Scalar) (f : State n) : State n :=
  fun x => a * f x

def add {n : Nat} (f g : State n) : State n :=
  fun x => f x + g x

def sign {n : Nat} : Generator n → Operator n
  | .inl j => fun f x => f (flip j x)
  | .inr k => fun f x => ofRat (bondSign k x) * f x

def T {n : Nat} (i : Generator n) : Operator n :=
  fun f x => f x + sign i f x

private theorem scalarBond_square {n : Nat}
    (k : Fin (n + 1)) (x : Cube n) :
    ofRat (bondSign k x) * ofRat (bondSign k x) = 1 := by
  have h := congrArg ofRat (bondSign_square k x)
  simpa only [ofRat_mul, ofRat_one] using h

private theorem scalarBond_flip_incident {n : Nat}
    (j : Fin n) (k : Fin (n + 1)) (x : Cube n)
    (h : Incident j k) :
    ofRat (bondSign k (flip j x)) = -(ofRat (bondSign k x)) := by
  rw [bondSign_flip, ite_eq_left h, ofRat_neg]

private theorem scalarBond_flip_distant {n : Nat}
    (j : Fin n) (k : Fin (n + 1)) (x : Cube n)
    (h : ¬ Incident j k) :
    ofRat (bondSign k (flip j x)) = ofRat (bondSign k x) := by
  rw [bondSign_flip, ite_eq_right h]

theorem T_add {n : Nat} (i : Generator n) (f g : State n) :
    T i (add f g) = add (T i f) (T i g) := by
  funext x
  cases i <;> simp only [T, sign, add] <;> grind

theorem T_smul {n : Nat} (i : Generator n) (a : Scalar) (f : State n) :
    T i (smul a f) = smul a (T i f) := by
  funext x
  cases i <;> simp only [T, sign, smul] <;> grind

theorem T_square {n : Nat} (i : Generator n) (f : State n) :
    T i (T i f) = smul 2 (T i f) := by
  funext x
  cases i with
  | inl j =>
    simp only [T, sign, smul, flip_flip]
    grind
  | inr k =>
    have hs := scalarBond_square k x
    simp only [T, sign, smul]
    grind

theorem T_adjacent {n : Nat} (i j : Generator n)
    (h : Adjacent i j) (f : State n) :
    T i (T j (T i f)) = smul 2 (T i f) := by
  cases i with
  | inl a =>
    cases j with
    | inl b => cases h
    | inr b =>
      have hi : Incident a b := h
      funext x
      have hs := scalarBond_square b x
      have ha := scalarBond_flip_incident a b x hi
      simp only [T, sign, smul, flip_flip]
      grind
  | inr a =>
    cases j with
    | inl b =>
      have hi : Incident b a := h
      funext x
      have hs := scalarBond_square a x
      have ha := scalarBond_flip_incident b a x hi
      simp only [T, sign, smul]
      grind
    | inr b => cases h

theorem T_distant {n : Nat} (i j : Generator n)
    (h : ¬ Adjacent i j) (f : State n) :
    T i (T j f) = T j (T i f) := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      funext x
      have hf := flip_commute b a x
      simp only [T, sign]
      grind
    | inr b =>
      have hi : ¬ Incident a b := h
      funext x
      have hc := scalarBond_flip_distant a b x hi
      simp only [T, sign]
      grind
  | inr a =>
    cases j with
    | inl b =>
      have hi : ¬ Incident b a := h
      funext x
      have hc := scalarBond_flip_distant b a x hi
      simp only [T, sign]
      grind
    | inr b =>
      funext x
      simp only [T, sign]
      grind

/-- The concrete Ising generator e_i = (I + S_i) / delta. -/
def e {n : Nat} (i : Generator n) : Operator n :=
  fun f => smul invDelta (T i f)

theorem e_add {n : Nat} (i : Generator n) (f g : State n) :
    e i (add f g) = add (e i f) (e i g) := by
  unfold e
  rw [T_add]
  funext x
  simp only [smul, add]
  grind

theorem e_smul {n : Nat} (i : Generator n) (a : Scalar) (f : State n) :
    e i (smul a f) = smul a (e i f) := by
  unfold e
  rw [T_smul]
  funext x
  simp only [smul]
  grind

/-- Exact square relation, including the zero-bit boundary case. -/
theorem ising_square {n : Nat} (i : Generator n) (f : State n) :
    e i (e i f) = smul delta (e i f) := by
  simp only [e, T_smul, T_square]
  funext x
  simp only [smul]
  have h₁ := invDelta_square
  have h₂ := delta_inv
  grind

/-- Exact adjacent composition, in both directions along the generator line. -/
theorem ising_adjacent {n : Nat} (i j : Generator n)
    (h : Adjacent i j) (f : State n) :
    e i (e j (e i f)) = e i f := by
  simp only [e, T_smul, T_adjacent i j h]
  funext x
  simp only [smul]
  have hc := invDelta_cube
  grind

theorem ising_distant {n : Nat} (i j : Generator n)
    (h : ¬ Adjacent i j) (f : State n) :
    e i (e j f) = e j (e i f) := by
  simp only [e, T_smul, T_distant i j h]

theorem ising_adjacent_positions {n : Nat} (i j : Generator n)
    (h : position i + 1 = position j ∨ position j + 1 = position i)
    (f : State n) :
    e i (e j (e i f)) = e i f := by
  exact ising_adjacent i j ((adjacent_iff_positions i j).mpr h) f

theorem ising_distant_positions {n : Nat} (i j : Generator n)
    (h₁ : position i + 1 ≠ position j)
    (h₂ : position j + 1 ≠ position i) (f : State n) :
    e i (e j f) = e j (e i f) := by
  apply ising_distant i j
  intro h
  have hp := (adjacent_iff_positions i j).mp h
  cases hp with
  | inl hp => exact h₁ hp
  | inr hp => exact h₂ hp

/-- Projection obtained from e_i by one more division by delta. -/
def projector {n : Nat} (i : Generator n) : Operator n :=
  fun f => smul invDelta (e i f)

theorem projector_idempotent {n : Nat} (i : Generator n) (f : State n) :
    projector i (projector i f) = projector i f := by
  simp only [projector, e_smul, ising_square]
  funext x
  simp only [smul]
  have hi := inv_delta
  grind

end Obelisk.Readings.Pairing.PairingIsing.Exact
