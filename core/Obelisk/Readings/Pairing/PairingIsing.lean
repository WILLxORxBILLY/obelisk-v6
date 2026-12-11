import Std
import Lean

/-!
# Reading: rational Ising operators at every finite size

Lean core only. **This file adds one thing the invariants do not give:** the unnormalized rational
Ising operator algebra `T_i = I + S_i` acting on `ℚ`-valued functions on `n` Boolean coordinates.
Concrete rational functions on `n` Boolean coordinates carry the unnormalized
Ising generators T = I + S. They obey T_i^2 = 2 T_i, the adjacent sandwich
T_i T_j T_i = 2 T_i, and distant commutation.

The order is Z(0), X(0), Z(1), ..., X(n-1), Z(n). Both outside bits are
fixed false. The zero-bit case has one generator, twice the identity.
No rational square root or positivity hypothesis is introduced.
-/

namespace Obelisk.Readings.Pairing.PairingIsing

abbrev Cube (n : Nat) := Fin n → Bool
abbrev State (n : Nat) := Cube n → Rat
abbrev Operator (n : Nat) := State n → State n
abbrev Generator (n : Nat) := Sum (Fin n) (Fin (n + 1))

def addState {n : Nat} (f g : State n) : State n :=
  fun x => f x + g x

def scaleState {n : Nat} (a : Rat) (f : State n) : State n :=
  fun x => a * f x

def compose {n : Nat} (A B : Operator n) : Operator n :=
  fun f => A (B f)

def scaleOperator {n : Nat} (a : Rat) (A : Operator n) : Operator n :=
  fun f => scaleState a (A f)

def identity {n : Nat} : Operator n := fun f => f

theorem compose_assoc {n : Nat} (A B C : Operator n) :
    compose (compose A B) C = compose A (compose B C) := by
  rfl

theorem identity_compose {n : Nat} (A : Operator n) :
    compose identity A = A := by rfl

theorem compose_identity {n : Nat} (A : Operator n) :
    compose A identity = A := by rfl

def flip {n : Nat} (j : Fin n) (x : Cube n) : Cube n :=
  fun k => if k = j then !(x k) else x k

@[simp] theorem flip_flip {n : Nat} (j : Fin n) (x : Cube n) :
    flip j (flip j x) = x := by
  funext k
  by_cases h : k = j <;> simp [flip, h]

theorem flip_commute {n : Nat} (j k : Fin n) (x : Cube n) :
    flip j (flip k x) = flip k (flip j x) := by
  funext a
  by_cases h : a = j
  · by_cases h' : a = k
    · simp only [flip, ite_eq_left h, ite_eq_left h', Bool.not_not]
    · simp only [flip, ite_eq_left h, ite_eq_right h']
  · by_cases h' : a = k
    · simp only [flip, ite_eq_right h, ite_eq_left h']
    · simp only [flip, ite_eq_right h, ite_eq_right h']

theorem flip_eq_iff {n : Nat} (j : Fin n) (x y : Cube n) :
    flip j x = y ↔ x = flip j y := by
  constructor
  · intro h
    rw [← h, flip_flip]
  · intro h
    rw [h, flip_flip]

private def boolSign (b : Bool) : Rat :=
  if b then -1 else 1

private theorem boolSign_not (b : Bool) :
    boolSign (!b) = -(boolSign b) := by
  cases b <;> decide

private theorem boolSign_square (b : Bool) :
    boolSign b * boolSign b = 1 := by
  cases b <;> simp only [boolSign] <;> grind

private def coordinateSign {n : Nat} (x : Cube n) (k : Nat) : Rat :=
  if h : k < n then boolSign (x ⟨k, h⟩) else 1

private theorem coordinateSign_square {n : Nat} (x : Cube n) (k : Nat) :
    coordinateSign x k * coordinateSign x k = 1 := by
  by_cases h : k < n
  · simp only [coordinateSign, dite_eq_left h]
    exact boolSign_square (x ⟨k, h⟩)
  · simp only [coordinateSign, dite_eq_right h]
    grind

private theorem coordinateSign_flip {n : Nat}
    (j : Fin n) (x : Cube n) (k : Nat) :
    coordinateSign (flip j x) k =
      if k = j.val then -(coordinateSign x k) else coordinateSign x k := by
  by_cases h : k < n
  · by_cases hj : k = j.val
    · have hfin : (⟨k, h⟩ : Fin n) = j := Fin.ext hj
      simp only [coordinateSign, dite_eq_left h, flip, ite_eq_left hfin, ite_eq_left hj]
      exact boolSign_not (x ⟨k, h⟩)
    · have hfin : (⟨k, h⟩ : Fin n) ≠ j := by
        intro he
        exact hj (congrArg Fin.val he)
      simp only [coordinateSign, dite_eq_left h, flip, ite_eq_right hfin, ite_eq_right hj]
  · have hj : k ≠ j.val := by
      have hjlt := j.isLt
      omega
    simp only [coordinateSign, dite_eq_right h, ite_eq_right hj]

def bondSign {n : Nat} (k : Fin (n + 1)) (x : Cube n) : Rat :=
  (if k.val = 0 then 1 else coordinateSign x (k.val - 1)) *
    coordinateSign x k.val

theorem bondSign_square {n : Nat} (k : Fin (n + 1)) (x : Cube n) :
    bondSign k x * bondSign k x = 1 := by
  have hright := coordinateSign_square x k.val
  by_cases hk : k.val = 0
  · simp only [bondSign, ite_eq_left hk]
    grind
  · have hleft := coordinateSign_square x (k.val - 1)
    simp only [bondSign, ite_eq_right hk]
    grind

def Incident {n : Nat} (j : Fin n) (k : Fin (n + 1)) : Prop :=
  j.val = k.val ∨ j.val + 1 = k.val

instance instDecidableIncident {n : Nat} (j : Fin n) (k : Fin (n + 1)) :
    Decidable (Incident j k) := by
  unfold Incident
  infer_instance

theorem bondSign_flip {n : Nat}
    (j : Fin n) (k : Fin (n + 1)) (x : Cube n) :
    bondSign k (flip j x) =
      if Incident j k then -(bondSign k x) else bondSign k x := by
  by_cases hk : k.val = 0
  · by_cases hr : k.val = j.val
    · have hi : Incident j k := Or.inl hr.symm
      simp only [bondSign, ite_eq_left hk, coordinateSign_flip,
        ite_eq_left hr, ite_eq_left hi]
      grind
    · have hi : ¬ Incident j k := by
        intro hi
        cases hi with
        | inl he => exact hr he.symm
        | inr he => omega
      simp only [bondSign, ite_eq_left hk, coordinateSign_flip,
        ite_eq_right hr, ite_eq_right hi]
  · by_cases hl : k.val - 1 = j.val
    · by_cases hr : k.val = j.val
      · omega
      · have hi : Incident j k := Or.inr (by omega)
        simp only [bondSign, ite_eq_right hk, coordinateSign_flip,
          ite_eq_left hl, ite_eq_right hr, ite_eq_left hi]
        grind
    · by_cases hr : k.val = j.val
      · have hi : Incident j k := Or.inl hr.symm
        simp only [bondSign, ite_eq_right hk, coordinateSign_flip,
          ite_eq_right hl, ite_eq_left hr, ite_eq_left hi]
        grind
      · have hi : ¬ Incident j k := by
          intro hi
          cases hi with
          | inl he => exact hr he.symm
          | inr he =>
            apply hl
            omega
        simp only [bondSign, ite_eq_right hk, coordinateSign_flip,
          ite_eq_right hl, ite_eq_right hr, ite_eq_right hi]

def X {n : Nat} (j : Fin n) : Operator n :=
  fun f x => f (flip j x)

def Z {n : Nat} (k : Fin (n + 1)) : Operator n :=
  fun f x => bondSign k x * f x

def sign {n : Nat} : Generator n → Operator n
  | .inl j => X j
  | .inr k => Z k

def T {n : Nat} (i : Generator n) : Operator n :=
  fun f x => f x + sign i f x

def Adjacent {n : Nat} : Generator n → Generator n → Prop
  | .inl j, .inr k => Incident j k
  | .inr k, .inl j => Incident j k
  | _, _ => False

def position {n : Nat} : Generator n → Nat
  | .inl j => 2 * j.val + 1
  | .inr k => 2 * k.val

theorem position_lt {n : Nat} (i : Generator n) :
    position i < 2 * n + 1 := by
  cases i with
  | inl j =>
    have hj := j.isLt
    simp only [position]
    omega
  | inr k =>
    have hk := k.isLt
    simp only [position]
    omega

theorem position_complete {n : Nat} (p : Nat) (hp : p < 2 * n + 1) :
    ∃ i : Generator n, position i = p := by
  by_cases h : p % 2 = 0
  · refine ⟨.inr ⟨p / 2, by omega⟩, ?_⟩
    simp only [position]
    omega
  · refine ⟨.inl ⟨p / 2, by omega⟩, ?_⟩
    simp only [position]
    omega

theorem position_injective {n : Nat} :
    Function.Injective (@position n) := by
  intro i j h
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      simp only [position] at h
      have hab : a = b := Fin.ext (by omega)
      cases hab
      rfl
    | inr b =>
      simp only [position] at h
      omega
  | inr a =>
    cases j with
    | inl b =>
      simp only [position] at h
      omega
    | inr b =>
      simp only [position] at h
      have hab : a = b := Fin.ext (by omega)
      cases hab
      rfl

theorem adjacent_iff_positions {n : Nat} (i j : Generator n) :
    Adjacent i j ↔
      position i + 1 = position j ∨ position j + 1 = position i := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change False ↔
        (2 * a.val + 1) + 1 = 2 * b.val + 1 ∨
          (2 * b.val + 1) + 1 = 2 * a.val + 1
      constructor
      · intro h
        exact False.elim h
      · intro h
        cases h with
        | inl h => omega
        | inr h => omega
    | inr b =>
      change (a.val = b.val ∨ a.val + 1 = b.val) ↔
        (2 * a.val + 1) + 1 = 2 * b.val ∨
          2 * b.val + 1 = 2 * a.val + 1
      constructor <;> intro h <;> omega
  | inr a =>
    cases j with
    | inl b =>
      change (b.val = a.val ∨ b.val + 1 = a.val) ↔
        2 * a.val + 1 = 2 * b.val + 1 ∨
          (2 * b.val + 1) + 1 = 2 * a.val
      constructor <;> intro h <;> omega
    | inr b =>
      change False ↔
        2 * a.val + 1 = 2 * b.val ∨
          2 * b.val + 1 = 2 * a.val
      constructor
      · intro h
        exact False.elim h
      · intro h
        cases h with
        | inl h => omega
        | inr h => omega

theorem sign_square {n : Nat} (i : Generator n) :
    compose (sign i) (sign i) = identity := by
  funext f x
  cases i with
  | inl j =>
    simp only [compose, sign, X, identity, flip_flip]
  | inr k =>
    have hs := bondSign_square k x
    simp only [compose, sign, Z, identity]
    grind

theorem T_add {n : Nat} (i : Generator n) (f g : State n) :
    T i (addState f g) = addState (T i f) (T i g) := by
  funext x
  cases i <;>
    simp only [T, sign, X, Z, addState] <;>
      grind

theorem T_smul {n : Nat} (i : Generator n) (a : Rat) (f : State n) :
    T i (scaleState a f) = scaleState a (T i f) := by
  funext x
  cases i <;>
    simp only [T, sign, X, Z, scaleState] <;>
      grind

theorem scaledTL_square {n : Nat} (i : Generator n) :
    compose (T i) (T i) = scaleOperator 2 (T i) := by
  funext f x
  cases i with
  | inl j =>
    simp only [compose, scaleOperator, scaleState,
      T, sign, X, flip_flip]
    grind
  | inr k =>
    have hs := bondSign_square k x
    simp only [compose, scaleOperator, scaleState, T, sign, Z]
    grind

theorem scaledTL_adjacent {n : Nat} (i j : Generator n)
    (h : Adjacent i j) :
    compose (T i) (compose (T j) (T i)) = scaleOperator 2 (T i) := by
  cases i with
  | inl a =>
    cases j with
    | inl b => cases h
    | inr b =>
      have hi : Incident a b := h
      funext f x
      have hs := bondSign_square b x
      have ha : bondSign b (flip a x) = -(bondSign b x) := by
        simpa only [ite_eq_left hi] using bondSign_flip a b x
      simp only [compose, scaleOperator, scaleState,
        T, sign, X, Z, flip_flip]
      grind
  | inr a =>
    cases j with
    | inl b =>
      have hi : Incident b a := h
      funext f x
      have hs := bondSign_square a x
      have ha : bondSign a (flip b x) = -(bondSign a x) := by
        simpa only [ite_eq_left hi] using bondSign_flip b a x
      simp only [compose, scaleOperator, scaleState,
        T, sign, X, Z]
      grind
    | inr b => cases h

theorem scaledTL_distant {n : Nat} (i j : Generator n)
    (h : ¬ Adjacent i j) :
    compose (T i) (T j) = compose (T j) (T i) := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      funext f x
      have hf := flip_commute b a x
      simp only [compose, T, sign, X]
      grind
    | inr b =>
      have hi : ¬ Incident a b := h
      funext f x
      have hc : bondSign b (flip a x) = bondSign b x := by
        simpa only [ite_eq_right hi] using bondSign_flip a b x
      simp only [compose, T, sign, X, Z]
      grind
  | inr a =>
    cases j with
    | inl b =>
      have hi : ¬ Incident b a := h
      funext f x
      have hc : bondSign a (flip b x) = bondSign a x := by
        simpa only [ite_eq_right hi] using bondSign_flip b a x
      simp only [compose, T, sign, X, Z]
      grind
    | inr b =>
      funext f x
      simp only [compose, T, sign, Z]
      grind

theorem scaledTL_adjacent_positions {n : Nat} (i j : Generator n)
    (h : position i + 1 = position j ∨ position j + 1 = position i) :
    compose (T i) (compose (T j) (T i)) = scaleOperator 2 (T i) := by
  exact scaledTL_adjacent i j ((adjacent_iff_positions i j).mpr h)

theorem scaledTL_distant_positions {n : Nat} (i j : Generator n)
    (h₁ : position i + 1 ≠ position j)
    (h₂ : position j + 1 ≠ position i) :
    compose (T i) (T j) = compose (T j) (T i) := by
  apply scaledTL_distant i j
  intro h
  have hp := (adjacent_iff_positions i j).mp h
  cases hp with
  | inl hp => exact h₁ hp
  | inr hp => exact h₂ hp

end Obelisk.Readings.Pairing.PairingIsing
