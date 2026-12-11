import Obelisk.Readings.Pairing.PairingIsing
import Obelisk.Readings.Pairing.PairingIsingScalar

/-!
# Reading: exact Ising cups and caps at a leading bit

Lean core only. **This file adds one thing the invariants do not give:** leading-bit Ising cup and
cap linear operators over `Scalar` and the weighted coordinate bilinear form `invDelta^n · cubeSum`
for which caps are adjoint to cups. The even cup inserts `false` with coefficient `delta`; its cap
restricts to `false`.
The odd cup repeats at both values; its cap sums with coefficient invDelta.
Both bubbles equal delta, both mixed bubbles equal one, and the cup-cap maps
obey the neighboring normalized Temperley-Lieb relations.

Caps are adjoints for the stated weighted form invDelta^n times the coordinate
sum. This form differs from the m=n+1 cell normalization by a common factor
delta, which does not change adjointness. Scope: leading-bit insertion/deletion.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Endpoint

abbrev QState (n : Nat) := Cube n → Scalar

def scale {n : Nat} (a : Scalar) (f : QState n) : QState n :=
  fun x => a * f x

def prepend {n : Nat} (b : Bool) (x : Cube n) : Cube (n + 1) :=
  Fin.cases b x

def head {n : Nat} (y : Cube (n + 1)) : Bool := y 0
def tail {n : Nat} (y : Cube (n + 1)) : Cube n := fun j => y j.succ

@[simp] theorem head_prepend {n : Nat} (b : Bool) (x : Cube n) :
    head (prepend b x) = b := by rfl

@[simp] theorem tail_prepend {n : Nat} (b : Bool) (x : Cube n) :
    tail (prepend b x) = x := by rfl

theorem prepend_head_tail {n : Nat} (y : Cube (n + 1)) :
    prepend (head y) (tail y) = y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

def switchHead {n : Nat} (y : Cube (n + 1)) : Cube (n + 1) :=
  prepend (!(head y)) (tail y)

theorem switchHead_switchHead {n : Nat} (y : Cube (n + 1)) :
    switchHead (switchHead y) = y := by
  simp only [switchHead, head_prepend, tail_prepend, Bool.not_not]
  exact prepend_head_tail y

def evenCup {n : Nat} (f : QState n) : QState (n + 1) :=
  fun y => match head y with
    | false => Scalar.delta * f (tail y)
    | true => 0

def evenCap {n : Nat} (g : QState (n + 1)) : QState n :=
  fun x => g (prepend false x)

def oddCup {n : Nat} (f : QState n) : QState (n + 1) :=
  fun y => f (tail y)

def oddCap {n : Nat} (g : QState (n + 1)) : QState n :=
  fun x => Scalar.invDelta * (g (prepend false x) + g (prepend true x))

theorem evenCup_smul {n : Nat} (a : Scalar) (f : QState n) :
    evenCup (scale a f) = scale a (evenCup f) := by
  funext y
  cases h : head y <;> simp only [evenCup, scale, h] <;> grind

theorem oddCup_smul {n : Nat} (a : Scalar) (f : QState n) :
    oddCup (scale a f) = scale a (oddCup f) := by rfl

theorem evenCap_smul {n : Nat} (a : Scalar) (g : QState (n + 1)) :
    evenCap (scale a g) = scale a (evenCap g) := by rfl

theorem oddCap_smul {n : Nat} (a : Scalar) (g : QState (n + 1)) :
    oddCap (scale a g) = scale a (oddCap g) := by
  funext x
  simp only [oddCap, scale]
  grind

theorem even_bubble {n : Nat} (f : QState n) :
    evenCap (evenCup f) = scale Scalar.delta f := by
  funext x
  rfl

theorem odd_bubble {n : Nat} (f : QState n) :
    oddCap (oddCup f) = scale Scalar.delta f := by
  funext x
  change Scalar.invDelta * (f x + f x) = Scalar.delta * f x
  have h := Scalar.twice_invDelta
  grind

theorem even_odd_bubble {n : Nat} (f : QState n) :
    evenCap (oddCup f) = f := by
  funext x
  rfl

theorem odd_even_bubble {n : Nat} (f : QState n) :
    oddCap (evenCup f) = f := by
  funext x
  change Scalar.invDelta * (Scalar.delta * f x + 0) = f x
  have h := Scalar.inv_delta
  grind

theorem even_composite_square {n : Nat} (g : QState (n + 1)) :
    evenCup (evenCap (evenCup (evenCap g))) =
      scale Scalar.delta (evenCup (evenCap g)) := by
  rw [even_bubble, evenCup_smul]

theorem odd_composite_square {n : Nat} (g : QState (n + 1)) :
    oddCup (oddCap (oddCup (oddCap g))) =
      scale Scalar.delta (oddCup (oddCap g)) := by
  rw [odd_bubble, oddCup_smul]

theorem even_odd_even {n : Nat} (g : QState (n + 1)) :
    evenCup (evenCap (oddCup (oddCap (evenCup (evenCap g))))) =
      evenCup (evenCap g) := by
  rw [odd_even_bubble, even_odd_bubble]

theorem odd_even_odd {n : Nat} (g : QState (n + 1)) :
    oddCup (oddCap (evenCup (evenCap (oddCup (oddCap g))))) =
      oddCup (oddCap g) := by
  rw [even_odd_bubble, odd_even_bubble]

def headSign {n : Nat} (y : Cube (n + 1)) : Scalar :=
  match head y with
  | false => 1
  | true => -1

theorem even_composite_apply {n : Nat}
    (g : QState (n + 1)) (y : Cube (n + 1)) :
    evenCup (evenCap g) y =
      match head y with
      | false => Scalar.delta * g y
      | true => 0 := by
  cases hh : head y with
  | false =>
    have hy : prepend false (tail y) = y := by
      simpa only [hh] using prepend_head_tail y
    simp only [evenCup, evenCap, hh, hy]
  | true => simp only [evenCup, hh]

theorem even_composite_normalized {n : Nat}
    (g : QState (n + 1)) (y : Cube (n + 1)) :
    evenCup (evenCap g) y =
      Scalar.invDelta * (g y + headSign y * g y) := by
  rw [even_composite_apply]
  cases hh : head y with
  | false =>
    simp only [headSign, hh]
    have h := Scalar.twice_invDelta
    grind
  | true =>
    simp only [headSign, hh]
    grind

theorem odd_composite_normalized {n : Nat}
    (g : QState (n + 1)) (y : Cube (n + 1)) :
    oddCup (oddCap g) y =
      Scalar.invDelta * (g y + g (switchHead y)) := by
  change
    Scalar.invDelta * (g (prepend false (tail y)) + g (prepend true (tail y))) =
      Scalar.invDelta * (g y + g (switchHead y))
  cases hh : head y with
  | false =>
    have hy : prepend false (tail y) = y := by
      simpa only [hh] using prepend_head_tail y
    simp [switchHead, hh, hy] <;> grind
  | true =>
    have hy : prepend true (tail y) = y := by
      simpa only [hh] using prepend_head_tail y
    simp [switchHead, hh, hy] <;> grind

def cubeSum : (n : Nat) → QState n → Scalar
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSum n (fun x => f (prepend false x)) +
      cubeSum n (fun x => f (prepend true x))

theorem cubeSum_zero (n : Nat) : cubeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    grind

theorem cubeSum_add (n : Nat) (f g : QState n) :
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    grind

theorem cubeSum_smul (n : Nat) (a : Scalar) (f : QState n) :
    cubeSum n (fun x => a * f x) = a * cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    grind

def weight : Nat → Scalar
  | 0 => 1
  | n + 1 => Scalar.invDelta * weight n

def pairing (n : Nat) (f g : QState n) : Scalar :=
  weight n * cubeSum n (fun x => f x * g x)

theorem pairing_symm (n : Nat) (f g : QState n) :
    pairing n f g = pairing n g f := by
  have h : (fun x : Cube n => f x * g x) = (fun x : Cube n => g x * f x) := by
    funext x
    grind
  unfold pairing
  rw [h]

theorem pairing_add_left (n : Nat) (f g h : QState n) :
    pairing n (fun x => f x + g x) h = pairing n f h + pairing n g h := by
  have hd :
      (fun x : Cube n => (f x + g x) * h x) =
        (fun x : Cube n => f x * h x + g x * h x) := by
    funext x
    grind
  unfold pairing
  rw [hd, cubeSum_add]
  grind

theorem pairing_smul_left (n : Nat) (a : Scalar) (f g : QState n) :
    pairing n (scale a f) g = a * pairing n f g := by
  have hd :
      (fun x : Cube n => scale a f x * g x) =
        (fun x : Cube n => a * (f x * g x)) := by
    funext x
    simp only [scale]
    grind
  unfold pairing
  rw [hd, cubeSum_smul]
  grind

theorem even_adjoint {n : Nat} (f : QState n) (g : QState (n + 1)) :
    pairing (n + 1) (evenCup f) g = pairing n f (evenCap g) := by
  unfold pairing
  change
    (Scalar.invDelta * weight n) *
        (cubeSum n (fun x => (Scalar.delta * f x) * g (prepend false x)) +
          cubeSum n (fun x => (0 : Scalar) * g (prepend true x))) =
      weight n * cubeSum n (fun x => f x * g (prepend false x))
  have hp :
      (fun x : Cube n => (Scalar.delta * f x) * g (prepend false x)) =
        (fun x : Cube n => Scalar.delta * (f x * g (prepend false x))) := by
    funext x
    grind
  have hz :
      (fun x : Cube n => (0 : Scalar) * g (prepend true x)) =
        (fun _ : Cube n => (0 : Scalar)) := by
    funext x
    grind
  rw [hp, hz, cubeSum_smul, cubeSum_zero]
  have h := Scalar.inv_delta
  grind

theorem odd_adjoint {n : Nat} (f : QState n) (g : QState (n + 1)) :
    pairing (n + 1) (oddCup f) g = pairing n f (oddCap g) := by
  unfold pairing
  change
    (Scalar.invDelta * weight n) *
        (cubeSum n (fun x => f x * g (prepend false x)) +
          cubeSum n (fun x => f x * g (prepend true x))) =
      weight n * cubeSum n (fun x => f x * oddCap g x)
  have hr :
      (fun x : Cube n => f x * oddCap g x) =
        (fun x : Cube n => Scalar.invDelta *
          (f x * g (prepend false x) + f x * g (prepend true x))) := by
    funext x
    simp only [oddCap]
    grind
  rw [hr, cubeSum_smul, cubeSum_add]
  grind

end Obelisk.Readings.Pairing.PairingIsing.Endpoint
