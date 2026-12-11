import Obelisk.Readings.Pairing.PairingIsingScalar

/-!
# Reading: a linear planar cup-cap presentation

Lean core only. **This file adds one thing the invariants do not give:** the free `Scalar`-linear
planar cup-cap diagram syntax on endpoint counts and its syntactic Temperley–Lieb quotient category
at loop weight `δ` (`δ² = 2`). Objects are natural endpoint counts. Terms are built from identity strands,
positioned cups and caps, vertical composition, and exact linear combinations.
The relation is generated syntactically by the linear category laws, circle
evaluation at delta, the two straightening laws, and the four disjoint moves.
It is not defined by equality of operators in any representation.

This module constructs the quotient and its composition. Sound evaluation on
all A3 endpoint-charge sectors is proved in PairingIsingDiagramAction.
No completeness theorem for a separate raw rectangle-matching encoding is
asserted by this presentation.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Diagrams

open Scalar

def keepIndex {n : Nat} (i : Fin (n + 1)) : Fin (n + 3) :=
  ⟨i.val, by omega⟩

def shiftIndex {n : Nat} (i : Fin (n + 1)) : Fin (n + 3) :=
  ⟨i.val + 2, by omega⟩

inductive Term : Nat → Nat → Type where
  | identity (n : Nat) : Term n n
  | cup (n : Nat) (i : Fin (n + 1)) : Term n (n + 2)
  | cap (n : Nat) (i : Fin (n + 1)) : Term (n + 2) n
  | comp {n m k : Nat} : Term m k → Term n m → Term n k
  | zero (n m : Nat) : Term n m
  | add {n m : Nat} : Term n m → Term n m → Term n m
  | scale {n m : Nat} : Scalar → Term n m → Term n m

open Term

/-- The defining planar and linear relations, closed under expression contexts. -/
inductive Related : {n m : Nat} → Term n m → Term n m → Prop where
  | refl {n m : Nat} (f : Term n m) : Related f f
  | symm {n m : Nat} {f g : Term n m} : Related f g → Related g f
  | trans {n m : Nat} {f g h : Term n m} : Related f g → Related g h → Related f h
  | comp_congr {n m k : Nat} {f f' : Term m k} {g g' : Term n m} :
      Related f f' → Related g g' → Related (comp f g) (comp f' g')
  | add_congr {n m : Nat} {f f' g g' : Term n m} :
      Related f f' → Related g g' → Related (add f g) (add f' g')
  | scale_congr {n m : Nat} (a : Scalar) {f g : Term n m} :
      Related f g → Related (scale a f) (scale a g)
  | comp_assoc {n m k l : Nat} (f : Term k l) (g : Term m k) (h : Term n m) :
      Related (comp (comp f g) h) (comp f (comp g h))
  | identity_left {n m : Nat} (f : Term n m) : Related (comp (identity m) f) f
  | identity_right {n m : Nat} (f : Term n m) : Related (comp f (identity n)) f
  | add_assoc {n m : Nat} (f g h : Term n m) :
      Related (add (add f g) h) (add f (add g h))
  | add_comm {n m : Nat} (f g : Term n m) : Related (add f g) (add g f)
  | zero_add {n m : Nat} (f : Term n m) : Related (add (zero n m) f) f
  | scale_one {n m : Nat} (f : Term n m) : Related (scale 1 f) f
  | scale_zero {n m : Nat} (f : Term n m) : Related (scale 0 f) (zero n m)
  | scale_zero_term {n m : Nat} (a : Scalar) :
      Related (scale a (zero n m)) (zero n m)
  | scale_scale {n m : Nat} (a b : Scalar) (f : Term n m) :
      Related (scale a (scale b f)) (scale (a * b) f)
  | scale_add {n m : Nat} (a : Scalar) (f g : Term n m) :
      Related (scale a (add f g)) (add (scale a f) (scale a g))
  | add_scale {n m : Nat} (a b : Scalar) (f : Term n m) :
      Related (scale (a + b) f) (add (scale a f) (scale b f))
  | comp_add_left {n m k : Nat} (f g : Term m k) (h : Term n m) :
      Related (comp (add f g) h) (add (comp f h) (comp g h))
  | comp_add_right {n m k : Nat} (f : Term m k) (g h : Term n m) :
      Related (comp f (add g h)) (add (comp f g) (comp f h))
  | comp_scale_left {n m k : Nat} (a : Scalar) (f : Term m k) (g : Term n m) :
      Related (comp (scale a f) g) (scale a (comp f g))
  | comp_scale_right {n m k : Nat} (a : Scalar) (f : Term m k) (g : Term n m) :
      Related (comp f (scale a g)) (scale a (comp f g))
  | comp_zero_left {n m k : Nat} (g : Term n m) :
      Related (comp (zero m k) g) (zero n k)
  | comp_zero_right {n m k : Nat} (f : Term m k) :
      Related (comp f (zero n m)) (zero n k)
  | bubble (n : Nat) (i : Fin (n + 1)) :
      Related (comp (cap n i) (cup n i)) (scale delta (identity n))
  | snake_right (n : Nat) (i : Fin (n + 1)) :
      Related (comp (cap (n + 1) i.succ) (cup (n + 1) i.castSucc))
        (identity (n + 1))
  | snake_left (n : Nat) (i : Fin (n + 1)) :
      Related (comp (cap (n + 1) i.castSucc) (cup (n + 1) i.succ))
        (identity (n + 1))
  | cup_cup (n : Nat) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
      Related (comp (cup (n + 2) (keepIndex i)) (cup n j))
        (comp (cup (n + 2) (shiftIndex j)) (cup n i))
  | cap_cap (n : Nat) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
      Related (comp (cap n j) (cap (n + 2) (keepIndex i)))
        (comp (cap n i) (cap (n + 2) (shiftIndex j)))
  | mixed_right (n : Nat) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
      Related (comp (cap (n + 2) (shiftIndex j)) (cup (n + 2) (keepIndex i)))
        (comp (cup n i) (cap n j))
  | mixed_left (n : Nat) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
      Related (comp (cap (n + 2) (keepIndex i)) (cup (n + 2) (shiftIndex j)))
        (comp (cup n j) (cap n i))

def diagramSetoid (n m : Nat) : Setoid (Term n m) where
  r := Related
  iseqv := ⟨Related.refl, Related.symm, Related.trans⟩

abbrev Diagram (n m : Nat) := Quotient (diagramSetoid n m)

def ofTerm {n m : Nat} (f : Term n m) : Diagram n m := Quotient.mk _ f

def identityDiagram (n : Nat) : Diagram n n := ofTerm (identity n)

def compose {n m k : Nat} (f : Diagram m k) (g : Diagram n m) : Diagram n k :=
  Quotient.liftOn₂ f g (fun a b => ofTerm (comp a b))
    (fun _ _ _ _ hf hg => Quotient.sound (Related.comp_congr hf hg))

def addDiagram {n m : Nat} (f g : Diagram n m) : Diagram n m :=
  Quotient.liftOn₂ f g (fun a b => ofTerm (add a b))
    (fun _ _ _ _ hf hg => Quotient.sound (Related.add_congr hf hg))

def scaleDiagram {n m : Nat} (a : Scalar) (f : Diagram n m) : Diagram n m :=
  Quotient.liftOn f (fun b => ofTerm (scale a b))
    (fun _ _ h => Quotient.sound (Related.scale_congr a h))

theorem compose_ofTerm {n m k : Nat} (f : Term m k) (g : Term n m) :
    compose (ofTerm f) (ofTerm g) = ofTerm (comp f g) := rfl

theorem addDiagram_ofTerm {n m : Nat} (f g : Term n m) :
    addDiagram (ofTerm f) (ofTerm g) = ofTerm (add f g) := rfl

theorem scaleDiagram_ofTerm {n m : Nat} (a : Scalar) (f : Term n m) :
    scaleDiagram a (ofTerm f) = ofTerm (scale a f) := rfl

theorem compose_assoc {n m k l : Nat}
    (f : Diagram k l) (g : Diagram m k) (h : Diagram n m) :
    compose (compose f g) h = compose f (compose g h) := by
  refine Quotient.inductionOn₃ f g h ?_
  intro f g h
  exact Quotient.sound (Related.comp_assoc f g h)

theorem compose_identity_left {n m : Nat} (f : Diagram n m) :
    compose (identityDiagram m) f = f := by
  refine Quotient.inductionOn f ?_
  intro f
  exact Quotient.sound (Related.identity_left f)

theorem compose_identity_right {n m : Nat} (f : Diagram n m) :
    compose f (identityDiagram n) = f := by
  refine Quotient.inductionOn f ?_
  intro f
  exact Quotient.sound (Related.identity_right f)

theorem compose_add_left {n m k : Nat}
    (f g : Diagram m k) (h : Diagram n m) :
    compose (addDiagram f g) h = addDiagram (compose f h) (compose g h) := by
  refine Quotient.inductionOn₃ f g h ?_
  intro f g h
  exact Quotient.sound (Related.comp_add_left f g h)

theorem compose_add_right {n m k : Nat}
    (f : Diagram m k) (g h : Diagram n m) :
    compose f (addDiagram g h) = addDiagram (compose f g) (compose f h) := by
  refine Quotient.inductionOn₃ f g h ?_
  intro f g h
  exact Quotient.sound (Related.comp_add_right f g h)

theorem compose_scale_left {n m k : Nat}
    (a : Scalar) (f : Diagram m k) (g : Diagram n m) :
    compose (scaleDiagram a f) g = scaleDiagram a (compose f g) := by
  refine Quotient.inductionOn₂ f g ?_
  intro f g
  exact Quotient.sound (Related.comp_scale_left a f g)

theorem compose_scale_right {n m k : Nat}
    (a : Scalar) (f : Diagram m k) (g : Diagram n m) :
    compose f (scaleDiagram a g) = scaleDiagram a (compose f g) := by
  refine Quotient.inductionOn₂ f g ?_
  intro f g
  exact Quotient.sound (Related.comp_scale_right a f g)

theorem diagram_bubble (n : Nat) (i : Fin (n + 1)) :
    compose (ofTerm (cap n i)) (ofTerm (cup n i)) =
      scaleDiagram delta (identityDiagram n) :=
  Quotient.sound (Related.bubble n i)

theorem diagram_snake_right (n : Nat) (i : Fin (n + 1)) :
    compose (ofTerm (cap (n + 1) i.succ)) (ofTerm (cup (n + 1) i.castSucc)) =
      identityDiagram (n + 1) :=
  Quotient.sound (Related.snake_right n i)

theorem diagram_snake_left (n : Nat) (i : Fin (n + 1)) :
    compose (ofTerm (cap (n + 1) i.castSucc)) (ofTerm (cup (n + 1) i.succ)) =
      identityDiagram (n + 1) :=
  Quotient.sound (Related.snake_left n i)

end Obelisk.Readings.Pairing.PairingIsing.Diagrams
