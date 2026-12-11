import Obelisk.Readings.Pairing.PairingIsingDiagramSyntax

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingDiagramSyntax`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingDiagramSyntax — `core/Obelisk/Readings/Pairing/PairingIsingDiagramSyntax.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex : {n : Nat} → Fin (n + 1) → Fin (n + 3) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨(↑i : Nat), ⋯⟩
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex : {n : Nat} → Fin (n + 1) → Fin (n + 3) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨(↑i : Nat) + 2, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex

/--
info: inductive Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term : Nat → Nat → Type
number of parameters: 0
constructors:
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n n
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup : (n : Nat) →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n (n + 2)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap : (n : Nat) →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 2) n
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.comp : {n m k : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n k
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero : (n m : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.add : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term

/--
info: inductive Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m → Prop
number of parameters: 0
constructors:
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.refl : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.symm : ∀ {n m : Nat}
  {f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f g →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related g f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.trans : ∀ {n m : Nat}
  {f g h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f g →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related g h →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f h
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_congr : ∀ {n m k : Nat}
  {f f' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k}
  {g g' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f f' →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related g g' →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f.comp g) (f'.comp g')
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.add_congr : ∀ {n m : Nat}
  {f f' g g' : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f f' →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related g g' →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f.add g) (f'.add g')
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_congr : ∀ {n m : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) {f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m},
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related f g →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a f)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a g)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_assoc : ∀ {n m k l : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term k l)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related ((f.comp g).comp h) (f.comp (g.comp h))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.identity_left : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity m).comp f) f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.identity_right : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (f.comp (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity n)) f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.add_assoc : ∀ {n m : Nat}
  (f g h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related ((f.add g).add h) (f.add (g.add h))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.add_comm : ∀ {n m : Nat}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f.add g) (g.add f)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.zero_add : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m).add f) f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_one : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale 1 f)
    f
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_zero : ∀ {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale 0 f)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_zero_term : ∀ {n m : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_scale : ∀ {n m : Nat}
  (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale b f))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (a * b) f)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.scale_add : ∀ {n m : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (f.add g))
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a f).add
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a g))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.add_scale : ∀ {n m : Nat}
  (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (a + b) f)
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a f).add
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale b f))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_add_left : ∀ {n m k : Nat}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related ((f.add g).comp h) ((f.comp h).add (g.comp h))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_add_right : ∀ {n m k : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (g h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f.comp (g.add h)) ((f.comp g).add (f.comp h))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_scale_left : ∀ {n m k : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a f).comp g)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (f.comp g))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_scale_right : ∀ {n m k : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (f.comp (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a g))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (f.comp g))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_zero_left : ∀ {n m k : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero m k).comp g)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n k)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.comp_zero_right : ∀ {n m k : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (f.comp (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n k)
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.bubble : ∀ (n : Nat) (i : Fin (n + 1)),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i).comp
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity n))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.snake_right : ∀ (n : Nat) (i : Fin (n + 1)),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.succ).comp
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.castSucc))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity (n + 1))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.snake_left : ∀ (n : Nat) (i : Fin (n + 1)),
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.castSucc).comp
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.succ))
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity (n + 1))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.cup_cup : ∀ (n : Nat) (i j : Fin (n + 1)),
  (↑i : Nat) ≤ (↑j : Nat) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 2)
            (Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex i)).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n j))
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 2)
            (Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex j)).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.cap_cap : ∀ (n : Nat) (i j : Fin (n + 1)),
  (↑i : Nat) ≤ (↑j : Nat) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n j).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 2)
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex i)))
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 2)
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex j)))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.mixed_right : ∀ (n : Nat) (i j : Fin (n + 1)),
  (↑i : Nat) ≤ (↑j : Nat) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 2)
            (Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex j)).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 2)
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex i)))
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n j))
Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related.mixed_left : ∀ (n : Nat) (i j : Fin (n + 1)),
  (↑i : Nat) ≤ (↑j : Nat) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 2)
            (Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex i)).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 2)
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex j)))
      ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n j).comp
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i))
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagramSetoid : (n m : Nat) →
  Setoid (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :=
fun (n m : Nat) => { r := Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related, iseqv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagramSetoid

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram : Nat → Nat → Type :=
fun (n m : Nat) => Quotient (Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagramSetoid n m)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m :=
fun {n m : Nat} (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
  Quotient.mk (Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagramSetoid n m) f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n n :=
fun (n : Nat) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity n)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose : {n m k : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n k :=
fun {n m k : Nat} (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
    (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) =>
  Quotient.liftOn₂ f g
    (fun (a : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
        (b : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (a.comp b))
    ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m :=
fun {n m : Nat} (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) =>
  Quotient.liftOn₂ f g
    (fun (a b : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (a.add b))
    ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m :=
fun {n m : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) =>
  Quotient.liftOn f
    (fun (b : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a b))
    ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_ofTerm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_ofTerm {n m k : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm f)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm g) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (f.comp g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_ofTerm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram_ofTerm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram_ofTerm {n m : Nat}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm f)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm g) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (f.add g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram_ofTerm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram_ofTerm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram_ofTerm {n m : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram a
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm f) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram_ofTerm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_assoc

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_assoc {n m k l : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram k l)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f g)
      h =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose g h)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_assoc

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_left {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram m) f =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_right {n m : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram n) =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_identity_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_left {n m k : Nat}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose (Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram f g)
      h =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f h)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose g h)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_right {n m k : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (g h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram g h) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f g)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f h)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_add_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_left {n m k : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram a f) g =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram a
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_right {n m k : Nat}
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (g : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram a g) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram a
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose f g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose_scale_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_bubble' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_bubble (n : Nat) (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i))
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i)) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram n)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_right (n : Nat) (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.succ))
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.castSucc)) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram (n + 1)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_left (n : Nat) (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.castSucc))
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.succ)) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram (n + 1)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.diagram_snake_left
