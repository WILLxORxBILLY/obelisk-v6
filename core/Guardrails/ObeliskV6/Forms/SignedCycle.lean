import ObeliskV6.Forms.SignedCycle

/-! # Guard entries for `ObeliskV6.Forms.SignedCycle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SignedCycle — `core/ObeliskV6/Forms/SignedCycle.lean` -/

/--
info: 'ObeliskV6.Forms.SignedCycle.ma' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.ma

/--
info: ObeliskV6.Forms.SignedCycle.ma {R : Type} [Lean.Grind.Ring R] (a b c : R) : a * b * c = a * (b * c)
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.ma

/--
info: def ObeliskV6.Forms.SignedCycle.A : {R : Type} → [Lean.Grind.Ring R] → (Nat → R) → Nat → Nat → R :=
fun {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (i j : Nat) => U i * U j + U j * U i
-/
#guard_msgs in
#print ObeliskV6.Forms.SignedCycle.A

/--
info: 'ObeliskV6.Forms.SignedCycle.triangle_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.triangle_sos

/--
info: ObeliskV6.Forms.SignedCycle.triangle_sos {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (h1 : U 1 * U 1 = 1)
  (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1) :
  (U 1 - U 2 + U 3) * (U 1 - U 2 + U 3) =
    3 -
      (ObeliskV6.Forms.SignedCycle.A U 1 2 + ObeliskV6.Forms.SignedCycle.A U 2 3 - ObeliskV6.Forms.SignedCycle.A U 1 3)
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.triangle_sos

/--
info: 'ObeliskV6.Forms.SignedCycle.triangle_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.triangle_saturated

/--
info: ObeliskV6.Forms.SignedCycle.triangle_saturated {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (h1 : U 1 * U 1 = 1)
  (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1) (hsat : U 2 = U 1 + U 3) : ObeliskV6.Forms.SignedCycle.A U 1 3 = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.triangle_saturated

/--
info: 'ObeliskV6.Forms.SignedCycle.square_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.square_sos

/--
info: ObeliskV6.Forms.SignedCycle.square_sos {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (s : R)
  (hs : ∀ (x : R), s * x = x * s) (hss : s * s = 2) (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1)
  (h4 : U 4 * U 4 = 1) :
  (U 1 + U 3 - s * U 2) * (U 1 + U 3 - s * U 2) + (U 1 - U 3 + s * U 4) * (U 1 - U 3 + s * U 4) =
    8 -
      s *
        (ObeliskV6.Forms.SignedCycle.A U 1 2 + ObeliskV6.Forms.SignedCycle.A U 2 3 +
            ObeliskV6.Forms.SignedCycle.A U 3 4 -
          ObeliskV6.Forms.SignedCycle.A U 1 4)
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.square_sos

/--
info: 'ObeliskV6.Forms.SignedCycle.square_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.square_saturated

/--
info: ObeliskV6.Forms.SignedCycle.square_saturated {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (s : R)
  (hs : ∀ (x : R), s * x = x * s) (hss : s * s = 2) (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1)
  (h4 : U 4 * U 4 = 1) (two : ∀ (x y : R), x + x = y + y → x = y) (l1 : s * U 2 = U 1 + U 3)
  (l2 : s * U 4 = U 3 - U 1) : ObeliskV6.Forms.SignedCycle.A U 1 3 = 0 ∧ ObeliskV6.Forms.SignedCycle.A U 2 4 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.square_saturated

/--
info: def ObeliskV6.Forms.SignedCycle.sgnAt : Nat → Nat → Int :=
fun (b i : Nat) => if b.testBit i = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Forms.SignedCycle.sgnAt

/--
info: def ObeliskV6.Forms.SignedCycle.cycleSum : Nat → Nat → Nat → Int :=
fun (n e a : Nat) =>
  (List.map
      (fun (i : Nat) =>
        ObeliskV6.Forms.SignedCycle.sgnAt e i * ObeliskV6.Forms.SignedCycle.sgnAt a i *
          ObeliskV6.Forms.SignedCycle.sgnAt a ((i + 1) % n))
      (List.range n)).sum
-/
#guard_msgs in
#print ObeliskV6.Forms.SignedCycle.cycleSum

/--
info: def ObeliskV6.Forms.SignedCycle.signClass : Nat → Nat → Int :=
fun (n e : Nat) => (List.map (fun (i : Nat) => ObeliskV6.Forms.SignedCycle.sgnAt e i) (List.range n)).prod
-/
#guard_msgs in
#print ObeliskV6.Forms.SignedCycle.signClass

/--
info: def ObeliskV6.Forms.SignedCycle.flipAt : Nat → Nat → Nat → Nat :=
fun (n e j : Nat) => e ^^^ (1 <<< j ||| 1 <<< ((j + n - 1) % n))
-/
#guard_msgs in
#print ObeliskV6.Forms.SignedCycle.flipAt

/--
info: 'ObeliskV6.Forms.SignedCycle.sign_class_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.sign_class_invariant

/--
info: ObeliskV6.Forms.SignedCycle.sign_class_invariant :
  ([3, 4, 5, 6].all fun (n : Nat) =>
      (List.range (2 ^ n)).all fun (e : Nat) =>
        (List.range n).all fun (j : Nat) =>
          ObeliskV6.Forms.SignedCycle.signClass n (ObeliskV6.Forms.SignedCycle.flipAt n e j) ==
            ObeliskV6.Forms.SignedCycle.signClass n e) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.sign_class_invariant

/--
info: 'ObeliskV6.Forms.SignedCycle.frustration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SignedCycle.frustration

/--
info: ObeliskV6.Forms.SignedCycle.frustration :
  ([3, 4, 5, 6].all fun (n : Nat) =>
      (List.range (2 ^ n)).all fun (e : Nat) =>
        ((List.range (2 ^ n)).all fun (a : Nat) =>
            decide
              (ObeliskV6.Forms.SignedCycle.cycleSum n e a ≤
                if (ObeliskV6.Forms.SignedCycle.signClass n e == 1) = true then (↑n : Int) else (↑n : Int) - 2)) &&
          (List.range (2 ^ n)).any fun (a : Nat) =>
            ObeliskV6.Forms.SignedCycle.cycleSum n e a ==
              if (ObeliskV6.Forms.SignedCycle.signClass n e == 1) = true then (↑n : Int) else (↑n : Int) - 2) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.SignedCycle.frustration
