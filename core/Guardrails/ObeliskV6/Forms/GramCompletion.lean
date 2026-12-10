import ObeliskV6.Forms.GramCompletion

/-! # Guard entries for `ObeliskV6.Forms.GramCompletion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.GramCompletion — `core/ObeliskV6/Forms/GramCompletion.lean` -/

/--
info: 'ObeliskV6.Forms.GramCompletion.det_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.det_completion

/--
info: ObeliskV6.Forms.GramCompletion.det_completion (a b c : Rat) :
  ObeliskV6.Forms.ResponseSufficiency.gramDet a b c = (1 - a * a) * (1 - b * b) - (c - a * b) * (c - a * b)
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.det_completion

/--
info: 'ObeliskV6.Forms.GramCompletion.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.sq_nn

/--
info: ObeliskV6.Forms.GramCompletion.sq_nn (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.sq_nn

/--
info: def ObeliskV6.Forms.GramCompletion.Valid : Rat → Rat → Rat → Prop :=
fun (a b c : Rat) => 0 ≤ ObeliskV6.Forms.ResponseSufficiency.gramDet a b c
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.Valid

/--
info: 'ObeliskV6.Forms.GramCompletion.valid_c_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.valid_c_le

/--
info: ObeliskV6.Forms.GramCompletion.valid_c_le (a b c : Rat) (ha : a * a < 1)
  (h : ObeliskV6.Forms.GramCompletion.Valid a b c) : c * c ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.valid_c_le

/--
info: 'ObeliskV6.Forms.GramCompletion.unique_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.unique_iff

/--
info: ObeliskV6.Forms.GramCompletion.unique_iff (a b : Rat) (ha : a * a ≤ 1) (hb : b * b ≤ 1) :
  (∀ (c c' : Rat), ObeliskV6.Forms.GramCompletion.Valid a b c → ObeliskV6.Forms.GramCompletion.Valid a b c' → c = c') ↔
    (1 - a * a) * (1 - b * b) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.unique_iff

/--
info: 'ObeliskV6.Forms.GramCompletion.ma' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.ma

/--
info: ObeliskV6.Forms.GramCompletion.ma {R : Type} [Lean.Grind.Ring R] (a b c : R) : a * b * c = a * (b * c)
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.ma

/--
info: 'ObeliskV6.Forms.GramCompletion.forced_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.forced_scalar

/--
info: ObeliskV6.Forms.GramCompletion.forced_scalar {R : Type} [Lean.Grind.Ring R] (U1 U2 U3 a b : R)
  (ha : ∀ (x : R), a * x = x * a) (haa : a * a = 1) (h1 : U1 * U1 = 1) (h2 : U2 * U2 = 1)
  (h12 : U1 * U2 + U2 * U1 = a + a) (h23 : U2 * U3 + U3 * U2 = b + b) (reduced : ∀ (x : R), x * x = 0 → x = 0) :
  U1 = a * U2 ∧ U1 * U3 + U3 * U1 = a * b + a * b
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.forced_scalar

/--
info: def ObeliskV6.Forms.GramCompletion.mul4 : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A B : Nat → Nat → Int) (r c : Nat) => A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.mul4

/--
info: def ObeliskV6.Forms.GramCompletion.kron : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A B : Nat → Nat → Int) (r c : Nat) => A (r / 2) (c / 2) * B (r % 2) (c % 2)
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.kron

/--
info: def ObeliskV6.Forms.GramCompletion.Zm : Nat → Nat → Int :=
fun (r c : Nat) => if r = c then if r = 0 then 1 else -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.Zm

/--
info: def ObeliskV6.Forms.GramCompletion.Xm : Nat → Nat → Int :=
fun (r c : Nat) => if r ≠ c ∧ r < 2 ∧ c < 2 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.Xm

/--
info: def ObeliskV6.Forms.GramCompletion.Im : Nat → Nat → Int :=
fun (r c : Nat) => if r = c ∧ r < 2 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.Im

/--
info: def ObeliskV6.Forms.GramCompletion.anti4 : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A B : Nat → Nat → Int) (r c : Nat) =>
  ObeliskV6.Forms.GramCompletion.mul4 A B r c + ObeliskV6.Forms.GramCompletion.mul4 B A r c
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.anti4

/--
info: def ObeliskV6.Forms.GramCompletion.all4 : (Nat → Nat → Bool) → Bool :=
fun (f : Nat → Nat → Bool) => [0, 1, 2, 3].all fun (r : Nat) => [0, 1, 2, 3].all fun (c : Nat) => f r c
-/
#guard_msgs in
#print ObeliskV6.Forms.GramCompletion.all4

/--
info: 'ObeliskV6.Forms.GramCompletion.fair_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GramCompletion.fair_not_enough

/--
info: ObeliskV6.Forms.GramCompletion.fair_not_enough :
  (ObeliskV6.Forms.GramCompletion.all4 fun (r c : Nat) =>
        ObeliskV6.Forms.GramCompletion.anti4
            (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Zm ObeliskV6.Forms.GramCompletion.Im)
            (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Xm ObeliskV6.Forms.GramCompletion.Im) r
            c ==
          0) =
      true ∧
    (ObeliskV6.Forms.GramCompletion.all4 fun (r c : Nat) =>
          ObeliskV6.Forms.GramCompletion.anti4
              (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Xm ObeliskV6.Forms.GramCompletion.Im)
              (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Zm ObeliskV6.Forms.GramCompletion.Zm)
              r c ==
            0) =
        true ∧
      (ObeliskV6.Forms.GramCompletion.all4 fun (r c : Nat) =>
            ObeliskV6.Forms.GramCompletion.anti4
                (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Zm
                  ObeliskV6.Forms.GramCompletion.Im)
                (ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Zm
                  ObeliskV6.Forms.GramCompletion.Zm)
                r c ==
              2 *
                ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Im ObeliskV6.Forms.GramCompletion.Zm
                  r c) =
          true ∧
        ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Im ObeliskV6.Forms.GramCompletion.Zm 0 0 ≠
          ObeliskV6.Forms.GramCompletion.kron ObeliskV6.Forms.GramCompletion.Im ObeliskV6.Forms.GramCompletion.Zm 1 1
-/
#guard_msgs in
#check ObeliskV6.Forms.GramCompletion.fair_not_enough
