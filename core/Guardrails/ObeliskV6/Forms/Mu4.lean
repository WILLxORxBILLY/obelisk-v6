import ObeliskV6.Forms.Mu4

/-! # Guard entries for `ObeliskV6.Forms.Mu4`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Forms: quadratic forms on `ℤ/2 ⊕ ℤ/2` with values in `ℤ/4` (Lemma 6) — `ObeliskV6/Forms/Mu4.lean` -/

/--
info: def ObeliskV6.Forms.Mu4.V4 : List ObeliskV6.Forms.Mu4.V :=
[(0, 0), (1, 0), (0, 1), (1, 1)]
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.V4

/--
info: def ObeliskV6.Forms.Mu4.addV : ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V :=
fun (x y : ObeliskV6.Forms.Mu4.V) => ((x.fst + y.fst) % 2, (x.snd + y.snd) % 2)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.addV

/--
info: def ObeliskV6.Forms.Mu4.ev : Nat × Nat × Nat → ObeliskV6.Forms.Mu4.V → Nat :=
fun (t : Nat × Nat × Nat) (x : ObeliskV6.Forms.Mu4.V) =>
  match x with
  | (1, 0) => t.fst
  | (0, 1) => t.snd.fst
  | (1, 1) => t.snd.snd
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.ev

/--
info: def ObeliskV6.Forms.Mu4.bil : Nat × Nat × Nat → ObeliskV6.Forms.Mu4.V → ObeliskV6.Forms.Mu4.V → Nat :=
fun (t : Nat × Nat × Nat) (x y : ObeliskV6.Forms.Mu4.V) =>
  (ObeliskV6.Forms.Mu4.ev t (ObeliskV6.Forms.Mu4.addV x y) + 8 - ObeliskV6.Forms.Mu4.ev t x -
      ObeliskV6.Forms.Mu4.ev t y) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.bil

/--
info: def ObeliskV6.Forms.Mu4.isQuadratic : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) =>
  ObeliskV6.Forms.Mu4.V4.all fun (x : ObeliskV6.Forms.Mu4.V) =>
    ObeliskV6.Forms.Mu4.V4.all fun (x' : ObeliskV6.Forms.Mu4.V) =>
      ObeliskV6.Forms.Mu4.V4.all fun (y : ObeliskV6.Forms.Mu4.V) =>
        ObeliskV6.Forms.Mu4.bil t (ObeliskV6.Forms.Mu4.addV x x') y ==
          (ObeliskV6.Forms.Mu4.bil t x y + ObeliskV6.Forms.Mu4.bil t x' y) % 4
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.isQuadratic

/--
info: def ObeliskV6.Forms.Mu4.allT : List (Nat × Nat × Nat) :=
List.flatMap
  (fun (a : Nat) => List.flatMap (fun (b : Nat) => List.map (fun (c : Nat) => (a, b, c)) (List.range 4)) (List.range 4))
  (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.allT

/--
info: def ObeliskV6.Forms.Mu4.Q : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.isQuadratic ObeliskV6.Forms.Mu4.allT
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Q

/--
info: def ObeliskV6.Forms.Mu4.nondegenerate : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) => ObeliskV6.Forms.Mu4.bil t (1, 0) (0, 1) == 2
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.nondegenerate

/--
info: def ObeliskV6.Forms.Mu4.Qnd : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.nondegenerate ObeliskV6.Forms.Mu4.Q
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Qnd

/--
info: def ObeliskV6.Forms.Mu4.symmetric : Nat × Nat × Nat → Bool :=
fun (t : Nat × Nat × Nat) =>
  ObeliskV6.Forms.Mu4.V4.all fun (x : ObeliskV6.Forms.Mu4.V) =>
    ObeliskV6.Forms.Mu4.ev t x == ObeliskV6.Forms.Mu4.ev t (x.snd, x.fst)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.symmetric

/--
info: def ObeliskV6.Forms.Mu4.Qsym : List (Nat × Nat × Nat) :=
List.filter ObeliskV6.Forms.Mu4.symmetric ObeliskV6.Forms.Mu4.Qnd
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.Qsym

/--
info: def ObeliskV6.Forms.Mu4.swap : Nat × Nat × Nat → Nat × Nat × Nat :=
fun (t : Nat × Nat × Nat) => (t.snd.fst, t.fst, t.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.swap

/--
info: 'ObeliskV6.Forms.Mu4.count_quadratic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_quadratic

/--
info: ObeliskV6.Forms.Mu4.count_quadratic : ObeliskV6.Forms.Mu4.Q.length = 32
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_quadratic

/--
info: 'ObeliskV6.Forms.Mu4.count_nondegenerate' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_nondegenerate

/--
info: ObeliskV6.Forms.Mu4.count_nondegenerate : ObeliskV6.Forms.Mu4.Qnd.length = 16
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_nondegenerate

/--
info: 'ObeliskV6.Forms.Mu4.count_symmetric' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.count_symmetric

/--
info: ObeliskV6.Forms.Mu4.count_symmetric : ObeliskV6.Forms.Mu4.Qsym.length = 4
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.count_symmetric

/--
info: 'ObeliskV6.Forms.Mu4.survivors' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.survivors

/--
info: ObeliskV6.Forms.Mu4.survivors : ObeliskV6.Forms.Mu4.Qsym = [(0, 0, 2), (1, 1, 0), (2, 2, 2), (3, 3, 0)]
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.survivors

/--
info: 'ObeliskV6.Forms.Mu4.swap_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.swap_closed

/--
info: ObeliskV6.Forms.Mu4.swap_closed :
  (ObeliskV6.Forms.Mu4.Qnd.all fun (t : Nat × Nat × Nat) =>
      ObeliskV6.Forms.Mu4.Qnd.contains (ObeliskV6.Forms.Mu4.swap t)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.swap_closed

/--
info: 'ObeliskV6.Forms.Mu4.swap_involutive' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.swap_involutive

/--
info: ObeliskV6.Forms.Mu4.swap_involutive :
  (ObeliskV6.Forms.Mu4.Qnd.all fun (t : Nat × Nat × Nat) =>
      ObeliskV6.Forms.Mu4.swap (ObeliskV6.Forms.Mu4.swap t) == t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.swap_involutive

/--
info: 'ObeliskV6.Forms.Mu4.fixed_iff_survivor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Mu4.fixed_iff_survivor

/--
info: ObeliskV6.Forms.Mu4.fixed_iff_survivor :
  List.filter (fun (t : Nat × Nat × Nat) => ObeliskV6.Forms.Mu4.swap t == t) ObeliskV6.Forms.Mu4.Qnd =
    ObeliskV6.Forms.Mu4.Qsym
-/
#guard_msgs in
#check ObeliskV6.Forms.Mu4.fixed_iff_survivor

/-! ## ObeliskV6.Forms.Mu4 — `ObeliskV6/Forms/Mu4.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.Mu4.V : Type :=
Nat × Nat
-/
#guard_msgs in
#print ObeliskV6.Forms.Mu4.V
