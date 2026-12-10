import ObeliskV6.Fusion.Ising

/-! # Guard entries for `ObeliskV6.Fusion.Ising`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Fusion: the Ising fusion ring (Lemma 3, parts 1–3) — `ObeliskV6/Fusion/Ising.lean` -/

/--
info: inductive ObeliskV6.Fusion.Ising.L : Type
number of parameters: 0
constructors:
ObeliskV6.Fusion.Ising.L.one : ObeliskV6.Fusion.Ising.L
ObeliskV6.Fusion.Ising.L.eta : ObeliskV6.Fusion.Ising.L
ObeliskV6.Fusion.Ising.L.N : ObeliskV6.Fusion.Ising.L
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.L

/--
info: def ObeliskV6.Fusion.Ising.sumL : (ObeliskV6.Fusion.Ising.L → Nat) → Nat :=
fun (f : ObeliskV6.Fusion.Ising.L → Nat) =>
  f ObeliskV6.Fusion.Ising.L.one + f ObeliskV6.Fusion.Ising.L.eta + f ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.sumL

/--
info: def ObeliskV6.Fusion.Ising.fus : ObeliskV6.Fusion.Ising.L → ObeliskV6.Fusion.Ising.L → ObeliskV6.Fusion.Ising.L → Nat :=
fun (x x_1 x_2 : ObeliskV6.Fusion.Ising.L) =>
  match x, x_1, x_2 with
  | ObeliskV6.Fusion.Ising.L.one, y, z => if y = z then 1 else 0
  | x, ObeliskV6.Fusion.Ising.L.one, z => if x = z then 1 else 0
  | ObeliskV6.Fusion.Ising.L.eta, ObeliskV6.Fusion.Ising.L.eta, z => if z = ObeliskV6.Fusion.Ising.L.one then 1 else 0
  | ObeliskV6.Fusion.Ising.L.eta, ObeliskV6.Fusion.Ising.L.N, z => if z = ObeliskV6.Fusion.Ising.L.N then 1 else 0
  | ObeliskV6.Fusion.Ising.L.N, ObeliskV6.Fusion.Ising.L.eta, z => if z = ObeliskV6.Fusion.Ising.L.N then 1 else 0
  | ObeliskV6.Fusion.Ising.L.N, ObeliskV6.Fusion.Ising.L.N, z => if z = ObeliskV6.Fusion.Ising.L.N then 0 else 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.fus

/--
info: def ObeliskV6.Fusion.Ising.isUnit : (ObeliskV6.Fusion.Ising.L → Nat) → Bool :=
fun (v : ObeliskV6.Fusion.Ising.L → Nat) =>
  v ObeliskV6.Fusion.Ising.L.one == 1 && v ObeliskV6.Fusion.Ising.L.eta == 0 && v ObeliskV6.Fusion.Ising.L.N == 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.isUnit

/--
info: def ObeliskV6.Fusion.Ising.dsq : ObeliskV6.Fusion.Ising.L → Nat :=
fun (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => 1
  | ObeliskV6.Fusion.Ising.L.eta => 1
  | ObeliskV6.Fusion.Ising.L.N => 2
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.dsq

/--
info: def ObeliskV6.Fusion.Ising.allL : (ObeliskV6.Fusion.Ising.L → Bool) → Bool :=
fun (f : ObeliskV6.Fusion.Ising.L → Bool) =>
  f ObeliskV6.Fusion.Ising.L.one && f ObeliskV6.Fusion.Ising.L.eta && f ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.allL

/--
info: def ObeliskV6.Fusion.Ising.mkDeg : Bool → Bool → Bool → ObeliskV6.Fusion.Ising.L → Bool :=
fun (a b c : Bool) (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => a
  | ObeliskV6.Fusion.Ising.L.eta => b
  | ObeliskV6.Fusion.Ising.L.N => c
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.mkDeg

/--
info: def ObeliskV6.Fusion.Ising.respects : (ObeliskV6.Fusion.Ising.L → Bool) → Bool :=
fun (deg : ObeliskV6.Fusion.Ising.L → Bool) =>
  ObeliskV6.Fusion.Ising.allL fun (x : ObeliskV6.Fusion.Ising.L) =>
    ObeliskV6.Fusion.Ising.allL fun (y : ObeliskV6.Fusion.Ising.L) =>
      ObeliskV6.Fusion.Ising.allL fun (z : ObeliskV6.Fusion.Ising.L) =>
        ObeliskV6.Fusion.Ising.fus x y z == 0 || deg z == (deg x ^^ deg y)
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.respects

/--
info: def ObeliskV6.Fusion.Ising.deg : ObeliskV6.Fusion.Ising.L → Bool :=
ObeliskV6.Fusion.Ising.mkDeg false false true
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.deg

/--
info: def ObeliskV6.Fusion.Ising.grade : Bool → List ObeliskV6.Fusion.Ising.L :=
fun (g : Bool) =>
  List.filter (fun (x : ObeliskV6.Fusion.Ising.L) => ObeliskV6.Fusion.Ising.deg x == g)
    [ObeliskV6.Fusion.Ising.L.one, ObeliskV6.Fusion.Ising.L.eta, ObeliskV6.Fusion.Ising.L.N]
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.grade

/--
info: 'ObeliskV6.Fusion.Ising.fus_unit' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.fus_unit

/--
info: ObeliskV6.Fusion.Ising.fus_unit (y z : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.one y z = if y = z then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.fus_unit

/--
info: 'ObeliskV6.Fusion.Ising.fus_comm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.fus_comm

/--
info: ObeliskV6.Fusion.Ising.fus_comm (x y z : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.fus x y z = ObeliskV6.Fusion.Ising.fus y x z
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.fus_comm

/--
info: 'ObeliskV6.Fusion.Ising.fus_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.fus_assoc

/--
info: ObeliskV6.Fusion.Ising.fus_assoc (x y z w : ObeliskV6.Fusion.Ising.L) :
  (ObeliskV6.Fusion.Ising.sumL fun (u : ObeliskV6.Fusion.Ising.L) =>
      ObeliskV6.Fusion.Ising.fus x y u * ObeliskV6.Fusion.Ising.fus u z w) =
    ObeliskV6.Fusion.Ising.sumL fun (u : ObeliskV6.Fusion.Ising.L) =>
      ObeliskV6.Fusion.Ising.fus y z u * ObeliskV6.Fusion.Ising.fus x u w
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.fus_assoc

/--
info: 'ObeliskV6.Fusion.Ising.based_selfdual' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.based_selfdual

/--
info: ObeliskV6.Fusion.Ising.based_selfdual (x y : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.one = if x = y then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.based_selfdual

/--
info: 'ObeliskV6.Fusion.Ising.eta_inverse' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.eta_inverse

/--
info: ObeliskV6.Fusion.Ising.eta_inverse :
  ObeliskV6.Fusion.Ising.isUnit (ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.eta ObeliskV6.Fusion.Ising.L.eta) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.eta_inverse

/--
info: 'ObeliskV6.Fusion.Ising.N_no_inverse' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.N_no_inverse

/--
info: ObeliskV6.Fusion.Ising.N_no_inverse (y : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.isUnit (ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N y) = false
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.N_no_inverse

/--
info: 'ObeliskV6.Fusion.Ising.N_N_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.N_N_two

/--
info: ObeliskV6.Fusion.Ising.N_N_two :
  ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.one = 1 ∧
    ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.eta = 1 ∧
      ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N = 0 ∧
        ObeliskV6.Fusion.Ising.sumL (ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N) =
          2
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.N_N_two

/--
info: 'ObeliskV6.Fusion.Ising.no_nat_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.no_nat_size

/--
info: ObeliskV6.Fusion.Ising.no_nat_size :
  ¬∃ (d : ObeliskV6.Fusion.Ising.L → Nat),
      d ObeliskV6.Fusion.Ising.L.one = 1 ∧
        ∀ (x y : ObeliskV6.Fusion.Ising.L),
          d x * d y =
            ObeliskV6.Fusion.Ising.sumL fun (z : ObeliskV6.Fusion.Ising.L) => ObeliskV6.Fusion.Ising.fus x y z * d z
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.no_nat_size

/--
info: 'ObeliskV6.Fusion.Ising.dsq_rules' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.dsq_rules

/--
info: ObeliskV6.Fusion.Ising.dsq_rules :
  ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta * ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta =
      ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.one ∧
    ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N =
      ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.one + ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.dsq_rules

/--
info: 'ObeliskV6.Fusion.Ising.dsq_N_from_rules' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.dsq_N_from_rules

/--
info: ObeliskV6.Fusion.Ising.dsq_N_from_rules :
  ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N =
    ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.one *
        ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.one +
      ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.eta *
        ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.dsq_N_from_rules

/--
info: 'ObeliskV6.Fusion.Ising.total_four' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.total_four

/--
info: ObeliskV6.Fusion.Ising.total_four : ObeliskV6.Fusion.Ising.sumL ObeliskV6.Fusion.Ising.dsq = 4
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.total_four

/--
info: 'ObeliskV6.Fusion.Ising.grading_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.grading_unique

/--
info: ObeliskV6.Fusion.Ising.grading_unique (a b c : Bool)
  (h : ObeliskV6.Fusion.Ising.respects (ObeliskV6.Fusion.Ising.mkDeg a b c) = true) :
  (a, b, c) = (false, false, false) ∨ (a, b, c) = (false, false, true)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.grading_unique

/--
info: 'ObeliskV6.Fusion.Ising.deg_respects' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.deg_respects

/--
info: ObeliskV6.Fusion.Ising.deg_respects : ObeliskV6.Fusion.Ising.respects ObeliskV6.Fusion.Ising.deg = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.deg_respects

/--
info: 'ObeliskV6.Fusion.Ising.grade_counts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.grade_counts

/--
info: ObeliskV6.Fusion.Ising.grade_counts :
  ObeliskV6.Fusion.Ising.grade false = [ObeliskV6.Fusion.Ising.L.one, ObeliskV6.Fusion.Ising.L.eta] ∧
    ObeliskV6.Fusion.Ising.grade true = [ObeliskV6.Fusion.Ising.L.N]
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.grade_counts

/-! ## `ObeliskV6/Fusion/Ising.lean` -/

/--
info: 'ObeliskV6.Fusion.Ising.sq_eq_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.sq_eq_one

/--
info: ObeliskV6.Fusion.Ising.sq_eq_one (n : Nat) (h : n * n = 1) : n = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.sq_eq_one

/--
info: 'ObeliskV6.Fusion.Ising.sq_ne_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Ising.sq_ne_two

/--
info: ObeliskV6.Fusion.Ising.sq_ne_two (n : Nat) : n * n ≠ 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.Ising.sq_ne_two
