import ObeliskV6.Fusion.Ising
import ObeliskV6.Fusion.Convolution
import ObeliskV6.Fusion.TermCount
import ObeliskV6.Fusion.KramersWannier
import ObeliskV6.Fusion.Rings
import ObeliskV6.Fusion.Dimensions

/-! # Guardrails for the layer `Fusion`. See `Guardrails.lean` for the rules. -/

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

/-! ## Fusion: a constant element under convolution is not a unit (Lemma 7) — `ObeliskV6/Fusion/Convolution.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Fusion.Convolution.S.eq_1 : ∀ {α : Type} [inst : Add α] [inst_1 : Zero α]
  (x : Nat → α), ObeliskV6.Fusion.Convolution.S 0 x = 0
@[backward_defeq] theorem ObeliskV6.Fusion.Convolution.S.eq_2 : ∀ {α : Type} [inst : Add α] [inst_1 : Zero α]
  (x : Nat → α) (n : Nat), ObeliskV6.Fusion.Convolution.S n.succ x = ObeliskV6.Fusion.Convolution.S n x + x n
-/
#guard_msgs in
#print equations ObeliskV6.Fusion.Convolution.S

/--
info: def ObeliskV6.Fusion.Convolution.conv : {α : Type} →
  [Add α] → [Zero α] → [Mul α] → (Nat → Nat → Nat) → Nat → (Nat → α) → (Nat → α) → Nat → α :=
fun {α : Type} [Add α] [Zero α] [Mul α] (op : Nat → Nat → Nat) (n : Nat) (f g : Nat → α) (k : Nat) =>
  ObeliskV6.Fusion.Convolution.S n fun (i : Nat) => f (op k i) * g i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.conv

/--
info: def ObeliskV6.Fusion.Convolution.delta : {α : Type} → [Zero α] → [One α] → Nat → Nat → α :=
fun {α : Type} [Zero α] [One α] (h i : Nat) => if i = h then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.delta

/--
info: def ObeliskV6.Fusion.Convolution.C : Nat → Int :=
fun (x : Nat) => 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.C

/--
info: def ObeliskV6.Fusion.Convolution.zmod : Nat → Nat → Nat → Nat :=
fun (n k i : Nat) => (k + n - i) % n
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.zmod

/--
info: def ObeliskV6.Fusion.Convolution.z2cube : Nat → Nat → Nat :=
fun (k i : Nat) => k ^^^ i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.z2cube

/--
info: 'ObeliskV6.Fusion.Convolution.C_absorbs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: ObeliskV6.Fusion.Convolution.C_absorbs (op : Nat → Nat → Nat) (n h : Nat) (hh : h < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C (ObeliskV6.Fusion.Convolution.delta h) k =
    ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: 'ObeliskV6.Fusion.Convolution.C_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_sq

/--
info: ObeliskV6.Fusion.Convolution.C_sq (op : Nat → Nat → Nat) (n k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C k =
    (↑n : Int) * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_sq

/--
info: 'ObeliskV6.Fusion.Convolution.C_annihilates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: ObeliskV6.Fusion.Convolution.C_annihilates (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C
      (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i) k =
    0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: 'ObeliskV6.Fusion.Convolution.factors_nonzero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: ObeliskV6.Fusion.Convolution.factors_nonzero (n : Nat) (_hn : 1 < n) :
  ObeliskV6.Fusion.Convolution.C 1 ≠ 0 ∧
    ObeliskV6.Fusion.Convolution.C 1 - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 1 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: 'ObeliskV6.Fusion.Convolution.no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.no_inverse

/--
info: ObeliskV6.Fusion.Convolution.no_inverse {α : Type} [Add α] [Zero α] [Mul α] [One α] (h10 : 1 ≠ 0) (op : Nat → Nat → Nat)
  (n : Nat) (hn : 1 < n) (c : α) :
  ¬∃ (u : Nat → α),
      ∀ (k : Nat),
        k < n → ObeliskV6.Fusion.Convolution.conv op n (fun (x : Nat) => c) u k = ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.C_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.C_no_inverse (op : Nat → Nat → Nat) (n : Nat) (hn : 1 < n) :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < n →
          ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.trivial_H_invertible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: ObeliskV6.Fusion.Convolution.trivial_H_invertible (op : Nat → Nat → Nat) :
  ObeliskV6.Fusion.Convolution.C 0 = ObeliskV6.Fusion.Convolution.delta 0 0 ∧
    ObeliskV6.Fusion.Convolution.conv op 1 ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C 0 =
      ObeliskV6.Fusion.Convolution.delta 0 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: 'ObeliskV6.Fusion.Convolution.delta0_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: ObeliskV6.Fusion.Convolution.delta0_unit (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (f : Nat → Int) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n f (ObeliskV6.Fusion.Convolution.delta 0) k = f (op k 0)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: 'ObeliskV6.Fusion.Convolution.zmod_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: ObeliskV6.Fusion.Convolution.zmod_unit (n k : Nat) (hk : k < n) : ObeliskV6.Fusion.Convolution.zmod n k 0 = k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: 'ObeliskV6.Fusion.Convolution.z2cube_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: ObeliskV6.Fusion.Convolution.z2cube_unit :
  ((List.range 8).all fun (k : Nat) => ObeliskV6.Fusion.Convolution.z2cube k 0 == k) = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: 'ObeliskV6.Fusion.Convolution.rule_n2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.rule_n2

/--
info: ObeliskV6.Fusion.Convolution.rule_n2 :
  ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 0 =
      2 * ObeliskV6.Fusion.Convolution.C 0 ∧
    ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 1 =
      2 * ObeliskV6.Fusion.Convolution.C 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.rule_n2

/--
info: 'ObeliskV6.Fusion.Convolution.small_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.small_cases

/--
info: ObeliskV6.Fusion.Convolution.small_cases :
  ([2, 3, 4].all fun (n : Nat) =>
      (List.range n).all fun (k : Nat) =>
        ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              ObeliskV6.Fusion.Convolution.C k ==
            (↑n : Int) &&
          ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i)
              k ==
            0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.small_cases

/--
info: 'ObeliskV6.Fusion.Convolution.T3_square' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_square

/--
info: ObeliskV6.Fusion.Convolution.T3_square (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C
      ObeliskV6.Fusion.Convolution.C k =
    8 * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_square

/--
info: 'ObeliskV6.Fusion.Convolution.T3_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.T3_no_inverse :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < 8 →
          ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_no_inverse

/-! ## Fusion: term count of the KOZ fusion rule (Lemma 11) — `ObeliskV6/Fusion/TermCount.lean` -/

/--
info: def ObeliskV6.Fusion.TermCount.homCount : Nat → Nat → Nat :=
fun (m N : Nat) => (List.filter (fun (x : Nat) => m * x % N == 0) (List.range N)).length
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.homCount

/--
info: def ObeliskV6.Fusion.TermCount.terms : Nat → Nat × List Nat → Nat :=
fun (N : Nat) (H : Nat × List Nat) =>
  N ^ H.fst *
    List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1
      (List.map (fun (t : Nat) => ObeliskV6.Fusion.TermCount.homCount t N) H.snd)
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.terms

/--
info: def ObeliskV6.Fusion.TermCount.S3 : Nat × List Nat :=
(0, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S3

/--
info: def ObeliskV6.Fusion.TermCount.L31 : Nat × List Nat :=
(0, [3])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.L31

/--
info: def ObeliskV6.Fusion.TermCount.RP3 : Nat × List Nat :=
(0, [2])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.RP3

/--
info: def ObeliskV6.Fusion.TermCount.S1S2 : Nat × List Nat :=
(1, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S1S2

/--
info: def ObeliskV6.Fusion.TermCount.T3 : Nat × List Nat :=
(3, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.T3

/--
info: def ObeliskV6.Fusion.TermCount.oneTermRule : Nat → Nat × List Nat → Bool :=
fun (N : Nat) (H : Nat × List Nat) => H.fst == 0 && H.snd.all fun (t : Nat) => t.gcd N == 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.oneTermRule

/--
info: 'ObeliskV6.Fusion.TermCount.hom_count_gcd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: ObeliskV6.Fusion.TermCount.hom_count_gcd :
  ((List.range 12).all fun (i : Nat) =>
      (List.range 12).all fun (j : Nat) => ObeliskV6.Fusion.TermCount.homCount (i + 1) (j + 1) == (i + 1).gcd (j + 1)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: 'ObeliskV6.Fusion.TermCount.terms_N2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.terms_N2

/--
info: ObeliskV6.Fusion.TermCount.terms_N2 :
  ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S3 = 1 ∧
    ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.L31 = 1 ∧
      ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.RP3 = 2 ∧
        ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S1S2 = 2 ∧
          ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.T3 = 8
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.terms_N2

/--
info: 'ObeliskV6.Fusion.TermCount.one_term_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.one_term_iff

/--
info: ObeliskV6.Fusion.TermCount.one_term_iff :
  ([2, 3].all fun (N : Nat) =>
      [ObeliskV6.Fusion.TermCount.S3, ObeliskV6.Fusion.TermCount.L31, ObeliskV6.Fusion.TermCount.RP3,
            ObeliskV6.Fusion.TermCount.S1S2, ObeliskV6.Fusion.TermCount.T3, (0, [4]), (0, [5]), (0, [6])].all
        fun (H : Nat × List Nat) =>
        (ObeliskV6.Fusion.TermCount.terms N H == 1) == ObeliskV6.Fusion.TermCount.oneTermRule N H) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.one_term_iff

/-! ## `ObeliskV6/Fusion/Ising.lean` -/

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
info: def ObeliskV6.Fusion.Ising.isUnit : (ObeliskV6.Fusion.Ising.L → Nat) → Bool :=
fun (v : ObeliskV6.Fusion.Ising.L → Nat) =>
  v ObeliskV6.Fusion.Ising.L.one == 1 && v ObeliskV6.Fusion.Ising.L.eta == 0 && v ObeliskV6.Fusion.Ising.L.N == 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.isUnit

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
info: def ObeliskV6.Fusion.Ising.deg : ObeliskV6.Fusion.Ising.L → Bool :=
ObeliskV6.Fusion.Ising.mkDeg false false true
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.deg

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
info: def ObeliskV6.Fusion.Ising.grade : Bool → List ObeliskV6.Fusion.Ising.L :=
fun (g : Bool) =>
  List.filter (fun (x : ObeliskV6.Fusion.Ising.L) => ObeliskV6.Fusion.Ising.deg x == g)
    [ObeliskV6.Fusion.Ising.L.one, ObeliskV6.Fusion.Ising.L.eta, ObeliskV6.Fusion.Ising.L.N]
-/
#guard_msgs in
#print ObeliskV6.Fusion.Ising.grade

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

/-! ## `ObeliskV6/Fusion/Convolution.lean` -/

/--
info: def ObeliskV6.Fusion.Convolution.S : {α : Type} → [Add α] → [Zero α] → Nat → (Nat → α) → α :=
fun {α : Type} [Add α] [Zero α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x ObeliskV6.Fusion.Convolution.S._f x_1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.S

/--
info: def ObeliskV6.Fusion.Convolution.conv : {α : Type} →
  [Add α] → [Zero α] → [Mul α] → (Nat → Nat → Nat) → Nat → (Nat → α) → (Nat → α) → Nat → α :=
fun {α : Type} [Add α] [Zero α] [Mul α] (op : Nat → Nat → Nat) (n : Nat) (f g : Nat → α) (k : Nat) =>
  ObeliskV6.Fusion.Convolution.S n fun (i : Nat) => f (op k i) * g i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.conv

/--
info: def ObeliskV6.Fusion.Convolution.delta : {α : Type} → [Zero α] → [One α] → Nat → Nat → α :=
fun {α : Type} [Zero α] [One α] (h i : Nat) => if i = h then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.delta

/--
info: def ObeliskV6.Fusion.Convolution.C : Nat → Int :=
fun (x : Nat) => 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.C

/--
info: 'ObeliskV6.Fusion.Convolution.S_pick' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_pick

/--
info: ObeliskV6.Fusion.Convolution.S_pick (g : Nat → Int) (h n : Nat) :
  (ObeliskV6.Fusion.Convolution.S n fun (i : Nat) => g i * ObeliskV6.Fusion.Convolution.delta h i) =
    if h < n then g h else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_pick

/--
info: 'ObeliskV6.Fusion.Convolution.S_delta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_delta

/--
info: ObeliskV6.Fusion.Convolution.S_delta (h n : Nat) (hh : h < n) :
  ObeliskV6.Fusion.Convolution.S n (ObeliskV6.Fusion.Convolution.delta h) = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_delta

/--
info: 'ObeliskV6.Fusion.Convolution.S_const' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_const

/--
info: ObeliskV6.Fusion.Convolution.S_const (n : Nat) : (ObeliskV6.Fusion.Convolution.S n fun (x : Nat) => 1) = (↑n : Int)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_const

/--
info: 'ObeliskV6.Fusion.Convolution.S_lin' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_lin

/--
info: ObeliskV6.Fusion.Convolution.S_lin (a b : Nat → Int) (c : Int) (m : Nat) :
  (ObeliskV6.Fusion.Convolution.S m fun (i : Nat) => a i - c * b i) =
    ObeliskV6.Fusion.Convolution.S m a - c * ObeliskV6.Fusion.Convolution.S m b
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_lin

/--
info: 'ObeliskV6.Fusion.Convolution.C_absorbs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: ObeliskV6.Fusion.Convolution.C_absorbs (op : Nat → Nat → Nat) (n h : Nat) (hh : h < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C (ObeliskV6.Fusion.Convolution.delta h) k =
    ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: 'ObeliskV6.Fusion.Convolution.C_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_sq

/--
info: ObeliskV6.Fusion.Convolution.C_sq (op : Nat → Nat → Nat) (n k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C k =
    (↑n : Int) * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_sq

/--
info: 'ObeliskV6.Fusion.Convolution.C_annihilates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: ObeliskV6.Fusion.Convolution.C_annihilates (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C
      (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i) k =
    0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: 'ObeliskV6.Fusion.Convolution.factors_nonzero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: ObeliskV6.Fusion.Convolution.factors_nonzero (n : Nat) (_hn : 1 < n) :
  ObeliskV6.Fusion.Convolution.C 1 ≠ 0 ∧
    ObeliskV6.Fusion.Convolution.C 1 - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 1 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: 'ObeliskV6.Fusion.Convolution.no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.no_inverse

/--
info: ObeliskV6.Fusion.Convolution.no_inverse {α : Type} [Add α] [Zero α] [Mul α] [One α] (h10 : 1 ≠ 0) (op : Nat → Nat → Nat)
  (n : Nat) (hn : 1 < n) (c : α) :
  ¬∃ (u : Nat → α),
      ∀ (k : Nat),
        k < n → ObeliskV6.Fusion.Convolution.conv op n (fun (x : Nat) => c) u k = ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.C_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.C_no_inverse (op : Nat → Nat → Nat) (n : Nat) (hn : 1 < n) :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < n →
          ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.trivial_H_invertible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: ObeliskV6.Fusion.Convolution.trivial_H_invertible (op : Nat → Nat → Nat) :
  ObeliskV6.Fusion.Convolution.C 0 = ObeliskV6.Fusion.Convolution.delta 0 0 ∧
    ObeliskV6.Fusion.Convolution.conv op 1 ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C 0 =
      ObeliskV6.Fusion.Convolution.delta 0 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: 'ObeliskV6.Fusion.Convolution.delta0_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: ObeliskV6.Fusion.Convolution.delta0_unit (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (f : Nat → Int) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n f (ObeliskV6.Fusion.Convolution.delta 0) k = f (op k 0)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: def ObeliskV6.Fusion.Convolution.zmod : Nat → Nat → Nat → Nat :=
fun (n k i : Nat) => (k + n - i) % n
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.zmod

/--
info: 'ObeliskV6.Fusion.Convolution.zmod_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: ObeliskV6.Fusion.Convolution.zmod_unit (n k : Nat) (hk : k < n) : ObeliskV6.Fusion.Convolution.zmod n k 0 = k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: def ObeliskV6.Fusion.Convolution.z2cube : Nat → Nat → Nat :=
fun (k i : Nat) => k ^^^ i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.z2cube

/--
info: 'ObeliskV6.Fusion.Convolution.z2cube_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: ObeliskV6.Fusion.Convolution.z2cube_unit :
  ((List.range 8).all fun (k : Nat) => ObeliskV6.Fusion.Convolution.z2cube k 0 == k) = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: 'ObeliskV6.Fusion.Convolution.rule_n2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.rule_n2

/--
info: ObeliskV6.Fusion.Convolution.rule_n2 :
  ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 0 =
      2 * ObeliskV6.Fusion.Convolution.C 0 ∧
    ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 1 =
      2 * ObeliskV6.Fusion.Convolution.C 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.rule_n2

/--
info: 'ObeliskV6.Fusion.Convolution.small_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.small_cases

/--
info: ObeliskV6.Fusion.Convolution.small_cases :
  ([2, 3, 4].all fun (n : Nat) =>
      (List.range n).all fun (k : Nat) =>
        ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              ObeliskV6.Fusion.Convolution.C k ==
            (↑n : Int) &&
          ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i)
              k ==
            0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.small_cases

/--
info: 'ObeliskV6.Fusion.Convolution.T3_square' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_square

/--
info: ObeliskV6.Fusion.Convolution.T3_square (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C
      ObeliskV6.Fusion.Convolution.C k =
    8 * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_square

/--
info: 'ObeliskV6.Fusion.Convolution.T3_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.T3_no_inverse :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < 8 →
          ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_no_inverse

/-! ## `ObeliskV6/Fusion/TermCount.lean` -/

/--
info: def ObeliskV6.Fusion.TermCount.homCount : Nat → Nat → Nat :=
fun (m N : Nat) => (List.filter (fun (x : Nat) => m * x % N == 0) (List.range N)).length
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.homCount

/--
info: 'ObeliskV6.Fusion.TermCount.hom_count_gcd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: ObeliskV6.Fusion.TermCount.hom_count_gcd :
  ((List.range 12).all fun (i : Nat) =>
      (List.range 12).all fun (j : Nat) => ObeliskV6.Fusion.TermCount.homCount (i + 1) (j + 1) == (i + 1).gcd (j + 1)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.hom_count_gcd

/--
info: def ObeliskV6.Fusion.TermCount.terms : Nat → Nat × List Nat → Nat :=
fun (N : Nat) (H : Nat × List Nat) =>
  N ^ H.fst *
    List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1
      (List.map (fun (t : Nat) => ObeliskV6.Fusion.TermCount.homCount t N) H.snd)
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.terms

/--
info: def ObeliskV6.Fusion.TermCount.S3 : Nat × List Nat :=
(0, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S3

/--
info: def ObeliskV6.Fusion.TermCount.L31 : Nat × List Nat :=
(0, [3])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.L31

/--
info: def ObeliskV6.Fusion.TermCount.RP3 : Nat × List Nat :=
(0, [2])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.RP3

/--
info: def ObeliskV6.Fusion.TermCount.S1S2 : Nat × List Nat :=
(1, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.S1S2

/--
info: def ObeliskV6.Fusion.TermCount.T3 : Nat × List Nat :=
(3, [])
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.T3

/--
info: 'ObeliskV6.Fusion.TermCount.terms_N2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.terms_N2

/--
info: ObeliskV6.Fusion.TermCount.terms_N2 :
  ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S3 = 1 ∧
    ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.L31 = 1 ∧
      ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.RP3 = 2 ∧
        ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S1S2 = 2 ∧
          ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.T3 = 8
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.terms_N2

/--
info: def ObeliskV6.Fusion.TermCount.oneTermRule : Nat → Nat × List Nat → Bool :=
fun (N : Nat) (H : Nat × List Nat) => H.fst == 0 && H.snd.all fun (t : Nat) => t.gcd N == 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.TermCount.oneTermRule

/--
info: 'ObeliskV6.Fusion.TermCount.one_term_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.one_term_iff

/--
info: ObeliskV6.Fusion.TermCount.one_term_iff :
  ([2, 3].all fun (N : Nat) =>
      [ObeliskV6.Fusion.TermCount.S3, ObeliskV6.Fusion.TermCount.L31, ObeliskV6.Fusion.TermCount.RP3,
            ObeliskV6.Fusion.TermCount.S1S2, ObeliskV6.Fusion.TermCount.T3, (0, [4]), (0, [5]), (0, [6])].all
        fun (H : Nat × List Nat) =>
        (ObeliskV6.Fusion.TermCount.terms N H == 1) == ObeliskV6.Fusion.TermCount.oneTermRule N H) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.one_term_iff

/-! ## `ObeliskV6/Fusion/KramersWannier.lean` -/

/--
info: def ObeliskV6.Fusion.KramersWannier.bit : Nat → Nat → Nat :=
fun (s j : Nat) => if s.testBit j = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.bit

/--
info: def ObeliskV6.Fusion.KramersWannier.D : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) =>
  have e :=
    List.foldl
      (fun (acc j : Nat) =>
        acc +
          ObeliskV6.Fusion.KramersWannier.bit s' j *
            ((ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2))
      0 (List.range N);
  if e % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.D

/--
info: def ObeliskV6.Fusion.KramersWannier.eta : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) => if s' = 2 ^ N - 1 ^^^ s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.eta

/--
info: def ObeliskV6.Fusion.KramersWannier.one : Nat → Nat → Int :=
fun (s' s : Nat) => if s' = s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.one

/--
info: def ObeliskV6.Fusion.KramersWannier.shiftState : Nat → Nat → Nat :=
fun (N s : Nat) =>
  List.foldl (fun (acc j : Nat) => acc + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N) * 2 ^ j) 0 (List.range N)
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.shiftState

/--
info: def ObeliskV6.Fusion.KramersWannier.T : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) => if s' = ObeliskV6.Fusion.KramersWannier.shiftState N s then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.T

/--
info: def ObeliskV6.Fusion.KramersWannier.H : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) =>
  have zz :=
    List.foldl
      (fun (acc : Int) (j : Nat) =>
        acc +
          (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s j) : Int)) *
            (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) : Int)))
      0 (List.range N);
  have diag := if s' = s then -zz else 0;
  have flips := List.foldl (fun (acc : Int) (j : Nat) => acc + if s' = s ^^^ 2 ^ j then -1 else 0) 0 (List.range N);
  diag + flips
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.H

/--
info: def ObeliskV6.Fusion.KramersWannier.mul : Nat → (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (M : Nat) (A B : Nat → Nat → Int) (i k : Nat) =>
  List.foldl (fun (acc : Int) (j : Nat) => acc + A i j * B j k) 0 (List.range M)
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.mul

/--
info: def ObeliskV6.Fusion.KramersWannier.tr : (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A : Nat → Nat → Int) (i k : Nat) => A k i
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.tr

/--
info: def ObeliskV6.Fusion.KramersWannier.allEq : Nat → (Nat → Nat → Int) → (Nat → Nat → Int) → Bool :=
fun (M : Nat) (A B : Nat → Nat → Int) =>
  (List.range M).all fun (i : Nat) => (List.range M).all fun (k : Nat) => A i k == B i k
-/
#guard_msgs in
#print ObeliskV6.Fusion.KramersWannier.allEq

/--
info: 'ObeliskV6.Fusion.KramersWannier.dtd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.dtd_three

/--
info: ObeliskV6.Fusion.KramersWannier.dtd_three :
  (ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 3))
        (ObeliskV6.Fusion.KramersWannier.D 3))
      fun (i k : Nat) => 8 * (ObeliskV6.Fusion.KramersWannier.one i k + ObeliskV6.Fusion.KramersWannier.eta 3 i k)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.dtd_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.dtd_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.dtd_four

/--
info: ObeliskV6.Fusion.KramersWannier.dtd_four :
  (ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 4))
        (ObeliskV6.Fusion.KramersWannier.D 4))
      fun (i k : Nat) => 16 * (ObeliskV6.Fusion.KramersWannier.one i k + ObeliskV6.Fusion.KramersWannier.eta 4 i k)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.dtd_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.kills_odd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.kills_odd_three

/--
info: ObeliskV6.Fusion.KramersWannier.kills_odd_three :
  ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.eta 3))
      (ObeliskV6.Fusion.KramersWannier.D 3) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.kills_odd_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.kills_odd_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.kills_odd_four

/--
info: ObeliskV6.Fusion.KramersWannier.kills_odd_four :
  ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.eta 4))
      (ObeliskV6.Fusion.KramersWannier.D 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.kills_odd_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.square_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.square_three

/--
info: ObeliskV6.Fusion.KramersWannier.square_three :
  (ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.D 3))
      fun (i k : Nat) =>
      8 *
        ObeliskV6.Fusion.KramersWannier.mul 8
          (fun (a b : Nat) => ObeliskV6.Fusion.KramersWannier.one a b + ObeliskV6.Fusion.KramersWannier.eta 3 a b)
          (ObeliskV6.Fusion.KramersWannier.T 3) i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.square_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.square_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.square_four

/--
info: ObeliskV6.Fusion.KramersWannier.square_four :
  (ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.D 4))
      fun (i k : Nat) =>
      16 *
        ObeliskV6.Fusion.KramersWannier.mul 16
          (fun (a b : Nat) => ObeliskV6.Fusion.KramersWannier.one a b + ObeliskV6.Fusion.KramersWannier.eta 4 a b)
          (ObeliskV6.Fusion.KramersWannier.T 4) i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.square_four

/--
info: 'ObeliskV6.Fusion.KramersWannier.commutes_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.commutes_three

/--
info: ObeliskV6.Fusion.KramersWannier.commutes_three :
  ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.H 3)
        (ObeliskV6.Fusion.KramersWannier.D 3))
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.H 3)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.commutes_three

/--
info: 'ObeliskV6.Fusion.KramersWannier.commutes_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.KramersWannier.commutes_four

/--
info: ObeliskV6.Fusion.KramersWannier.commutes_four :
  ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.H 4)
        (ObeliskV6.Fusion.KramersWannier.D 4))
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.H 4)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.KramersWannier.commutes_four

/-! ## ObeliskV6.Fusion.TermCount — `ObeliskV6/Fusion/TermCount.lean` -/

/--
info: 'ObeliskV6.Fusion.TermCount.count_multiples_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.count_multiples_step

/--
info: ObeliskV6.Fusion.TermCount.count_multiples_step (q d : Nat) (hd : 0 < d) :
  (List.filter (fun (x : Nat) => x % d == 0) (List.range ((q + 1) * d))).length =
    (List.filter (fun (x : Nat) => x % d == 0) (List.range (q * d))).length + 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.count_multiples_step

/--
info: 'ObeliskV6.Fusion.TermCount.count_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.count_multiples

/--
info: ObeliskV6.Fusion.TermCount.count_multiples (q d : Nat) (hd : 0 < d) :
  (List.filter (fun (x : Nat) => x % d == 0) (List.range (q * d))).length = q
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.count_multiples

/--
info: 'ObeliskV6.Fusion.TermCount.homCount_eq_gcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.homCount_eq_gcd

/--
info: ObeliskV6.Fusion.TermCount.homCount_eq_gcd (m N : Nat) (_hm : 0 < m) (hN : 0 < N) :
  ObeliskV6.Fusion.TermCount.homCount m N = m.gcd N
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.homCount_eq_gcd

/--
info: 'ObeliskV6.Fusion.TermCount.foldl_mul_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.foldl_mul_eq

/--
info: ObeliskV6.Fusion.TermCount.foldl_mul_eq (acc : Nat) (l : List Nat) :
  List.foldl (fun (x1 x2 : Nat) => x1 * x2) acc l = acc * List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1 l
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.foldl_mul_eq

/--
info: 'ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff

/--
info: ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff (a b : Nat) : a * b = 1 ↔ a = 1 ∧ b = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.nat_mul_eq_one_iff

/--
info: 'ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff

/--
info: ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff (l : List Nat) (hpos : ∀ (x : Nat), x ∈ l → 0 < x) :
  List.foldl (fun (x1 x2 : Nat) => x1 * x2) 1 l = 1 ↔ ∀ (x : Nat), x ∈ l → x = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.foldl_mul_eq_one_iff

/--
info: 'ObeliskV6.Fusion.TermCount.one_term_iff_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.TermCount.one_term_iff_all

/--
info: ObeliskV6.Fusion.TermCount.one_term_iff_all (N : Nat) (hN : 2 ≤ N) (H : Nat × List Nat)
  (ht : ∀ (t : Nat), t ∈ H.snd → 0 < t) :
  ObeliskV6.Fusion.TermCount.terms N H = 1 ↔ H.fst = 0 ∧ ∀ (t : Nat), t ∈ H.snd → t.gcd N = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.TermCount.one_term_iff_all

/-! ## ObeliskV6.Fusion.Rings — `ObeliskV6/Fusion/Rings.lean` -/

/--
info: def ObeliskV6.Fusion.sumTo : (Nat → Nat) → Nat → Nat :=
fun (f : Nat → Nat) (x : Nat) => Nat.brecOn x (ObeliskV6.Fusion.sumTo._f f)
-/
#guard_msgs in
#print ObeliskV6.Fusion.sumTo

/--
info: def ObeliskV6.Fusion.allTo : Nat → (Nat → Bool) → Bool :=
fun (m : Nat) (p : Nat → Bool) => (List.range m).all p
-/
#guard_msgs in
#print ObeliskV6.Fusion.allTo

/--
info: 'ObeliskV6.Fusion.allTo_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.allTo_spec

/--
info: ObeliskV6.Fusion.allTo_spec {m : Nat} {p : Nat → Bool} (h : ObeliskV6.Fusion.allTo m p = true) {i : Nat} (hi : i < m) :
  p i = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.allTo_spec

/--
info: 'ObeliskV6.Fusion.allTo_intro' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.allTo_intro

/--
info: ObeliskV6.Fusion.allTo_intro {m : Nat} {p : Nat → Bool} (h : ∀ (i : Nat), i < m → p i = true) :
  ObeliskV6.Fusion.allTo m p = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.allTo_intro

/--
info: 'ObeliskV6.Fusion.sumTo_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.sumTo_congr

/--
info: ObeliskV6.Fusion.sumTo_congr (f g : Nat → Nat) (m : Nat) :
  (∀ (i : Nat), i < m → f i = g i) → ObeliskV6.Fusion.sumTo f m = ObeliskV6.Fusion.sumTo g m
-/
#guard_msgs in
#check ObeliskV6.Fusion.sumTo_congr

/--
info: 'ObeliskV6.Fusion.sumTo_eq_one_of_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.sumTo_eq_one_of_single

/--
info: ObeliskV6.Fusion.sumTo_eq_one_of_single (f : Nat → Nat) (j : Nat) (hf : f j = 1) (h0 : ∀ (i : Nat), i ≠ j → f i = 0)
  (m : Nat) : j < m → ObeliskV6.Fusion.sumTo f m = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.sumTo_eq_one_of_single

/--
info: structure ObeliskV6.Fusion.Table : Type
number of parameters: 0
fields:
  ObeliskV6.Fusion.Table.size : Nat
  ObeliskV6.Fusion.Table.N : Nat → Nat → Nat → Nat
  ObeliskV6.Fusion.Table.dual : Nat → Nat
constructor:
  ObeliskV6.Fusion.Table.mk (size : Nat) (N : Nat → Nat → Nat → Nat) (dual : Nat → Nat) : ObeliskV6.Fusion.Table
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table

/--
info: def ObeliskV6.Fusion.Table.unitCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      (T.N 0 a b == if a = b then 1 else 0) && T.N a 0 b == if a = b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.unitCheck

/--
info: def ObeliskV6.Fusion.Table.dualCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) => decide (T.dual a < T.size) && T.dual (T.dual a) == a
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.dualCheck

/--
info: def ObeliskV6.Fusion.Table.basedCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) => T.N a b 0 == if b = T.dual a then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.basedCheck

/--
info: def ObeliskV6.Fusion.Table.assocCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      ObeliskV6.Fusion.allTo T.size fun (c : Nat) =>
        ObeliskV6.Fusion.allTo T.size fun (d : Nat) =>
          ObeliskV6.Fusion.sumTo (fun (e : Nat) => T.N a b e * T.N e c d) T.size ==
            ObeliskV6.Fusion.sumTo (fun (e : Nat) => T.N b c e * T.N a e d) T.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.assocCheck

/--
info: def ObeliskV6.Fusion.Table.frobCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      ObeliskV6.Fusion.allTo T.size fun (c : Nat) => T.N a b c == T.N (T.dual a) c b
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.frobCheck

/--
info: structure ObeliskV6.Fusion.FusionRing : Type
number of parameters: 0
parents:
  ObeliskV6.Fusion.FusionRing.toTable : ObeliskV6.Fusion.Table
fields:
  ObeliskV6.Fusion.Table.size : Nat
  ObeliskV6.Fusion.Table.N : Nat → Nat → Nat → Nat
  ObeliskV6.Fusion.Table.dual : Nat → Nat
  ObeliskV6.Fusion.FusionRing.size_pos : 0 < self.size
  ObeliskV6.Fusion.FusionRing.unit_ok : self.unitCheck = true
  ObeliskV6.Fusion.FusionRing.dual_ok : self.dualCheck = true
  ObeliskV6.Fusion.FusionRing.based_ok : self.basedCheck = true
  ObeliskV6.Fusion.FusionRing.assoc_ok : self.assocCheck = true
  ObeliskV6.Fusion.FusionRing.frob_ok : self.frobCheck = true
constructor:
  ObeliskV6.Fusion.FusionRing.mk (toTable : ObeliskV6.Fusion.Table) (size_pos : 0 < toTable.size)
    (unit_ok : toTable.unitCheck = true) (dual_ok : toTable.dualCheck = true) (based_ok : toTable.basedCheck = true)
    (assoc_ok : toTable.assocCheck = true) (frob_ok : toTable.frobCheck = true) : ObeliskV6.Fusion.FusionRing
field notation resolution order:
  ObeliskV6.Fusion.FusionRing, ObeliskV6.Fusion.Table
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_left

/--
info: ObeliskV6.Fusion.FusionRing.unit_left (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size)
  (hb : b < F.size) : F.N 0 a b = if a = b then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_left

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_right

/--
info: ObeliskV6.Fusion.FusionRing.unit_right (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size)
  (hb : b < F.size) : F.N a 0 b = if a = b then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_right

/--
info: 'ObeliskV6.Fusion.FusionRing.dual_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.dual_lt

/--
info: ObeliskV6.Fusion.FusionRing.dual_lt (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) : F.dual a < F.size
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.dual_lt

/--
info: 'ObeliskV6.Fusion.FusionRing.dual_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.dual_dual

/--
info: ObeliskV6.Fusion.FusionRing.dual_dual (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.dual (F.dual a) = a
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.dual_dual

/--
info: 'ObeliskV6.Fusion.FusionRing.based' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.based

/--
info: ObeliskV6.Fusion.FusionRing.based (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size) (hb : b < F.size) :
  F.N a b 0 = if b = F.dual a then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.based

/--
info: 'ObeliskV6.Fusion.FusionRing.assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.assoc

/--
info: ObeliskV6.Fusion.FusionRing.assoc (F : ObeliskV6.Fusion.FusionRing) {a b c d : Nat} (ha : a < F.size) (hb : b < F.size)
  (hc : c < F.size) (hd : d < F.size) :
  ObeliskV6.Fusion.sumTo (fun (e : Nat) => F.N a b e * F.N e c d) F.size =
    ObeliskV6.Fusion.sumTo (fun (e : Nat) => F.N b c e * F.N a e d) F.size
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.assoc

/--
info: 'ObeliskV6.Fusion.FusionRing.frob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.frob

/--
info: ObeliskV6.Fusion.FusionRing.frob (F : ObeliskV6.Fusion.FusionRing) {a b c : Nat} (ha : a < F.size) (hb : b < F.size)
  (hc : c < F.size) : F.N a b c = F.N (F.dual a) c b
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.frob

/--
info: def ObeliskV6.Fusion.FusionRing.outcomes : ObeliskV6.Fusion.FusionRing → Nat → Nat → Nat :=
fun (F : ObeliskV6.Fusion.FusionRing) (a b : Nat) => ObeliskV6.Fusion.sumTo (F.N a b) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.outcomes

/--
info: def ObeliskV6.Fusion.FusionRing.Invertible : ObeliskV6.Fusion.FusionRing → Nat → Prop :=
fun (F : ObeliskV6.Fusion.FusionRing) (a : Nat) => F.outcomes a (F.dual a) = 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.Invertible

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_once

/--
info: ObeliskV6.Fusion.FusionRing.unit_once (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.N a (F.dual a) 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_once

/--
info: 'ObeliskV6.Fusion.FusionRing.invertible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.invertible_iff

/--
info: ObeliskV6.Fusion.FusionRing.invertible_iff (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.Invertible a ↔ ∀ (c : Nat), 0 < c → c < F.size → F.N a (F.dual a) c = 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.invertible_iff

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_invertible

/--
info: ObeliskV6.Fusion.FusionRing.unit_invertible (F : ObeliskV6.Fusion.FusionRing) : F.Invertible 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_invertible

/--
info: def ObeliskV6.Fusion.vecTable : Nat → ObeliskV6.Fusion.Table :=
fun (n : Nat) =>
  { size := n, N := fun (a b c : Nat) => if (a + b) % n = c then 1 else 0, dual := fun (a : Nat) => (n - a) % n }
-/
#guard_msgs in
#print ObeliskV6.Fusion.vecTable

/--
info: def ObeliskV6.Fusion.tyTable : Nat → ObeliskV6.Fusion.Table :=
fun (n : Nat) =>
  { size := n + 1,
    N := fun (a b c : Nat) =>
      if a < n ∧ b < n then if c = (a + b) % n then 1 else 0
      else if a < n ∨ b < n then if c = n then 1 else 0 else if c < n then 1 else 0,
    dual := fun (a : Nat) => if a < n then (n - a) % n else n }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyTable

/--
info: def ObeliskV6.Fusion.tyKleinTable : ObeliskV6.Fusion.Table :=
{ size := 5,
  N := fun (a b c : Nat) =>
    if a < 4 ∧ b < 4 then if c = a ^^^ b then 1 else 0
    else if a < 4 ∨ b < 4 then if c = 4 then 1 else 0 else if c < 4 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKleinTable

/--
info: def ObeliskV6.Fusion.isingTable : ObeliskV6.Fusion.Table :=
{ size := 3,
  N := fun (a b c : Nat) =>
    if a = 0 then if b = c then 1 else 0
    else
      if b = 0 then if a = c then 1 else 0
      else
        if a = 1 ∧ b = 1 then if c = 0 then 1 else 0
        else if a = 2 ∧ b = 2 then if c = 2 then 0 else 1 else if c = 2 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingTable

/--
info: def ObeliskV6.Fusion.fibTable : ObeliskV6.Fusion.Table :=
{ size := 2,
  N := fun (a b c : Nat) => if a = 0 then if b = c then 1 else 0 else if b = 0 then if a = c then 1 else 0 else 1,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.fibTable

/--
info: def ObeliskV6.Fusion.repS3Table : ObeliskV6.Fusion.Table :=
{ size := 3,
  N := fun (a b c : Nat) =>
    if a = 0 then if b = c then 1 else 0
    else
      if b = 0 then if a = c then 1 else 0
      else if a = 1 ∧ b = 1 then if c = 0 then 1 else 0 else if a = 2 ∧ b = 2 then 1 else if c = 2 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3Table

/--
info: def ObeliskV6.Fusion.FusionRing.ofChecks : (T : ObeliskV6.Fusion.Table) →
  0 < T.size →
    T.unitCheck = true →
      T.dualCheck = true →
        T.basedCheck = true → T.assocCheck = true → T.frobCheck = true → ObeliskV6.Fusion.FusionRing :=
fun (T : ObeliskV6.Fusion.Table) (h0 : 0 < T.size) (h1 : T.unitCheck = true) (h2 : T.dualCheck = true)
    (h3 : T.basedCheck = true) (h4 : T.assocCheck = true) (h5 : T.frobCheck = true) =>
  { toTable := T, size_pos := h0, unit_ok := h1, dual_ok := h2, based_ok := h3, assoc_ok := h4, frob_ok := h5 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.ofChecks

/--
info: def ObeliskV6.Fusion.vec1 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 1) ObeliskV6.Fusion.vec1._proof_1
  ObeliskV6.Fusion.vec1._proof_2 ObeliskV6.Fusion.vec1._proof_3 ObeliskV6.Fusion.vec1._proof_4
  ObeliskV6.Fusion.vec1._proof_5 ObeliskV6.Fusion.vec1._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec1

/--
info: def ObeliskV6.Fusion.vec2 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 2) ObeliskV6.Fusion.vec2._proof_1
  ObeliskV6.Fusion.vec2._proof_2 ObeliskV6.Fusion.vec2._proof_3 ObeliskV6.Fusion.vec2._proof_4
  ObeliskV6.Fusion.vec2._proof_5 ObeliskV6.Fusion.vec2._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec2

/--
info: def ObeliskV6.Fusion.vec3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 3) ObeliskV6.Fusion.vec3._proof_1
  ObeliskV6.Fusion.vec3._proof_2 ObeliskV6.Fusion.vec3._proof_3 ObeliskV6.Fusion.vec3._proof_4
  ObeliskV6.Fusion.vec3._proof_5 ObeliskV6.Fusion.vec3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec3

/--
info: def ObeliskV6.Fusion.vec4 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 4) ObeliskV6.Fusion.vec4._proof_1
  ObeliskV6.Fusion.vec4._proof_2 ObeliskV6.Fusion.vec4._proof_3 ObeliskV6.Fusion.vec4._proof_4
  ObeliskV6.Fusion.vec4._proof_5 ObeliskV6.Fusion.vec4._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec4

/--
info: def ObeliskV6.Fusion.vec5 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 5) ObeliskV6.Fusion.vec5._proof_1
  ObeliskV6.Fusion.vec5._proof_2 ObeliskV6.Fusion.vec5._proof_3 ObeliskV6.Fusion.vec5._proof_4
  ObeliskV6.Fusion.vec5._proof_5 ObeliskV6.Fusion.vec5._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec5

/--
info: def ObeliskV6.Fusion.ty1 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 1) ObeliskV6.Fusion.ty1._proof_1
  ObeliskV6.Fusion.ty1._proof_2 ObeliskV6.Fusion.ty1._proof_3 ObeliskV6.Fusion.ty1._proof_4
  ObeliskV6.Fusion.ty1._proof_5 ObeliskV6.Fusion.ty1._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty1

/--
info: def ObeliskV6.Fusion.ty2 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 2) ObeliskV6.Fusion.ty2._proof_1
  ObeliskV6.Fusion.ty2._proof_2 ObeliskV6.Fusion.ty2._proof_3 ObeliskV6.Fusion.ty2._proof_4
  ObeliskV6.Fusion.ty2._proof_5 ObeliskV6.Fusion.ty2._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty2

/--
info: def ObeliskV6.Fusion.ty3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 3) ObeliskV6.Fusion.ty3._proof_1
  ObeliskV6.Fusion.ty3._proof_2 ObeliskV6.Fusion.ty3._proof_3 ObeliskV6.Fusion.ty3._proof_4
  ObeliskV6.Fusion.ty3._proof_5 ObeliskV6.Fusion.ty3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty3

/--
info: def ObeliskV6.Fusion.ty4 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 4) ObeliskV6.Fusion.ty4._proof_1
  ObeliskV6.Fusion.ty4._proof_2 ObeliskV6.Fusion.ty4._proof_3 ObeliskV6.Fusion.ty4._proof_4
  ObeliskV6.Fusion.ty4._proof_5 ObeliskV6.Fusion.ty4._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty4

/--
info: def ObeliskV6.Fusion.ty5 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 5) ObeliskV6.Fusion.ty5._proof_1
  ObeliskV6.Fusion.ty5._proof_2 ObeliskV6.Fusion.ty5._proof_3 ObeliskV6.Fusion.ty5._proof_4
  ObeliskV6.Fusion.ty5._proof_5 ObeliskV6.Fusion.ty5._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty5

/--
info: def ObeliskV6.Fusion.tyKlein : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.tyKleinTable ObeliskV6.Fusion.tyKlein._proof_1
  ObeliskV6.Fusion.tyKlein._proof_2 ObeliskV6.Fusion.tyKlein._proof_3 ObeliskV6.Fusion.tyKlein._proof_4
  ObeliskV6.Fusion.tyKlein._proof_5 ObeliskV6.Fusion.tyKlein._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKlein

/--
info: def ObeliskV6.Fusion.ising : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.isingTable ObeliskV6.Fusion.ising._proof_1
  ObeliskV6.Fusion.ising._proof_2 ObeliskV6.Fusion.ising._proof_3 ObeliskV6.Fusion.ising._proof_4
  ObeliskV6.Fusion.ising._proof_5 ObeliskV6.Fusion.ising._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ising

/--
info: def ObeliskV6.Fusion.fib : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.fibTable ObeliskV6.Fusion.fib._proof_1
  ObeliskV6.Fusion.fib._proof_2 ObeliskV6.Fusion.fib._proof_3 ObeliskV6.Fusion.fib._proof_4
  ObeliskV6.Fusion.fib._proof_5 ObeliskV6.Fusion.fib._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.fib

/--
info: def ObeliskV6.Fusion.repS3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.repS3Table ObeliskV6.Fusion.repS3._proof_1
  ObeliskV6.Fusion.repS3._proof_2 ObeliskV6.Fusion.repS3._proof_3 ObeliskV6.Fusion.repS3._proof_4
  ObeliskV6.Fusion.repS3._proof_5 ObeliskV6.Fusion.repS3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3

/--
info: 'ObeliskV6.Fusion.vec_all_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.vec_all_invertible

/--
info: ObeliskV6.Fusion.vec_all_invertible :
  (∀ (a : Nat), a < 1 → ObeliskV6.Fusion.vec1.Invertible a) ∧
    (∀ (a : Nat), a < 2 → ObeliskV6.Fusion.vec2.Invertible a) ∧
      (∀ (a : Nat), a < 3 → ObeliskV6.Fusion.vec3.Invertible a) ∧
        (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.vec4.Invertible a) ∧
          ∀ (a : Nat), a < 5 → ObeliskV6.Fusion.vec5.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Fusion.vec_all_invertible

/--
info: 'ObeliskV6.Fusion.ty_line_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_not_invertible

/--
info: ObeliskV6.Fusion.ty_line_not_invertible :
  ObeliskV6.Fusion.ty1.Invertible 0 ∧
    ObeliskV6.Fusion.ty1.Invertible 1 ∧
      (∀ (a : Nat), a < 2 → ObeliskV6.Fusion.ty2.Invertible a) ∧
        ¬ObeliskV6.Fusion.ty2.Invertible 2 ∧
          (∀ (a : Nat), a < 3 → ObeliskV6.Fusion.ty3.Invertible a) ∧
            ¬ObeliskV6.Fusion.ty3.Invertible 3 ∧
              (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.ty4.Invertible a) ∧
                ¬ObeliskV6.Fusion.ty4.Invertible 4 ∧
                  (∀ (a : Nat), a < 5 → ObeliskV6.Fusion.ty5.Invertible a) ∧ ¬ObeliskV6.Fusion.ty5.Invertible 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_not_invertible

/--
info: 'ObeliskV6.Fusion.ty_line_square_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_square_count

/--
info: ObeliskV6.Fusion.ty_line_square_count :
  ObeliskV6.Fusion.ty1.outcomes 1 1 = 1 ∧
    ObeliskV6.Fusion.ty2.outcomes 2 2 = 2 ∧
      ObeliskV6.Fusion.ty3.outcomes 3 3 = 3 ∧
        ObeliskV6.Fusion.ty4.outcomes 4 4 = 4 ∧ ObeliskV6.Fusion.ty5.outcomes 5 5 = 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_square_count

/--
info: 'ObeliskV6.Fusion.tyKlein_line' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.tyKlein_line

/--
info: ObeliskV6.Fusion.tyKlein_line :
  (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.tyKlein.Invertible a) ∧
    ¬ObeliskV6.Fusion.tyKlein.Invertible 4 ∧
      ObeliskV6.Fusion.tyKlein.N 4 4 0 = 1 ∧
        ObeliskV6.Fusion.tyKlein.N 4 4 1 = 1 ∧
          ObeliskV6.Fusion.tyKlein.N 4 4 2 = 1 ∧
            ObeliskV6.Fusion.tyKlein.N 4 4 3 = 1 ∧
              ObeliskV6.Fusion.tyKlein.N 4 4 4 = 0 ∧ ObeliskV6.Fusion.tyKlein.outcomes 4 4 = 4
-/
#guard_msgs in
#check ObeliskV6.Fusion.tyKlein_line

/--
info: 'ObeliskV6.Fusion.fib_tau_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_not_invertible

/--
info: ObeliskV6.Fusion.fib_tau_not_invertible : ObeliskV6.Fusion.fib.Invertible 0 ∧ ¬ObeliskV6.Fusion.fib.Invertible 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_not_invertible

/--
info: 'ObeliskV6.Fusion.repS3_std_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.repS3_std_not_invertible

/--
info: ObeliskV6.Fusion.repS3_std_not_invertible :
  ObeliskV6.Fusion.repS3.Invertible 0 ∧ ObeliskV6.Fusion.repS3.Invertible 1 ∧ ¬ObeliskV6.Fusion.repS3.Invertible 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.repS3_std_not_invertible

/--
info: 'ObeliskV6.Fusion.ising_N_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_N_not_invertible

/--
info: ObeliskV6.Fusion.ising_N_not_invertible :
  ObeliskV6.Fusion.ising.Invertible 0 ∧ ObeliskV6.Fusion.ising.Invertible 1 ∧ ¬ObeliskV6.Fusion.ising.Invertible 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_N_not_invertible

/--
info: 'ObeliskV6.Fusion.ising_eq_ty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_eq_ty

/--
info: ObeliskV6.Fusion.ising_eq_ty (a : Nat) :
  a < 3 → ∀ (b : Nat), b < 3 → ∀ (c : Nat), c < 3 → ObeliskV6.Fusion.ising.N a b c = ObeliskV6.Fusion.ty2.N a b c
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_eq_ty

/--
info: def ObeliskV6.Fusion.isingLabel : ObeliskV6.Fusion.Ising.L → Nat :=
fun (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => 0
  | ObeliskV6.Fusion.Ising.L.eta => 1
  | ObeliskV6.Fusion.Ising.L.N => 2
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingLabel

/--
info: 'ObeliskV6.Fusion.ising_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_agrees

/--
info: ObeliskV6.Fusion.ising_agrees (x y z : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.fus x y z =
    ObeliskV6.Fusion.ising.N (ObeliskV6.Fusion.isingLabel x) (ObeliskV6.Fusion.isingLabel y)
      (ObeliskV6.Fusion.isingLabel z)
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_agrees

/--
info: 'ObeliskV6.Fusion.fib_tau_in_square' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_in_square

/--
info: ObeliskV6.Fusion.fib_tau_in_square : ObeliskV6.Fusion.fib.N 1 1 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_in_square

/-! ## ObeliskV6.Fusion.Dimensions — `ObeliskV6/Fusion/Dimensions.lean` -/

/--
info: structure ObeliskV6.Fusion.Quad (p q : Int) : Type
number of parameters: 2
fields:
  ObeliskV6.Fusion.Quad.a : Int
  ObeliskV6.Fusion.Quad.b : Int
constructor:
  ObeliskV6.Fusion.Quad.mk {p q : Int} (a b : Int) : ObeliskV6.Fusion.Quad p q
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad

/--
info: def ObeliskV6.Fusion.Quad.add : {p q : Int} →
  ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (u v : ObeliskV6.Fusion.Quad p q) => { a := u.a + v.a, b := u.b + v.b }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.add

/--
info: def ObeliskV6.Fusion.Quad.mul : {p q : Int} →
  ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (u v : ObeliskV6.Fusion.Quad p q) =>
  { a := u.a * v.a + p * (u.b * v.b), b := u.a * v.b + u.b * v.a + q * (u.b * v.b) }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.mul

/--
info: def ObeliskV6.Fusion.Quad.ofNat : {p q : Int} → Nat → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (n : Nat) => { a := (↑n : Int), b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.ofNat

/--
info: def ObeliskV6.Fusion.Quad.nsmul : {p q : Int} → Nat → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (n : Nat) (u : ObeliskV6.Fusion.Quad p q) => { a := (↑n : Int) * u.a, b := (↑n : Int) * u.b }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.nsmul

/--
info: def ObeliskV6.Fusion.Quad.zero : {p q : Int} → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} => { a := 0, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.zero

/--
info: def ObeliskV6.Fusion.Quad.sumTo : {p q : Int} → (Nat → ObeliskV6.Fusion.Quad p q) → Nat → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (f : Nat → ObeliskV6.Fusion.Quad p q) (x : Nat) => Nat.brecOn x (ObeliskV6.Fusion.Quad.sumTo._f f)
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.sumTo

/--
info: def ObeliskV6.Fusion.IsCharacter : {p q : Int} →
  ObeliskV6.Fusion.FusionRing → (Nat → ObeliskV6.Fusion.Quad p q) → Bool :=
fun {p q : Int} (F : ObeliskV6.Fusion.FusionRing) (d : Nat → ObeliskV6.Fusion.Quad p q) =>
  d 0 == ObeliskV6.Fusion.Quad.ofNat 1 &&
    ObeliskV6.Fusion.allTo F.size fun (a : Nat) =>
      ObeliskV6.Fusion.allTo F.size fun (b : Nat) =>
        (d a).mul (d b) ==
          ObeliskV6.Fusion.Quad.sumTo (fun (c : Nat) => ObeliskV6.Fusion.Quad.nsmul (F.N a b c) (d c)) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.IsCharacter

/--
info: def ObeliskV6.Fusion.globalDim : {p q : Int} →
  ObeliskV6.Fusion.FusionRing → (Nat → ObeliskV6.Fusion.Quad p q) → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (F : ObeliskV6.Fusion.FusionRing) (d : Nat → ObeliskV6.Fusion.Quad p q) =>
  ObeliskV6.Fusion.Quad.sumTo (fun (a : Nat) => (d a).mul (d (F.dual a))) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.globalDim

/--
info: def ObeliskV6.Fusion.isingDim : Nat → ObeliskV6.Fusion.Quad 2 0 :=
fun (x : Nat) =>
  match x with
  | 2 => { a := 0, b := 1 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingDim

/--
info: 'ObeliskV6.Fusion.ising_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_dim

/--
info: ObeliskV6.Fusion.ising_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ising ObeliskV6.Fusion.isingDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ising ObeliskV6.Fusion.isingDim = { a := 4, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_dim

/--
info: def ObeliskV6.Fusion.fibDim : Nat → ObeliskV6.Fusion.Quad 1 1 :=
fun (x : Nat) =>
  match x with
  | 1 => { a := 0, b := 1 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.fibDim

/--
info: 'ObeliskV6.Fusion.fib_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_dim

/--
info: ObeliskV6.Fusion.fib_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.fib ObeliskV6.Fusion.fibDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.fib ObeliskV6.Fusion.fibDim = { a := 2, b := 1 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_dim

/--
info: 'ObeliskV6.Fusion.fib_tau_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_sq

/--
info: ObeliskV6.Fusion.fib_tau_sq :
  (ObeliskV6.Fusion.fibDim 1).mul (ObeliskV6.Fusion.fibDim 1) =
    (ObeliskV6.Fusion.fibDim 0).add (ObeliskV6.Fusion.fibDim 1)
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_sq

/--
info: def ObeliskV6.Fusion.repS3Dim : Nat → ObeliskV6.Fusion.Quad 0 0 :=
fun (x : Nat) =>
  match x with
  | 2 => { a := 2, b := 0 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3Dim

/--
info: 'ObeliskV6.Fusion.repS3_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.repS3_dim

/--
info: ObeliskV6.Fusion.repS3_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.repS3 ObeliskV6.Fusion.repS3Dim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.repS3 ObeliskV6.Fusion.repS3Dim = { a := 6, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.repS3_dim

/--
info: def ObeliskV6.Fusion.tyKleinDim : Nat → ObeliskV6.Fusion.Quad 0 0 :=
fun (x : Nat) =>
  match x with
  | 4 => { a := 2, b := 0 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKleinDim

/--
info: 'ObeliskV6.Fusion.tyKlein_dim' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.tyKlein_dim

/--
info: ObeliskV6.Fusion.tyKlein_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.tyKlein ObeliskV6.Fusion.tyKleinDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.tyKlein ObeliskV6.Fusion.tyKleinDim = { a := 8, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.tyKlein_dim

/--
info: def ObeliskV6.Fusion.tyDim : (n : Nat) → Nat → ObeliskV6.Fusion.Quad (↑n : Int) 0 :=
fun (n a : Nat) => if a = n then { a := 0, b := 1 } else { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyDim

/--
info: 'ObeliskV6.Fusion.ty_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_dim

/--
info: ObeliskV6.Fusion.ty_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty2 (ObeliskV6.Fusion.tyDim 2) = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty2 (ObeliskV6.Fusion.tyDim 2) = { a := 4, b := 0 } ∧
      ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty3 (ObeliskV6.Fusion.tyDim 3) = true ∧
        ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty3 (ObeliskV6.Fusion.tyDim 3) = { a := 6, b := 0 } ∧
          ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty4 (ObeliskV6.Fusion.tyDim 4) = true ∧
            ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty4 (ObeliskV6.Fusion.tyDim 4) = { a := 8, b := 0 } ∧
              ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty5 (ObeliskV6.Fusion.tyDim 5) = true ∧
                ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty5 (ObeliskV6.Fusion.tyDim 5) = { a := 10, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_dim

/--
info: 'ObeliskV6.Fusion.ty_line_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_sq

/--
info: ObeliskV6.Fusion.ty_line_sq :
  (ObeliskV6.Fusion.tyDim 2 2).mul (ObeliskV6.Fusion.tyDim 2 2) =
      { a := (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Int), b := 0 } ∧
    (ObeliskV6.Fusion.tyDim 3 3).mul (ObeliskV6.Fusion.tyDim 3 3) =
        { a := (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Int), b := 0 } ∧
      (ObeliskV6.Fusion.tyDim 4 4).mul (ObeliskV6.Fusion.tyDim 4 4) =
          { a := (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Int), b := 0 } ∧
        (ObeliskV6.Fusion.tyDim 5 5).mul (ObeliskV6.Fusion.tyDim 5 5) =
          { a := (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Int), b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_sq

/--
info: 'ObeliskV6.Fusion.ty_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_unbiased

/--
info: ObeliskV6.Fusion.ty_unbiased :
  1 / (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Rat) = 1 / 2 ∧
    1 / (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Rat) = 1 / 3 ∧
      1 / (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Rat) = 1 / 4 ∧
        1 / (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Rat) = 1 / 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_unbiased
