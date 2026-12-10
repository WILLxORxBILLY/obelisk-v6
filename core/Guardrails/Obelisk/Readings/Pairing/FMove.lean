import Obelisk.Readings.Pairing.FMove

/-! # Guard entries for `Obelisk.Readings.Pairing.FMove`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/FMove.lean` -/

/--
info: @[reducible] def ObeliskPairing.FMove.FMove.Vec : Nat → Type :=
fun (n : Nat) => Fin n → Int
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.Vec

/--
info: @[reducible] def ObeliskPairing.FMove.FMove.Mat : Nat → Type :=
fun (n : Nat) => Fin n → Fin n → Int
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.Mat

/--
info: @[reducible] def ObeliskPairing.FMove.FMove.V2 : Type :=
Fin 2 → Int
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.V2

/--
info: @[reducible] def ObeliskPairing.FMove.FMove.M2 : Type :=
Fin 2 → Fin 2 → Int
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.M2

/--
info: @[reducible] def ObeliskPairing.FMove.FMove.TV : Nat → Type :=
fun (n : Nat) => Fin n → Fin 2 → Int
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.TV

/--
info: def ObeliskPairing.FMove.FMove.sum : {n : Nat} → (Fin n → Int) → Int :=
fun {n : Nat} (f : Fin n → Int) => (List.map f (List.finRange n)).sum
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.sum

/--
info: 'ObeliskPairing.FMove.FMove.list_sum_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.list_sum_mul

/--
info: ObeliskPairing.FMove.FMove.list_sum_mul {α : Type} (l : List α) (f : α → Int) (c : Int) :
  (List.map (fun (k : α) => f k * c) l).sum = (List.map f l).sum * c
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.list_sum_mul

/--
info: 'ObeliskPairing.FMove.FMove.list_sum_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.list_sum_neg

/--
info: ObeliskPairing.FMove.FMove.list_sum_neg {α : Type} (l : List α) (f : α → Int) :
  (List.map (fun (k : α) => -f k) l).sum = -(List.map f l).sum
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.list_sum_neg

/--
info: 'ObeliskPairing.FMove.FMove.sum_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.sum_mul

/--
info: ObeliskPairing.FMove.FMove.sum_mul {n : Nat} (f : Fin n → Int) (c : Int) :
  (ObeliskPairing.FMove.FMove.sum fun (k : Fin n) => f k * c) = ObeliskPairing.FMove.FMove.sum f * c
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.sum_mul

/--
info: 'ObeliskPairing.FMove.FMove.sum_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.sum_neg

/--
info: ObeliskPairing.FMove.FMove.sum_neg {n : Nat} (f : Fin n → Int) :
  (ObeliskPairing.FMove.FMove.sum fun (k : Fin n) => -f k) = -ObeliskPairing.FMove.FMove.sum f
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.sum_neg

/--
info: 'ObeliskPairing.FMove.FMove.sum_congr' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.sum_congr

/--
info: ObeliskPairing.FMove.FMove.sum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ (k : Fin n), f k = g k) :
  ObeliskPairing.FMove.FMove.sum f = ObeliskPairing.FMove.FMove.sum g
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.sum_congr

/--
info: 'ObeliskPairing.FMove.FMove.fin2_cases' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.fin2_cases

/--
info: ObeliskPairing.FMove.FMove.fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (a : Fin 2) : P a
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.fin2_cases

/--
info: def ObeliskPairing.FMove.FMove.mv : {n : Nat} →
  ObeliskPairing.FMove.FMove.Mat n → ObeliskPairing.FMove.FMove.Vec n → ObeliskPairing.FMove.FMove.Vec n :=
fun {n : Nat} (H : ObeliskPairing.FMove.FMove.Mat n) (y : ObeliskPairing.FMove.FMove.Vec n) (i : Fin n) =>
  ObeliskPairing.FMove.FMove.sum fun (k : Fin n) => H i k * y k
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.mv

/--
info: def ObeliskPairing.FMove.FMove.dotK : {n : Nat} →
  ObeliskPairing.FMove.FMove.Vec n → ObeliskPairing.FMove.FMove.Vec n → Int :=
fun {n : Nat} (p y : ObeliskPairing.FMove.FMove.Vec n) => ObeliskPairing.FMove.FMove.sum fun (i : Fin n) => p i * y i
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.dotK

/--
info: def ObeliskPairing.FMove.FMove.app2 : ObeliskPairing.FMove.FMove.M2 →
  ObeliskPairing.FMove.FMove.V2 → ObeliskPairing.FMove.FMove.V2 :=
fun (T : ObeliskPairing.FMove.FMove.M2) (v : ObeliskPairing.FMove.FMove.V2) (a : Fin 2) => T a 0 * v 0 + T a 1 * v 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.app2

/--
info: def ObeliskPairing.FMove.FMove.dotV : ObeliskPairing.FMove.FMove.V2 → ObeliskPairing.FMove.FMove.V2 → Int :=
fun (w v : ObeliskPairing.FMove.FMove.V2) => w 0 * v 0 + w 1 * v 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.dotV

/--
info: def ObeliskPairing.FMove.FMove.one2 : ObeliskPairing.FMove.FMove.M2 :=
fun (a b : Fin 2) => if a = b then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.one2

/--
info: def ObeliskPairing.FMove.FMove.tens : {n : Nat} →
  ObeliskPairing.FMove.FMove.Vec n → ObeliskPairing.FMove.FMove.V2 → ObeliskPairing.FMove.FMove.TV n :=
fun {n : Nat} (y : ObeliskPairing.FMove.FMove.Vec n) (v : ObeliskPairing.FMove.FMove.V2) (i : Fin n) (a : Fin 2) =>
  y i * v a
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.tens

/--
info: def ObeliskPairing.FMove.FMove.kron : {n : Nat} →
  ObeliskPairing.FMove.FMove.Mat n →
    ObeliskPairing.FMove.FMove.M2 → ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n :=
fun {n : Nat} (h : ObeliskPairing.FMove.FMove.Mat n) (T : ObeliskPairing.FMove.FMove.M2)
    (x : ObeliskPairing.FMove.FMove.TV n) (i : Fin n) (a : Fin 2) =>
  ObeliskPairing.FMove.FMove.sum fun (k : Fin n) => h i k * (T a 0 * x k 0 + T a 1 * x k 1)
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.kron

/--
info: def ObeliskPairing.FMove.FMove.addT : {n : Nat} →
  ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n :=
fun {n : Nat} (x y : ObeliskPairing.FMove.FMove.TV n) (i : Fin n) (a : Fin 2) => x i a + y i a
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.addT

/--
info: def ObeliskPairing.FMove.FMove.dotT : {n : Nat} →
  ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n → Int :=
fun {n : Nat} (p x : ObeliskPairing.FMove.FMove.TV n) =>
  ObeliskPairing.FMove.FMove.sum fun (i : Fin n) => p i 0 * x i 0 + p i 1 * x i 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.dotT

/--
info: def ObeliskPairing.FMove.FMove.sysT : {n : Nat} →
  (ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n) →
    ObeliskPairing.FMove.FMove.TV n →
      ObeliskPairing.FMove.FMove.TV n → Obelisk.Ceiling.Sys (ObeliskPairing.FMove.FMove.TV n) Int Int :=
fun {n : Nat} (H : ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n)
    (B P : ObeliskPairing.FMove.FMove.TV n) =>
  { step := H, inj := fun (u : Int) (i : Fin n) (a : Fin 2) => u * B i a, add := ObeliskPairing.FMove.FMove.addT,
    read := ObeliskPairing.FMove.FMove.dotT P }
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.sysT

/--
info: def ObeliskPairing.FMove.FMove.sysK : {n : Nat} →
  ObeliskPairing.FMove.FMove.Mat n →
    ObeliskPairing.FMove.FMove.Vec n →
      ObeliskPairing.FMove.FMove.Vec n → Int → Obelisk.Ceiling.Sys (ObeliskPairing.FMove.FMove.Vec n) Int Int :=
fun {n : Nat} (HK : ObeliskPairing.FMove.FMove.Mat n) (BK pK : ObeliskPairing.FMove.FMove.Vec n) (c : Int) =>
  { step := ObeliskPairing.FMove.FMove.mv HK, inj := fun (u : Int) (i : Fin n) => u * BK i,
    add := fun (f g : ObeliskPairing.FMove.FMove.Vec n) (i : Fin n) => f i + g i,
    read := fun (y : ObeliskPairing.FMove.FMove.Vec n) => c * ObeliskPairing.FMove.FMove.dotK pK y }
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.sysK

/--
info: 'ObeliskPairing.FMove.FMove.sysK_run' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.sysK_run

/--
info: ObeliskPairing.FMove.FMove.sysK_run {n : Nat} (HK : ObeliskPairing.FMove.FMove.Mat n)
  (BK pK : ObeliskPairing.FMove.FMove.Vec n) (c c' : Int) (us : List Int) (y : ObeliskPairing.FMove.FMove.Vec n) :
  (ObeliskPairing.FMove.FMove.sysK HK BK pK c).run y us = (ObeliskPairing.FMove.FMove.sysK HK BK pK c').run y us
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.sysK_run

/--
info: 'ObeliskPairing.FMove.FMove.kron_tens' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.kron_tens

/--
info: ObeliskPairing.FMove.FMove.kron_tens {n : Nat} (h : ObeliskPairing.FMove.FMove.Mat n)
  (T : ObeliskPairing.FMove.FMove.M2) (y : ObeliskPairing.FMove.FMove.Vec n) (v : ObeliskPairing.FMove.FMove.V2) :
  ObeliskPairing.FMove.FMove.kron h T (ObeliskPairing.FMove.FMove.tens y v) =
    ObeliskPairing.FMove.FMove.tens (ObeliskPairing.FMove.FMove.mv h y) (ObeliskPairing.FMove.FMove.app2 T v)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.kron_tens

/--
info: 'ObeliskPairing.FMove.FMove.app2_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.app2_one

/--
info: ObeliskPairing.FMove.FMove.app2_one (v : ObeliskPairing.FMove.FMove.V2) :
  ObeliskPairing.FMove.FMove.app2 ObeliskPairing.FMove.FMove.one2 v = v
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.app2_one

/--
info: 'ObeliskPairing.FMove.FMove.list_sum_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.list_sum_add

/--
info: ObeliskPairing.FMove.FMove.list_sum_add {α : Type} (l : List α) (f g : α → Int) :
  (List.map (fun (k : α) => f k + g k) l).sum = (List.map f l).sum + (List.map g l).sum
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.list_sum_add

/--
info: 'ObeliskPairing.FMove.FMove.sum_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.sum_add

/--
info: ObeliskPairing.FMove.FMove.sum_add {n : Nat} (f g : Fin n → Int) :
  (ObeliskPairing.FMove.FMove.sum fun (k : Fin n) => f k + g k) =
    ObeliskPairing.FMove.FMove.sum f + ObeliskPairing.FMove.FMove.sum g
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.sum_add

/--
info: 'ObeliskPairing.FMove.FMove.dotT_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.dotT_add

/--
info: ObeliskPairing.FMove.FMove.dotT_add {n : Nat} (P x y : ObeliskPairing.FMove.FMove.TV n) :
  ObeliskPairing.FMove.FMove.dotT P (ObeliskPairing.FMove.FMove.addT x y) =
    ObeliskPairing.FMove.FMove.dotT P x + ObeliskPairing.FMove.FMove.dotT P y
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.dotT_add

/--
info: 'ObeliskPairing.FMove.FMove.dotT_tens' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.dotT_tens

/--
info: ObeliskPairing.FMove.FMove.dotT_tens {n : Nat} (p x : ObeliskPairing.FMove.FMove.Vec n)
  (w v : ObeliskPairing.FMove.FMove.V2) :
  ObeliskPairing.FMove.FMove.dotT (ObeliskPairing.FMove.FMove.tens p w) (ObeliskPairing.FMove.FMove.tens x v) =
    ObeliskPairing.FMove.FMove.dotV w v * ObeliskPairing.FMove.FMove.dotK p x
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.dotT_tens

/--
info: 'ObeliskPairing.FMove.FMove.spectator_tensor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.spectator_tensor

/--
info: ObeliskPairing.FMove.FMove.spectator_tensor {n : Nat} (HK : ObeliskPairing.FMove.FMove.Mat n)
  (BK pK : ObeliskPairing.FMove.FMove.Vec n) (v w : ObeliskPairing.FMove.FMove.V2) (us : List Int)
  (y : ObeliskPairing.FMove.FMove.Vec n) :
  (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
          (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK w)).read
      ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
            (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK w)).run
        (ObeliskPairing.FMove.FMove.tens y v) us) =
    (ObeliskPairing.FMove.FMove.sysK HK BK pK (ObeliskPairing.FMove.FMove.dotV w v)).read
      ((ObeliskPairing.FMove.FMove.sysK HK BK pK (ObeliskPairing.FMove.FMove.dotV w v)).run y us)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.spectator_tensor

/--
info: 'ObeliskPairing.FMove.FMove.spectator_fixed_port' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.spectator_fixed_port

/--
info: ObeliskPairing.FMove.FMove.spectator_fixed_port {n : Nat} (HK : ObeliskPairing.FMove.FMove.Mat n)
  (BK pK y : ObeliskPairing.FMove.FMove.Vec n) (v w : ObeliskPairing.FMove.FMove.V2) (us : List Int) :
  (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
          (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK w)).read
      ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
            (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK w)).run
        (ObeliskPairing.FMove.FMove.tens y v) us) =
    ObeliskPairing.FMove.FMove.dotV w v *
      (ObeliskPairing.FMove.FMove.sysK HK BK pK 1).read ((ObeliskPairing.FMove.FMove.sysK HK BK pK 1).run y us)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.spectator_fixed_port

/--
info: 'ObeliskPairing.FMove.FMove.spectator_port_moves_with_state' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.spectator_port_moves_with_state

/--
info: ObeliskPairing.FMove.FMove.spectator_port_moves_with_state {n : Nat} (HK : ObeliskPairing.FMove.FMove.Mat n)
  (BK pK y : ObeliskPairing.FMove.FMove.Vec n) (v v' : ObeliskPairing.FMove.FMove.V2) (us : List Int) :
  (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
            (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK v)).read
        ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
              (ObeliskPairing.FMove.FMove.tens BK v) (ObeliskPairing.FMove.FMove.tens pK v)).run
          (ObeliskPairing.FMove.FMove.tens y v) us) *
      ObeliskPairing.FMove.FMove.dotV v' v' =
    (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
            (ObeliskPairing.FMove.FMove.tens BK v') (ObeliskPairing.FMove.FMove.tens pK v')).read
        ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2)
              (ObeliskPairing.FMove.FMove.tens BK v') (ObeliskPairing.FMove.FMove.tens pK v')).run
          (ObeliskPairing.FMove.FMove.tens y v') us) *
      ObeliskPairing.FMove.FMove.dotV v v
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.spectator_port_moves_with_state

/--
info: def ObeliskPairing.FMove.FMove.Fm : ObeliskPairing.FMove.FMove.M2 :=
fun (a b : Fin 2) => if a = 1 ∧ b = 1 then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.Fm

/--
info: def ObeliskPairing.FMove.FMove.mm : ObeliskPairing.FMove.FMove.M2 →
  ObeliskPairing.FMove.FMove.M2 → ObeliskPairing.FMove.FMove.M2 :=
fun (A B : ObeliskPairing.FMove.FMove.M2) (a c : Fin 2) => A a 0 * B 0 c + A a 1 * B 1 c
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.mm

/--
info: def ObeliskPairing.FMove.FMove.PiP : ObeliskPairing.FMove.FMove.M2 :=
fun (a b : Fin 2) => if a = 0 ∧ b = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.PiP

/--
info: def ObeliskPairing.FMove.FMove.Zm : ObeliskPairing.FMove.FMove.M2 :=
fun (a b : Fin 2) => if a = b then if a = 0 then 1 else -1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.Zm

/--
info: def ObeliskPairing.FMove.FMove.e0 : ObeliskPairing.FMove.FMove.V2 :=
fun (a : Fin 2) => if a = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.e0

/--
info: def ObeliskPairing.FMove.FMove.e1 : ObeliskPairing.FMove.FMove.V2 :=
fun (a : Fin 2) => if a = 0 then 0 else 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.e1

/--
info: def ObeliskPairing.FMove.FMove.q0 : ObeliskPairing.FMove.FMove.V2 :=
fun (x : Fin 2) => 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.q0

/--
info: def ObeliskPairing.FMove.FMove.q1 : ObeliskPairing.FMove.FMove.V2 :=
fun (a : Fin 2) => if a = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.q1

/--
info: 'ObeliskPairing.FMove.FMove.Fm_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.Fm_sq

/--
info: ObeliskPairing.FMove.FMove.Fm_sq (a b : Fin 2) :
  ObeliskPairing.FMove.FMove.mm ObeliskPairing.FMove.FMove.Fm ObeliskPairing.FMove.FMove.Fm a b =
    2 * ObeliskPairing.FMove.FMove.one2 a b
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.Fm_sq

/--
info: 'ObeliskPairing.FMove.FMove.q0_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.q0_eq

/--
info: ObeliskPairing.FMove.FMove.q0_eq (a : Fin 2) :
  ObeliskPairing.FMove.FMove.app2 ObeliskPairing.FMove.FMove.Fm ObeliskPairing.FMove.FMove.e0 a =
    ObeliskPairing.FMove.FMove.q0 a
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.q0_eq

/--
info: 'ObeliskPairing.FMove.FMove.q1_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.q1_eq

/--
info: ObeliskPairing.FMove.FMove.q1_eq (a : Fin 2) :
  ObeliskPairing.FMove.FMove.app2 ObeliskPairing.FMove.FMove.Fm ObeliskPairing.FMove.FMove.e1 a =
    ObeliskPairing.FMove.FMove.q1 a
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.q1_eq

/--
info: 'ObeliskPairing.FMove.FMove.Pi_P_is_Fmove_in_Q' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.Pi_P_is_Fmove_in_Q

/--
info: ObeliskPairing.FMove.FMove.Pi_P_is_Fmove_in_Q :
  (ObeliskPairing.FMove.FMove.PiP 0 1 = 0 ∧ ObeliskPairing.FMove.FMove.PiP 1 0 = 0) ∧
    ∀ (a b : Fin 2),
      ObeliskPairing.FMove.FMove.mm ObeliskPairing.FMove.FMove.Fm
          (ObeliskPairing.FMove.FMove.mm ObeliskPairing.FMove.FMove.PiP ObeliskPairing.FMove.FMove.Fm) a b =
        1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.Pi_P_is_Fmove_in_Q

/--
info: 'ObeliskPairing.FMove.FMove.Z_is_pure_Fmove_in_Q' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.Z_is_pure_Fmove_in_Q

/--
info: ObeliskPairing.FMove.FMove.Z_is_pure_Fmove_in_Q :
  (ObeliskPairing.FMove.FMove.Zm 0 1 = 0 ∧ ObeliskPairing.FMove.FMove.Zm 1 0 = 0) ∧
    ∀ (a b : Fin 2),
      ObeliskPairing.FMove.FMove.mm ObeliskPairing.FMove.FMove.Fm
          (ObeliskPairing.FMove.FMove.mm ObeliskPairing.FMove.FMove.Zm ObeliskPairing.FMove.FMove.Fm) a b =
        if a = b then 0 else 2
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.Z_is_pure_Fmove_in_Q

/--
info: def ObeliskPairing.FMove.FMove.HK2 : ObeliskPairing.FMove.FMove.Mat 2 :=
fun (i k : Fin 2) => if i = k then 0 else 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.HK2

/--
info: def ObeliskPairing.FMove.FMove.h2 : ObeliskPairing.FMove.FMove.Mat 2 :=
fun (i k : Fin 2) => if i = 0 ∧ k = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.h2

/--
info: def ObeliskPairing.FMove.FMove.b2 : ObeliskPairing.FMove.FMove.Vec 2 :=
fun (i : Fin 2) => if i = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.b2

/--
info: def ObeliskPairing.FMove.FMove.Hterm : {n : Nat} →
  ObeliskPairing.FMove.FMove.Mat n →
    ObeliskPairing.FMove.FMove.Mat n →
      ObeliskPairing.FMove.FMove.M2 → ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n :=
fun {n : Nat} (HK h : ObeliskPairing.FMove.FMove.Mat n) (T : ObeliskPairing.FMove.FMove.M2)
    (x : ObeliskPairing.FMove.FMove.TV n) =>
  ObeliskPairing.FMove.FMove.addT (ObeliskPairing.FMove.FMove.kron HK ObeliskPairing.FMove.FMove.one2 x)
    (ObeliskPairing.FMove.FMove.kron h T x)
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.Hterm

/--
info: def ObeliskPairing.FMove.FMove.rd : (ObeliskPairing.FMove.FMove.TV 2 → ObeliskPairing.FMove.FMove.TV 2) →
  ObeliskPairing.FMove.FMove.V2 → List Int → Int :=
fun (H : ObeliskPairing.FMove.FMove.TV 2 → ObeliskPairing.FMove.FMove.TV 2) (v : ObeliskPairing.FMove.FMove.V2)
    (us : List Int) =>
  (ObeliskPairing.FMove.FMove.sysT H (ObeliskPairing.FMove.FMove.tens ObeliskPairing.FMove.FMove.b2 v)
        (ObeliskPairing.FMove.FMove.tens ObeliskPairing.FMove.FMove.b2 v)).read
    ((ObeliskPairing.FMove.FMove.sysT H (ObeliskPairing.FMove.FMove.tens ObeliskPairing.FMove.FMove.b2 v)
          (ObeliskPairing.FMove.FMove.tens ObeliskPairing.FMove.FMove.b2 v)).run
      (ObeliskPairing.FMove.FMove.tens ObeliskPairing.FMove.FMove.b2 v) us)
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.rd

/--
info: def ObeliskPairing.FMove.FMove.rd1 : {n : Nat} →
  ObeliskPairing.FMove.FMove.Mat n →
    ObeliskPairing.FMove.FMove.Mat n →
      ObeliskPairing.FMove.FMove.M2 →
        ObeliskPairing.FMove.FMove.Vec n →
          ObeliskPairing.FMove.FMove.Vec n → ObeliskPairing.FMove.FMove.Vec n → ObeliskPairing.FMove.FMove.V2 → Int :=
fun {n : Nat} (HK h : ObeliskPairing.FMove.FMove.Mat n) (T : ObeliskPairing.FMove.FMove.M2)
    (BK p y : ObeliskPairing.FMove.FMove.Vec n) (v : ObeliskPairing.FMove.FMove.V2) =>
  (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T) (ObeliskPairing.FMove.FMove.tens BK v)
        (ObeliskPairing.FMove.FMove.tens p v)).read
    ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T) (ObeliskPairing.FMove.FMove.tens BK v)
          (ObeliskPairing.FMove.FMove.tens p v)).run
      (ObeliskPairing.FMove.FMove.tens y v) [0])
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.rd1

/--
info: 'ObeliskPairing.FMove.FMove.list_sum_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.list_sum_zero

/--
info: ObeliskPairing.FMove.FMove.list_sum_zero {α : Type} (l : List α) : (List.map (fun (x : α) => 0) l).sum = 0
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.list_sum_zero

/--
info: 'ObeliskPairing.FMove.FMove.dotT_zero_drive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.dotT_zero_drive

/--
info: ObeliskPairing.FMove.FMove.dotT_zero_drive {n : Nat} (P B : ObeliskPairing.FMove.FMove.TV n) :
  (ObeliskPairing.FMove.FMove.dotT P fun (i : Fin n) (a : Fin 2) => 0 * B i a) = 0
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.dotT_zero_drive

/--
info: 'ObeliskPairing.FMove.FMove.first_reading' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.first_reading

/--
info: ObeliskPairing.FMove.FMove.first_reading {n : Nat} (HK h : ObeliskPairing.FMove.FMove.Mat n)
  (T : ObeliskPairing.FMove.FMove.M2) (BK p y : ObeliskPairing.FMove.FMove.Vec n) (v : ObeliskPairing.FMove.FMove.V2) :
  ObeliskPairing.FMove.FMove.rd1 HK h T BK p y v =
    ObeliskPairing.FMove.FMove.dotK p (ObeliskPairing.FMove.FMove.mv HK y) * ObeliskPairing.FMove.FMove.dotV v v +
      ObeliskPairing.FMove.FMove.dotK p (ObeliskPairing.FMove.FMove.mv h y) *
        ObeliskPairing.FMove.FMove.dotV v (ObeliskPairing.FMove.FMove.app2 T v)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.first_reading

/--
info: 'ObeliskPairing.FMove.FMove.norm_e0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.norm_e0

/--
info: ObeliskPairing.FMove.FMove.norm_e0 :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0 ObeliskPairing.FMove.FMove.e0 = 1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.norm_e0

/--
info: 'ObeliskPairing.FMove.FMove.norm_e1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.norm_e1

/--
info: ObeliskPairing.FMove.FMove.norm_e1 :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e1 ObeliskPairing.FMove.FMove.e1 = 1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.norm_e1

/--
info: 'ObeliskPairing.FMove.FMove.norm_q0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.norm_q0

/--
info: ObeliskPairing.FMove.FMove.norm_q0 :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0 ObeliskPairing.FMove.FMove.q0 = 2
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.norm_q0

/--
info: 'ObeliskPairing.FMove.FMove.norm_q1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.norm_q1

/--
info: ObeliskPairing.FMove.FMove.norm_q1 :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q1 ObeliskPairing.FMove.FMove.q1 = 2
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.norm_q1

/--
info: 'ObeliskPairing.FMove.FMove.mean_e0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.mean_e0

/--
info: ObeliskPairing.FMove.FMove.mean_e0 (T : ObeliskPairing.FMove.FMove.M2) :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0
      (ObeliskPairing.FMove.FMove.app2 T ObeliskPairing.FMove.FMove.e0) =
    T 0 0
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.mean_e0

/--
info: 'ObeliskPairing.FMove.FMove.mean_e1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.mean_e1

/--
info: ObeliskPairing.FMove.FMove.mean_e1 (T : ObeliskPairing.FMove.FMove.M2) :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e1
      (ObeliskPairing.FMove.FMove.app2 T ObeliskPairing.FMove.FMove.e1) =
    T 1 1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.mean_e1

/--
info: 'ObeliskPairing.FMove.FMove.mean_q0' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.mean_q0

/--
info: ObeliskPairing.FMove.FMove.mean_q0 (T : ObeliskPairing.FMove.FMove.M2) :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0
      (ObeliskPairing.FMove.FMove.app2 T ObeliskPairing.FMove.FMove.q0) =
    T 0 0 + T 0 1 + T 1 0 + T 1 1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.mean_q0

/--
info: 'ObeliskPairing.FMove.FMove.mean_q1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.mean_q1

/--
info: ObeliskPairing.FMove.FMove.mean_q1 (T : ObeliskPairing.FMove.FMove.M2) :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q1
      (ObeliskPairing.FMove.FMove.app2 T ObeliskPairing.FMove.FMove.q1) =
    T 0 0 - T 0 1 - T 1 0 + T 1 1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.mean_q1

/--
info: 'ObeliskPairing.FMove.FMove.nonscalar_sees' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.nonscalar_sees

/--
info: ObeliskPairing.FMove.FMove.nonscalar_sees {n : Nat} (HK h : ObeliskPairing.FMove.FMove.Mat n)
  (T : ObeliskPairing.FMove.FMove.M2) (BK p y : ObeliskPairing.FMove.FMove.Vec n) (hsym : T 0 1 = T 1 0)
  (hns : ¬(T 0 1 = 0 ∧ T 0 0 = T 1 1))
  (hc : ObeliskPairing.FMove.FMove.dotK p (ObeliskPairing.FMove.FMove.mv h y) ≠ 0) :
  ∃ (v : ObeliskPairing.FMove.FMove.V2),
    v ∈
        [ObeliskPairing.FMove.FMove.e0, ObeliskPairing.FMove.FMove.e1, ObeliskPairing.FMove.FMove.q0,
          ObeliskPairing.FMove.FMove.q1] ∧
      ∃ (v' : ObeliskPairing.FMove.FMove.V2),
        v' ∈
            [ObeliskPairing.FMove.FMove.e0, ObeliskPairing.FMove.FMove.e1, ObeliskPairing.FMove.FMove.q0,
              ObeliskPairing.FMove.FMove.q1] ∧
          ObeliskPairing.FMove.FMove.rd1 HK h T BK p y v * ObeliskPairing.FMove.FMove.dotV v' v' ≠
            ObeliskPairing.FMove.FMove.rd1 HK h T BK p y v' * ObeliskPairing.FMove.FMove.dotV v v
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.nonscalar_sees

/--
info: 'ObeliskPairing.FMove.FMove.PiP_nonscalar' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.PiP_nonscalar

/--
info: ObeliskPairing.FMove.FMove.PiP_nonscalar :
  ObeliskPairing.FMove.FMove.PiP 0 1 = ObeliskPairing.FMove.FMove.PiP 1 0 ∧
    ¬(ObeliskPairing.FMove.FMove.PiP 0 1 = 0 ∧ ObeliskPairing.FMove.FMove.PiP 0 0 = ObeliskPairing.FMove.FMove.PiP 1 1)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.PiP_nonscalar

/--
info: 'ObeliskPairing.FMove.FMove.PiP_means' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.PiP_means

/--
info: ObeliskPairing.FMove.FMove.PiP_means :
  ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0
        (ObeliskPairing.FMove.FMove.app2 ObeliskPairing.FMove.FMove.PiP ObeliskPairing.FMove.FMove.e0) =
      1 ∧
    ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0
        (ObeliskPairing.FMove.FMove.app2 ObeliskPairing.FMove.FMove.PiP ObeliskPairing.FMove.FMove.q0) =
      1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.PiP_means

/--
info: 'ObeliskPairing.FMove.FMove.converse_3a' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.converse_3a

/--
info: ObeliskPairing.FMove.FMove.converse_3a :
  ObeliskPairing.FMove.FMove.rd
          (ObeliskPairing.FMove.FMove.kron ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.one2)
          ObeliskPairing.FMove.FMove.e0 [0] *
        ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0 ObeliskPairing.FMove.FMove.q0 =
      ObeliskPairing.FMove.FMove.rd
          (ObeliskPairing.FMove.FMove.kron ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.one2)
          ObeliskPairing.FMove.FMove.q0 [0] *
        ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0 ObeliskPairing.FMove.FMove.e0 ∧
    ObeliskPairing.FMove.FMove.rd
          (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
            ObeliskPairing.FMove.FMove.PiP)
          ObeliskPairing.FMove.FMove.e0 [0] =
        1 ∧
      ObeliskPairing.FMove.FMove.rd
            (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
              ObeliskPairing.FMove.FMove.PiP)
            ObeliskPairing.FMove.FMove.q0 [0] =
          1 ∧
        ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0 ObeliskPairing.FMove.FMove.q0 = 2 ∧
          ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0 ObeliskPairing.FMove.FMove.e0 = 1 ∧
            ObeliskPairing.FMove.FMove.rd
                  (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
                    ObeliskPairing.FMove.FMove.PiP)
                  ObeliskPairing.FMove.FMove.e0 [0] *
                ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0 ObeliskPairing.FMove.FMove.q0 ≠
              ObeliskPairing.FMove.FMove.rd
                  (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
                    ObeliskPairing.FMove.FMove.PiP)
                  ObeliskPairing.FMove.FMove.q0 [0] *
                ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0 ObeliskPairing.FMove.FMove.e0
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.converse_3a

/--
info: 'ObeliskPairing.FMove.FMove.converse_3a_history' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.converse_3a_history

/--
info: ObeliskPairing.FMove.FMove.converse_3a_history :
  ObeliskPairing.FMove.FMove.rd
        (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
          ObeliskPairing.FMove.FMove.PiP)
        ObeliskPairing.FMove.FMove.e0 [1, 0, 2] *
      ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.q0 ObeliskPairing.FMove.FMove.q0 ≠
    ObeliskPairing.FMove.FMove.rd
        (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
          ObeliskPairing.FMove.FMove.PiP)
        ObeliskPairing.FMove.FMove.q0 [1, 0, 2] *
      ObeliskPairing.FMove.FMove.dotV ObeliskPairing.FMove.FMove.e0 ObeliskPairing.FMove.FMove.e0
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.converse_3a_history

/--
info: 'ObeliskPairing.FMove.FMove.pureZ_sees_P' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.pureZ_sees_P

/--
info: ObeliskPairing.FMove.FMove.pureZ_sees_P :
  ObeliskPairing.FMove.FMove.rd
        (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
          ObeliskPairing.FMove.FMove.Zm)
        ObeliskPairing.FMove.FMove.e0 [0] =
      1 ∧
    ObeliskPairing.FMove.FMove.rd
        (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
          ObeliskPairing.FMove.FMove.Zm)
        ObeliskPairing.FMove.FMove.e1 [0] =
      -1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.pureZ_sees_P

/--
info: def ObeliskPairing.FMove.FMove.zflip : {n : Nat} → ObeliskPairing.FMove.FMove.TV n → ObeliskPairing.FMove.FMove.TV n :=
fun {n : Nat} (x : ObeliskPairing.FMove.FMove.TV n) (i : Fin n) (a : Fin 2) => if a = 0 then x i 0 else -x i 1
-/
#guard_msgs in
#print ObeliskPairing.FMove.FMove.zflip

/--
info: 'ObeliskPairing.FMove.FMove.zflip_kron_diag' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.zflip_kron_diag

/--
info: ObeliskPairing.FMove.FMove.zflip_kron_diag {n : Nat} (h : ObeliskPairing.FMove.FMove.Mat n)
  (T : ObeliskPairing.FMove.FMove.M2) (h01 : T 0 1 = 0) (h10 : T 1 0 = 0) (x : ObeliskPairing.FMove.FMove.TV n) :
  ObeliskPairing.FMove.FMove.zflip (ObeliskPairing.FMove.FMove.kron h T x) =
    ObeliskPairing.FMove.FMove.kron h T (ObeliskPairing.FMove.FMove.zflip x)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.zflip_kron_diag

/--
info: 'ObeliskPairing.FMove.FMove.zflip_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.zflip_add

/--
info: ObeliskPairing.FMove.FMove.zflip_add {n : Nat} (x y : ObeliskPairing.FMove.FMove.TV n) :
  ObeliskPairing.FMove.FMove.zflip (ObeliskPairing.FMove.FMove.addT x y) =
    ObeliskPairing.FMove.FMove.addT (ObeliskPairing.FMove.FMove.zflip x) (ObeliskPairing.FMove.FMove.zflip y)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.zflip_add

/--
info: 'ObeliskPairing.FMove.FMove.zflip_q0' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.zflip_q0

/--
info: ObeliskPairing.FMove.FMove.zflip_q0 {n : Nat} (y : ObeliskPairing.FMove.FMove.Vec n) :
  ObeliskPairing.FMove.FMove.zflip (ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q0) =
    ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q1
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.zflip_q0

/--
info: 'ObeliskPairing.FMove.FMove.q_channels_blind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.q_channels_blind

/--
info: ObeliskPairing.FMove.FMove.q_channels_blind {n : Nat} (HK h : ObeliskPairing.FMove.FMove.Mat n)
  (T : ObeliskPairing.FMove.FMove.M2) (h01 : T 0 1 = 0) (h10 : T 1 0 = 0) (BK pK y : ObeliskPairing.FMove.FMove.Vec n)
  (us : List Int) :
  (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T)
          (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q1)
          (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q1)).read
      ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T)
            (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q1)
            (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q1)).run
        (ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q1) us) =
    (ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T)
          (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q0)
          (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q0)).read
      ((ObeliskPairing.FMove.FMove.sysT (ObeliskPairing.FMove.FMove.Hterm HK h T)
            (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q0)
            (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q0)).run
        (ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q0) us)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.q_channels_blind

/--
info: 'ObeliskPairing.FMove.FMove.wave3a_term_q_blind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.FMove.FMove.wave3a_term_q_blind

/--
info: ObeliskPairing.FMove.FMove.wave3a_term_q_blind (BK pK y : ObeliskPairing.FMove.FMove.Vec 2) (us : List Int) :
  (ObeliskPairing.FMove.FMove.sysT
          (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
            ObeliskPairing.FMove.FMove.PiP)
          (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q1)
          (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q1)).read
      ((ObeliskPairing.FMove.FMove.sysT
            (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
              ObeliskPairing.FMove.FMove.PiP)
            (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q1)
            (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q1)).run
        (ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q1) us) =
    (ObeliskPairing.FMove.FMove.sysT
          (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
            ObeliskPairing.FMove.FMove.PiP)
          (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q0)
          (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q0)).read
      ((ObeliskPairing.FMove.FMove.sysT
            (ObeliskPairing.FMove.FMove.Hterm ObeliskPairing.FMove.FMove.HK2 ObeliskPairing.FMove.FMove.h2
              ObeliskPairing.FMove.FMove.PiP)
            (ObeliskPairing.FMove.FMove.tens BK ObeliskPairing.FMove.FMove.q0)
            (ObeliskPairing.FMove.FMove.tens pK ObeliskPairing.FMove.FMove.q0)).run
        (ObeliskPairing.FMove.FMove.tens y ObeliskPairing.FMove.FMove.q0) us)
-/
#guard_msgs in
#check ObeliskPairing.FMove.FMove.wave3a_term_q_blind
