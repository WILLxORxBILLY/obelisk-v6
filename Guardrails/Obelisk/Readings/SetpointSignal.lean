import Obelisk.Readings.SetpointSignal

/-! # Guard entries for `Obelisk.Readings.SetpointSignal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SetpointSignal.lean` -/

/--
info: def Obelisk.coupledTick : {E I P : Type} → (E → P) → (E → E → E) → (E → E) → (I → E) → (I → P → I) → E × I → E × I :=
fun {E I P : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → P → I) (s : E × I) =>
  (add (ext s.fst) (back s.snd), inside s.snd (port s.fst))
-/
#guard_msgs in
#print Obelisk.coupledTick

/--
info: def Obelisk.coupledTicks : {S : Type} → (S → S) → Nat → S → S :=
fun {S : Type} (step : S → S) (x : Nat) (x_1 : S) =>
  Nat.brecOn (motive := fun (x : Nat) => S → S) x (Obelisk.coupledTicks._f step) x_1
-/
#guard_msgs in
#print Obelisk.coupledTicks

/--
info: 'Obelisk.setpoint_signal_factors' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.setpoint_signal_factors

/--
info: Obelisk.setpoint_signal_factors {E I P R : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E)
  (inside : I → P → I) (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (x y : E) (u : I)
  (equal_port : port x = port y) (n : Nat) (read : P → I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  have a := Obelisk.coupledTicks tick n (x, u);
  have b := Obelisk.coupledTicks tick n (y, u);
  read (port a.fst) a.snd = read (port b.fst) b.snd
-/
#guard_msgs in
#check Obelisk.setpoint_signal_factors

/--
info: 'Obelisk.return_after_exterior_reset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.return_after_exterior_reset

/--
info: Obelisk.return_after_exterior_reset {E I P R : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E)
  (inside : I → P → I) (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (x y erased : E) (u : I)
  (equal_port : port x = port y) (writeTicks : Nat) (future : E × I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  future (erased, (Obelisk.coupledTicks tick writeTicks (x, u)).snd) =
    future (erased, (Obelisk.coupledTicks tick writeTicks (y, u)).snd)
-/
#guard_msgs in
#check Obelisk.return_after_exterior_reset

/--
info: def Obelisk.weightedSetpointPort : (Nat → Rat) → (Nat → Rat) → Obelisk.Table → Nat → Rat :=
fun (wr wv : Nat → Rat) (s : Obelisk.Table) (k : Nat) =>
  wr k * Obelisk.radialTotal s k + wv k * Obelisk.verticalTotal s k
-/
#guard_msgs in
#print Obelisk.weightedSetpointPort

/--
info: 'Obelisk.weightedSetpointPort_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weightedSetpointPort_swap

/--
info: Obelisk.weightedSetpointPort_swap (wr wv : Nat → Rat) (a b c d : Nat) (m : Rat) :
  Obelisk.weightedSetpointPort wr wv [(a, c, m), (b, d, m)] = Obelisk.weightedSetpointPort wr wv [(a, d, m), (b, c, m)]
-/
#guard_msgs in
#check Obelisk.weightedSetpointPort_swap

/--
info: 'Obelisk.weightedSetpointPort_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weightedSetpointPort_contrast

/--
info: Obelisk.weightedSetpointPort_contrast (wr wv : Nat → Rat) (a b c d k : Nat) (m : Rat) :
  Obelisk.weightedSetpointPort wr wv [(a, c, m), (b, d, m)] k -
      Obelisk.weightedSetpointPort wr wv [(a, d, m), (b, c, m)] k =
    0
-/
#guard_msgs in
#check Obelisk.weightedSetpointPort_contrast

/--
info: 'Obelisk.swapped_writes_return_after_reset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swapped_writes_return_after_reset

/--
info: Obelisk.swapped_writes_return_after_reset {E I R : Type} (encode : Obelisk.Table → E) (port : E → Nat → Rat)
  (wr wv : Nat → Rat) (localPort : ∀ (s : Obelisk.Table), port (encode s) = Obelisk.weightedSetpointPort wr wv s)
  (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → (Nat → Rat) → I)
  (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (a b c d : Nat) (m : Rat) (u : I)
  (erased : E) (n : Nat) (future : E × I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  have x := encode [(a, c, m), (b, d, m)];
  have y := encode [(a, d, m), (b, c, m)];
  future (erased, (Obelisk.coupledTicks tick n (x, u)).snd) = future (erased, (Obelisk.coupledTicks tick n (y, u)).snd)
-/
#guard_msgs in
#check Obelisk.swapped_writes_return_after_reset

/--
info: 'Obelisk.port_respects_of_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.port_respects_of_kernel

/--
info: Obelisk.port_respects_of_kernel {E P : Type} [Sub E] [Sub P] [Zero P] (port : E → P) (ext : E → E)
  (subzero : ∀ (a b : P), a - b = 0 ↔ a = b) (port_sub : ∀ (a b : E), port (a - b) = port a - port b)
  (ext_sub : ∀ (a b : E), ext (a - b) = ext a - ext b) (kernel : ∀ (a : E), port a = 0 → port (ext a) = 0) (x y : E)
  (eq : port x = port y) : port (ext x) = port (ext y)
-/
#guard_msgs in
#check Obelisk.port_respects_of_kernel

/--
info: 'Obelisk.linear_setpoint_signals_of_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.linear_setpoint_signals_of_kernel

/--
info: Obelisk.linear_setpoint_signals_of_kernel {E I P R : Type} [Add E] [Sub E] [Add P] [Sub P] [Zero P] (port : E → P)
  (ext : E → E) (back : I → E) (inside : I → P → I) (subzero : ∀ (a b : P), a - b = 0 ↔ a = b)
  (port_add : ∀ (a b : E), port (a + b) = port a + port b) (port_sub : ∀ (a b : E), port (a - b) = port a - port b)
  (ext_sub : ∀ (a b : E), ext (a - b) = ext a - ext b) (kernel : ∀ (a : E), port a = 0 → port (ext a) = 0) (x y : E)
  (u : I) (hp : port x = port y) (n : Nat) (read : P → I → R) :
  have tick := Obelisk.coupledTick port (fun (x1 x2 : E) => x1 + x2) ext back inside;
  have a := Obelisk.coupledTicks tick n (x, u);
  have b := Obelisk.coupledTicks tick n (y, u);
  read (port a.fst) a.snd = read (port b.fst) b.snd
-/
#guard_msgs in
#check Obelisk.linear_setpoint_signals_of_kernel

/--
info: def Obelisk.portPencil : {X Y Z : Type} →
  Rat →
    ((X → Rat) → Z → Rat) →
      ((X → Rat) → X → Rat) →
        ((Y → Rat) → X → Rat) →
          ((Y → Rat) → Y → Rat) → ((Z → Rat) → Y → Rat) → (X → Rat) × (Y → Rat) → (X → Rat) × (Y → Rat) :=
fun {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (ext : (X → Rat) → X → Rat) (back : (Y → Rat) → X → Rat)
    (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat) (s : (X → Rat) × (Y → Rat)) =>
  (fun (x : X) => s.fst x + h * (ext s.fst x - back s.snd x), fun (y : Y) =>
    s.snd y + h * (inside s.snd y + drive (port s.fst) y))
-/
#guard_msgs in
#print Obelisk.portPencil

/--
info: 'Obelisk.cayley_port_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cayley_port_hidden

/--
info: Obelisk.cayley_port_hidden {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (ext : (X → Rat) → X → Rat)
  (back : (Y → Rat) → X → Rat) (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat)
  (hb : (back fun (x : Y) => 0) = fun (x : X) => 0) (hi : (inside fun (x : Y) => 0) = fun (x : Y) => 0)
  (hd : (drive fun (x : Z) => 0) = fun (x : Y) => 0)
  (unique :
    ∀ (a b : (X → Rat) × (Y → Rat)),
      Obelisk.portPencil (-h) port ext back inside drive a = Obelisk.portPencil (-h) port ext back inside drive b →
        a = b)
  (e : X → Rat) (dark : port e = fun (x : Z) => 0)
  (exteriorSolve :
    ∀ (v : X → Rat),
      (port v = fun (x : Z) => 0) →
        ∃ (w : X → Rat), (port w = fun (x : Z) => 0) ∧ ∀ (x : X), w x - h * ext w x = v x + h * ext v x)
  (t : (X → Rat) × (Y → Rat))
  (step :
    Obelisk.portPencil (-h) port ext back inside drive t =
      Obelisk.portPencil h port ext back inside drive (e, fun (x : Y) => 0)) :
  (port t.fst = fun (x : Z) => 0) ∧ t.snd = fun (x : Y) => 0
-/
#guard_msgs in
#check Obelisk.cayley_port_hidden

/--
info: 'Obelisk.no_exterior_hidden_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_exterior_hidden_solve

/--
info: Obelisk.no_exterior_hidden_solve {X Z : Type} (port : (X → Rat) → Z → Rat) (h : Rat) (v : X → Rat)
  (hv : port v = fun (x : Z) => 0) : ∃ (w : X → Rat), (port w = fun (x : Z) => 0) ∧ ∀ (x : X), w x - h * 0 = v x + h * 0
-/
#guard_msgs in
#check Obelisk.no_exterior_hidden_solve

/--
info: 'Obelisk.cayley_stationary_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cayley_stationary_exterior

/--
info: Obelisk.cayley_stationary_exterior {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (back : (Y → Rat) → X → Rat)
  (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat) (hb : (back fun (x : Y) => 0) = fun (x : X) => 0)
  (hi : (inside fun (x : Y) => 0) = fun (x : Y) => 0) (hd : (drive fun (x : Z) => 0) = fun (x : Y) => 0)
  (unique :
    ∀ (a b : (X → Rat) × (Y → Rat)),
      Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive a =
          Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive b →
        a = b)
  (e : X → Rat) (dark : port e = fun (x : Z) => 0) (t : (X → Rat) × (Y → Rat))
  (step :
    Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive t =
      Obelisk.portPencil h port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive (e, fun (x : Y) => 0)) :
  (port t.fst = fun (x : Z) => 0) ∧ t.snd = fun (x : Y) => 0
-/
#guard_msgs in
#check Obelisk.cayley_stationary_exterior
