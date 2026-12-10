import Obelisk.Readings.Dynamics.ParityProcess

/-! # Guard entries for `Obelisk.Readings.Dynamics.ParityProcess`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.ParityProcess — `core/Obelisk/Readings/Dynamics/ParityProcess.lean` -/

/--
info: def Obelisk.Readings.Dynamics.ParityProcess.pbit : Nat → Nat :=
fun (j : Nat) => (j % 2 + j / 2 % 2 + j / 4 % 2) % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.ParityProcess.pbit

/--
info: def Obelisk.Readings.Dynamics.ParityProcess.par : Nat → Rat :=
fun (j : Nat) => if Obelisk.Readings.Dynamics.ParityProcess.pbit j = 0 then 1 else -1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.ParityProcess.par

/--
info: def Obelisk.Readings.Dynamics.ParityProcess.portLaw : Rat → Nat → Rat :=
fun (l : Rat) (s : Nat) => (1 + l * Obelisk.Readings.Dynamics.ParityProcess.par s) / 8
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.ParityProcess.portLaw

/--
info: def Obelisk.Readings.Dynamics.ParityProcess.step : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (l : Rat) (i j : Nat) =>
  (1 + l * Obelisk.Readings.Dynamics.ParityProcess.par i * Obelisk.Readings.Dynamics.ParityProcess.par j) / 8
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.ParityProcess.step

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.pbit_xor' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.pbit_xor

/--
info: Obelisk.Readings.Dynamics.ParityProcess.pbit_xor (i : Nat) :
  i < 8 →
    ∀ (j : Nat),
      j < 8 →
        Obelisk.Readings.Dynamics.ParityProcess.pbit (i ^^^ j) =
          (Obelisk.Readings.Dynamics.ParityProcess.pbit i + Obelisk.Readings.Dynamics.ParityProcess.pbit j) % 2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.pbit_xor

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.step_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.step_local

/--
info: Obelisk.Readings.Dynamics.ParityProcess.step_local (l : Rat) (i j : Nat) (hi : i < 8) (hj : j < 8) :
  Obelisk.Readings.Dynamics.ParityProcess.step l i j = Obelisk.Readings.Dynamics.ParityProcess.portLaw l (i ^^^ j)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.step_local

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.step_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.step_stochastic

/--
info: Obelisk.Readings.Dynamics.ParityProcess.step_stochastic (l : Rat) (h0 : -1 ≤ l) (h1 : l ≤ 1) :
  Obelisk.Readings.Dynamics.Stochastic 8 (Obelisk.Readings.Dynamics.ParityProcess.step l)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.step_stochastic

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.parity_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.parity_chain

/--
info: Obelisk.Readings.Dynamics.ParityProcess.parity_chain (l : Rat) (b j : Nat) (hb : b < 2) (hj : j < 8) :
  Obelisk.Readings.Dynamics.blockMass 8 Obelisk.Readings.Dynamics.ParityProcess.pbit
      (Obelisk.Readings.Dynamics.ParityProcess.step l) b j =
    (1 + l * Obelisk.Readings.Dynamics.ParityProcess.par j * if b = 0 then 1 else -1) / 2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.parity_chain

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.parity_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.parity_lumpable

/--
info: Obelisk.Readings.Dynamics.ParityProcess.parity_lumpable (l : Rat) :
  Obelisk.Readings.Dynamics.Lumpable 8 Obelisk.Readings.Dynamics.ParityProcess.pbit
    (Obelisk.Readings.Dynamics.ParityProcess.step l)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.parity_lumpable

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.predictive_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.predictive_classes

/--
info: Obelisk.Readings.Dynamics.ParityProcess.predictive_classes (l : Rat) (hl : l ≠ 0) (j j' : Nat) :
  (∀ (i : Nat),
      i < 8 →
        Obelisk.Readings.Dynamics.ParityProcess.step l i j = Obelisk.Readings.Dynamics.ParityProcess.step l i j') ↔
    Obelisk.Readings.Dynamics.ParityProcess.pbit j = Obelisk.Readings.Dynamics.ParityProcess.pbit j'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.predictive_classes

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.pair_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.pair_uniform

/--
info: Obelisk.Readings.Dynamics.ParityProcess.pair_uniform (l : Rat) (c j : Nat) (hc : c < 4) (hj : j < 8) :
  (Obelisk.sumTo 8 fun (i : Nat) => if i % 4 = c then Obelisk.Readings.Dynamics.ParityProcess.step l i j else 0) = 1 / 4
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.pair_uniform

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.pair_uniform'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.pair_uniform'

/--
info: Obelisk.Readings.Dynamics.ParityProcess.pair_uniform' (l : Rat) (c j : Nat) (hc : c < 4) (hj : j < 8) :
  (Obelisk.sumTo 8 fun (i : Nat) =>
        if i % 2 + 2 * (i / 4) = c then Obelisk.Readings.Dynamics.ParityProcess.step l i j else 0) =
      1 / 4 ∧
    (Obelisk.sumTo 8 fun (i : Nat) => if i / 2 = c then Obelisk.Readings.Dynamics.ParityProcess.step l i j else 0) =
      1 / 4
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.pair_uniform'

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.single_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.single_uniform

/--
info: Obelisk.Readings.Dynamics.ParityProcess.single_uniform (l : Rat) (a c j : Nat) (ha : a < 3) (hc : c < 2) (hj : j < 8) :
  (Obelisk.sumTo 8 fun (i : Nat) =>
      if i / 2 ^ a % 2 = c then Obelisk.Readings.Dynamics.ParityProcess.step l i j else 0) =
    1 / 2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.single_uniform

/--
info: 'Obelisk.Readings.Dynamics.ParityProcess.pair_and_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.ParityProcess.pair_and_parity

/--
info: Obelisk.Readings.Dynamics.ParityProcess.pair_and_parity (l : Rat) (c b j : Nat) (hc : c < 4) (hb : b < 2) (hj : j < 8) :
  (Obelisk.sumTo 8 fun (i : Nat) =>
      if i % 4 = c ∧ Obelisk.Readings.Dynamics.ParityProcess.pbit i = b then
        Obelisk.Readings.Dynamics.ParityProcess.step l i j
      else 0) =
    1 / 4 * ((1 + l * Obelisk.Readings.Dynamics.ParityProcess.par j * if b = 0 then 1 else -1) / 2)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.ParityProcess.pair_and_parity
