import Obelisk.Readings.Dynamics.CommonPort

/-! # Guard entries for `Obelisk.Readings.Dynamics.CommonPort`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.CommonPort — `core/Obelisk/Readings/Dynamics/CommonPort.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.kernel_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.kernel_line

/--
info: Obelisk.Readings.Dynamics.CommonPort.kernel_line (K : Obelisk.Readings.Dynamics.ChanceTable)
  (hK : Obelisk.Readings.Dynamics.Stochastic 2 K) : K 0 0 - K 0 1 = K 0 0 - K 0 1 ∧ K 1 0 - K 1 1 = -(K 0 0 - K 0 1)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.kernel_line

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.affine_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.affine_form

/--
info: Obelisk.Readings.Dynamics.CommonPort.affine_form (K : Obelisk.Readings.Dynamics.ChanceTable) (x : Rat) :
  K 0 0 * x + K 0 1 * (1 - x) = (K 0 0 - K 0 1) * x + K 0 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.affine_form

/--
info: def Obelisk.Readings.Dynamics.CommonPort.affT : Rat → Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r c : Rat) (i j : Nat) =>
  if i = 0 then if j = 0 then r + (1 - r) * c else (1 - r) * c else if j = 0 then (1 - r) * (1 - c) else 1 - (1 - r) * c
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.CommonPort.affT

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.affT_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.affT_stochastic

/--
info: Obelisk.Readings.Dynamics.CommonPort.affT_stochastic (r c : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc0 : 0 ≤ c)
  (hc1 : c ≤ 1) : Obelisk.Readings.Dynamics.Stochastic 2 (Obelisk.Readings.Dynamics.CommonPort.affT r c)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.affT_stochastic

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.affT_acts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.affT_acts

/--
info: Obelisk.Readings.Dynamics.CommonPort.affT_acts (r c x : Rat) :
  Obelisk.Readings.Dynamics.CommonPort.affT r c 0 0 * x + Obelisk.Readings.Dynamics.CommonPort.affT r c 0 1 * (1 - x) =
    r * x + (1 - r) * c
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.affT_acts

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.is_affT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.is_affT

/--
info: Obelisk.Readings.Dynamics.CommonPort.is_affT (K : Obelisk.Readings.Dynamics.ChanceTable)
  (hK : Obelisk.Readings.Dynamics.Stochastic 2 K) (hr : K 0 0 - K 0 1 ≠ 1) :
  Obelisk.Readings.Dynamics.TEq 2 K
    (Obelisk.Readings.Dynamics.CommonPort.affT (K 0 0 - K 0 1) (K 0 1 / (1 - (K 0 0 - K 0 1))))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.is_affT

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.order_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.order_effect

/--
info: Obelisk.Readings.Dynamics.CommonPort.order_effect (rA cA rB cB : Rat) (k : Nat) (hk : k < 2) :
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
        (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) 0 k -
      Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
        (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) 0 k =
    (1 - rA) * (1 - rB) * (cB - cA)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.order_effect

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.order_effect_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.order_effect_mix

/--
info: Obelisk.Readings.Dynamics.CommonPort.order_effect_mix (rA cA rB cB x : Rat) :
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
            (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) 0 0 *
          x +
        Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
            (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) 0 1 *
          (1 - x) -
      (Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
            (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) 0 0 *
          x +
        Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
            (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) 0 1 *
          (1 - x)) =
    (1 - rA) * (1 - rB) * (cB - cA)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.order_effect_mix

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.order_effect_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.order_effect_corners

/--
info: Obelisk.Readings.Dynamics.CommonPort.order_effect_corners (rA rB : Rat) (k : Nat) (hk : k < 2) :
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB 1)
        (Obelisk.Readings.Dynamics.CommonPort.affT rA 0) 0 k -
      Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA 0)
        (Obelisk.Readings.Dynamics.CommonPort.affT rB 1) 0 k =
    (1 - rA) * (1 - rB)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.order_effect_corners

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.same_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.same_trace

/--
info: Obelisk.Readings.Dynamics.CommonPort.same_trace (rA cA rB cB : Rat) :
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
          (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) 0 0 +
        Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
          (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) 1 1 =
      1 + rA * rB ∧
    Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
          (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) 0 0 +
        Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
          (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) 1 1 =
      1 + rA * rB
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.same_trace

/--
info: def Obelisk.Readings.Dynamics.CommonPort.comm : Rat → Rat → Rat → Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (rA cA rB cB : Rat) (i k : Nat) =>
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rB cB)
      (Obelisk.Readings.Dynamics.CommonPort.affT rA cA) i k -
    Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.affT rA cA)
      (Obelisk.Readings.Dynamics.CommonPort.affT rB cB) i k
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.CommonPort.comm

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.commutator_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.commutator_sq_zero

/--
info: Obelisk.Readings.Dynamics.CommonPort.commutator_sq_zero (rA cA rB cB : Rat) (i k : Nat) (hi : i < 2) (hk : k < 2) :
  Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.CommonPort.comm rA cA rB cB)
      (Obelisk.Readings.Dynamics.CommonPort.comm rA cA rB cB) i k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.commutator_sq_zero

/--
info: 'Obelisk.Readings.Dynamics.CommonPort.stochastic_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.CommonPort.stochastic_inverse

/--
info: Obelisk.Readings.Dynamics.CommonPort.stochastic_inverse (K L : Obelisk.Readings.Dynamics.ChanceTable)
  (hK : Obelisk.Readings.Dynamics.Stochastic 2 K) (hL : Obelisk.Readings.Dynamics.Stochastic 2 L)
  (hinv : Obelisk.Readings.Dynamics.TEq 2 (Obelisk.Readings.Dynamics.tmul 2 L K) Obelisk.Readings.Dynamics.idT) :
  K 0 0 = 1 ∧ K 0 1 = 0 ∨ K 0 0 = 0 ∧ K 0 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.CommonPort.stochastic_inverse
