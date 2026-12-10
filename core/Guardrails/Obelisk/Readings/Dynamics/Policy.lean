import Obelisk.Readings.Dynamics.Policy

/-! # Guard entries for `Obelisk.Readings.Dynamics.Policy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Policy — `core/Obelisk/Readings/Dynamics/Policy.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.Policy.sumTo_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.sumTo_swap

/--
info: Obelisk.Readings.Dynamics.Policy.sumTo_swap (n A : Nat) (f : Nat → Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo A fun (a : Nat) => f a i) =
    Obelisk.sumTo A fun (a : Nat) => Obelisk.sumTo n fun (i : Nat) => f a i
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.sumTo_swap

/--
info: 'Obelisk.Readings.Dynamics.Policy.sumTo_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.sumTo_mul_left

/--
info: Obelisk.Readings.Dynamics.Policy.sumTo_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => c * f i) = c * Obelisk.sumTo n f
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.sumTo_mul_left

/--
info: def Obelisk.Readings.Dynamics.Policy.policyT : Nat →
  (Nat → Obelisk.Readings.Dynamics.ChanceTable) → (Nat → Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (A : Nat) (K : Nat → Obelisk.Readings.Dynamics.ChanceTable) (π : Nat → Nat → Rat) (i j : Nat) =>
  Obelisk.sumTo A fun (a : Nat) => π a j * K a i j
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.policyT

/--
info: def Obelisk.Readings.Dynamics.Policy.IsPolicy : Nat → Nat → (Nat → Nat → Rat) → Prop :=
fun (N A : Nat) (π : Nat → Nat → Rat) =>
  (∀ (a j : Nat), a < A → j < N → 0 ≤ π a j) ∧ ∀ (j : Nat), j < N → (Obelisk.sumTo A fun (a : Nat) => π a j) = 1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.IsPolicy

/--
info: 'Obelisk.Readings.Dynamics.Policy.policyT_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.policyT_stochastic

/--
info: Obelisk.Readings.Dynamics.Policy.policyT_stochastic (N A : Nat) (K : Nat → Obelisk.Readings.Dynamics.ChanceTable)
  (π : Nat → Nat → Rat) (hK : ∀ (a : Nat), a < A → Obelisk.Readings.Dynamics.Stochastic N (K a))
  (hπ : Obelisk.Readings.Dynamics.Policy.IsPolicy N A π) :
  Obelisk.Readings.Dynamics.Stochastic N (Obelisk.Readings.Dynamics.Policy.policyT A K π)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.policyT_stochastic

/--
info: def Obelisk.Readings.Dynamics.Policy.feedbackT : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (Fb : Nat) (F : Obelisk.Readings.Dynamics.ChanceTable) (π : Nat → Nat → Rat) (a j : Nat) =>
  Obelisk.sumTo Fb fun (f : Nat) => π a f * F f j
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.feedbackT

/--
info: 'Obelisk.Readings.Dynamics.Policy.feedback_is_policy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.feedback_is_policy

/--
info: Obelisk.Readings.Dynamics.Policy.feedback_is_policy (N A Fb : Nat) (F : Obelisk.Readings.Dynamics.ChanceTable)
  (π : Nat → Nat → Rat) (hFpos : ∀ (f j : Nat), f < Fb → j < N → 0 ≤ F f j)
  (hFsum : ∀ (j : Nat), j < N → (Obelisk.sumTo Fb fun (f : Nat) => F f j) = 1)
  (hπ : Obelisk.Readings.Dynamics.Policy.IsPolicy Fb A π) :
  Obelisk.Readings.Dynamics.Policy.IsPolicy N A (Obelisk.Readings.Dynamics.Policy.feedbackT Fb F π)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.feedback_is_policy

/--
info: 'Obelisk.Readings.Dynamics.Policy.policy_blockMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.policy_blockMass

/--
info: Obelisk.Readings.Dynamics.Policy.policy_blockMass (N A : Nat) (q : Nat → Nat)
  (K : Nat → Obelisk.Readings.Dynamics.ChanceTable) (π : Nat → Nat → Rat) (b j : Nat) :
  Obelisk.Readings.Dynamics.blockMass N q (Obelisk.Readings.Dynamics.Policy.policyT A K π) b j =
    Obelisk.sumTo A fun (a : Nat) => π a j * Obelisk.Readings.Dynamics.blockMass N q (K a) b j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.policy_blockMass

/--
info: 'Obelisk.Readings.Dynamics.Policy.merge_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.merge_exact

/--
info: Obelisk.Readings.Dynamics.Policy.merge_exact (N A : Nat) (q : Nat → Nat)
  (K : Nat → Obelisk.Readings.Dynamics.ChanceTable) (π : Nat → Nat → Rat)
  (hK : ∀ (a : Nat), a < A → Obelisk.Readings.Dynamics.Lumpable N q (K a))
  (hπ : ∀ (a j j' : Nat), a < A → j < N → j' < N → q j = q j' → π a j = π a j') :
  Obelisk.Readings.Dynamics.Lumpable N q (Obelisk.Readings.Dynamics.Policy.policyT A K π)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.merge_exact

/--
info: def Obelisk.Readings.Dynamics.Policy.blocks : Nat → Nat :=
fun (j : Nat) => j / 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.blocks

/--
info: def Obelisk.Readings.Dynamics.Policy.act : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (a i j : Nat) => if j < 4 ∧ i = if a = 0 then j else (j + 2) % 4 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.act

/--
info: def Obelisk.Readings.Dynamics.Policy.hiddenPolicy : Nat → Nat → Rat :=
fun (a j : Nat) => if (j = 0) = (a = 0) then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Policy.hiddenPolicy

/--
info: 'Obelisk.Readings.Dynamics.Policy.act_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.act_lumpable

/--
info: Obelisk.Readings.Dynamics.Policy.act_lumpable (a : Nat) :
  a < 2 →
    Obelisk.Readings.Dynamics.Lumpable 4 Obelisk.Readings.Dynamics.Policy.blocks
      (Obelisk.Readings.Dynamics.Policy.act a)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.act_lumpable

/--
info: 'Obelisk.Readings.Dynamics.Policy.hiddenPolicy_policy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.hiddenPolicy_policy

/--
info: Obelisk.Readings.Dynamics.Policy.hiddenPolicy_policy :
  Obelisk.Readings.Dynamics.Policy.IsPolicy 4 2 Obelisk.Readings.Dynamics.Policy.hiddenPolicy
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.hiddenPolicy_policy

/--
info: 'Obelisk.Readings.Dynamics.Policy.policy_reads_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Policy.policy_reads_hidden

/--
info: Obelisk.Readings.Dynamics.Policy.policy_reads_hidden :
  ¬Obelisk.Readings.Dynamics.Lumpable 4 Obelisk.Readings.Dynamics.Policy.blocks
      (Obelisk.Readings.Dynamics.Policy.policyT 2 Obelisk.Readings.Dynamics.Policy.act
        Obelisk.Readings.Dynamics.Policy.hiddenPolicy)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Policy.policy_reads_hidden
