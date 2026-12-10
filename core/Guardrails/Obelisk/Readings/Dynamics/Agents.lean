import Obelisk.Readings.Dynamics.Agents

/-! # Guard entries for `Obelisk.Readings.Dynamics.Agents`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Agents — `core/Obelisk/Readings/Dynamics/Agents.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.Agents.sumTo_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.sumTo_append

/--
info: Obelisk.Readings.Dynamics.Agents.sumTo_append (a b : Nat) (f : Nat → Rat) :
  Obelisk.sumTo (a + b) f = Obelisk.sumTo a f + Obelisk.sumTo b fun (i : Nat) => f (a + i)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.sumTo_append

/--
info: 'Obelisk.Readings.Dynamics.Agents.sumTo_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.sumTo_pairs

/--
info: Obelisk.Readings.Dynamics.Agents.sumTo_pairs (n m : Nat) (f : Nat → Rat) :
  Obelisk.sumTo (n * m) f = Obelisk.sumTo n fun (x : Nat) => Obelisk.sumTo m fun (y : Nat) => f (x * m + y)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.sumTo_pairs

/--
info: def Obelisk.Readings.Dynamics.Agents.pairT : Nat →
  Obelisk.Readings.Dynamics.ChanceTable →
    Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable :=
fun (m : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) (i j : Nat) => A (i / m) (j / m) * B (i % m) (j % m)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.pairT

/--
info: def Obelisk.Readings.Dynamics.Agents.first : Nat → Nat → Nat :=
fun (m i : Nat) => i / m
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.first

/--
info: 'Obelisk.Readings.Dynamics.Agents.isolated_blockMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.isolated_blockMass

/--
info: Obelisk.Readings.Dynamics.Agents.isolated_blockMass (n m : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable)
  (hm : 0 < m) (hB : Obelisk.Readings.Dynamics.Stochastic m B) (b j : Nat) :
  Obelisk.Readings.Dynamics.blockMass (n * m) (Obelisk.Readings.Dynamics.Agents.first m)
      (Obelisk.Readings.Dynamics.Agents.pairT m A B) b j =
    if b < n then A b (j / m) else 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.isolated_blockMass

/--
info: 'Obelisk.Readings.Dynamics.Agents.isolated_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.isolated_lumpable

/--
info: Obelisk.Readings.Dynamics.Agents.isolated_lumpable (n m : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable)
  (hm : 0 < m) (hB : Obelisk.Readings.Dynamics.Stochastic m B) :
  Obelisk.Readings.Dynamics.Lumpable (n * m) (Obelisk.Readings.Dynamics.Agents.first m)
    (Obelisk.Readings.Dynamics.Agents.pairT m A B)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.isolated_lumpable

/--
info: 'Obelisk.Readings.Dynamics.Agents.agent_not_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.agent_not_chain

/--
info: Obelisk.Readings.Dynamics.Agents.agent_not_chain :
  ¬∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic 3 P ∧
        ∀ (k : Nat),
          Obelisk.Readings.Dynamics.TEq 3 (Obelisk.Readings.Dynamics.Observed.observed k)
            (Obelisk.Readings.Dynamics.iter 3 P k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.agent_not_chain

/--
info: def Obelisk.Readings.Dynamics.Agents.agent1 : Nat → Nat :=
fun (j : Nat) => j % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.agent1

/--
info: def Obelisk.Readings.Dynamics.Agents.env : Nat → Nat :=
fun (j : Nat) => j / 2 % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.env

/--
info: def Obelisk.Readings.Dynamics.Agents.agent2 : Nat → Nat :=
fun (j : Nat) => j / 4 % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.agent2

/--
info: def Obelisk.Readings.Dynamics.Agents.relay : Nat → Nat :=
fun (j : Nat) =>
  Obelisk.Readings.Dynamics.Agents.agent1 j + 2 * Obelisk.Readings.Dynamics.Agents.agent1 j +
    4 * Obelisk.Readings.Dynamics.Agents.env j
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.relay

/--
info: 'Obelisk.Readings.Dynamics.Agents.relay_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.relay_lt

/--
info: Obelisk.Readings.Dynamics.Agents.relay_lt (j : Nat) : j < 8 → Obelisk.Readings.Dynamics.Agents.relay j < 8
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.relay_lt

/--
info: 'Obelisk.Readings.Dynamics.Agents.relay_reads_environment' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.relay_reads_environment

/--
info: Obelisk.Readings.Dynamics.Agents.relay_reads_environment (j j' : Nat) :
  j < 8 →
    j' < 8 →
      Obelisk.Readings.Dynamics.Agents.env j = Obelisk.Readings.Dynamics.Agents.env j' →
        Obelisk.Readings.Dynamics.Agents.agent2 (Obelisk.Readings.Dynamics.Agents.relay j) =
          Obelisk.Readings.Dynamics.Agents.agent2 (Obelisk.Readings.Dynamics.Agents.relay j')
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.relay_reads_environment

/--
info: 'Obelisk.Readings.Dynamics.Agents.relay_channel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.relay_channel

/--
info: Obelisk.Readings.Dynamics.Agents.relay_channel (j : Nat) :
  j < 8 →
    Obelisk.Readings.Dynamics.Agents.agent2
        (Obelisk.Readings.Dynamics.Agents.relay (Obelisk.Readings.Dynamics.Agents.relay j)) =
      Obelisk.Readings.Dynamics.Agents.agent1 j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.relay_channel

/--
info: 'Obelisk.Readings.Dynamics.Agents.sampled_semigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.sampled_semigroup

/--
info: Obelisk.Readings.Dynamics.Agents.sampled_semigroup (n k : Nat) (P : Obelisk.Readings.Dynamics.ChanceTable) :
  Obelisk.Readings.Dynamics.Semigroup n fun (t : Nat) => Obelisk.Readings.Dynamics.iter n P (k * t)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.sampled_semigroup

/--
info: def Obelisk.Readings.Dynamics.Agents.reset : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i x : Nat) => if i = 0 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Agents.reset

/--
info: 'Obelisk.Readings.Dynamics.Agents.reset_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.reset_stochastic

/--
info: Obelisk.Readings.Dynamics.Agents.reset_stochastic (n : Nat) (hn : 0 < n) :
  Obelisk.Readings.Dynamics.Stochastic n Obelisk.Readings.Dynamics.Agents.reset
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.reset_stochastic

/--
info: 'Obelisk.Readings.Dynamics.Agents.reset_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.reset_idem

/--
info: Obelisk.Readings.Dynamics.Agents.reset_idem (n : Nat) (hn : 0 < n) :
  Obelisk.Readings.Dynamics.TEq n
    (Obelisk.Readings.Dynamics.tmul n Obelisk.Readings.Dynamics.Agents.reset Obelisk.Readings.Dynamics.Agents.reset)
    Obelisk.Readings.Dynamics.Agents.reset
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.reset_idem

/--
info: 'Obelisk.Readings.Dynamics.Agents.reset_semigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.reset_semigroup

/--
info: Obelisk.Readings.Dynamics.Agents.reset_semigroup (n : Nat) :
  Obelisk.Readings.Dynamics.Semigroup n (Obelisk.Readings.Dynamics.iter n Obelisk.Readings.Dynamics.Agents.reset)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.reset_semigroup

/--
info: 'Obelisk.Readings.Dynamics.Agents.reset_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.reset_divisible

/--
info: Obelisk.Readings.Dynamics.Agents.reset_divisible (n : Nat) (hn : 0 < n) :
  Obelisk.Readings.Dynamics.Divisible n (Obelisk.Readings.Dynamics.iter n Obelisk.Readings.Dynamics.Agents.reset)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.reset_divisible

/--
info: 'Obelisk.Readings.Dynamics.Agents.reset_forgets' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Agents.reset_forgets

/--
info: Obelisk.Readings.Dynamics.Agents.reset_forgets (i j j' : Nat) :
  Obelisk.Readings.Dynamics.Agents.reset i j = Obelisk.Readings.Dynamics.Agents.reset i j'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Agents.reset_forgets
