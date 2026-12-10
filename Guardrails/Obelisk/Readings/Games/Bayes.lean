import Obelisk.Readings.Games.Bayes

/-! # Guard entries for `Obelisk.Readings.Games.Bayes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Bayes — `Obelisk/Readings/Games/Bayes.lean` -/

/--
info: def Obelisk.Games.meanFit : Nat → (Nat → Rat) → (Nat → Rat) → Rat :=
fun (n : Nat) (x f : Nat → Rat) => Obelisk.sumTo n fun (j : Nat) => x j * f j
-/
#guard_msgs in
#print Obelisk.Games.meanFit

/--
info: def Obelisk.Games.repStep : Nat → (Nat → Rat) → (Nat → Rat) → Nat → Rat :=
fun (n : Nat) (x f : Nat → Rat) (i : Nat) => x i * f i / Obelisk.Games.meanFit n x f
-/
#guard_msgs in
#print Obelisk.Games.repStep

/--
info: def Obelisk.Games.posterior : Nat → (Nat → Rat) → (Nat → Rat) → Nat → Rat :=
fun (n : Nat) (prior lik : Nat → Rat) (i : Nat) => prior i * lik i / Obelisk.sumTo n fun (j : Nat) => prior j * lik j
-/
#guard_msgs in
#print Obelisk.Games.posterior

/--
info: 'Obelisk.Games.repStep_eq_posterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.repStep_eq_posterior

/--
info: Obelisk.Games.repStep_eq_posterior (n : Nat) (x f : Nat → Rat) :
  Obelisk.Games.repStep n x f = Obelisk.Games.posterior n x f
-/
#guard_msgs in
#check Obelisk.Games.repStep_eq_posterior

/--
info: 'Obelisk.Games.repStep_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.repStep_sum

/--
info: Obelisk.Games.repStep_sum (n : Nat) (x f : Nat → Rat) (hZ : Obelisk.Games.meanFit n x f ≠ 0) :
  Obelisk.sumTo n (Obelisk.Games.repStep n x f) = 1
-/
#guard_msgs in
#check Obelisk.Games.repStep_sum

/--
info: 'Obelisk.Games.meanFit_repStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.meanFit_repStep

/--
info: Obelisk.Games.meanFit_repStep (n : Nat) (x f g : Nat → Rat) :
  Obelisk.Games.meanFit n (Obelisk.Games.repStep n x f) g =
    (Obelisk.Games.meanFit n x f)⁻¹ * Obelisk.Games.meanFit n x fun (i : Nat) => f i * g i
-/
#guard_msgs in
#check Obelisk.Games.meanFit_repStep

/--
info: 'Obelisk.Games.repStep_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.repStep_comp

/--
info: Obelisk.Games.repStep_comp (n : Nat) (x f g : Nat → Rat) (hZ : Obelisk.Games.meanFit n x f ≠ 0)
  (hW : (Obelisk.Games.meanFit n x fun (i : Nat) => f i * g i) ≠ 0) (i : Nat) :
  Obelisk.Games.repStep n (Obelisk.Games.repStep n x f) g i = Obelisk.Games.repStep n x (fun (i : Nat) => f i * g i) i
-/
#guard_msgs in
#check Obelisk.Games.repStep_comp

/--
info: 'Obelisk.Games.repStep_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.repStep_const

/--
info: Obelisk.Games.repStep_const (n : Nat) (x : Nat → Rat) (c : Rat) (hc : c ≠ 0) (hx : Obelisk.sumTo n x = 1) (i : Nat) :
  Obelisk.Games.repStep n x (fun (x : Nat) => c) i = x i
-/
#guard_msgs in
#check Obelisk.Games.repStep_const
