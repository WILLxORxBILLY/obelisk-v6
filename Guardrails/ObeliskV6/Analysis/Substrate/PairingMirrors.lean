import ObeliskV6.Analysis.Substrate.PairingMirrors

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingMirrors`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingMirrors — `ObeliskV6/Analysis/Substrate/PairingMirrors.lean` -/

/--
info: def Obelisk.Substrate.recouplingOf : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (d s : ℝ) => !![1 / d, s / d; s / d, -(1 / d)]
-/
#guard_msgs in
#print Obelisk.Substrate.recouplingOf

/--
info: def Obelisk.Substrate.axisOp : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (u v : ℝ) => !![u, v; v, -u]
-/
#guard_msgs in
#print Obelisk.Substrate.axisOp

/--
info: 'Obelisk.Substrate.recouplingOf_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_mul_self

/--
info: Obelisk.Substrate.recouplingOf_mul_self (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.recouplingOf d s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_mul_self

/--
info: 'Obelisk.Substrate.recouplingOf_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_conj

/--
info: Obelisk.Substrate.recouplingOf_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s =
    Obelisk.Substrate.axisOp (2 / d ^ 2 - 1) (2 * s / d ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_conj

/--
info: def Obelisk.Substrate.mirrorOne : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (x : Obelisk.Substrate.Spin3) => (x.1, x.2.1, -x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorOne

/--
info: def Obelisk.Substrate.mirrorAxis : ℝ → ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (x : Obelisk.Substrate.Spin3) =>
  (x.1, (2 * u ^ 2 - 1) * x.2.1 + 2 * u * v * x.2.2, 2 * u * v * x.2.1 + (1 - 2 * u ^ 2) * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxis

/--
info: 'Obelisk.Substrate.pairingOp_mirrorOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mirrorOne

/--
info: Obelisk.Substrate.pairingOp_mirrorOne (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorOne x) =
    Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.axisOp 1 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mirrorOne

/--
info: 'Obelisk.Substrate.pairingOp_mirrorAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mirrorAxis

/--
info: Obelisk.Substrate.pairingOp_mirrorAxis (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorAxis u v x) =
    Obelisk.Substrate.axisOp u v * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.axisOp u v
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mirrorAxis

/--
info: def Obelisk.Substrate.pairRotation : ℝ → ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (x : Obelisk.Substrate.Spin3) => Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorOne x)
-/
#guard_msgs in
#print Obelisk.Substrate.pairRotation

/--
info: 'Obelisk.Substrate.pairRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_apply

/--
info: Obelisk.Substrate.pairRotation_apply (u v : ℝ) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation u v x =
    (x.1, (2 * u ^ 2 - 1) * x.2.1 - 2 * u * v * x.2.2, 2 * u * v * x.2.1 + (2 * u ^ 2 - 1) * x.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_apply

/--
info: 'Obelisk.Substrate.pairRotation_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising

/--
info: Obelisk.Substrate.pairRotation_ising (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x = (x.1, -x.2.1, -x.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising

/--
info: 'Obelisk.Substrate.pairRotation_ising_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_sq

/--
info: Obelisk.Substrate.pairRotation_ising_sq (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.pairRotation 0 1 x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_sq

/--
info: 'Obelisk.Substrate.mirror_trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirror_trace_identity

/--
info: Obelisk.Substrate.mirror_trace_identity (t : ℝ) (ht : 2 + t ≠ 0) :
  2 * (2 * (2 / (2 + t) - 1) ^ 2 - 1) = 2 - 16 * (1 + t) / (2 + t) ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.mirror_trace_identity

/--
info: 'Obelisk.Substrate.two_lt_of_lt_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.two_lt_of_lt_neg_one

/--
info: Obelisk.Substrate.two_lt_of_lt_neg_one (t : ℝ) (h1 : -2 < t) (h2 : t < -1) : 2 < 2 - 16 * (1 + t) / (2 + t) ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.two_lt_of_lt_neg_one

/--
info: 'Obelisk.Substrate.exists_coprime_between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_coprime_between

/--
info: Obelisk.Substrate.exists_coprime_between (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) :
  ∃ (j : ℕ), j.Coprime n ∧ n < 3 * j ∧ 2 * j < n
-/
#guard_msgs in
#check Obelisk.Substrate.exists_coprime_between
