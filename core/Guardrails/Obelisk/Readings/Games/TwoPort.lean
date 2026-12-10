import Obelisk.Readings.Games.TwoPort

/-! # Guard entries for `Obelisk.Readings.Games.TwoPort`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.TwoPort — `Obelisk/Readings/Games/TwoPort.lean` -/

/--
info: structure Obelisk.Games.TwoPort : Type
number of parameters: 0
fields:
  Obelisk.Games.TwoPort.a : Rat
  Obelisk.Games.TwoPort.b : Rat
  Obelisk.Games.TwoPort.c : Rat
  Obelisk.Games.TwoPort.d : Rat
constructor:
  Obelisk.Games.TwoPort.mk (a b c d : Rat) : Obelisk.Games.TwoPort
-/
#guard_msgs in
#print Obelisk.Games.TwoPort

/--
info: def Obelisk.Games.pay : Obelisk.Games.TwoPort → Rat → Rat → Rat :=
fun (G : Obelisk.Games.TwoPort) (q s : Rat) =>
  q * s * G.a + q * (1 - s) * G.b + (1 - q) * s * G.c + (1 - q) * (1 - s) * G.d
-/
#guard_msgs in
#print Obelisk.Games.pay

/--
info: def Obelisk.Games.InUnit : Rat → Prop :=
fun (s : Rat) => 0 ≤ s ∧ s ≤ 1
-/
#guard_msgs in
#print Obelisk.Games.InUnit

/--
info: def Obelisk.Games.IsESS : Obelisk.Games.TwoPort → Rat → Prop :=
fun (G : Obelisk.Games.TwoPort) (s : Rat) =>
  Obelisk.Games.InUnit s ∧
    ∀ (q : Rat),
      Obelisk.Games.InUnit q →
        q ≠ s →
          Obelisk.Games.pay G q s ≤ Obelisk.Games.pay G s s ∧
            (Obelisk.Games.pay G q s = Obelisk.Games.pay G s s → Obelisk.Games.pay G q q < Obelisk.Games.pay G s q)
-/
#guard_msgs in
#print Obelisk.Games.IsESS

/--
info: def Obelisk.Games.portSwap : Obelisk.Games.TwoPort → Obelisk.Games.TwoPort :=
fun (G : Obelisk.Games.TwoPort) => { a := G.d, b := G.c, c := G.b, d := G.a }
-/
#guard_msgs in
#print Obelisk.Games.portSwap

/--
info: 'Obelisk.Games.portSwap_portSwap' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Games.portSwap_portSwap

/--
info: Obelisk.Games.portSwap_portSwap (G : Obelisk.Games.TwoPort) : Obelisk.Games.portSwap (Obelisk.Games.portSwap G) = G
-/
#guard_msgs in
#check Obelisk.Games.portSwap_portSwap

/--
info: 'Obelisk.Games.pay_portSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.pay_portSwap

/--
info: Obelisk.Games.pay_portSwap (G : Obelisk.Games.TwoPort) (q s : Rat) :
  Obelisk.Games.pay (Obelisk.Games.portSwap G) q s = Obelisk.Games.pay G (1 - q) (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.pay_portSwap

/--
info: 'Obelisk.Games.ess_portSwap_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.ess_portSwap_of

/--
info: Obelisk.Games.ess_portSwap_of (G : Obelisk.Games.TwoPort) (s : Rat) (h : Obelisk.Games.IsESS G s) :
  Obelisk.Games.IsESS (Obelisk.Games.portSwap G) (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.ess_portSwap_of

/--
info: 'Obelisk.Games.ess_portSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.ess_portSwap

/--
info: Obelisk.Games.ess_portSwap (G : Obelisk.Games.TwoPort) (s : Rat) :
  Obelisk.Games.IsESS (Obelisk.Games.portSwap G) s ↔ Obelisk.Games.IsESS G (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.ess_portSwap

/--
info: 'Obelisk.Games.ess_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.ess_symm

/--
info: Obelisk.Games.ess_symm (G : Obelisk.Games.TwoPort) (hG : Obelisk.Games.portSwap G = G) (s : Rat) :
  Obelisk.Games.IsESS G s ↔ Obelisk.Games.IsESS G (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.ess_symm

/--
info: 'Obelisk.Games.unique_ess_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.unique_ess_half

/--
info: Obelisk.Games.unique_ess_half (G : Obelisk.Games.TwoPort) (hG : Obelisk.Games.portSwap G = G) (s : Rat)
  (hs : Obelisk.Games.IsESS G s) (huniq : ∀ (t : Rat), Obelisk.Games.IsESS G t → t = s) : s + s = 1
-/
#guard_msgs in
#check Obelisk.Games.unique_ess_half

/--
info: def Obelisk.Games.portShare : Rat → Obelisk.Games.TwoPort :=
fun (δ : Rat) => { a := δ, b := 2 * δ, c := 2 * δ, d := δ }
-/
#guard_msgs in
#print Obelisk.Games.portShare

/--
info: 'Obelisk.Games.portShare_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.portShare_fixed

/--
info: Obelisk.Games.portShare_fixed (δ : Rat) : Obelisk.Games.portSwap (Obelisk.Games.portShare δ) = Obelisk.Games.portShare δ
-/
#guard_msgs in
#check Obelisk.Games.portShare_fixed

/--
info: 'Obelisk.Games.pay_share' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.pay_share

/--
info: Obelisk.Games.pay_share (δ q s : Rat) : Obelisk.Games.pay (Obelisk.Games.portShare δ) q s = δ * (1 + q + s - 2 * q * s)
-/
#guard_msgs in
#check Obelisk.Games.pay_share

/--
info: 'Obelisk.Games.mul_self_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.mul_self_pos'

/--
info: Obelisk.Games.mul_self_pos' (x : Rat) (hx : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check Obelisk.Games.mul_self_pos'

/--
info: 'Obelisk.Games.share_ess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.share_ess_iff

/--
info: Obelisk.Games.share_ess_iff (δ : Rat) (hδ : 0 < δ) (s : Rat) :
  Obelisk.Games.IsESS (Obelisk.Games.portShare δ) s ↔ s + s = 1
-/
#guard_msgs in
#check Obelisk.Games.share_ess_iff

/--
info: 'Obelisk.Games.cell_ess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cell_ess_iff

/--
info: Obelisk.Games.cell_ess_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.InStrictExterior p) (s : Rat) :
  Obelisk.radialArm p = Obelisk.verticalArm p ∧
    (Obelisk.Games.IsESS (Obelisk.Games.portShare (Obelisk.radialArm p)) s ↔ s + s = 1)
-/
#guard_msgs in
#check Obelisk.Games.cell_ess_iff
