import Obelisk.Readings.Games.Hypergraph

/-! # Guard entries for `Obelisk.Readings.Games.Hypergraph`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Hypergraph — `core/Obelisk/Readings/Games/Hypergraph.lean` -/

/--
info: 'Obelisk.Games.config_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.config_one

/--
info: Obelisk.Games.config_one (a b c d : Obelisk.ExteriorField.Port Rat) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := a, q := c })
      (Obelisk.Games.el { p := a, q := d }) =
    0
-/
#guard_msgs in
#check Obelisk.Games.config_one

/--
info: 'Obelisk.Games.config_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.config_two

/--
info: Obelisk.Games.config_two (a b c : Obelisk.ExteriorField.Port Rat) (hab : Obelisk.ExteriorField.bracket a b ≠ 0)
  (hbc : Obelisk.ExteriorField.bracket b c ≠ 0) (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
      (Obelisk.Games.el { p := c, q := a }) ≠
    0
-/
#guard_msgs in
#check Obelisk.Games.config_two

/--
info: 'Obelisk.Games.config_both_meet' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.config_both_meet

/--
info: Obelisk.Games.config_both_meet {P : Type} (a b c d : P) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
  have A := { p := a, q := b, ne := hab };
  have B := { p := a, q := c, ne := hac };
  have C := { p := a, q := d, ne := had };
  have B' := { p := b, q := c, ne := hbc };
  have C' := { p := c, q := a, ne := ⋯ };
  (A.Meet B ∧ B.Meet C ∧ C.Meet A) ∧ A.Meet B' ∧ B'.Meet C' ∧ C'.Meet A
-/
#guard_msgs in
#check Obelisk.Games.config_both_meet

/--
info: 'Obelisk.Games.hyper_rosenthal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.hyper_rosenthal

/--
info: Obelisk.Games.hyper_rosenthal {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) (k : Nat) (hk : k < m) (w : P) :
  Obelisk.Games.pot m (Obelisk.Games.update σ k w) - Obelisk.Games.pot m σ =
    2 * (Obelisk.Games.cost m (Obelisk.Games.update σ k w) k - Obelisk.Games.cost m σ k)
-/
#guard_msgs in
#check Obelisk.Games.hyper_rosenthal

/--
info: def Obelisk.Games.share : {P : Type} → [DecidableEq P] → (Nat → Nat) → (Nat → Nat → P) → Nat → P → Rat :=
fun {P : Type} [DecidableEq P] (k : Nat → Nat) (port : Nat → Nat → P) (j : Nat) (v : P) =>
  (Obelisk.sumTo (k j) fun (r : Nat) => Obelisk.Games.ind v (port j r)) / (↑(k j) : Rat)
-/
#guard_msgs in
#print Obelisk.Games.share

/--
info: def Obelisk.Games.wdeg : {P : Type} → [DecidableEq P] → Nat → (Nat → Nat) → (Nat → Nat → P) → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (k : Nat → Nat) (port : Nat → Nat → P) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => Obelisk.Games.share k port j v
-/
#guard_msgs in
#print Obelisk.Games.wdeg

/--
info: def Obelisk.Games.ucost : {P : Type} → [DecidableEq P] → Nat → (Nat → Nat) → (Nat → Nat → P) → Nat → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (k : Nat → Nat) (port : Nat → Nat → P) (i : Nat) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => if j = i then 0 else Obelisk.Games.share k port j v
-/
#guard_msgs in
#print Obelisk.Games.ucost

/--
info: 'Obelisk.Games.ucost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.ucost_eq

/--
info: Obelisk.Games.ucost_eq {P : Type} [DecidableEq P] (m : Nat) (k : Nat → Nat) (port : Nat → Nat → P) (i : Nat)
  (hi : i < m) (v : P) :
  Obelisk.Games.ucost m k port i v = Obelisk.Games.wdeg m k port v - Obelisk.Games.share k port i v
-/
#guard_msgs in
#check Obelisk.Games.ucost_eq

/--
info: 'Obelisk.Games.share_own' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.share_own

/--
info: Obelisk.Games.share_own {P : Type} [DecidableEq P] (k : Nat → Nat) (port : Nat → Nat → P) (i r : Nat) (hr : r < k i)
  (hnd : ∀ (r s : Nat), r < k i → s < k i → port i r = port i s → r = s) :
  Obelisk.Games.share k port i (port i r) = 1 / (↑(k i) : Rat)
-/
#guard_msgs in
#check Obelisk.Games.share_own

/--
info: 'Obelisk.Games.uniform_rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.uniform_rest_iff

/--
info: Obelisk.Games.uniform_rest_iff {P : Type} [DecidableEq P] (m : Nat) (k : Nat → Nat) (port : Nat → Nat → P)
  (hnd : ∀ (i r s : Nat), r < k i → s < k i → port i r = port i s → r = s) :
  (∀ (i : Nat),
      i < m →
        ∀ (r s : Nat),
          r < k i → s < k i → Obelisk.Games.ucost m k port i (port i r) = Obelisk.Games.ucost m k port i (port i s)) ↔
    ∀ (i : Nat),
      i < m →
        ∀ (r s : Nat),
          r < k i → s < k i → Obelisk.Games.wdeg m k port (port i r) = Obelisk.Games.wdeg m k port (port i s)
-/
#guard_msgs in
#check Obelisk.Games.uniform_rest_iff
