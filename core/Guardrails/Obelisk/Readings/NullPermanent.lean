import Obelisk.Readings.NullPermanent

/-! # Guard entries for `Obelisk.Readings.NullPermanent`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.NullPermanent — `Obelisk/Readings/NullPermanent.lean` -/

/--
info: def Obelisk.Readings.NullPermanent.factRat : Nat → Rat :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.NullPermanent.factRat._f
-/
#guard_msgs in
#print Obelisk.Readings.NullPermanent.factRat

/--
info: def Obelisk.Readings.NullPermanent.minor0 : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (j : Nat) (M : Nat → Nat → Rat) (r c : Nat) => M (r + 1) (if c < j then c else c + 1)
-/
#guard_msgs in
#print Obelisk.Readings.NullPermanent.minor0

/--
info: def Obelisk.Readings.NullPermanent.permLap : Nat → (Nat → Nat → Rat) → Rat :=
fun (x : Nat) (x_1 : Nat → Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Nat → Rat) → Rat) x Obelisk.Readings.NullPermanent.permLap._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.NullPermanent.permLap

/--
info: 'Obelisk.Readings.NullPermanent.permLap_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.permLap_congr

/--
info: Obelisk.Readings.NullPermanent.permLap_congr (n : Nat) (M₁ M₂ : Nat → Nat → Rat)
  (h : ∀ (r c : Nat), r < n → c < n → M₁ r c = M₂ r c) :
  Obelisk.Readings.NullPermanent.permLap n M₁ = Obelisk.Readings.NullPermanent.permLap n M₂
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.permLap_congr

/--
info: 'Obelisk.Readings.NullPermanent.permLap_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.permLap_ones

/--
info: Obelisk.Readings.NullPermanent.permLap_ones (n : Nat) :
  (Obelisk.Readings.NullPermanent.permLap n fun (x x_1 : Nat) => 1) = Obelisk.Readings.NullPermanent.factRat n
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.permLap_ones

/--
info: 'Obelisk.Readings.NullPermanent.permLap_lastCol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.permLap_lastCol

/--
info: Obelisk.Readings.NullPermanent.permLap_lastCol (m : Nat) (c : Nat → Rat) :
  (Obelisk.Readings.NullPermanent.permLap (m + 1) fun (r col : Nat) => if col = m then 1 + c r else 1) =
    Obelisk.Readings.NullPermanent.factRat (m + 1) + Obelisk.sumTo (m + 1) c * Obelisk.Readings.NullPermanent.factRat m
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.permLap_lastCol

/--
info: 'Obelisk.Readings.NullPermanent.permLap_border' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.permLap_border

/--
info: Obelisk.Readings.NullPermanent.permLap_border (m : Nat) (T : Nat → Nat → Rat)
  (hsupp : ∀ (a b : Nat), 0 < a → a < m + 2 → b < m + 1 → T a b = 0) :
  (Obelisk.Readings.NullPermanent.permLap (m + 2) fun (a b : Nat) => 1 + T a b) =
    Obelisk.Readings.NullPermanent.factRat (m + 2) +
        ((Obelisk.sumTo (m + 1) fun (j : Nat) => T 0 j) + T 0 (m + 1) +
            Obelisk.sumTo (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) *
          Obelisk.Readings.NullPermanent.factRat (m + 1) +
      ((Obelisk.sumTo (m + 1) fun (j : Nat) => T 0 j) * Obelisk.sumTo (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) *
        Obelisk.Readings.NullPermanent.factRat m
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.permLap_border

/--
info: 'Obelisk.Readings.NullPermanent.perm_border_hook_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.perm_border_hook_level

/--
info: Obelisk.Readings.NullPermanent.perm_border_hook_level (m : Nat) (T : Nat → Nat → Rat)
  (hsupp : ∀ (a b : Nat), 0 < a → a < m + 2 → b < m + 1 → T a b = 0)
  (hrow0 : (Obelisk.sumTo (m + 1) fun (j : Nat) => T 0 j) = 0)
  (htot :
    ((Obelisk.sumTo (m + 1) fun (j : Nat) => T 0 j) + T 0 (m + 1) +
        Obelisk.sumTo (m + 1) fun (r : Nat) => T (r + 1) (m + 1)) =
      0) :
  (Obelisk.Readings.NullPermanent.permLap (m + 2) fun (a b : Nat) => 1 + T a b) =
    Obelisk.Readings.NullPermanent.factRat (m + 2)
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.perm_border_hook_level

/--
info: def Obelisk.Readings.NullPermanent.nullPlane : Nat → Rat → Rat → Obelisk.EndpointKernel.Grid :=
fun (k : Nat) (s u : Rat) =>
  Obelisk.Readings.CellPermanent.onCells fun (a b : Nat) =>
    s * Obelisk.Readings.CellPermanent.hook k a b + u * Obelisk.Readings.CellPermanent.topRow k a b
-/
#guard_msgs in
#print Obelisk.Readings.NullPermanent.nullPlane

/--
info: 'Obelisk.Readings.NullPermanent.nullPlane_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.nullPlane_supp

/--
info: Obelisk.Readings.NullPermanent.nullPlane_supp (k : Nat) (s u : Rat) (a b : Nat) (ha0 : 0 < a) (_ha : a < k + 2)
  (hb : b < k + 1) : Obelisk.Readings.NullPermanent.nullPlane k s u a b = 0
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.nullPlane_supp

/--
info: 'Obelisk.Readings.NullPermanent.nullPlane_row0_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.nullPlane_row0_prefix

/--
info: Obelisk.Readings.NullPermanent.nullPlane_row0_prefix (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
  (Obelisk.sumTo (k + 1) fun (j : Nat) => Obelisk.Readings.NullPermanent.nullPlane k s u 0 j) = 0
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.nullPlane_row0_prefix

/--
info: 'Obelisk.Readings.NullPermanent.nullPlane_col_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.nullPlane_col_suffix

/--
info: Obelisk.Readings.NullPermanent.nullPlane_col_suffix (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
  (Obelisk.sumTo (k + 1) fun (r : Nat) => Obelisk.Readings.NullPermanent.nullPlane k s u (r + 1) (k + 1)) = 0
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.nullPlane_col_suffix

/--
info: 'Obelisk.Readings.NullPermanent.perm_null_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.perm_null_plane

/--
info: Obelisk.Readings.NullPermanent.perm_null_plane (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
  (Obelisk.Readings.NullPermanent.permLap (k + 2) fun (a b : Nat) =>
      1 + Obelisk.Readings.NullPermanent.nullPlane k s u a b) =
    Obelisk.Readings.NullPermanent.factRat (k + 2) + u * Obelisk.Readings.NullPermanent.factRat (k + 1)
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.perm_null_plane

/--
info: 'Obelisk.Readings.NullPermanent.perm_hook_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.NullPermanent.perm_hook_line

/--
info: Obelisk.Readings.NullPermanent.perm_hook_line (k : Nat) (hk : 1 ≤ k) (s : Rat) :
  (Obelisk.Readings.NullPermanent.permLap (k + 2) fun (a b : Nat) =>
      1 + Obelisk.Readings.NullPermanent.nullPlane k s 0 a b) =
    Obelisk.Readings.NullPermanent.factRat (k + 2)
-/
#guard_msgs in
#check Obelisk.Readings.NullPermanent.perm_hook_line
