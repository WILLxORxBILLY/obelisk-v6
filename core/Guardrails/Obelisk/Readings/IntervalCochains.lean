import Obelisk.Readings.IntervalCochains

/-! # Guard entries for `Obelisk.Readings.IntervalCochains`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.IntervalCochains — `Obelisk/Readings/IntervalCochains.lean` -/

/--
info: 'Obelisk.IntervalCochains.gradient_iff_triangles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.gradient_iff_triangles

/--
info: Obelisk.IntervalCochains.gradient_iff_triangles (n : Nat) (A : Nat → Nat → Rat) :
  (∀ (i j k : Nat), i < n → j < n → k < n → A i j + A j k + A k i = 0) ↔
    ∃ (r : Nat → Rat), ∀ (i j : Nat), i < n → j < n → A i j = r i - r j
-/
#guard_msgs in
#check Obelisk.IntervalCochains.gradient_iff_triangles

/--
info: 'Obelisk.IntervalCochains.potential_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.potential_unique

/--
info: Obelisk.IntervalCochains.potential_unique (n : Nat) (r s : Nat → Rat)
  (h : ∀ (i j : Nat), i < n → j < n → r i - r j = s i - s j) (i : Nat) : i < n → r i = s i + (r 0 - s 0)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.potential_unique

/--
info: 'Obelisk.IntervalCochains.flat_iff_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.flat_iff_coboundary

/--
info: Obelisk.IntervalCochains.flat_iff_coboundary (n : Nat) (e : Nat → Nat → Rat) :
  (∀ (a b c : Nat), a < b → b < c → c ≤ n → e a b + e b c = e a c) ↔
    ∃ (v : Nat → Rat), ∀ (a b : Nat), a < b → b ≤ n → e a b = v b - v a
-/
#guard_msgs in
#check Obelisk.IntervalCochains.flat_iff_coboundary

/--
info: 'Obelisk.IntervalCochains.bit_flat_iff_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.bit_flat_iff_coboundary

/--
info: Obelisk.IntervalCochains.bit_flat_iff_coboundary (n : Nat) (U : Nat → Nat → Bool) :
  (∀ (i j k : Nat), i < n → j < n → k < n → (U i j ^^ U j k ^^ U k i) = false) ↔
    ∃ (v : Nat → Bool), ∀ (i j : Nat), i < n → j < n → U i j = (v i ^^ v j)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.bit_flat_iff_coboundary

/--
info: 'Obelisk.IntervalCochains.bit_potential_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.bit_potential_unique

/--
info: Obelisk.IntervalCochains.bit_potential_unique (n : Nat) (v w : Nat → Bool)
  (h : ∀ (i j : Nat), i < n → j < n → (v i ^^ v j) = (w i ^^ w j)) :
  (∀ (i : Nat), i < n → v i = w i) ∨ ∀ (i : Nat), i < n → v i = !w i
-/
#guard_msgs in
#check Obelisk.IntervalCochains.bit_potential_unique

/--
info: 'Obelisk.IntervalCochains.bit_triangle_obstruction' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.bit_triangle_obstruction

/--
info: Obelisk.IntervalCochains.bit_triangle_obstruction (U : Nat → Nat → Bool) (i j k : Nat)
  (h : (U i j ^^ U j k ^^ U k i) = true) :
  ¬∃ (v : Nat → Bool), U i j = (v i ^^ v j) ∧ U j k = (v j ^^ v k) ∧ U k i = (v k ^^ v i)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.bit_triangle_obstruction

/--
info: def Obelisk.IntervalCochains.out : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (n k : Nat) => Obelisk.sumTo n (v k)
-/
#guard_msgs in
#print Obelisk.IntervalCochains.out

/--
info: def Obelisk.IntervalCochains.into : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (n k : Nat) => Obelisk.sumTo n fun (i : Nat) => v i k
-/
#guard_msgs in
#print Obelisk.IntervalCochains.into

/--
info: def Obelisk.IntervalCochains.shadow : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (n k : Nat) =>
  Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo n fun (j : Nat) => if i ≤ k ∧ k ≤ j then v i j else 0
-/
#guard_msgs in
#print Obelisk.IntervalCochains.shadow

/--
info: def Obelisk.IntervalCochains.twoPoints : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (n k : Nat) =>
  Obelisk.IntervalCochains.out v n k + Obelisk.IntervalCochains.into v n k
-/
#guard_msgs in
#print Obelisk.IntervalCochains.twoPoints

/--
info: def Obelisk.IntervalCochains.inflow : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (n c : Nat) => if c = 0 then 0 else Obelisk.IntervalCochains.into v n (c - 1)
-/
#guard_msgs in
#print Obelisk.IntervalCochains.inflow

/--
info: 'Obelisk.IntervalCochains.sumTo_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.sumTo_add'

/--
info: Obelisk.IntervalCochains.sumTo_add' (n : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i + g i) = Obelisk.sumTo n f + Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.IntervalCochains.sumTo_add'

/--
info: 'Obelisk.IntervalCochains.sumTo_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.sumTo_congr

/--
info: Obelisk.IntervalCochains.sumTo_congr (n : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < n → f i = g i) :
  Obelisk.sumTo n f = Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.IntervalCochains.sumTo_congr

/--
info: 'Obelisk.IntervalCochains.sumTo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.sumTo_le

/--
info: Obelisk.IntervalCochains.sumTo_le (n k : Nat) (hk : k < n) (g : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => if i ≤ k then g i else 0) = Obelisk.sumTo (k + 1) g
-/
#guard_msgs in
#check Obelisk.IntervalCochains.sumTo_le

/--
info: 'Obelisk.IntervalCochains.sumTo_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.sumTo_ge

/--
info: Obelisk.IntervalCochains.sumTo_ge (n k : Nat) (hk : k ≤ n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (j : Nat) => if k ≤ j then f j else 0) = Obelisk.sumTo n f - Obelisk.sumTo k f
-/
#guard_msgs in
#check Obelisk.IntervalCochains.sumTo_ge

/--
info: 'Obelisk.IntervalCochains.shadow_running' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.shadow_running

/--
info: Obelisk.IntervalCochains.shadow_running (v : Obelisk.EndpointKernel.Grid) (n k : Nat) (hk : k < n)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  Obelisk.IntervalCochains.shadow v n k =
    Obelisk.sumTo (k + 1) (Obelisk.IntervalCochains.out v n) - Obelisk.sumTo k (Obelisk.IntervalCochains.into v n)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.shadow_running

/--
info: 'Obelisk.IntervalCochains.sumTo_inflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.sumTo_inflow

/--
info: Obelisk.IntervalCochains.sumTo_inflow (v : Obelisk.EndpointKernel.Grid) (n k : Nat) :
  Obelisk.sumTo (k + 1) (Obelisk.IntervalCochains.inflow v n) = Obelisk.sumTo k (Obelisk.IntervalCochains.into v n)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.sumTo_inflow

/--
info: 'Obelisk.IntervalCochains.shadow_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.shadow_kernel_iff

/--
info: Obelisk.IntervalCochains.shadow_kernel_iff (v : Obelisk.EndpointKernel.Grid) (n : Nat)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  (∀ (k : Nat), k < n → Obelisk.IntervalCochains.shadow v n k = 0) ↔
    ∀ (c : Nat), c < n → Obelisk.IntervalCochains.out v n c = Obelisk.IntervalCochains.inflow v n c
-/
#guard_msgs in
#check Obelisk.IntervalCochains.shadow_kernel_iff

/--
info: 'Obelisk.IntervalCochains.total_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.total_balance

/--
info: Obelisk.IntervalCochains.total_balance (v : Obelisk.EndpointKernel.Grid) (n : Nat) :
  Obelisk.sumTo n (Obelisk.IntervalCochains.out v n) = Obelisk.sumTo n (Obelisk.IntervalCochains.into v n)
-/
#guard_msgs in
#check Obelisk.IntervalCochains.total_balance

/--
info: 'Obelisk.IntervalCochains.both_landings_iff_zero_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.both_landings_iff_zero_margins

/--
info: Obelisk.IntervalCochains.both_landings_iff_zero_margins (v : Obelisk.EndpointKernel.Grid) (n : Nat)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  ((∀ (k : Nat), k < n → Obelisk.IntervalCochains.shadow v n k = 0) ∧
      ∀ (k : Nat), k < n → Obelisk.IntervalCochains.twoPoints v n k = 0) ↔
    Obelisk.EndpointKernel.zeroMargins n v
-/
#guard_msgs in
#check Obelisk.IntervalCochains.both_landings_iff_zero_margins

/--
info: 'Obelisk.IntervalCochains.both_landings_iff_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.IntervalCochains.both_landings_iff_squares

/--
info: Obelisk.IntervalCochains.both_landings_iff_squares (v : Obelisk.EndpointKernel.Grid) (n : Nat)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  ((∀ (k : Nat), k < n → Obelisk.IntervalCochains.shadow v n k = 0) ∧
      ∀ (k : Nat), k < n → Obelisk.IntervalCochains.twoPoints v n k = 0) ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat), i < n → j < n → v i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check Obelisk.IntervalCochains.both_landings_iff_squares
