import Obelisk.Readings.CellPermanent

/-! # Guard entries for `Obelisk.Readings.CellPermanent`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: the second-order term of the permanent, on the cells — `Obelisk/Readings/CellPermanent.lean` -/

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_shift

/--
info: Obelisk.Readings.CellPermanent.sumTo_shift (m : Nat) (f : Nat → Rat) :
  Obelisk.sumTo (m + 1) f = f 0 + Obelisk.sumTo m fun (j : Nat) => f (j + 1)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_shift

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_const

/--
info: Obelisk.Readings.CellPermanent.sumTo_const (m : Nat) (f : Nat → Rat) (b : Rat) (h : ∀ (j : Nat), j < m → f j = b) :
  Obelisk.sumTo m f = (↑m : Rat) * b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_const

/--
info: 'Obelisk.Readings.CellPermanent.three_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.three_part

/--
info: Obelisk.Readings.CellPermanent.three_part (k : Nat) (f : Nat → Rat) (b : Rat)
  (hmid : ∀ (j : Nat), 1 ≤ j → j ≤ k → f j = b) : Obelisk.sumTo (k + 2) f = f 0 + (↑k : Rat) * b + f (k + 1)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.three_part

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_ite_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_ite_const

/--
info: Obelisk.Readings.CellPermanent.sumTo_ite_const (n : Nat) (P : Prop) [Decidable P] (h : Nat → Rat) :
  (Obelisk.sumTo n fun (j : Nat) => if P then h j else 0) = if P then Obelisk.sumTo n h else 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_ite_const

/--
info: 'Obelisk.Readings.CellPermanent.sum4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum4

/--
info: Obelisk.Readings.CellPermanent.sum4 (n : Nat) (f g h e : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i - g i - h i + e i) =
    Obelisk.sumTo n f - Obelisk.sumTo n g - Obelisk.sumTo n h + Obelisk.sumTo n e
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum4

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_eq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_eq_single

/--
info: Obelisk.Readings.CellPermanent.sumTo_eq_single (n i' : Nat) (hi : i' < n) (h : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => if i = i' then h i else 0) = h i'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_eq_single

/--
info: def Obelisk.Readings.CellPermanent.onCells : Obelisk.EndpointKernel.Grid → Obelisk.EndpointKernel.Grid :=
fun (v : Obelisk.EndpointKernel.Grid) (a b : Nat) => if a ≤ b then v a b else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.onCells

/--
info: def Obelisk.Readings.CellPermanent.G : Nat → Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' b' : Nat) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.sumTo n fun (b : Nat) => if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.G

/--
info: def Obelisk.Readings.CellPermanent.pair : Nat → Obelisk.EndpointKernel.Grid → Obelisk.EndpointKernel.Grid → Rat :=
fun (n : Nat) (v w : Obelisk.EndpointKernel.Grid) =>
  Obelisk.sumTo n fun (a' : Nat) =>
    Obelisk.sumTo n fun (b' : Nat) =>
      Obelisk.Readings.CellPermanent.onCells w a' b' * Obelisk.Readings.CellPermanent.G n v a' b'
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.pair

/--
info: def Obelisk.Readings.CellPermanent.total : Nat → Obelisk.EndpointKernel.Grid → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.onCells v a b
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.total

/--
info: def Obelisk.Readings.CellPermanent.rowOf : Nat → Obelisk.EndpointKernel.Grid → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' : Nat) =>
  Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.onCells v a' b
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.rowOf

/--
info: def Obelisk.Readings.CellPermanent.colOf : Nat → Obelisk.EndpointKernel.Grid → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (b' : Nat) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.Readings.CellPermanent.onCells v a b'
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.colOf

/--
info: 'Obelisk.Readings.CellPermanent.G_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_eq

/--
info: Obelisk.Readings.CellPermanent.G_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' b' : Nat) (ha : a' < n)
  (hb : b' < n) :
  Obelisk.Readings.CellPermanent.G n v a' b' =
    Obelisk.Readings.CellPermanent.total n v - Obelisk.Readings.CellPermanent.rowOf n v a' -
        Obelisk.Readings.CellPermanent.colOf n v b' +
      Obelisk.Readings.CellPermanent.onCells v a' b'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_eq

/--
info: def Obelisk.Readings.CellPermanent.hook : Nat → Obelisk.EndpointKernel.Grid :=
fun (k a b : Nat) =>
  if a = 0 ∧ b = 0 then 1
  else
    if a = 0 ∧ b ≤ k then -(↑k : Rat)⁻¹
    else if b = k + 1 ∧ 1 ≤ a ∧ a ≤ k then (↑k : Rat)⁻¹ else if a = k + 1 ∧ b = k + 1 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.hook

/--
info: 'Obelisk.Readings.CellPermanent.k_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.k_inv

/--
info: Obelisk.Readings.CellPermanent.k_inv (k : Nat) (hk : 1 ≤ k) : (↑k : Rat) * (↑k : Rat)⁻¹ = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.k_inv

/--
info: def Obelisk.Readings.CellPermanent.rowVal : Nat → Nat → Rat :=
fun (k a : Nat) => if a = 0 then 0 else if a ≤ k then (↑k : Rat)⁻¹ else if a = k + 1 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.rowVal

/--
info: def Obelisk.Readings.CellPermanent.colVal : Nat → Nat → Rat :=
fun (k b : Nat) => if b = 0 then 1 else if b ≤ k then -(↑k : Rat)⁻¹ else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.colVal

/--
info: 'Obelisk.Readings.CellPermanent.hook_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_row

/--
info: Obelisk.Readings.CellPermanent.hook_row (k : Nat) (hk : 1 ≤ k) (a : Nat) (ha : a < k + 2) :
  Obelisk.Readings.CellPermanent.rowOf (k + 2) (Obelisk.Readings.CellPermanent.hook k) a =
    Obelisk.Readings.CellPermanent.rowVal k a
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_row

/--
info: 'Obelisk.Readings.CellPermanent.hook_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_col

/--
info: Obelisk.Readings.CellPermanent.hook_col (k : Nat) (hk : 1 ≤ k) (b : Nat) (hb : b < k + 2) :
  Obelisk.Readings.CellPermanent.colOf (k + 2) (Obelisk.Readings.CellPermanent.hook k) b =
    Obelisk.Readings.CellPermanent.colVal k b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_col

/--
info: 'Obelisk.Readings.CellPermanent.hook_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_total

/--
info: Obelisk.Readings.CellPermanent.hook_total (k : Nat) (hk : 1 ≤ k) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.hook k) = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_total

/--
info: 'Obelisk.Readings.CellPermanent.hook_G_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_G_zero

/--
info: Obelisk.Readings.CellPermanent.hook_G_zero (k : Nat) (hk : 1 ≤ k) (a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
  Obelisk.Readings.CellPermanent.G (k + 2) (Obelisk.Readings.CellPermanent.hook k) a' b' = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_G_zero

/--
info: 'Obelisk.Readings.CellPermanent.hook_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_null

/--
info: Obelisk.Readings.CellPermanent.hook_null (k : Nat) (hk : 1 ≤ k) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (Obelisk.Readings.CellPermanent.hook k) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_null

/--
info: 'Obelisk.Readings.CellPermanent.hook_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_ne_zero

/--
info: Obelisk.Readings.CellPermanent.hook_ne_zero (k : Nat) : Obelisk.Readings.CellPermanent.hook k 0 0 = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_ne_zero
