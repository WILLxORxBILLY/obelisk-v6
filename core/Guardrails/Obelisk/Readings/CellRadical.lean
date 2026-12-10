import Obelisk.Readings.CellRadical

/-! # Guard entries for `Obelisk.Readings.CellRadical`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: the hook is the only null direction of σ₂ on the cells — `Obelisk/Readings/CellRadical.lean` -/

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_congr

/--
info: Obelisk.Readings.CellPermanent.sumTo_congr (m : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < m → f i = g i) :
  Obelisk.sumTo m f = Obelisk.sumTo m g
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_congr

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_mul

/--
info: Obelisk.Readings.CellPermanent.sumTo_mul (m : Nat) (s : Rat) (f : Nat → Rat) :
  (Obelisk.sumTo m fun (i : Nat) => s * f i) = s * Obelisk.sumTo m f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_mul

/--
info: 'Obelisk.Readings.CellPermanent.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum_le

/--
info: Obelisk.Readings.CellPermanent.sum_le (n b : Nat) (hb : b < n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (a : Nat) => if a ≤ b then f a else 0) = Obelisk.sumTo (b + 1) f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum_le

/--
info: 'Obelisk.Readings.CellPermanent.sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum_ge

/--
info: Obelisk.Readings.CellPermanent.sum_ge (n a : Nat) (ha : a ≤ n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (b : Nat) => if a ≤ b then f b else 0) = Obelisk.sumTo n f - Obelisk.sumTo a f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum_ge

/--
info: def Obelisk.Readings.CellPermanent.unit : Nat → Nat → Obelisk.EndpointKernel.Grid :=
fun (a b x y : Nat) => if x = a ∧ y = b then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.unit

/--
info: 'Obelisk.Readings.CellPermanent.pair_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.pair_sub

/--
info: Obelisk.Readings.CellPermanent.pair_sub (n : Nat) (v w₁ w₂ : Obelisk.EndpointKernel.Grid) :
  (Obelisk.Readings.CellPermanent.pair n v fun (x y : Nat) => w₁ x y - w₂ x y) =
    Obelisk.Readings.CellPermanent.pair n v w₁ - Obelisk.Readings.CellPermanent.pair n v w₂
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.pair_sub

/--
info: 'Obelisk.Readings.CellPermanent.total_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_sub

/--
info: Obelisk.Readings.CellPermanent.total_sub (n : Nat) (w₁ w₂ : Obelisk.EndpointKernel.Grid) :
  (Obelisk.Readings.CellPermanent.total n fun (x y : Nat) => w₁ x y - w₂ x y) =
    Obelisk.Readings.CellPermanent.total n w₁ - Obelisk.Readings.CellPermanent.total n w₂
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_sub

/--
info: 'Obelisk.Readings.CellPermanent.pair_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.pair_unit

/--
info: Obelisk.Readings.CellPermanent.pair_unit (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a b : Nat) (hab : a ≤ b)
  (hb : b < n) :
  Obelisk.Readings.CellPermanent.pair n v (Obelisk.Readings.CellPermanent.unit a b) =
    Obelisk.Readings.CellPermanent.G n v a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.pair_unit

/--
info: 'Obelisk.Readings.CellPermanent.total_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_unit

/--
info: Obelisk.Readings.CellPermanent.total_unit (n a b : Nat) (hab : a ≤ b) (hb : b < n) :
  Obelisk.Readings.CellPermanent.total n (Obelisk.Readings.CellPermanent.unit a b) = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_unit

/--
info: def Obelisk.Readings.CellPermanent.Null : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  ∀ (w : Obelisk.EndpointKernel.Grid),
    Obelisk.Readings.CellPermanent.total n w = 0 → Obelisk.Readings.CellPermanent.pair n v w = 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.Null

/--
info: 'Obelisk.Readings.CellPermanent.G_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_const

/--
info: Obelisk.Readings.CellPermanent.G_const (n : Nat) (v : Obelisk.EndpointKernel.Grid)
  (hv : Obelisk.Readings.CellPermanent.Null n v) (a b : Nat) (hab : a ≤ b) (hb : b < n) :
  Obelisk.Readings.CellPermanent.G n v a b = Obelisk.Readings.CellPermanent.G n v 0 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_const

/--
info: 'Obelisk.Readings.CellPermanent.colOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.colOf_eq

/--
info: Obelisk.Readings.CellPermanent.colOf_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (b : Nat) (hb : b < n) :
  Obelisk.Readings.CellPermanent.colOf n v b = Obelisk.sumTo (b + 1) fun (a : Nat) => v a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.colOf_eq

/--
info: 'Obelisk.Readings.CellPermanent.rowOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.rowOf_eq

/--
info: Obelisk.Readings.CellPermanent.rowOf_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a : Nat) (ha : a ≤ n) :
  Obelisk.Readings.CellPermanent.rowOf n v a = Obelisk.sumTo n (v a) - Obelisk.sumTo a (v a)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.rowOf_eq

/--
info: 'Obelisk.Readings.CellPermanent.total_eq_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_eq_cols

/--
info: Obelisk.Readings.CellPermanent.total_eq_cols (n : Nat) (v : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.total n v = Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.colOf n v b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_eq_cols

/--
info: 'Obelisk.Readings.CellPermanent.seq_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.seq_solve

/--
info: Obelisk.Readings.CellPermanent.seq_solve (k : Nat) (hk : 1 ≤ k) (F Gs : Nat → Rat) (κ : Rat)
  (E1 : ∀ (b : Nat), b < k + 2 → (↑b : Rat) * Gs b + Obelisk.sumTo (b + 1) F = 0)
  (E2 :
    ∀ (a : Nat),
      a < k + 2 → ((↑k : Rat) + 1 - (↑a : Rat)) * F a + Obelisk.sumTo (k + 2) Gs - Obelisk.sumTo a Gs + κ = 0)
  (E3 : Obelisk.sumTo (k + 2) Gs = 0) :
  F 0 = 0 ∧
    Gs 0 = -(↑k : Rat) * Gs 1 ∧
      (∀ (j : Nat), 1 ≤ j → j ≤ k → Gs j = Gs 1 ∧ F j = -Gs 1) ∧ Gs (k + 1) = 0 ∧ F (k + 1) = (↑k : Rat) * Gs 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.seq_solve

/--
info: 'Obelisk.Readings.CellPermanent.radical_eq_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.radical_eq_hook

/--
info: Obelisk.Readings.CellPermanent.radical_eq_hook (k : Nat) (hk : 1 ≤ k) (v : Obelisk.EndpointKernel.Grid)
  (hv : Obelisk.Readings.CellPermanent.Null (k + 2) v) (ht : Obelisk.Readings.CellPermanent.total (k + 2) v = 0) :
  ∃ (s : Rat), ∀ (a b : Nat), a ≤ b → b < k + 2 → v a b = s * Obelisk.Readings.CellPermanent.hook k a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.radical_eq_hook

/--
info: 'Obelisk.Readings.CellPermanent.hook_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_radical

/--
info: Obelisk.Readings.CellPermanent.hook_radical (k : Nat) (hk : 1 ≤ k) (s : Rat) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (fun (a b : Nat) => s * Obelisk.Readings.CellPermanent.hook k a b) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_radical

/--
info: def Obelisk.Readings.CellPermanent.topRow : Nat → Obelisk.EndpointKernel.Grid :=
fun (k a b : Nat) => if a = 0 then if b = 0 then -(↑k : Rat) else 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.topRow

/--
info: 'Obelisk.Readings.CellPermanent.topRow_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_row

/--
info: Obelisk.Readings.CellPermanent.topRow_row (k a : Nat) :
  Obelisk.Readings.CellPermanent.rowOf (k + 2) (Obelisk.Readings.CellPermanent.topRow k) a = if a = 0 then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_row

/--
info: 'Obelisk.Readings.CellPermanent.topRow_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_col

/--
info: Obelisk.Readings.CellPermanent.topRow_col (k b : Nat) :
  Obelisk.Readings.CellPermanent.colOf (k + 2) (Obelisk.Readings.CellPermanent.topRow k) b =
    if b = 0 then -(↑k : Rat) else 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_col

/--
info: 'Obelisk.Readings.CellPermanent.topRow_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_total

/--
info: Obelisk.Readings.CellPermanent.topRow_total (k : Nat) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.topRow k) = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_total

/--
info: 'Obelisk.Readings.CellPermanent.topRow_G_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_G_zero

/--
info: Obelisk.Readings.CellPermanent.topRow_G_zero (k a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
  Obelisk.Readings.CellPermanent.G (k + 2) (Obelisk.Readings.CellPermanent.topRow k) a' b' = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_G_zero

/--
info: 'Obelisk.Readings.CellPermanent.topRow_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_null

/--
info: Obelisk.Readings.CellPermanent.topRow_null (k : Nat) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (Obelisk.Readings.CellPermanent.topRow k) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_null

/--
info: 'Obelisk.Readings.CellPermanent.G_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_sub_smul

/--
info: Obelisk.Readings.CellPermanent.G_sub_smul (n : Nat) (v u : Obelisk.EndpointKernel.Grid) (c : Rat) (a' b' : Nat) :
  Obelisk.Readings.CellPermanent.G n (fun (a b : Nat) => v a b - c * u a b) a' b' =
    Obelisk.Readings.CellPermanent.G n v a' b' - c * Obelisk.Readings.CellPermanent.G n u a' b'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_sub_smul

/--
info: 'Obelisk.Readings.CellPermanent.total_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_sub_smul

/--
info: Obelisk.Readings.CellPermanent.total_sub_smul (n : Nat) (v u : Obelisk.EndpointKernel.Grid) (c : Rat) :
  (Obelisk.Readings.CellPermanent.total n fun (a b : Nat) => v a b - c * u a b) =
    Obelisk.Readings.CellPermanent.total n v - c * Obelisk.Readings.CellPermanent.total n u
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_sub_smul

/--
info: 'Obelisk.Readings.CellPermanent.null_eq_topRow_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.null_eq_topRow_hook

/--
info: Obelisk.Readings.CellPermanent.null_eq_topRow_hook (k : Nat) (hk : 1 ≤ k) (v : Obelisk.EndpointKernel.Grid)
  (hv : ∀ (w : Obelisk.EndpointKernel.Grid), Obelisk.Readings.CellPermanent.pair (k + 2) v w = 0) :
  ∃ (s : Rat),
    ∀ (a b : Nat),
      a ≤ b →
        b < k + 2 →
          v a b =
            Obelisk.Readings.CellPermanent.total (k + 2) v * Obelisk.Readings.CellPermanent.topRow k a b +
              s * Obelisk.Readings.CellPermanent.hook k a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.null_eq_topRow_hook

/--
info: 'Obelisk.Readings.CellPermanent.topRow_hook_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_hook_independent

/--
info: Obelisk.Readings.CellPermanent.topRow_hook_independent (k : Nat) (hk : 1 ≤ k) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.topRow k) = 1 ∧
    Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.hook k) = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_hook_independent
