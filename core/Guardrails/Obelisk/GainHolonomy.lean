import Obelisk.GainHolonomy

/-! # Guard entries for `Obelisk.GainHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.GainHolonomy — `core/Obelisk/GainHolonomy.lean` -/

/--
info: def Obelisk.GainHolonomy.prodN : Nat → (Nat → Rat) → Rat :=
fun (x : Nat) (x_1 : Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Rat) → Rat) x Obelisk.GainHolonomy.prodN._f x_1
-/
#guard_msgs in
#print Obelisk.GainHolonomy.prodN

/--
info: def Obelisk.GainHolonomy.sumI : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x Obelisk.GainHolonomy.sumI._f x_1
-/
#guard_msgs in
#print Obelisk.GainHolonomy.sumI

/--
info: 'Obelisk.GainHolonomy.prodN_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_mul

/--
info: Obelisk.GainHolonomy.prodN_mul (n : Nat) (f g : Nat → Rat) :
  (Obelisk.GainHolonomy.prodN n fun (i : Nat) => f i * g i) =
    Obelisk.GainHolonomy.prodN n f * Obelisk.GainHolonomy.prodN n g
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_mul

/--
info: 'Obelisk.GainHolonomy.prodN_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_congr

/--
info: Obelisk.GainHolonomy.prodN_congr (n : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < n → f i = g i) :
  Obelisk.GainHolonomy.prodN n f = Obelisk.GainHolonomy.prodN n g
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_congr

/--
info: 'Obelisk.GainHolonomy.prodN_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_one

/--
info: Obelisk.GainHolonomy.prodN_one (n : Nat) : (Obelisk.GainHolonomy.prodN n fun (x : Nat) => 1) = 1
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_one

/--
info: 'Obelisk.GainHolonomy.prodN_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_comm

/--
info: Obelisk.GainHolonomy.prodN_comm (m n : Nat) (f : Nat → Nat → Rat) :
  (Obelisk.GainHolonomy.prodN m fun (i : Nat) => Obelisk.GainHolonomy.prodN n fun (j : Nat) => f i j) =
    Obelisk.GainHolonomy.prodN n fun (j : Nat) => Obelisk.GainHolonomy.prodN m fun (i : Nat) => f i j
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_comm

/--
info: 'Obelisk.GainHolonomy.prodN_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_ne_zero

/--
info: Obelisk.GainHolonomy.prodN_ne_zero (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → f i ≠ 0) :
  Obelisk.GainHolonomy.prodN n f ≠ 0
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_ne_zero

/--
info: 'Obelisk.GainHolonomy.prodN_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_single

/--
info: Obelisk.GainHolonomy.prodN_single (n i0 : Nat) (f : Nat → Rat) (hi0 : i0 < n) (h : ∀ (i : Nat), i ≠ i0 → f i = 1) :
  Obelisk.GainHolonomy.prodN n f = f i0
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_single

/--
info: 'Obelisk.GainHolonomy.pow_mul_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.pow_mul_nat

/--
info: Obelisk.GainHolonomy.pow_mul_nat (a b : Rat) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k
-/
#guard_msgs in
#check Obelisk.GainHolonomy.pow_mul_nat

/--
info: 'Obelisk.GainHolonomy.mul_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.mul_zpow

/--
info: Obelisk.GainHolonomy.mul_zpow (a b : Rat) (k : Int) : (a * b) ^ k = a ^ k * b ^ k
-/
#guard_msgs in
#check Obelisk.GainHolonomy.mul_zpow

/--
info: 'Obelisk.GainHolonomy.one_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.one_zpow

/--
info: Obelisk.GainHolonomy.one_zpow (k : Int) : 1 ^ k = 1
-/
#guard_msgs in
#check Obelisk.GainHolonomy.one_zpow

/--
info: 'Obelisk.GainHolonomy.zpow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.zpow_ne_zero

/--
info: Obelisk.GainHolonomy.zpow_ne_zero (a : Rat) (ha : a ≠ 0) (k : Int) : a ^ k ≠ 0
-/
#guard_msgs in
#check Obelisk.GainHolonomy.zpow_ne_zero

/--
info: 'Obelisk.GainHolonomy.prodN_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.prodN_zpow

/--
info: Obelisk.GainHolonomy.prodN_zpow (n : Nat) (a : Rat) (ha : a ≠ 0) (c : Nat → Int) :
  (Obelisk.GainHolonomy.prodN n fun (j : Nat) => a ^ c j) = a ^ Obelisk.GainHolonomy.sumI n c
-/
#guard_msgs in
#check Obelisk.GainHolonomy.prodN_zpow

/--
info: 'Obelisk.GainHolonomy.two_zpow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.two_zpow_eq_one

/--
info: Obelisk.GainHolonomy.two_zpow_eq_one (r : Int) (h : 2 ^ r = 1) : r = 0
-/
#guard_msgs in
#check Obelisk.GainHolonomy.two_zpow_eq_one

/--
info: def Obelisk.GainHolonomy.hol : Nat → Nat → (Nat → Nat → Int) → (Nat → Nat → Rat) → Rat :=
fun (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat) =>
  Obelisk.GainHolonomy.prodN m fun (i : Nat) => Obelisk.GainHolonomy.prodN n fun (j : Nat) => p i j ^ c i j
-/
#guard_msgs in
#print Obelisk.GainHolonomy.hol

/--
info: def Obelisk.GainHolonomy.gain : (Nat → Rat) → (Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (u x : Nat → Rat) (p : Nat → Nat → Rat) (i j : Nat) => u i * p i j * x j
-/
#guard_msgs in
#print Obelisk.GainHolonomy.gain

/--
info: def Obelisk.GainHolonomy.IsCycle : Nat → Nat → (Nat → Nat → Int) → Prop :=
fun (m n : Nat) (c : Nat → Nat → Int) =>
  (∀ (i : Nat), i < m → Obelisk.GainHolonomy.sumI n (c i) = 0) ∧
    ∀ (j : Nat), j < n → (Obelisk.GainHolonomy.sumI m fun (i : Nat) => c i j) = 0
-/
#guard_msgs in
#print Obelisk.GainHolonomy.IsCycle

/--
info: 'Obelisk.GainHolonomy.hol_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.hol_gain

/--
info: Obelisk.GainHolonomy.hol_gain (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat) (u x : Nat → Rat)
  (hu : ∀ (i : Nat), u i ≠ 0) (hx : ∀ (j : Nat), x j ≠ 0) :
  Obelisk.GainHolonomy.hol m n c (Obelisk.GainHolonomy.gain u x p) =
    (Obelisk.GainHolonomy.hol m n c p *
        Obelisk.GainHolonomy.prodN m fun (i : Nat) => u i ^ Obelisk.GainHolonomy.sumI n (c i)) *
      Obelisk.GainHolonomy.prodN n fun (j : Nat) => x j ^ Obelisk.GainHolonomy.sumI m fun (i : Nat) => c i j
-/
#guard_msgs in
#check Obelisk.GainHolonomy.hol_gain

/--
info: 'Obelisk.GainHolonomy.gain_invariant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.gain_invariant_iff

/--
info: Obelisk.GainHolonomy.gain_invariant_iff (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat)
  (hp : ∀ (i j : Nat), p i j ≠ 0) :
  (∀ (u x : Nat → Rat),
      (∀ (i : Nat), u i ≠ 0) →
        (∀ (j : Nat), x j ≠ 0) →
          Obelisk.GainHolonomy.hol m n c (Obelisk.GainHolonomy.gain u x p) = Obelisk.GainHolonomy.hol m n c p) ↔
    Obelisk.GainHolonomy.IsCycle m n c
-/
#guard_msgs in
#check Obelisk.GainHolonomy.gain_invariant_iff

/--
info: def Obelisk.GainHolonomy.cross : Nat → Nat → Int :=
fun (i j : Nat) => if i = j then 1 else -1
-/
#guard_msgs in
#print Obelisk.GainHolonomy.cross

/--
info: def Obelisk.GainHolonomy.tab : Rat → Rat → Rat → Rat → Nat → Nat → Rat :=
fun (a b c d : Rat) (i j : Nat) => if i = 0 then if j = 0 then a else b else if j = 0 then c else d
-/
#guard_msgs in
#print Obelisk.GainHolonomy.tab

/--
info: 'Obelisk.GainHolonomy.cross_is_cycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.cross_is_cycle

/--
info: Obelisk.GainHolonomy.cross_is_cycle : Obelisk.GainHolonomy.IsCycle 2 2 Obelisk.GainHolonomy.cross
-/
#guard_msgs in
#check Obelisk.GainHolonomy.cross_is_cycle

/--
info: 'Obelisk.GainHolonomy.endpoint_is_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.endpoint_is_hol

/--
info: Obelisk.GainHolonomy.endpoint_is_hol (a b c d : Rat) :
  Obelisk.endpointRatio a b c d =
    Obelisk.GainHolonomy.hol 2 2 Obelisk.GainHolonomy.cross (Obelisk.GainHolonomy.tab a b c d)
-/
#guard_msgs in
#check Obelisk.GainHolonomy.endpoint_is_hol

/--
info: 'Obelisk.GainHolonomy.product_weight_cancels_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.GainHolonomy.product_weight_cancels_recovered

/--
info: Obelisk.GainHolonomy.product_weight_cancels_recovered (u v x y a b c d : Rat) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0)
  (hy : y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
  Obelisk.endpointRatio (u * a * x) (u * b * y) (v * c * x) (v * d * y) = Obelisk.endpointRatio a b c d
-/
#guard_msgs in
#check Obelisk.GainHolonomy.product_weight_cancels_recovered
