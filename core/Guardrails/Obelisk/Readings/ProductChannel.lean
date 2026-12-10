import Obelisk.Readings.ProductChannel

/-! # Guard entries for `Obelisk.Readings.ProductChannel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ProductChannel — `Obelisk/Readings/ProductChannel.lean` -/

/--
info: def Obelisk.Readings.ProductChannel.Side.flip : Obelisk.Readings.ProductChannel.Side →
  Obelisk.Readings.ProductChannel.Side :=
fun (x : Obelisk.Readings.ProductChannel.Side) =>
  match x with
  | Obelisk.Readings.ProductChannel.Side.E => Obelisk.Readings.ProductChannel.Side.I
  | Obelisk.Readings.ProductChannel.Side.I => Obelisk.Readings.ProductChannel.Side.E
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Side.flip

/--
info: 'Obelisk.Readings.ProductChannel.Side.flip_flip' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Side.flip_flip

/--
info: Obelisk.Readings.ProductChannel.Side.flip_flip (s : Obelisk.Readings.ProductChannel.Side) : s.flip.flip = s
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Side.flip_flip

/--
info: def Obelisk.Readings.ProductChannel.validSite : Nat → Obelisk.Readings.ProductChannel.Side → Nat → Nat → Prop :=
fun (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E => j ≤ i ∧ i < n
  | Obelisk.Readings.ProductChannel.Side.I => i ≤ j ∧ j < n
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.validSite

/--
info: @[reducible] def Obelisk.Readings.ProductChannel.Vec : Type :=
Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Vec

/--
info: def Obelisk.Readings.ProductChannel.zeroVec : Obelisk.Readings.ProductChannel.Vec :=
fun (x : Obelisk.Readings.ProductChannel.Side) (x_1 x_2 : Nat) => 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.zeroVec

/--
info: def Obelisk.Readings.ProductChannel.addVec : Obelisk.Readings.ProductChannel.Vec →
  Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (u v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  u s i j + v s i j
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.addVec

/--
info: def Obelisk.Readings.ProductChannel.subVec : Obelisk.Readings.ProductChannel.Vec →
  Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (u v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  u s i j - v s i j
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.subVec

/--
info: def Obelisk.Readings.ProductChannel.scaleVec : Rat →
  Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (c : Rat) (v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  c * v s i j
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.scaleVec

/--
info: def Obelisk.Readings.ProductChannel.unitVec : Obelisk.Readings.ProductChannel.Side →
  Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (s₀ : Obelisk.Readings.ProductChannel.Side) (i₀ j₀ : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  if s = s₀ ∧ i = i₀ ∧ j = j₀ then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.unitVec

/--
info: def Obelisk.Readings.ProductChannel.partnerVec : Obelisk.Readings.ProductChannel.Vec →
  Obelisk.Readings.ProductChannel.Vec :=
fun (v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) => v s.flip j i
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.partnerVec

/--
info: def Obelisk.Readings.ProductChannel.evenPart : Obelisk.Readings.ProductChannel.Vec →
  Obelisk.Readings.ProductChannel.Vec :=
fun (v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  1 / 2 * (v s i j + v s.flip j i)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.evenPart

/--
info: def Obelisk.Readings.ProductChannel.oddPart : Obelisk.Readings.ProductChannel.Vec →
  Obelisk.Readings.ProductChannel.Vec :=
fun (v : Obelisk.Readings.ProductChannel.Vec) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  1 / 2 * (v s i j - v s.flip j i)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.oddPart

/--
info: 'Obelisk.Readings.ProductChannel.partnerVec_involutive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.partnerVec_involutive

/--
info: Obelisk.Readings.ProductChannel.partnerVec_involutive (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.partnerVec (Obelisk.Readings.ProductChannel.partnerVec v) = v
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.partnerVec_involutive

/--
info: 'Obelisk.Readings.ProductChannel.even_add_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.even_add_odd

/--
info: Obelisk.Readings.ProductChannel.even_add_odd (v : Obelisk.Readings.ProductChannel.Vec)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.evenPart v s i j + Obelisk.Readings.ProductChannel.oddPart v s i j = v s i j
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.even_add_odd

/--
info: 'Obelisk.Readings.ProductChannel.partnerVec_oddPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.partnerVec_oddPart

/--
info: Obelisk.Readings.ProductChannel.partnerVec_oddPart (v : Obelisk.Readings.ProductChannel.Vec)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.partnerVec (Obelisk.Readings.ProductChannel.oddPart v) s i j =
    -Obelisk.Readings.ProductChannel.oddPart v s i j
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.partnerVec_oddPart

/--
info: 'Obelisk.Readings.ProductChannel.rat_div_eq_of_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.rat_div_eq_of_mul_eq

/--
info: Obelisk.Readings.ProductChannel.rat_div_eq_of_mul_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
  a / b = c / d
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.rat_div_eq_of_mul_eq

/--
info: 'Obelisk.Readings.ProductChannel.rat_neg_div_mul_neg_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.rat_neg_div_mul_neg_div

/--
info: Obelisk.Readings.ProductChannel.rat_neg_div_mul_neg_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
  -(a / b) * -(c / d) = a * c / (b * d)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.rat_neg_div_mul_neg_div

/--
info: 'Obelisk.Readings.ProductChannel.rat_neg_div_mul_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.rat_neg_div_mul_div

/--
info: Obelisk.Readings.ProductChannel.rat_neg_div_mul_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
  -(a / b) * (c / d) = -(a * c) / (b * d)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.rat_neg_div_mul_div

/--
info: 'Obelisk.Readings.ProductChannel.rat_neg_one_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.rat_neg_one_div

/--
info: Obelisk.Readings.ProductChannel.rat_neg_one_div (b : Rat) (hb : b ≠ 0) : -(1 / b) = -1 / b
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.rat_neg_one_div

/--
info: 'Obelisk.Readings.ProductChannel.rat_add_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.rat_add_div_eq

/--
info: Obelisk.Readings.ProductChannel.rat_add_div_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
  a / b + c / d = (a * d + c * b) / (b * d)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.rat_add_div_eq

/--
info: 'Obelisk.Readings.ProductChannel.evenPart_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.evenPart_idem

/--
info: Obelisk.Readings.ProductChannel.evenPart_idem (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.evenPart (Obelisk.Readings.ProductChannel.evenPart v) =
    Obelisk.Readings.ProductChannel.evenPart v
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.evenPart_idem

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_add_eq

/--
info: Obelisk.Readings.ProductChannel.sumTo_add_eq (m : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo m fun (k : Nat) => f k + g k) = Obelisk.sumTo m f + Obelisk.sumTo m g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_add_eq

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_sub_eq

/--
info: Obelisk.Readings.ProductChannel.sumTo_sub_eq (m : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo m fun (k : Nat) => f k - g k) = Obelisk.sumTo m f - Obelisk.sumTo m g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_sub_eq

/--
info: def Obelisk.Readings.ProductChannel.sumRange : Nat → Nat → (Nat → Rat) → Rat :=
fun (a m : Nat) (f : Nat → Rat) => Obelisk.sumTo m fun (k : Nat) => f (a + k)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.sumRange

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_congr

/--
info: Obelisk.Readings.ProductChannel.sumRange_congr (a m : Nat) (f g : Nat → Rat)
  (h : ∀ (k : Nat), a ≤ k → k < a + m → f k = g k) :
  Obelisk.Readings.ProductChannel.sumRange a m f = Obelisk.Readings.ProductChannel.sumRange a m g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_congr

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_add

/--
info: Obelisk.Readings.ProductChannel.sumRange_add (a m : Nat) (f g : Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumRange a m fun (k : Nat) => f k + g k) =
    Obelisk.Readings.ProductChannel.sumRange a m f + Obelisk.Readings.ProductChannel.sumRange a m g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_add

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_sub

/--
info: Obelisk.Readings.ProductChannel.sumRange_sub (a m : Nat) (f g : Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumRange a m fun (k : Nat) => f k - g k) =
    Obelisk.Readings.ProductChannel.sumRange a m f - Obelisk.Readings.ProductChannel.sumRange a m g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_sub

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_mul

/--
info: Obelisk.Readings.ProductChannel.sumRange_mul (a m : Nat) (c : Rat) (f : Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumRange a m fun (k : Nat) => c * f k) =
    c * Obelisk.Readings.ProductChannel.sumRange a m f
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_mul

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_zero

/--
info: Obelisk.Readings.ProductChannel.sumRange_zero (a m : Nat) (f : Nat → Rat)
  (h : ∀ (k : Nat), a ≤ k → k < a + m → f k = 0) : Obelisk.Readings.ProductChannel.sumRange a m f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_zero

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_split

/--
info: Obelisk.Readings.ProductChannel.sumTo_split (a b : Nat) (f : Nat → Rat) :
  Obelisk.sumTo (a + b) f = Obelisk.sumTo a f + Obelisk.Readings.ProductChannel.sumRange a b f
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_split

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_comm

/--
info: Obelisk.Readings.ProductChannel.sumTo_comm (n m : Nat) (f : Nat → Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo m fun (j : Nat) => f i j) =
    Obelisk.sumTo m fun (j : Nat) => Obelisk.sumTo n fun (i : Nat) => f i j
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_comm

/--
info: def Obelisk.Readings.ProductChannel.sumSites : Nat → (Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) → Rat :=
fun (n : Nat) (f : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) =>
  Obelisk.sumTo n fun (i : Nat) =>
    Obelisk.sumTo n fun (j : Nat) =>
      (if j ≤ i then f Obelisk.Readings.ProductChannel.Side.E i j else 0) +
        if i ≤ j then f Obelisk.Readings.ProductChannel.Side.I i j else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.sumSites

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_add

/--
info: Obelisk.Readings.ProductChannel.sumSites_add (n : Nat) (f g : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      f s i j + g s i j) =
    Obelisk.Readings.ProductChannel.sumSites n f + Obelisk.Readings.ProductChannel.sumSites n g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_add

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_sub

/--
info: Obelisk.Readings.ProductChannel.sumSites_sub (n : Nat) (f g : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      f s i j - g s i j) =
    Obelisk.Readings.ProductChannel.sumSites n f - Obelisk.Readings.ProductChannel.sumSites n g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_sub

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_mul

/--
info: Obelisk.Readings.ProductChannel.sumSites_mul (n : Nat) (c : Rat)
  (f : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      c * f s i j) =
    c * Obelisk.Readings.ProductChannel.sumSites n f
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_mul

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_zero

/--
info: Obelisk.Readings.ProductChannel.sumSites_zero (n : Nat) (f : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat)
  (h :
    ∀ (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat),
      Obelisk.Readings.ProductChannel.validSite n s i j → f s i j = 0) :
  Obelisk.Readings.ProductChannel.sumSites n f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_zero

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_congr

/--
info: Obelisk.Readings.ProductChannel.sumSites_congr (n : Nat) (f g : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat)
  (h :
    ∀ (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat),
      Obelisk.Readings.ProductChannel.validSite n s i j → f s i j = g s i j) :
  Obelisk.Readings.ProductChannel.sumSites n f = Obelisk.Readings.ProductChannel.sumSites n g
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_congr

/--
info: 'Obelisk.Readings.ProductChannel.sumSites_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumSites_unit

/--
info: Obelisk.Readings.ProductChannel.sumSites_unit (n : Nat) (s₀ : Obelisk.Readings.ProductChannel.Side) (i₀ j₀ : Nat)
  (hs₀ : Obelisk.Readings.ProductChannel.validSite n s₀ i₀ j₀)
  (g : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat) :
  (Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      Obelisk.Readings.ProductChannel.unitVec s₀ i₀ j₀ s i j * g s i j) =
    g s₀ i₀ j₀
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumSites_unit

/--
info: def Obelisk.Readings.ProductChannel.margI : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (i : Nat) =>
  if i < n then
    Obelisk.sumTo n fun (j : Nat) =>
      (if j ≤ i then v Obelisk.Readings.ProductChannel.Side.E i j else 0) +
        if i ≤ j then v Obelisk.Readings.ProductChannel.Side.I i j else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.margI

/--
info: def Obelisk.Readings.ProductChannel.margJ : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (j : Nat) =>
  if j < n then
    Obelisk.sumTo n fun (i : Nat) =>
      (if j ≤ i then v Obelisk.Readings.ProductChannel.Side.E i j else 0) +
        if i ≤ j then v Obelisk.Readings.ProductChannel.Side.I i j else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.margJ

/--
info: def Obelisk.Readings.ProductChannel.finePooled : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) =>
  1 / 2 * (Obelisk.Readings.ProductChannel.margI n v k + Obelisk.Readings.ProductChannel.margJ n v k)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.finePooled

/--
info: def Obelisk.Readings.ProductChannel.coarsePooled : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (m : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (b : Nat) =>
  if b < 4 then
    Obelisk.Readings.ProductChannel.sumRange (b * m) m (Obelisk.Readings.ProductChannel.finePooled (4 * m) v)
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.coarsePooled

/--
info: 'Obelisk.Readings.ProductChannel.margI_partner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_partner

/--
info: Obelisk.Readings.ProductChannel.margI_partner (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.partnerVec v) k =
    Obelisk.Readings.ProductChannel.margJ n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_partner

/--
info: 'Obelisk.Readings.ProductChannel.margJ_partner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_partner

/--
info: Obelisk.Readings.ProductChannel.margJ_partner (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.partnerVec v) k =
    Obelisk.Readings.ProductChannel.margI n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_partner

/--
info: 'Obelisk.Readings.ProductChannel.margI_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_add

/--
info: Obelisk.Readings.ProductChannel.margI_add (n : Nat) (u v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.addVec u v) k =
    Obelisk.Readings.ProductChannel.margI n u k + Obelisk.Readings.ProductChannel.margI n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_add

/--
info: 'Obelisk.Readings.ProductChannel.margJ_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_add

/--
info: Obelisk.Readings.ProductChannel.margJ_add (n : Nat) (u v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.addVec u v) k =
    Obelisk.Readings.ProductChannel.margJ n u k + Obelisk.Readings.ProductChannel.margJ n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_add

/--
info: 'Obelisk.Readings.ProductChannel.margI_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_scale

/--
info: Obelisk.Readings.ProductChannel.margI_scale (n : Nat) (c : Rat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.scaleVec c v) k =
    c * Obelisk.Readings.ProductChannel.margI n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_scale

/--
info: 'Obelisk.Readings.ProductChannel.margJ_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_scale

/--
info: Obelisk.Readings.ProductChannel.margJ_scale (n : Nat) (c : Rat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.scaleVec c v) k =
    c * Obelisk.Readings.ProductChannel.margJ n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_scale

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_add

/--
info: Obelisk.Readings.ProductChannel.finePooled_add (n : Nat) (u v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.addVec u v) k =
    Obelisk.Readings.ProductChannel.finePooled n u k + Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_add

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_sub

/--
info: Obelisk.Readings.ProductChannel.finePooled_sub (n : Nat) (u v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.subVec u v) k =
    Obelisk.Readings.ProductChannel.finePooled n u k - Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_sub

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_scale

/--
info: Obelisk.Readings.ProductChannel.finePooled_scale (n : Nat) (c : Rat) (v : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.scaleVec c v) k =
    c * Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_scale

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_eq_sumSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_eq_sumSites

/--
info: Obelisk.Readings.ProductChannel.finePooled_eq_sumSites (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat)
  (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n v k =
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      ((if i = k then 1 / 2 else 0) + if j = k then 1 / 2 else 0) * v s i j
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_eq_sumSites

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_unit

/--
info: Obelisk.Readings.ProductChannel.finePooled_unit (n : Nat) (s₀ : Obelisk.Readings.ProductChannel.Side) (i₀ j₀ : Nat)
  (hs₀ : Obelisk.Readings.ProductChannel.validSite n s₀ i₀ j₀) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.unitVec s₀ i₀ j₀) k =
    (if i₀ = k then 1 / 2 else 0) + if j₀ = k then 1 / 2 else 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_unit

/--
info: 'Obelisk.Readings.ProductChannel.sensor_partner_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sensor_partner_invariant

/--
info: Obelisk.Readings.ProductChannel.sensor_partner_invariant (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.partnerVec v) k =
    Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sensor_partner_invariant

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_oddPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_oddPart_zero

/--
info: Obelisk.Readings.ProductChannel.finePooled_oddPart_zero (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.oddPart v) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_oddPart_zero

/--
info: 'Obelisk.Readings.ProductChannel.margI_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_evenPart

/--
info: Obelisk.Readings.ProductChannel.margI_evenPart (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.evenPart v) k =
    Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_evenPart

/--
info: 'Obelisk.Readings.ProductChannel.margJ_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_evenPart

/--
info: Obelisk.Readings.ProductChannel.margJ_evenPart (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.evenPart v) k =
    Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_evenPart

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_evenPart

/--
info: Obelisk.Readings.ProductChannel.finePooled_evenPart (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.evenPart v) k =
    Obelisk.Readings.ProductChannel.finePooled n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_evenPart

/--
info: 'Obelisk.Readings.ProductChannel.margI_evenPart_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_evenPart_fn

/--
info: Obelisk.Readings.ProductChannel.margI_evenPart_fn (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.evenPart v) =
    Obelisk.Readings.ProductChannel.finePooled n v
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_evenPart_fn

/--
info: 'Obelisk.Readings.ProductChannel.margJ_evenPart_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_evenPart_fn

/--
info: Obelisk.Readings.ProductChannel.margJ_evenPart_fn (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.evenPart v) =
    Obelisk.Readings.ProductChannel.finePooled n v
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_evenPart_fn

/--
info: def Obelisk.Readings.ProductChannel.iterOp : (Obelisk.Readings.ProductChannel.Vec →
    Obelisk.Readings.ProductChannel.Vec) →
  Nat → Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (T : Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec) (x : Nat)
    (x_1 : Obelisk.Readings.ProductChannel.Vec) =>
  Nat.brecOn (motive := fun (x : Nat) => Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec) x
    (Obelisk.Readings.ProductChannel.iterOp._f T) x_1
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.iterOp

/--
info: 'Obelisk.Readings.ProductChannel.comm_kills_odd_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.comm_kills_odd_iter

/--
info: Obelisk.Readings.ProductChannel.comm_kills_odd_iter (n : Nat)
  (T : Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec)
  (hcomm :
    ∀ (w : Obelisk.Readings.ProductChannel.Vec),
      Obelisk.Readings.ProductChannel.partnerVec (T w) = T (Obelisk.Readings.ProductChannel.partnerVec w))
  (hodd_map :
    ∀ (w : Obelisk.Readings.ProductChannel.Vec),
      Obelisk.Readings.ProductChannel.partnerVec w = Obelisk.Readings.ProductChannel.scaleVec (-1) w →
        T (Obelisk.Readings.ProductChannel.scaleVec (-1) w) = Obelisk.Readings.ProductChannel.scaleVec (-1) (T w))
  (v : Obelisk.Readings.ProductChannel.Vec) (r k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp T r (Obelisk.Readings.ProductChannel.oddPart v)) k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.comm_kills_odd_iter

/--
info: def Obelisk.Readings.ProductChannel.radUp : Bool → Nat → Rat :=
fun (ring : Bool) (i : Nat) => if ring = true then (↑(2 * (i + 1)) : Rat) / (↑(2 * i + 1) : Rat) else 1
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.radUp

/--
info: def Obelisk.Readings.ProductChannel.radDn : Bool → Nat → Rat :=
fun (ring : Bool) (i : Nat) => if ring = true then (↑(2 * i) : Rat) / (↑(2 * i + 1) : Rat) else 1
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.radDn

/--
info: def Obelisk.Readings.ProductChannel.dipole : Obelisk.Readings.ProductChannel.Side →
  Nat → Nat → Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat → Obelisk.Readings.ProductChannel.Vec :=
fun (s₁ : Obelisk.Readings.ProductChannel.Side) (i₁ j₁ : Nat) (s₂ : Obelisk.Readings.ProductChannel.Side) (i₂ j₂ : Nat)
    (rate : Rat) =>
  Obelisk.Readings.ProductChannel.addVec
    (Obelisk.Readings.ProductChannel.scaleVec rate (Obelisk.Readings.ProductChannel.unitVec s₂ i₂ j₂))
    (Obelisk.Readings.ProductChannel.scaleVec (-rate) (Obelisk.Readings.ProductChannel.unitVec s₁ i₁ j₁))
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.dipole

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_dipole

/--
info: Obelisk.Readings.ProductChannel.finePooled_dipole (n : Nat) (s₁ : Obelisk.Readings.ProductChannel.Side) (i₁ j₁ : Nat)
  (s₂ : Obelisk.Readings.ProductChannel.Side) (i₂ j₂ : Nat) (h₁ : Obelisk.Readings.ProductChannel.validSite n s₁ i₁ j₁)
  (h₂ : Obelisk.Readings.ProductChannel.validSite n s₂ i₂ j₂) (rate : Rat) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.dipole s₁ i₁ j₁ s₂ i₂ j₂ rate) k =
    rate *
      (((if i₂ = k then 1 / 2 else 0) + if j₂ = k then 1 / 2 else 0) -
        ((if i₁ = k then 1 / 2 else 0) + if j₁ = k then 1 / 2 else 0))
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_dipole

/--
info: def Obelisk.Readings.ProductChannel.colL0 : Bool →
  Nat → Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  have dm := if i = j then 2 else 1;
  match s with
  | Obelisk.Readings.ProductChannel.Side.E =>
    Obelisk.Readings.ProductChannel.addVec
      (Obelisk.Readings.ProductChannel.addVec
        (if i + 1 < n then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.E i j
            Obelisk.Readings.ProductChannel.Side.E (i + 1) j (dm * Obelisk.Readings.ProductChannel.radUp ring i)
        else Obelisk.Readings.ProductChannel.zeroVec)
        (if j < i then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.E i j
            Obelisk.Readings.ProductChannel.Side.E (i - 1) j (dm * Obelisk.Readings.ProductChannel.radDn ring i)
        else Obelisk.Readings.ProductChannel.zeroVec))
      (Obelisk.Readings.ProductChannel.addVec
        (if j + 1 ≤ i then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.E i j
            Obelisk.Readings.ProductChannel.Side.E i (j + 1) dm
        else Obelisk.Readings.ProductChannel.zeroVec)
        (if 0 < j then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.E i j
            Obelisk.Readings.ProductChannel.Side.E i (j - 1) dm
        else Obelisk.Readings.ProductChannel.zeroVec))
  | Obelisk.Readings.ProductChannel.Side.I =>
    Obelisk.Readings.ProductChannel.addVec
      (Obelisk.Readings.ProductChannel.addVec
        (if i + 1 ≤ j then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.I i j
            Obelisk.Readings.ProductChannel.Side.I (i + 1) j (dm * Obelisk.Readings.ProductChannel.radUp ring i)
        else Obelisk.Readings.ProductChannel.zeroVec)
        (if 0 < i then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.I i j
            Obelisk.Readings.ProductChannel.Side.I (i - 1) j (dm * Obelisk.Readings.ProductChannel.radDn ring i)
        else Obelisk.Readings.ProductChannel.zeroVec))
      (Obelisk.Readings.ProductChannel.addVec
        (if j + 1 < n then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.I i j
            Obelisk.Readings.ProductChannel.Side.I i (j + 1) dm
        else Obelisk.Readings.ProductChannel.zeroVec)
        (if i < j then
          Obelisk.Readings.ProductChannel.dipole Obelisk.Readings.ProductChannel.Side.I i j
            Obelisk.Readings.ProductChannel.Side.I i (j - 1) dm
        else Obelisk.Readings.ProductChannel.zeroVec))
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.colL0

/--
info: def Obelisk.Readings.ProductChannel.exchRate : Bool → Nat → Nat → Rat :=
fun (ring : Bool) (i j : Nat) => if (!ring || i == j) = true then 1 else (↑(i + j + 1) : Rat) / (↑(2 * i + 1) : Rat)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.exchRate

/--
info: def Obelisk.Readings.ProductChannel.colL1 : Bool →
  Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  Obelisk.Readings.ProductChannel.dipole s i j s.flip j i (Obelisk.Readings.ProductChannel.exchRate ring i j)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.colL1

/--
info: def Obelisk.Readings.ProductChannel.applyCols : Nat →
  (Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec) →
    Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (n : Nat) (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
    (v : Obelisk.Readings.ProductChannel.Vec) (s' : Obelisk.Readings.ProductChannel.Side) (i' j' : Nat) =>
  Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
    v s i j * col s i j s' i' j'
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.applyCols

/--
info: def Obelisk.Readings.ProductChannel.L0 : Bool →
  Nat → Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (n : Nat) =>
  Obelisk.Readings.ProductChannel.applyCols n (Obelisk.Readings.ProductChannel.colL0 ring n)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.L0

/--
info: def Obelisk.Readings.ProductChannel.L1 : Bool →
  Nat → Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (n : Nat) => Obelisk.Readings.ProductChannel.applyCols n (Obelisk.Readings.ProductChannel.colL1 ring)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.L1

/--
info: def Obelisk.Readings.ProductChannel.Lg : Bool →
  Nat → Rat → Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (n : Nat) (g : Rat) (v : Obelisk.Readings.ProductChannel.Vec) =>
  Obelisk.Readings.ProductChannel.addVec (Obelisk.Readings.ProductChannel.L0 ring n v)
    (Obelisk.Readings.ProductChannel.scaleVec g (Obelisk.Readings.ProductChannel.L1 ring n v))
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Lg

/--
info: 'Obelisk.Readings.ProductChannel.applyCols_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.applyCols_add

/--
info: Obelisk.Readings.ProductChannel.applyCols_add (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
  (u v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.applyCols n col (Obelisk.Readings.ProductChannel.addVec u v) =
    Obelisk.Readings.ProductChannel.addVec (Obelisk.Readings.ProductChannel.applyCols n col u)
      (Obelisk.Readings.ProductChannel.applyCols n col v)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.applyCols_add

/--
info: 'Obelisk.Readings.ProductChannel.applyCols_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.applyCols_scale

/--
info: Obelisk.Readings.ProductChannel.applyCols_scale (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec) (c : Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.applyCols n col (Obelisk.Readings.ProductChannel.scaleVec c v) =
    Obelisk.Readings.ProductChannel.scaleVec c (Obelisk.Readings.ProductChannel.applyCols n col v)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.applyCols_scale

/--
info: 'Obelisk.Readings.ProductChannel.margI_applyCols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_applyCols

/--
info: Obelisk.Readings.ProductChannel.margI_applyCols (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
  (v : Obelisk.Readings.ProductChannel.Vec) (r : Nat) (hr : r < n) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.applyCols n col v) r =
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      v s i j * Obelisk.Readings.ProductChannel.margI n (col s i j) r
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_applyCols

/--
info: 'Obelisk.Readings.ProductChannel.margJ_applyCols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_applyCols

/--
info: Obelisk.Readings.ProductChannel.margJ_applyCols (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
  (v : Obelisk.Readings.ProductChannel.Vec) (c : Nat) (hc : c < n) :
  Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.applyCols n col v) c =
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      v s i j * Obelisk.Readings.ProductChannel.margJ n (col s i j) c
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_applyCols

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_applyCols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_applyCols

/--
info: Obelisk.Readings.ProductChannel.finePooled_applyCols (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
  (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.applyCols n col v) k =
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      v s i j * Obelisk.Readings.ProductChannel.finePooled n (col s i j) k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_applyCols

/--
info: 'Obelisk.Readings.ProductChannel.validSite_flip' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.validSite_flip

/--
info: Obelisk.Readings.ProductChannel.validSite_flip (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat)
  (h : Obelisk.Readings.ProductChannel.validSite n s i j) : Obelisk.Readings.ProductChannel.validSite n s.flip j i
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.validSite_flip

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_L1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_L1_zero

/--
info: Obelisk.Readings.ProductChannel.finePooled_L1_zero (ring : Bool) (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) : Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L1 ring n v) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_L1_zero

/--
info: 'Obelisk.Readings.ProductChannel.second_order_affine_in_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.second_order_affine_in_g

/--
info: Obelisk.Readings.ProductChannel.second_order_affine_in_g (ring : Bool) (n : Nat) (g : Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.Lg ring n g (Obelisk.Readings.ProductChannel.Lg ring n g v)) k =
    Obelisk.Readings.ProductChannel.finePooled n
        (Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.ProductChannel.L0 ring n v)) k +
      g *
        Obelisk.Readings.ProductChannel.finePooled n
          (Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.ProductChannel.L1 ring n v)) k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.second_order_affine_in_g

/--
info: def Obelisk.Readings.ProductChannel.flux1D : Bool → (Nat → Rat) → Nat → Rat :=
fun (ring : Bool) (u : Nat → Rat) (l : Nat) =>
  Obelisk.Readings.ProductChannel.radUp ring l * u l - Obelisk.Readings.ProductChannel.radDn ring (l + 1) * u (l + 1)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.flux1D

/--
info: def Obelisk.Readings.ProductChannel.K1D : Bool → Nat → (Nat → Rat) → Nat → Rat :=
fun (ring : Bool) (n : Nat) (u : Nat → Rat) (k : Nat) =>
  if k < n then
    (if 0 < k then Obelisk.Readings.ProductChannel.flux1D ring u (k - 1) else 0) -
      if k + 1 < n then Obelisk.Readings.ProductChannel.flux1D ring u k else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.K1D

/--
info: def Obelisk.Readings.ProductChannel.colK1D : Bool → Nat → Nat → Nat → Rat :=
fun (ring : Bool) (n c k : Nat) =>
  (if c + 1 < n then
      Obelisk.Readings.ProductChannel.radUp ring c * ((if c + 1 = k then 1 else 0) - if c = k then 1 else 0)
    else 0) +
    if 0 < c then Obelisk.Readings.ProductChannel.radDn ring c * ((if c - 1 = k then 1 else 0) - if c = k then 1 else 0)
    else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.colK1D

/--
info: 'Obelisk.Readings.ProductChannel.K1D_eq_sum_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.K1D_eq_sum_col

/--
info: Obelisk.Readings.ProductChannel.K1D_eq_sum_col (ring : Bool) (n : Nat) (u : Nat → Rat) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.K1D ring n u k =
    Obelisk.sumTo n fun (c : Nat) => u c * Obelisk.Readings.ProductChannel.colK1D ring n c k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.K1D_eq_sum_col

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_K1D_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_K1D_telescope

/--
info: Obelisk.Readings.ProductChannel.sumRange_K1D_telescope (ring : Bool) (n a m : Nat) (hm : 0 < m) (ham : a + m ≤ n)
  (u : Nat → Rat) :
  Obelisk.Readings.ProductChannel.sumRange a m (Obelisk.Readings.ProductChannel.K1D ring n u) =
    (if 0 < a then Obelisk.Readings.ProductChannel.flux1D ring u (a - 1) else 0) -
      if a + m < n then Obelisk.Readings.ProductChannel.flux1D ring u (a + m - 1) else 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_K1D_telescope

/--
info: def Obelisk.Readings.ProductChannel.Af : Bool → Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (ring : Bool) (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) =>
  1 / 2 *
    (Obelisk.Readings.ProductChannel.K1D ring n (Obelisk.Readings.ProductChannel.margI n v) k +
      Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ProductChannel.margJ n v) k)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Af

/--
info: def Obelisk.Readings.ProductChannel.colDf : Bool → Nat → Obelisk.Readings.ProductChannel.Side → Nat → Nat → Nat → Rat :=
fun (ring : Bool) (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j k : Nat) =>
  if (ring && i == j) = true then
    have sgn :=
      match s with
      | Obelisk.Readings.ProductChannel.Side.E => 1
      | Obelisk.Readings.ProductChannel.Side.I => -1;
    have amp := sgn / (↑(2 * (2 * i + 1)) : Rat);
    (if i + 1 < n then amp * ((if i + 1 = k then 1 else 0) - if i = k then 1 else 0) else 0) +
      if 0 < i then amp * ((if i - 1 = k then 1 else 0) - if i = k then 1 else 0) else 0
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.colDf

/--
info: def Obelisk.Readings.ProductChannel.Df : Bool → Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (ring : Bool) (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) =>
  if k < n then
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      v s i j * Obelisk.Readings.ProductChannel.colDf ring n s i j k
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Df

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_colL0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_colL0

/--
info: Obelisk.Readings.ProductChannel.finePooled_colL0 (ring : Bool) (n : Nat) (s : Obelisk.Readings.ProductChannel.Side)
  (i j : Nat) (hs : Obelisk.Readings.ProductChannel.validSite n s i j) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.colL0 ring n s i j) k =
    1 / 2 * (Obelisk.Readings.ProductChannel.colK1D ring n i k + Obelisk.Readings.ProductChannel.colK1D false n j k) +
      Obelisk.Readings.ProductChannel.colDf ring n s i j k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_colL0

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_L0_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_L0_decomp

/--
info: Obelisk.Readings.ProductChannel.finePooled_L0_decomp (ring : Bool) (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 ring n v) k =
    Obelisk.Readings.ProductChannel.Af ring n v k + Obelisk.Readings.ProductChannel.Df ring n v k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_L0_decomp

/--
info: 'Obelisk.Readings.ProductChannel.Df_flat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Df_flat_zero

/--
info: Obelisk.Readings.ProductChannel.Df_flat_zero (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.Df false n v k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Df_flat_zero

/--
info: 'Obelisk.Readings.ProductChannel.P3_flat_autonomous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P3_flat_autonomous

/--
info: Obelisk.Readings.ProductChannel.P3_flat_autonomous (n : Nat) (g : Rat) (v : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.Lg false n g v) k =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ProductChannel.finePooled n v) k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P3_flat_autonomous

/--
info: 'Obelisk.Readings.ProductChannel.K1D_zero_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.K1D_zero_of_zero

/--
info: Obelisk.Readings.ProductChannel.K1D_zero_of_zero (ring : Bool) (n : Nat) (u : Nat → Rat)
  (hu : ∀ (c : Nat), c < n → u c = 0) (k : Nat) : Obelisk.Readings.ProductChannel.K1D ring n u k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.K1D_zero_of_zero

/--
info: 'Obelisk.Readings.ProductChannel.P3_flat_all_orders_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P3_flat_all_orders_zero

/--
info: Obelisk.Readings.ProductChannel.P3_flat_all_orders_zero (n : Nat) (g : Rat) (v : Obelisk.Readings.ProductChannel.Vec)
  (hv : ∀ (c : Nat), c < n → Obelisk.Readings.ProductChannel.finePooled n v c = 0) (r k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.Lg false n g) r v) k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P3_flat_all_orders_zero

/--
info: 'Obelisk.Readings.ProductChannel.Df_evenPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Df_evenPart_zero

/--
info: Obelisk.Readings.ProductChannel.Df_evenPart_zero (ring : Bool) (n : Nat) (w : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) : Obelisk.Readings.ProductChannel.Df ring n (Obelisk.Readings.ProductChannel.evenPart w) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Df_evenPart_zero

/--
info: def Obelisk.Readings.ProductChannel.Lee : Nat →
  Rat → Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec :=
fun (n : Nat) (g : Rat) (w : Obelisk.Readings.ProductChannel.Vec) =>
  Obelisk.Readings.ProductChannel.evenPart
    (Obelisk.Readings.ProductChannel.Lg true n g (Obelisk.Readings.ProductChannel.evenPart w))
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Lee

/--
info: 'Obelisk.Readings.ProductChannel.P2_cone_even_autonomous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P2_cone_even_autonomous

/--
info: Obelisk.Readings.ProductChannel.P2_cone_even_autonomous (n : Nat) (g : Rat) (w : Obelisk.Readings.ProductChannel.Vec)
  (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.Lee n g w) k =
    1 / 2 *
      (Obelisk.Readings.ProductChannel.K1D true n
          (Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.evenPart w)) k +
        Obelisk.Readings.ProductChannel.K1D false n
          (Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.evenPart w)) k)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P2_cone_even_autonomous

/--
info: 'Obelisk.Readings.ProductChannel.sumRange_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumRange_odd

/--
info: Obelisk.Readings.ProductChannel.sumRange_odd (a m : Nat) :
  (Obelisk.Readings.ProductChannel.sumRange a m fun (k : Nat) => (↑(2 * k + 1) : Rat)) = (↑(m * (2 * a + m)) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumRange_odd

/--
info: def Obelisk.Readings.ProductChannel.rho : Bool → Nat → Nat → Rat :=
fun (ring : Bool) (m i : Nat) =>
  if 2 * m ≤ i ∧ i < 3 * m then if ring = true then (↑(2 * i + 1) : Rat) / (↑(5 * m * m) : Rat) else 1 / (↑m : Rat)
  else
    if 3 * m ≤ i ∧ i < 4 * m then
      if ring = true then -((↑(2 * i + 1) : Rat) / (↑(7 * m * m) : Rat)) else -(1 / (↑m : Rat))
    else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.rho

/--
info: def Obelisk.Readings.ProductChannel.tau : Nat → Nat → Rat :=
fun (m j : Nat) => if j < m then 1 / (↑(2 * m) : Rat) else if j < 2 * m then -(1 / (↑(2 * m) : Rat)) else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.tau

/--
info: def Obelisk.Readings.ProductChannel.delta : Bool → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (m : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E =>
    Obelisk.Readings.ProductChannel.rho ring m i * Obelisk.Readings.ProductChannel.tau m j
  | Obelisk.Readings.ProductChannel.Side.I => 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.delta

/--
info: def Obelisk.Readings.ProductChannel.seedWeight : Bool → Nat → Nat → Rat :=
fun (ring : Bool) (n i : Nat) => if ring = true then (↑(2 * i + 1) : Rat) / (↑(2 * n) : Rat) else 1
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.seedWeight

/--
info: def Obelisk.Readings.ProductChannel.blockPrep : Bool → Nat → Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (m a b : Nat) =>
  have n := 4 * m;
  have tot :=
    Obelisk.Readings.ProductChannel.sumSites n fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
      if s = Obelisk.Readings.ProductChannel.Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
        Obelisk.Readings.ProductChannel.seedWeight ring n i
      else 0;
  fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  if s = Obelisk.Readings.ProductChannel.Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
    1 / 2 * Obelisk.Readings.ProductChannel.seedWeight ring n i / tot
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.blockPrep

/--
info: def Obelisk.Readings.ProductChannel.prepI : Bool → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (m : Nat) =>
  Obelisk.Readings.ProductChannel.addVec (Obelisk.Readings.ProductChannel.blockPrep ring m 0 2)
    (Obelisk.Readings.ProductChannel.blockPrep ring m 1 3)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.prepI

/--
info: def Obelisk.Readings.ProductChannel.prepII : Bool → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (ring : Bool) (m : Nat) =>
  Obelisk.Readings.ProductChannel.addVec (Obelisk.Readings.ProductChannel.blockPrep ring m 0 3)
    (Obelisk.Readings.ProductChannel.blockPrep ring m 1 2)
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.prepII

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_indicator_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_indicator_range

/--
info: Obelisk.Readings.ProductChannel.sumTo_indicator_range (n a m : Nat) (h : a + m ≤ n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (k : Nat) => if a ≤ k ∧ k < a + m then f k else 0) =
    Obelisk.Readings.ProductChannel.sumRange a m f
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_indicator_range

/--
info: 'Obelisk.Readings.ProductChannel.blockPrep_eq_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.blockPrep_eq_closed

/--
info: Obelisk.Readings.ProductChannel.blockPrep_eq_closed (ring : Bool) (m a b : Nat) (hm : 0 < m) (hab : a + 1 ≤ b)
  (hb4 : b + 1 ≤ 4) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.blockPrep ring m a b s i j =
    if s = Obelisk.Readings.ProductChannel.Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
      (if ring = true then (↑(2 * i + 1) : Rat) / (↑((2 * b + 1) * m * m) : Rat) else 1 / (↑m : Rat)) *
        (1 / (↑(2 * m) : Rat))
    else 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.blockPrep_eq_closed

/--
info: 'Obelisk.Readings.ProductChannel.delta_eq_prepI_sub_prepII' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.delta_eq_prepI_sub_prepII

/--
info: Obelisk.Readings.ProductChannel.delta_eq_prepI_sub_prepII (ring : Bool) (m : Nat) (hm : 0 < m) :
  Obelisk.Readings.ProductChannel.delta ring m =
    Obelisk.Readings.ProductChannel.subVec (Obelisk.Readings.ProductChannel.prepI ring m)
      (Obelisk.Readings.ProductChannel.prepII ring m)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.delta_eq_prepI_sub_prepII

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_rho_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_rho_zero

/--
info: Obelisk.Readings.ProductChannel.sumTo_rho_zero (ring : Bool) (m : Nat) (hm : 0 < m) :
  Obelisk.sumTo (4 * m) (Obelisk.Readings.ProductChannel.rho ring m) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_rho_zero

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_tau_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_tau_zero

/--
info: Obelisk.Readings.ProductChannel.sumTo_tau_zero (m : Nat) :
  Obelisk.sumTo (4 * m) (Obelisk.Readings.ProductChannel.tau m) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_tau_zero

/--
info: 'Obelisk.Readings.ProductChannel.sumTo_j_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.sumTo_j_tau

/--
info: Obelisk.Readings.ProductChannel.sumTo_j_tau (m : Nat) (hm : 0 < m) :
  (Obelisk.sumTo (4 * m) fun (j : Nat) => (↑j : Rat) * Obelisk.Readings.ProductChannel.tau m j) = -((↑m : Rat) / 2)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.sumTo_j_tau

/--
info: 'Obelisk.Readings.ProductChannel.delta_not_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.delta_not_odd

/--
info: Obelisk.Readings.ProductChannel.delta_not_odd (ring : Bool) (m : Nat) (hm : 0 < m) :
  Obelisk.Readings.ProductChannel.evenPart (Obelisk.Readings.ProductChannel.delta ring m)
        Obelisk.Readings.ProductChannel.Side.E (2 * m) 0 ≠
      0 ∧
    Obelisk.Readings.ProductChannel.oddPart (Obelisk.Readings.ProductChannel.delta ring m)
        Obelisk.Readings.ProductChannel.Side.E (2 * m) 0 ≠
      0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.delta_not_odd

/--
info: 'Obelisk.Readings.ProductChannel.delta_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.delta_diag_zero

/--
info: Obelisk.Readings.ProductChannel.delta_diag_zero (ring : Bool) (m : Nat) (s : Obelisk.Readings.ProductChannel.Side)
  (i : Nat) : Obelisk.Readings.ProductChannel.delta ring m s i i = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.delta_diag_zero

/--
info: 'Obelisk.Readings.ProductChannel.margI_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_delta_zero

/--
info: Obelisk.Readings.ProductChannel.margI_delta_zero (ring : Bool) (m i : Nat) :
  Obelisk.Readings.ProductChannel.margI (4 * m) (Obelisk.Readings.ProductChannel.delta ring m) i = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.margJ_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_delta_zero

/--
info: Obelisk.Readings.ProductChannel.margJ_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (j : Nat) :
  Obelisk.Readings.ProductChannel.margJ (4 * m) (Obelisk.Readings.ProductChannel.delta ring m) j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_delta_zero

/--
info: Obelisk.Readings.ProductChannel.finePooled_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled (4 * m) (Obelisk.Readings.ProductChannel.delta ring m) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.Df_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Df_delta_zero

/--
info: Obelisk.Readings.ProductChannel.Df_delta_zero (ring : Bool) (m k : Nat) :
  Obelisk.Readings.ProductChannel.Df ring (4 * m) (Obelisk.Readings.ProductChannel.delta ring m) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Df_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_Lg_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_Lg_delta_zero

/--
info: Obelisk.Readings.ProductChannel.finePooled_Lg_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (g : Rat) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled (4 * m)
      (Obelisk.Readings.ProductChannel.Lg ring (4 * m) g (Obelisk.Readings.ProductChannel.delta ring m)) k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_Lg_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.P2_even_carrier_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P2_even_carrier_vanishes

/--
info: Obelisk.Readings.ProductChannel.P2_even_carrier_vanishes (m : Nat) (hm : 0 < m) (g : Rat) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled (4 * m)
        (Obelisk.Readings.ProductChannel.Lee (4 * m) g
          (Obelisk.Readings.ProductChannel.Lee (4 * m) g
            (Obelisk.Readings.ProductChannel.evenPart (Obelisk.Readings.ProductChannel.delta true m))))
        k =
      0 ∧
    Obelisk.Readings.ProductChannel.finePooled (4 * m)
        (Obelisk.Readings.ProductChannel.Lee (4 * m) g
          (Obelisk.Readings.ProductChannel.evenPart
            (Obelisk.Readings.ProductChannel.Lg true (4 * m) g
              (Obelisk.Readings.ProductChannel.oddPart (Obelisk.Readings.ProductChannel.delta true m)))))
        k =
      0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P2_even_carrier_vanishes

/--
info: 'Obelisk.Readings.ProductChannel.margI_colL0_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margI_colL0_offDiag

/--
info: Obelisk.Readings.ProductChannel.margI_colL0_offDiag (ring : Bool) (n i j : Nat) (hji : j < i) (hi : i < n) (r : Nat)
  (hr : r < n) :
  Obelisk.Readings.ProductChannel.margI n
      (Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.E i j) r =
    Obelisk.Readings.ProductChannel.colK1D ring n i r
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margI_colL0_offDiag

/--
info: 'Obelisk.Readings.ProductChannel.margJ_colL0_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.margJ_colL0_offDiag

/--
info: Obelisk.Readings.ProductChannel.margJ_colL0_offDiag (ring : Bool) (n i j : Nat) (hji : j < i) (hi : i < n) (c : Nat)
  (hc : c < n) :
  Obelisk.Readings.ProductChannel.margJ n
      (Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.E i j) c =
    Obelisk.Readings.ProductChannel.colK1D false n j c
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.margJ_colL0_offDiag

/--
info: 'Obelisk.Readings.ProductChannel.Af_L0_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Af_L0_delta_zero

/--
info: Obelisk.Readings.ProductChannel.Af_L0_delta_zero (m : Nat) (hm : 0 < m) (k : Nat) :
  Obelisk.Readings.ProductChannel.Af true (4 * m)
      (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)) k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Af_L0_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.L0_delta_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.L0_delta_diag

/--
info: Obelisk.Readings.ProductChannel.L0_delta_diag (m : Nat) (hm : 0 < m) (s : Obelisk.Readings.ProductChannel.Side)
  (k : Nat) (hk : k < 4 * m) :
  Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m) s k k =
    match s with
    | Obelisk.Readings.ProductChannel.Side.I => 0
    | Obelisk.Readings.ProductChannel.Side.E =>
      if k = 2 * m - 1 then -(2 / (↑(5 * m * m) : Rat))
      else if k = 2 * m then -((↑(4 * m + 1) : Rat) / (↑(10 * m * m * m) : Rat)) else 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.L0_delta_diag

/--
info: 'Obelisk.Readings.ProductChannel.finePooled_L0_sq_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.finePooled_L0_sq_delta

/--
info: Obelisk.Readings.ProductChannel.finePooled_L0_sq_delta (m : Nat) (hm : 0 < m) (k : Nat) (hk : k < 4 * m) :
  Obelisk.Readings.ProductChannel.finePooled (4 * m)
      (Obelisk.Readings.ProductChannel.L0 true (4 * m)
        (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
      k =
    -(2 / (↑(5 * m * m) : Rat)) *
        Obelisk.Readings.ProductChannel.colDf true (4 * m) Obelisk.Readings.ProductChannel.Side.E (2 * m - 1)
          (2 * m - 1) k +
      -((↑(4 * m + 1) : Rat) / (↑(10 * m * m * m) : Rat)) *
        Obelisk.Readings.ProductChannel.colDf true (4 * m) Obelisk.Readings.ProductChannel.Side.E (2 * m) (2 * m) k
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.finePooled_L0_sq_delta

/--
info: 'Obelisk.Readings.ProductChannel.P1_S0_m1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_S0_m1

/--
info: Obelisk.Readings.ProductChannel.P1_S0_m1 :
  Obelisk.Readings.ProductChannel.coarsePooled 1
        (Obelisk.Readings.ProductChannel.L0 true 4
          (Obelisk.Readings.ProductChannel.L0 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
        0 =
      -1 / 15 ∧
    Obelisk.Readings.ProductChannel.coarsePooled 1
          (Obelisk.Readings.ProductChannel.L0 true 4
            (Obelisk.Readings.ProductChannel.L0 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
          1 =
        1 / 12 ∧
      Obelisk.Readings.ProductChannel.coarsePooled 1
            (Obelisk.Readings.ProductChannel.L0 true 4
              (Obelisk.Readings.ProductChannel.L0 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
            2 =
          1 / 30 ∧
        Obelisk.Readings.ProductChannel.coarsePooled 1
            (Obelisk.Readings.ProductChannel.L0 true 4
              (Obelisk.Readings.ProductChannel.L0 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
            3 =
          -1 / 20
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_S0_m1

/--
info: 'Obelisk.Readings.ProductChannel.P1_S0_ge2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_S0_ge2

/--
info: Obelisk.Readings.ProductChannel.P1_S0_ge2 (m : Nat) (hm : 2 ≤ m) :
  have amp := 1 / (↑(20 * m * m * m * (4 * m - 1)) : Rat);
  Obelisk.Readings.ProductChannel.coarsePooled m
        (Obelisk.Readings.ProductChannel.L0 true (4 * m)
          (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
        0 =
      0 ∧
    Obelisk.Readings.ProductChannel.coarsePooled m
          (Obelisk.Readings.ProductChannel.L0 true (4 * m)
            (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
          1 =
        amp ∧
      Obelisk.Readings.ProductChannel.coarsePooled m
            (Obelisk.Readings.ProductChannel.L0 true (4 * m)
              (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
            2 =
          -amp ∧
        Obelisk.Readings.ProductChannel.coarsePooled m
            (Obelisk.Readings.ProductChannel.L0 true (4 * m)
              (Obelisk.Readings.ProductChannel.L0 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
            3 =
          0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_S0_ge2

/--
info: 'Obelisk.Readings.ProductChannel.L1_delta_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.L1_delta_diag_zero

/--
info: Obelisk.Readings.ProductChannel.L1_delta_diag_zero (m : Nat) (s : Obelisk.Readings.ProductChannel.Side) (k : Nat) :
  Obelisk.Readings.ProductChannel.L1 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m) s k k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.L1_delta_diag_zero

/--
info: 'Obelisk.Readings.ProductChannel.Df_L1_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.Df_L1_delta_zero

/--
info: Obelisk.Readings.ProductChannel.Df_L1_delta_zero (m k : Nat) :
  Obelisk.Readings.ProductChannel.Df true (4 * m)
      (Obelisk.Readings.ProductChannel.L1 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)) k =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.Df_L1_delta_zero

/--
info: 'Obelisk.Readings.ProductChannel.marg_L1_delta_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.marg_L1_delta_upper

/--
info: Obelisk.Readings.ProductChannel.marg_L1_delta_upper (m : Nat) (hm : 0 < m) (k : Nat) (hlo : 2 * m ≤ k)
  (hhi : k < 4 * m) :
  (Obelisk.Readings.ProductChannel.margI (4 * m)
        (Obelisk.Readings.ProductChannel.L1 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)) k =
      if k < 3 * m then 1 / (↑(10 * m) : Rat) else -(1 / (↑(14 * m) : Rat))) ∧
    Obelisk.Readings.ProductChannel.margJ (4 * m)
        (Obelisk.Readings.ProductChannel.L1 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)) k =
      if k < 3 * m then -(1 / (↑(10 * m) : Rat)) else 1 / (↑(14 * m) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.marg_L1_delta_upper

/--
info: 'Obelisk.Readings.ProductChannel.P1_r1_bin3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_r1_bin3

/--
info: Obelisk.Readings.ProductChannel.P1_r1_bin3 (m : Nat) (hm : 0 < m) :
  Obelisk.Readings.ProductChannel.coarsePooled m
      (Obelisk.Readings.ProductChannel.L0 true (4 * m)
        (Obelisk.Readings.ProductChannel.L1 true (4 * m) (Obelisk.Readings.ProductChannel.delta true m)))
      3 =
    (↑(3 * (m + 1)) : Rat) / (↑(35 * m * (36 * m * m - 1)) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_r1_bin3

/--
info: 'Obelisk.Readings.ProductChannel.P1_r1_m1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_r1_m1

/--
info: Obelisk.Readings.ProductChannel.P1_r1_m1 :
  Obelisk.Readings.ProductChannel.coarsePooled 1
        (Obelisk.Readings.ProductChannel.L0 true 4
          (Obelisk.Readings.ProductChannel.L1 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
        0 =
      0 ∧
    Obelisk.Readings.ProductChannel.coarsePooled 1
          (Obelisk.Readings.ProductChannel.L0 true 4
            (Obelisk.Readings.ProductChannel.L1 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
          1 =
        -1 / 350 ∧
      Obelisk.Readings.ProductChannel.coarsePooled 1
            (Obelisk.Readings.ProductChannel.L0 true 4
              (Obelisk.Readings.ProductChannel.L1 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
            2 =
          -1 / 490 ∧
        Obelisk.Readings.ProductChannel.coarsePooled 1
            (Obelisk.Readings.ProductChannel.L0 true 4
              (Obelisk.Readings.ProductChannel.L1 true 4 (Obelisk.Readings.ProductChannel.delta true 1)))
            3 =
          6 / 1225
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_r1_m1

/--
info: 'Obelisk.Readings.ProductChannel.coarsePooled_second_order_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.coarsePooled_second_order_affine

/--
info: Obelisk.Readings.ProductChannel.coarsePooled_second_order_affine (ring : Bool) (m : Nat) (g : Rat)
  (v : Obelisk.Readings.ProductChannel.Vec) (b : Nat) :
  Obelisk.Readings.ProductChannel.coarsePooled m
      (Obelisk.Readings.ProductChannel.Lg ring (4 * m) g (Obelisk.Readings.ProductChannel.Lg ring (4 * m) g v)) b =
    Obelisk.Readings.ProductChannel.coarsePooled m
        (Obelisk.Readings.ProductChannel.L0 ring (4 * m) (Obelisk.Readings.ProductChannel.L0 ring (4 * m) v)) b +
      g *
        Obelisk.Readings.ProductChannel.coarsePooled m
          (Obelisk.Readings.ProductChannel.L0 ring (4 * m) (Obelisk.Readings.ProductChannel.L1 ring (4 * m) v)) b
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.coarsePooled_second_order_affine

/--
info: 'Obelisk.Readings.ProductChannel.P1_order_two_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_order_two_nonzero

/--
info: Obelisk.Readings.ProductChannel.P1_order_two_nonzero (m : Nat) (hm : 0 < m) (g : Rat) :
  ∃ (b : Nat),
    b < 4 ∧
      Obelisk.Readings.ProductChannel.coarsePooled m
          (Obelisk.Readings.ProductChannel.Lg true (4 * m) g
            (Obelisk.Readings.ProductChannel.Lg true (4 * m) g (Obelisk.Readings.ProductChannel.delta true m)))
          b ≠
        0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_order_two_nonzero

/--
info: 'Obelisk.Readings.ProductChannel.P1_prep_diff_order_two_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ProductChannel.P1_prep_diff_order_two_nonzero

/--
info: Obelisk.Readings.ProductChannel.P1_prep_diff_order_two_nonzero (m : Nat) (hm : 0 < m) (g : Rat) :
  ∃ (b : Nat),
    b < 4 ∧
      Obelisk.Readings.ProductChannel.coarsePooled m
          (Obelisk.Readings.ProductChannel.Lg true (4 * m) g
            (Obelisk.Readings.ProductChannel.Lg true (4 * m) g
              (Obelisk.Readings.ProductChannel.subVec (Obelisk.Readings.ProductChannel.prepI true m)
                (Obelisk.Readings.ProductChannel.prepII true m))))
          b ≠
        0
-/
#guard_msgs in
#check Obelisk.Readings.ProductChannel.P1_prep_diff_order_two_nonzero

/-! ## Obelisk.Readings.ProductChannel — `Obelisk/Readings/ProductChannel.lean` -/

/--
info: inductive Obelisk.Readings.ProductChannel.Side : Type
number of parameters: 0
constructors:
Obelisk.Readings.ProductChannel.Side.E : Obelisk.Readings.ProductChannel.Side
Obelisk.Readings.ProductChannel.Side.I : Obelisk.Readings.ProductChannel.Side
-/
#guard_msgs in
#print Obelisk.Readings.ProductChannel.Side
