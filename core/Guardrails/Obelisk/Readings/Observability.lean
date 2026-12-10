import Obelisk.Readings.Observability

/-! # Guard entries for `Obelisk.Readings.Observability`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Observability — `Obelisk/Readings/Observability.lean` -/

/--
info: def Obelisk.Readings.Observability.bondCoord : (Nat → Rat) → Nat → Rat :=
fun (f : Nat → Rat) (j : Nat) => -Obelisk.sumTo (j + 1) f
-/
#guard_msgs in
#print Obelisk.Readings.Observability.bondCoord

/--
info: 'Obelisk.Readings.Observability.bondCoord_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_congr

/--
info: Obelisk.Readings.Observability.bondCoord_congr (f g : Nat → Rat) (j : Nat) (h : ∀ (k : Nat), k ≤ j → f k = g k) :
  Obelisk.Readings.Observability.bondCoord f j = Obelisk.Readings.Observability.bondCoord g j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_congr

/--
info: 'Obelisk.Readings.Observability.bondCoord_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_add

/--
info: Obelisk.Readings.Observability.bondCoord_add (f g : Nat → Rat) (j : Nat) :
  Obelisk.Readings.Observability.bondCoord (fun (k : Nat) => f k + g k) j =
    Obelisk.Readings.Observability.bondCoord f j + Obelisk.Readings.Observability.bondCoord g j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_add

/--
info: 'Obelisk.Readings.Observability.bondCoord_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_sub

/--
info: Obelisk.Readings.Observability.bondCoord_sub (f g : Nat → Rat) (j : Nat) :
  Obelisk.Readings.Observability.bondCoord (fun (k : Nat) => f k - g k) j =
    Obelisk.Readings.Observability.bondCoord f j - Obelisk.Readings.Observability.bondCoord g j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_sub

/--
info: 'Obelisk.Readings.Observability.bondCoord_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_mul

/--
info: Obelisk.Readings.Observability.bondCoord_mul (c : Rat) (f : Nat → Rat) (j : Nat) :
  Obelisk.Readings.Observability.bondCoord (fun (k : Nat) => c * f k) j =
    c * Obelisk.Readings.Observability.bondCoord f j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_mul

/--
info: 'Obelisk.Readings.Observability.sumTo_eq_sumRange_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_eq_sumRange_zero

/--
info: Obelisk.Readings.Observability.sumTo_eq_sumRange_zero (m : Nat) (f : Nat → Rat) :
  Obelisk.sumTo m f = Obelisk.Readings.ProductChannel.sumRange 0 m f
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_eq_sumRange_zero

/--
info: 'Obelisk.Readings.Observability.sumTo_K1D_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_K1D_zero

/--
info: Obelisk.Readings.Observability.sumTo_K1D_zero (ring : Bool) (n : Nat) (u : Nat → Rat) :
  Obelisk.sumTo n (Obelisk.Readings.ProductChannel.K1D ring n u) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_K1D_zero

/--
info: 'Obelisk.Readings.Observability.bondCoord_K1D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_K1D

/--
info: Obelisk.Readings.Observability.bondCoord_K1D (ring : Bool) (n : Nat) (u : Nat → Rat) (j : Nat) (hj : j + 1 < n) :
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.ProductChannel.K1D ring n u) j =
    Obelisk.Readings.ProductChannel.flux1D ring u j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_K1D

/--
info: 'Obelisk.Readings.Observability.mean_zero_eq_zero_of_bondCoord_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.mean_zero_eq_zero_of_bondCoord_zero

/--
info: Obelisk.Readings.Observability.mean_zero_eq_zero_of_bondCoord_zero (n : Nat) (f : Nat → Rat)
  (hsum : Obelisk.sumTo n f = 0) (hb : ∀ (j : Nat), j + 1 < n → Obelisk.Readings.Observability.bondCoord f j = 0)
  (k : Nat) : k < n → f k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.mean_zero_eq_zero_of_bondCoord_zero

/--
info: 'Obelisk.Readings.Observability.exists_ne_zero_of_bondCoord_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.exists_ne_zero_of_bondCoord_ne_zero

/--
info: Obelisk.Readings.Observability.exists_ne_zero_of_bondCoord_ne_zero (n : Nat) (f : Nat → Rat) (j : Nat) (hj : j + 1 < n)
  (hb : Obelisk.Readings.Observability.bondCoord f j ≠ 0) : ∃ (k : Nat), k < n ∧ f k ≠ 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.exists_ne_zero_of_bondCoord_ne_zero

/--
info: def Obelisk.Readings.Observability.iterK1D : Bool → Nat → Nat → (Nat → Rat) → Nat → Rat :=
fun (ring : Bool) (n x : Nat) (x_1 : Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Rat) → Nat → Rat) x (Obelisk.Readings.Observability.iterK1D._f ring n)
    x_1
-/
#guard_msgs in
#print Obelisk.Readings.Observability.iterK1D

/--
info: 'Obelisk.Readings.Observability.K1D_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.K1D_congr

/--
info: Obelisk.Readings.Observability.K1D_congr (ring : Bool) (n : Nat) (u v : Nat → Rat) (h : ∀ (c : Nat), c < n → u c = v c)
  (k : Nat) : Obelisk.Readings.ProductChannel.K1D ring n u k = Obelisk.Readings.ProductChannel.K1D ring n v k
-/
#guard_msgs in
#check Obelisk.Readings.Observability.K1D_congr

/--
info: 'Obelisk.Readings.Observability.flat_iter_autonomous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.flat_iter_autonomous

/--
info: Obelisk.Readings.Observability.flat_iter_autonomous (n : Nat) (g : Rat) (v : Obelisk.Readings.ProductChannel.Vec)
  (k b : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.Lg false n g) k v) b =
    Obelisk.Readings.Observability.iterK1D false n k (Obelisk.Readings.ProductChannel.finePooled n v) b
-/
#guard_msgs in
#check Obelisk.Readings.Observability.flat_iter_autonomous

/--
info: 'Obelisk.Readings.Observability.flat_blind_iff_ker_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.flat_blind_iff_ker_R

/--
info: Obelisk.Readings.Observability.flat_blind_iff_ker_R (n : Nat) (g : Rat) (v : Obelisk.Readings.ProductChannel.Vec) :
  (∀ (k b : Nat),
      b < n →
        Obelisk.Readings.ProductChannel.finePooled n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.Lg false n g) k v) b =
          0) ↔
    ∀ (b : Nat), b < n → Obelisk.Readings.ProductChannel.finePooled n v b = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.flat_blind_iff_ker_R

/--
info: def Obelisk.Readings.Observability.diagEmbed : (Nat → Rat) → Obelisk.Readings.ProductChannel.Vec :=
fun (u : Nat → Rat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  if s = Obelisk.Readings.ProductChannel.Side.E ∧ i = j then u i else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.diagEmbed

/--
info: 'Obelisk.Readings.Observability.finePooled_diagEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.finePooled_diagEmbed

/--
info: Obelisk.Readings.Observability.finePooled_diagEmbed (n : Nat) (u : Nat → Rat) (k : Nat) (hk : k < n) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.Observability.diagEmbed u) k = u k
-/
#guard_msgs in
#check Obelisk.Readings.Observability.finePooled_diagEmbed

/--
info: @[reducible] def Obelisk.Readings.Observability.CylGrid : Type :=
Nat → Nat → Rat
-/
#guard_msgs in
#print Obelisk.Readings.Observability.CylGrid

/--
info: def Obelisk.Readings.Observability.cylZero : Obelisk.Readings.Observability.CylGrid :=
fun (x x_1 : Nat) => 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylZero

/--
info: def Obelisk.Readings.Observability.cylAdd : Obelisk.Readings.Observability.CylGrid →
  Obelisk.Readings.Observability.CylGrid → Obelisk.Readings.Observability.CylGrid :=
fun (u v : Obelisk.Readings.Observability.CylGrid) (i j : Nat) => u i j + v i j
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylAdd

/--
info: def Obelisk.Readings.Observability.cylScale : Rat →
  Obelisk.Readings.Observability.CylGrid → Obelisk.Readings.Observability.CylGrid :=
fun (c : Rat) (u : Obelisk.Readings.Observability.CylGrid) (i j : Nat) => c * u i j
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylScale

/--
info: def Obelisk.Readings.Observability.cylUnit : Nat → Nat → Obelisk.Readings.Observability.CylGrid :=
fun (i₀ j₀ i j : Nat) => if i = i₀ ∧ j = j₀ then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylUnit

/--
info: def Obelisk.Readings.Observability.cylDipole : Nat → Nat → Nat → Nat → Rat → Obelisk.Readings.Observability.CylGrid :=
fun (i₁ j₁ i₂ j₂ : Nat) (rate : Rat) =>
  Obelisk.Readings.Observability.cylAdd
    (Obelisk.Readings.Observability.cylScale rate (Obelisk.Readings.Observability.cylUnit i₂ j₂))
    (Obelisk.Readings.Observability.cylScale (-rate) (Obelisk.Readings.Observability.cylUnit i₁ j₁))
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylDipole

/--
info: def Obelisk.Readings.Observability.cylMargI : Nat → Obelisk.Readings.Observability.CylGrid → Nat → Rat :=
fun (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (i : Nat) =>
  if i < n then Obelisk.sumTo n fun (j : Nat) => u i j else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylMargI

/--
info: def Obelisk.Readings.Observability.cylMargJ : Nat → Obelisk.Readings.Observability.CylGrid → Nat → Rat :=
fun (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (j : Nat) =>
  if j < n then Obelisk.sumTo n fun (i : Nat) => u i j else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylMargJ

/--
info: def Obelisk.Readings.Observability.cylR : Nat → Obelisk.Readings.Observability.CylGrid → Nat → Rat :=
fun (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (k : Nat) =>
  1 / 2 * (Obelisk.Readings.Observability.cylMargI n u k + Obelisk.Readings.Observability.cylMargJ n u k)
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylR

/--
info: def Obelisk.Readings.Observability.cylColL : Nat → Nat → Nat → Obelisk.Readings.Observability.CylGrid :=
fun (n i j : Nat) =>
  Obelisk.Readings.Observability.cylAdd
    (Obelisk.Readings.Observability.cylAdd
      (if i + 1 < n then
        Obelisk.Readings.Observability.cylDipole i j (i + 1) j (Obelisk.Readings.ProductChannel.radUp true i)
      else Obelisk.Readings.Observability.cylZero)
      (if 0 < i then
        Obelisk.Readings.Observability.cylDipole i j (i - 1) j (Obelisk.Readings.ProductChannel.radDn true i)
      else Obelisk.Readings.Observability.cylZero))
    (Obelisk.Readings.Observability.cylAdd
      (if j + 1 < n then Obelisk.Readings.Observability.cylDipole i j i (j + 1) 1
      else Obelisk.Readings.Observability.cylZero)
      (if 0 < j then Obelisk.Readings.Observability.cylDipole i j i (j - 1) 1
      else Obelisk.Readings.Observability.cylZero))
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylColL

/--
info: def Obelisk.Readings.Observability.cylL : Nat →
  Obelisk.Readings.Observability.CylGrid → Obelisk.Readings.Observability.CylGrid :=
fun (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (i' j' : Nat) =>
  Obelisk.sumTo n fun (i : Nat) =>
    Obelisk.sumTo n fun (j : Nat) => u i j * Obelisk.Readings.Observability.cylColL n i j i' j'
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylL

/--
info: def Obelisk.Readings.Observability.iterCylL : Nat →
  Nat → Obelisk.Readings.Observability.CylGrid → Obelisk.Readings.Observability.CylGrid :=
fun (n x : Nat) (x_1 : Obelisk.Readings.Observability.CylGrid) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Observability.CylGrid → Obelisk.Readings.Observability.CylGrid) x
    (Obelisk.Readings.Observability.iterCylL._f n) x_1
-/
#guard_msgs in
#print Obelisk.Readings.Observability.iterCylL

/--
info: def Obelisk.Readings.Observability.cylD : Nat → Obelisk.Readings.Observability.CylGrid → Nat → Rat :=
fun (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (k : Nat) =>
  1 / 2 *
    (Obelisk.Readings.ProductChannel.K1D true n (Obelisk.Readings.Observability.cylMargI n u) k -
      Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.Observability.cylMargI n u) k)
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylD

/--
info: 'Obelisk.Readings.Observability.cylMargI_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_add

/--
info: Obelisk.Readings.Observability.cylMargI_add (n : Nat) (u v : Obelisk.Readings.Observability.CylGrid) (i : Nat) :
  Obelisk.Readings.Observability.cylMargI n (Obelisk.Readings.Observability.cylAdd u v) i =
    Obelisk.Readings.Observability.cylMargI n u i + Obelisk.Readings.Observability.cylMargI n v i
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_add

/--
info: 'Obelisk.Readings.Observability.cylMargJ_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_add

/--
info: Obelisk.Readings.Observability.cylMargJ_add (n : Nat) (u v : Obelisk.Readings.Observability.CylGrid) (j : Nat) :
  Obelisk.Readings.Observability.cylMargJ n (Obelisk.Readings.Observability.cylAdd u v) j =
    Obelisk.Readings.Observability.cylMargJ n u j + Obelisk.Readings.Observability.cylMargJ n v j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_add

/--
info: 'Obelisk.Readings.Observability.cylMargI_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_zero

/--
info: Obelisk.Readings.Observability.cylMargI_zero (n i : Nat) :
  Obelisk.Readings.Observability.cylMargI n Obelisk.Readings.Observability.cylZero i = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_zero

/--
info: 'Obelisk.Readings.Observability.cylMargJ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_zero

/--
info: Obelisk.Readings.Observability.cylMargJ_zero (n j : Nat) :
  Obelisk.Readings.Observability.cylMargJ n Obelisk.Readings.Observability.cylZero j = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_zero

/--
info: 'Obelisk.Readings.Observability.cylMargI_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_unit

/--
info: Obelisk.Readings.Observability.cylMargI_unit (n i₀ j₀ : Nat) (hi₀ : i₀ < n) (hj₀ : j₀ < n) (r : Nat) (hr : r < n) :
  Obelisk.Readings.Observability.cylMargI n (Obelisk.Readings.Observability.cylUnit i₀ j₀) r = if i₀ = r then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_unit

/--
info: 'Obelisk.Readings.Observability.cylMargJ_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_unit

/--
info: Obelisk.Readings.Observability.cylMargJ_unit (n i₀ j₀ : Nat) (hi₀ : i₀ < n) (hj₀ : j₀ < n) (c : Nat) (hc : c < n) :
  Obelisk.Readings.Observability.cylMargJ n (Obelisk.Readings.Observability.cylUnit i₀ j₀) c = if j₀ = c then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_unit

/--
info: 'Obelisk.Readings.Observability.cylMargI_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_dipole

/--
info: Obelisk.Readings.Observability.cylMargI_dipole (n i₁ j₁ i₂ j₂ : Nat) (hi₁ : i₁ < n) (hj₁ : j₁ < n) (hi₂ : i₂ < n)
  (hj₂ : j₂ < n) (rate : Rat) (r : Nat) (hr : r < n) :
  Obelisk.Readings.Observability.cylMargI n (Obelisk.Readings.Observability.cylDipole i₁ j₁ i₂ j₂ rate) r =
    rate * ((if i₂ = r then 1 else 0) - if i₁ = r then 1 else 0)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_dipole

/--
info: 'Obelisk.Readings.Observability.cylMargJ_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_dipole

/--
info: Obelisk.Readings.Observability.cylMargJ_dipole (n i₁ j₁ i₂ j₂ : Nat) (hi₁ : i₁ < n) (hj₁ : j₁ < n) (hi₂ : i₂ < n)
  (hj₂ : j₂ < n) (rate : Rat) (c : Nat) (hc : c < n) :
  Obelisk.Readings.Observability.cylMargJ n (Obelisk.Readings.Observability.cylDipole i₁ j₁ i₂ j₂ rate) c =
    rate * ((if j₂ = c then 1 else 0) - if j₁ = c then 1 else 0)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_dipole

/--
info: 'Obelisk.Readings.Observability.cylMargI_colL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_colL

/--
info: Obelisk.Readings.Observability.cylMargI_colL (n i j : Nat) (hi : i < n) (hj : j < n) (r : Nat) (hr : r < n) :
  Obelisk.Readings.Observability.cylMargI n (Obelisk.Readings.Observability.cylColL n i j) r =
    Obelisk.Readings.ProductChannel.colK1D true n i r
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_colL

/--
info: 'Obelisk.Readings.Observability.cylMargJ_colL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_colL

/--
info: Obelisk.Readings.Observability.cylMargJ_colL (n i j : Nat) (hi : i < n) (hj : j < n) (c : Nat) (hc : c < n) :
  Obelisk.Readings.Observability.cylMargJ n (Obelisk.Readings.Observability.cylColL n i j) c =
    Obelisk.Readings.ProductChannel.colK1D false n j c
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_colL

/--
info: 'Obelisk.Readings.Observability.cylMargI_cylL_autonomous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargI_cylL_autonomous

/--
info: Obelisk.Readings.Observability.cylMargI_cylL_autonomous (n : Nat) (u : Obelisk.Readings.Observability.CylGrid)
  (r : Nat) :
  Obelisk.Readings.Observability.cylMargI n (Obelisk.Readings.Observability.cylL n u) r =
    Obelisk.Readings.ProductChannel.K1D true n (Obelisk.Readings.Observability.cylMargI n u) r
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargI_cylL_autonomous

/--
info: 'Obelisk.Readings.Observability.cylMargJ_cylL_autonomous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylMargJ_cylL_autonomous

/--
info: Obelisk.Readings.Observability.cylMargJ_cylL_autonomous (n : Nat) (u : Obelisk.Readings.Observability.CylGrid)
  (c : Nat) :
  Obelisk.Readings.Observability.cylMargJ n (Obelisk.Readings.Observability.cylL n u) c =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.Observability.cylMargJ n u) c
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylMargJ_cylL_autonomous

/--
info: 'Obelisk.Readings.Observability.cylR_cylL_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylR_cylL_decomp

/--
info: Obelisk.Readings.Observability.cylR_cylL_decomp (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (k : Nat) :
  Obelisk.Readings.Observability.cylR n (Obelisk.Readings.Observability.cylL n u) k =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.Observability.cylR n u) k +
      Obelisk.Readings.Observability.cylD n u k
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylR_cylL_decomp

/--
info: 'Obelisk.Readings.Observability.bondCoord_cylD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_cylD

/--
info: Obelisk.Readings.Observability.bondCoord_cylD (n : Nat) (u : Obelisk.Readings.Observability.CylGrid) (j : Nat)
  (hj : j + 1 < n) :
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.Observability.cylD n u) j =
    Obelisk.Readings.Observability.cylMargI n u j / (↑(2 * (2 * j + 1)) : Rat) +
      Obelisk.Readings.Observability.cylMargI n u (j + 1) / (↑(2 * (2 * j + 3)) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_cylD

/--
info: 'Obelisk.Readings.Observability.sumTo_alt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_alt_odd

/--
info: Obelisk.Readings.Observability.sumTo_alt_odd (n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => (if i % 2 = 0 then 1 else -1) * (↑(2 * i + 1) : Rat)) =
    if n % 2 = 1 then (↑n : Rat) else -(↑n : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_alt_odd

/--
info: 'Obelisk.Readings.Observability.cylinder_blind_iff_zero_marginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylinder_blind_iff_zero_marginals

/--
info: Obelisk.Readings.Observability.cylinder_blind_iff_zero_marginals (n : Nat) (hn : 2 ≤ n)
  (u : Obelisk.Readings.Observability.CylGrid) :
  (∀ (k : Nat),
      k < n →
        Obelisk.Readings.Observability.cylR n u k = 0 ∧
          Obelisk.Readings.Observability.cylR n (Obelisk.Readings.Observability.cylL n u) k = 0) ↔
    ∀ (i : Nat),
      i < n → Obelisk.Readings.Observability.cylMargI n u i = 0 ∧ Obelisk.Readings.Observability.cylMargJ n u i = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylinder_blind_iff_zero_marginals

/--
info: 'Obelisk.Readings.Observability.cylinder_rank_freezes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylinder_rank_freezes

/--
info: Obelisk.Readings.Observability.cylinder_rank_freezes (n : Nat) (hn : 2 ≤ n)
  (u : Obelisk.Readings.Observability.CylGrid) :
  (∀ (k : Nat),
      k < n →
        Obelisk.Readings.Observability.cylR n u k = 0 ∧
          Obelisk.Readings.Observability.cylR n (Obelisk.Readings.Observability.cylL n u) k = 0) ↔
    ∀ (r k : Nat), k < n → Obelisk.Readings.Observability.cylR n (Obelisk.Readings.Observability.iterCylL n r u) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylinder_rank_freezes

/--
info: def Obelisk.Readings.Observability.cylMargSol : (Nat → Rat) → Nat → Rat :=
fun (β : Nat → Rat) (x : Nat) => Nat.brecOn x (Obelisk.Readings.Observability.cylMargSol._f β)
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylMargSol

/--
info: def Obelisk.Readings.Observability.cylTargetMarg : Nat → (Nat → Rat) → Nat → Rat :=
fun (n : Nat) (β : Nat → Rat) (i : Nat) =>
  have c0 :=
    -Obelisk.sumTo n (Obelisk.Readings.Observability.cylMargSol β) / if n % 2 = 1 then (↑n : Rat) else -(↑n : Rat);
  Obelisk.Readings.Observability.cylMargSol β i + (if i % 2 = 0 then 1 else -1) * (↑(2 * i + 1) : Rat) * c0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylTargetMarg

/--
info: def Obelisk.Readings.Observability.cylBorderWitness : (Nat → Rat) → Obelisk.Readings.Observability.CylGrid :=
fun (m : Nat → Rat) (i j : Nat) => if 0 < i ∧ j = 0 then m i else if i = 0 ∧ 0 < j then -m j else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.cylBorderWitness

/--
info: 'Obelisk.Readings.Observability.cylinder_first_rung_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cylinder_first_rung_surjective

/--
info: Obelisk.Readings.Observability.cylinder_first_rung_surjective (n : Nat) (hn : 2 ≤ n) (β : Nat → Rat) :
  ∃ (u : Obelisk.Readings.Observability.CylGrid),
    (∀ (k : Nat), k < n → Obelisk.Readings.Observability.cylR n u k = 0) ∧
      ∀ (j : Nat),
        j + 1 < n → Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.Observability.cylD n u) j = β j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cylinder_first_rung_surjective

/--
info: def Obelisk.Readings.Observability.coneD : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) =>
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n v) k -
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ProductChannel.finePooled n v) k
-/
#guard_msgs in
#print Obelisk.Readings.Observability.coneD

/--
info: 'Obelisk.Readings.Observability.finePooled_L0_cone_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.finePooled_L0_cone_decomp

/--
info: Obelisk.Readings.Observability.finePooled_L0_cone_decomp (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n v) k =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ProductChannel.finePooled n v) k +
      Obelisk.Readings.Observability.coneD n v k
-/
#guard_msgs in
#check Obelisk.Readings.Observability.finePooled_L0_cone_decomp

/--
info: 'Obelisk.Readings.Observability.coneD_eq_axis_add_Df' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.coneD_eq_axis_add_Df

/--
info: Obelisk.Readings.Observability.coneD_eq_axis_add_Df (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat) :
  Obelisk.Readings.Observability.coneD n v k =
    1 / 2 *
        (Obelisk.Readings.ProductChannel.K1D true n (Obelisk.Readings.ProductChannel.margI n v) k -
          Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ProductChannel.margI n v) k) +
      Obelisk.Readings.ProductChannel.Df true n v k
-/
#guard_msgs in
#check Obelisk.Readings.Observability.coneD_eq_axis_add_Df

/--
info: 'Obelisk.Readings.Observability.sumTo_colDf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_colDf_zero

/--
info: Obelisk.Readings.Observability.sumTo_colDf_zero (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat)
  (hs : Obelisk.Readings.ProductChannel.validSite n s i j) :
  (Obelisk.sumTo n fun (k : Nat) => Obelisk.Readings.ProductChannel.colDf true n s i j k) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_colDf_zero

/--
info: 'Obelisk.Readings.Observability.sumTo_Df_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_Df_zero

/--
info: Obelisk.Readings.Observability.sumTo_Df_zero (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.sumTo n (Obelisk.Readings.ProductChannel.Df true n v) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_Df_zero

/--
info: 'Obelisk.Readings.Observability.sumTo_coneD_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.sumTo_coneD_zero

/--
info: Obelisk.Readings.Observability.sumTo_coneD_zero (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.sumTo n (Obelisk.Readings.Observability.coneD n v) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.sumTo_coneD_zero

/--
info: 'Obelisk.Readings.Observability.bondCoord_colDf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_colDf

/--
info: Obelisk.Readings.Observability.bondCoord_colDf (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j r : Nat)
  (hr : r + 1 < n) :
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.ProductChannel.colDf true n s i j) r =
    have sgn :=
      match s with
      | Obelisk.Readings.ProductChannel.Side.E => 1
      | Obelisk.Readings.ProductChannel.Side.I => -1;
    if i = j then
      if i = r then sgn / (↑(2 * (2 * r + 1)) : Rat) else if i = r + 1 then -(sgn / (↑(2 * (2 * r + 3)) : Rat)) else 0
    else 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_colDf

/--
info: 'Obelisk.Readings.Observability.bondCoord_Df' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_Df

/--
info: Obelisk.Readings.Observability.bondCoord_Df (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (j : Nat)
  (hj : j + 1 < n) :
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.ProductChannel.Df true n v) j =
    (v Obelisk.Readings.ProductChannel.Side.E j j - v Obelisk.Readings.ProductChannel.Side.I j j) /
        (↑(2 * (2 * j + 1)) : Rat) +
      (v Obelisk.Readings.ProductChannel.Side.I (j + 1) (j + 1) -
          v Obelisk.Readings.ProductChannel.Side.E (j + 1) (j + 1)) /
        (↑(2 * (2 * j + 3)) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_Df

/--
info: 'Obelisk.Readings.Observability.bondCoord_coneD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_coneD

/--
info: Obelisk.Readings.Observability.bondCoord_coneD (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (j : Nat)
  (hj : j + 1 < n) :
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.Observability.coneD n v) j =
    (Obelisk.Readings.ProductChannel.margI n v j + v Obelisk.Readings.ProductChannel.Side.E j j -
          v Obelisk.Readings.ProductChannel.Side.I j j) /
        (↑(2 * (2 * j + 1)) : Rat) +
      (Obelisk.Readings.ProductChannel.margI n v (j + 1) - v Obelisk.Readings.ProductChannel.Side.E (j + 1) (j + 1) +
          v Obelisk.Readings.ProductChannel.Side.I (j + 1) (j + 1)) /
        (↑(2 * (2 * j + 3)) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_coneD

/--
info: def Obelisk.Readings.Observability.oddDiagWitness : Nat → (Nat → Rat) → Obelisk.Readings.ProductChannel.Vec :=
fun (n : Nat) (β : Nat → Rat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  if i = j ∧ i + 1 < n then
    have c := (↑(2 * i + 1) : Rat) * Obelisk.Readings.ProductChannel.sumRange i (n - 1 - i) β;
    match s with
    | Obelisk.Readings.ProductChannel.Side.E => c
    | Obelisk.Readings.ProductChannel.Side.I => -c
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.oddDiagWitness

/--
info: 'Obelisk.Readings.Observability.cone_first_rung_odd_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cone_first_rung_odd_surjective

/--
info: Obelisk.Readings.Observability.cone_first_rung_odd_surjective (n : Nat) (hn : 2 ≤ n) (β : Nat → Rat) :
  have v := Obelisk.Readings.Observability.oddDiagWitness n β;
  Obelisk.Readings.ProductChannel.partnerVec v = Obelisk.Readings.ProductChannel.scaleVec (-1) v ∧
    (∀ (k : Nat), k < n → Obelisk.Readings.ProductChannel.finePooled n v k = 0) ∧
      ∀ (j : Nat),
        j + 1 < n → Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.Observability.coneD n v) j = β j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cone_first_rung_odd_surjective

/--
info: 'Obelisk.Readings.Observability.cone_even_ker_dark_order1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cone_even_ker_dark_order1

/--
info: Obelisk.Readings.Observability.cone_even_ker_dark_order1 (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (heven : Obelisk.Readings.ProductChannel.partnerVec v = v)
  (hker : ∀ (k : Nat), k < n → Obelisk.Readings.ProductChannel.finePooled n v k = 0) (k : Nat) :
  k < n → Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n v) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cone_even_ker_dark_order1

/--
info: 'Obelisk.Readings.Observability.margI_colL0_offDiag_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.margI_colL0_offDiag_I

/--
info: Obelisk.Readings.Observability.margI_colL0_offDiag_I (ring : Bool) (n i j : Nat) (hij : i < j) (hj : j < n) (r : Nat)
  (hr : r < n) :
  Obelisk.Readings.ProductChannel.margI n
      (Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.I i j) r =
    Obelisk.Readings.ProductChannel.colK1D ring n i r
-/
#guard_msgs in
#check Obelisk.Readings.Observability.margI_colL0_offDiag_I

/--
info: 'Obelisk.Readings.Observability.margJ_colL0_offDiag_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.margJ_colL0_offDiag_I

/--
info: Obelisk.Readings.Observability.margJ_colL0_offDiag_I (ring : Bool) (n i j : Nat) (hij : i < j) (hj : j < n) (c : Nat)
  (hc : c < n) :
  Obelisk.Readings.ProductChannel.margJ n
      (Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.I i j) c =
    Obelisk.Readings.ProductChannel.colK1D false n j c
-/
#guard_msgs in
#check Obelisk.Readings.Observability.margJ_colL0_offDiag_I

/--
info: 'Obelisk.Readings.Observability.offDiag_preserves_zero_marginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.offDiag_preserves_zero_marginals

/--
info: Obelisk.Readings.Observability.offDiag_preserves_zero_marginals (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (hdiag : ∀ (s : Obelisk.Readings.ProductChannel.Side) (k : Nat), k < n → v s k k = 0)
  (hmI : ∀ (r : Nat), r < n → Obelisk.Readings.ProductChannel.margI n v r = 0)
  (hmJ : ∀ (c : Nat), c < n → Obelisk.Readings.ProductChannel.margJ n v c = 0) :
  (∀ (r : Nat), r < n → Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.L0 true n v) r = 0) ∧
    ∀ (c : Nat), c < n → Obelisk.Readings.ProductChannel.margJ n (Obelisk.Readings.ProductChannel.L0 true n v) c = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.offDiag_preserves_zero_marginals

/--
info: def Obelisk.Readings.Observability.extPlaq : Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (i j : Nat) =>
  Obelisk.Readings.ProductChannel.addVec
    (Obelisk.Readings.ProductChannel.subVec
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E i j)
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E i (j + 1)))
    (Obelisk.Readings.ProductChannel.subVec
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E (i + 1) (j + 1))
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E (i + 1) j))
-/
#guard_msgs in
#print Obelisk.Readings.Observability.extPlaq

/--
info: def Obelisk.Readings.Observability.intPlaq : Nat → Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (i j : Nat) =>
  Obelisk.Readings.ProductChannel.addVec
    (Obelisk.Readings.ProductChannel.subVec
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I i j)
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I i (j + 1)))
    (Obelisk.Readings.ProductChannel.subVec
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I (i + 1) (j + 1))
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I (i + 1) j))
-/
#guard_msgs in
#print Obelisk.Readings.Observability.intPlaq

/--
info: 'Obelisk.Readings.Observability.extPlaq_propagates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.extPlaq_propagates

/--
info: Obelisk.Readings.Observability.extPlaq_propagates (n i j : Nat) (hji : j + 1 ≤ i) (hi : i + 1 < n) :
  have d := i - (j + 1);
  (∀ (r : Nat),
      r ≤ d →
        ∀ (k : Nat),
          k < n →
            Obelisk.Readings.ProductChannel.finePooled n
                (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) r
                  (Obelisk.Readings.Observability.extPlaq i j))
                k =
              0) ∧
    Obelisk.Readings.Observability.bondCoord
          (Obelisk.Readings.Observability.coneD n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) d
              (Obelisk.Readings.Observability.extPlaq i j)))
          i =
        -(1 / (↑(2 * (2 * i + 1)) : Rat)) ∧
      ∃ (k : Nat),
        k < n ∧
          Obelisk.Readings.ProductChannel.finePooled n
              (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) (d + 1)
                (Obelisk.Readings.Observability.extPlaq i j))
              k ≠
            0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.extPlaq_propagates

/--
info: 'Obelisk.Readings.Observability.intPlaq_propagates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.intPlaq_propagates

/--
info: Obelisk.Readings.Observability.intPlaq_propagates (n i j : Nat) (hij : i + 1 ≤ j) (hj : j + 1 < n) :
  have d := j - (i + 1);
  (∀ (r : Nat),
      r ≤ d →
        ∀ (k : Nat),
          k < n →
            Obelisk.Readings.ProductChannel.finePooled n
                (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) r
                  (Obelisk.Readings.Observability.intPlaq i j))
                k =
              0) ∧
    Obelisk.Readings.Observability.bondCoord
          (Obelisk.Readings.Observability.coneD n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) d
              (Obelisk.Readings.Observability.intPlaq i j)))
          i =
        -(1 / (↑(2 * (2 * i + 3)) : Rat)) ∧
      ∃ (k : Nat),
        k < n ∧
          Obelisk.Readings.ProductChannel.finePooled n
              (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) (d + 1)
                (Obelisk.Readings.Observability.intPlaq i j))
              k ≠
            0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.intPlaq_propagates

/--
info: def Obelisk.Readings.Observability.evenDiag : Nat → Obelisk.Readings.ProductChannel.Vec :=
fun (k : Nat) =>
  Obelisk.Readings.ProductChannel.addVec
    (Obelisk.Readings.ProductChannel.addVec
      (Obelisk.Readings.ProductChannel.addVec
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E k k)
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I k k))
      (Obelisk.Readings.ProductChannel.addVec
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E (k + 1) (k + 1))
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I (k + 1) (k + 1))))
    (Obelisk.Readings.ProductChannel.addVec
      (Obelisk.Readings.ProductChannel.scaleVec (-2)
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E (k + 1) k))
      (Obelisk.Readings.ProductChannel.scaleVec (-2)
        (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I k (k + 1))))
-/
#guard_msgs in
#print Obelisk.Readings.Observability.evenDiag

/--
info: 'Obelisk.Readings.Observability.evenDiag_even_kerR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.evenDiag_even_kerR

/--
info: Obelisk.Readings.Observability.evenDiag_even_kerR (n k : Nat) (hk : k + 1 < n) :
  Obelisk.Readings.ProductChannel.partnerVec (Obelisk.Readings.Observability.evenDiag k) =
      Obelisk.Readings.Observability.evenDiag k ∧
    (∀ (b : Nat), b < n → Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.Observability.evenDiag k) b = 0) ∧
      ∀ (b : Nat),
        b < n → Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.Observability.evenDiag k) b = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.evenDiag_even_kerR

/--
info: 'Obelisk.Readings.Observability.evenDiag_dark_order1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.evenDiag_dark_order1

/--
info: Obelisk.Readings.Observability.evenDiag_dark_order1 (n k : Nat) (hk : k + 1 < n) (b : Nat) :
  b < n →
    Obelisk.Readings.ProductChannel.finePooled n
        (Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)) b =
      0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.evenDiag_dark_order1

/--
info: 'Obelisk.Readings.Observability.margI_L0_even_kerR_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.margI_L0_even_kerR_zero

/--
info: Obelisk.Readings.Observability.margI_L0_even_kerR_zero (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec)
  (heven : Obelisk.Readings.ProductChannel.partnerVec v = v)
  (hmI : ∀ (r : Nat), r < n → Obelisk.Readings.ProductChannel.margI n v r = 0) (r : Nat) (hr : r < n) :
  Obelisk.Readings.ProductChannel.margI n (Obelisk.Readings.ProductChannel.L0 true n v) r = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.margI_L0_even_kerR_zero

/--
info: 'Obelisk.Readings.Observability.L0_evenDiag_diagDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.L0_evenDiag_diagDiff

/--
info: Obelisk.Readings.Observability.L0_evenDiag_diagDiff (n k a : Nat) (hk : k + 1 < n) (ha : a < n) :
  Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)
        Obelisk.Readings.ProductChannel.Side.E a a -
      Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)
        Obelisk.Readings.ProductChannel.Side.I a a =
    if a = k then if k = 0 then -(4 / 3) else -((↑(2 * (2 * k + 5)) : Rat) / (↑((2 * k + 1) * (2 * k + 3)) : Rat))
    else
      if a = k + 1 then
        if k + 2 = n then 4 / (↑((2 * k + 1) * (2 * k + 3)) : Rat)
        else -((↑(2 * (2 * (↑k : Int) - 1)) : Rat) / (↑((2 * k + 1) * (2 * k + 3)) : Rat))
      else 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.L0_evenDiag_diagDiff

/--
info: def Obelisk.Readings.Observability.evenDiagBond : Nat → Nat → Nat → Rat :=
fun (n k j : Nat) =>
  if j + 1 = k then (↑(2 * k + 5) : Rat) / (↑((2 * k + 1) * (2 * k + 1) * (2 * k + 3)) : Rat)
  else
    if j = k then
      if k = 0 ∧ k + 2 = n then -(8 / 9)
      else
        if k = 0 then -(7 / 9)
        else
          if k + 2 = n then
            -((↑(4 * k * k + 20 * k + 17) : Rat) / (↑((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3)) : Rat))
          else -((↑(16 * (k + 1)) : Rat) / (↑((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3)) : Rat))
    else
      if j = k + 1 then
        if k + 2 = n then 0 else -((↑(2 * (↑k : Int) - 1) : Rat) / (↑((2 * k + 1) * (2 * k + 3) * (2 * k + 3)) : Rat))
      else 0
-/
#guard_msgs in
#print Obelisk.Readings.Observability.evenDiagBond

/--
info: 'Obelisk.Readings.Observability.bondCoord_coneD_L0_evenDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.bondCoord_coneD_L0_evenDiag

/--
info: Obelisk.Readings.Observability.bondCoord_coneD_L0_evenDiag (n k j : Nat) (hk : k + 1 < n) (hj : j + 1 < n) :
  Obelisk.Readings.Observability.bondCoord
      (Obelisk.Readings.Observability.coneD n
        (Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)))
      j =
    Obelisk.Readings.Observability.evenDiagBond n k j
-/
#guard_msgs in
#check Obelisk.Readings.Observability.bondCoord_coneD_L0_evenDiag

/--
info: 'Obelisk.Readings.Observability.even_order2_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.even_order2_full_rank

/--
info: Obelisk.Readings.Observability.even_order2_full_rank (n : Nat) (hn : 2 ≤ n) (c : Nat → Rat)
  (hrel :
    ∀ (j : Nat),
      j + 1 < n →
        (Obelisk.sumTo (n - 1) fun (k : Nat) =>
            c k *
              Obelisk.Readings.Observability.bondCoord
                (Obelisk.Readings.Observability.coneD n
                  (Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)))
                j) =
          0)
  (k : Nat) : k < n - 1 → c k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.even_order2_full_rank

/--
info: 'Obelisk.Readings.Observability.cone_second_rung_W1_full_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.cone_second_rung_W1_full_rank

/--
info: Obelisk.Readings.Observability.cone_second_rung_W1_full_rank (n : Nat) (hn : 2 ≤ n) :
  (∀ (k : Nat),
      k + 1 < n →
        Obelisk.Readings.ProductChannel.partnerVec (Obelisk.Readings.Observability.evenDiag k) =
            Obelisk.Readings.Observability.evenDiag k ∧
          (∀ (a : Nat),
              a < n → Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.Observability.evenDiag k) a = 0) ∧
            ∀ (a : Nat),
              a < n →
                Obelisk.Readings.ProductChannel.finePooled n
                    (Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)) a =
                  0) ∧
    ∀ (c : Nat → Rat),
      (∀ (j : Nat),
          j + 1 < n →
            (Obelisk.sumTo (n - 1) fun (k : Nat) =>
                c k *
                  Obelisk.Readings.Observability.bondCoord
                    (Obelisk.Readings.Observability.coneD n
                      (Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.Observability.evenDiag k)))
                    j) =
              0) →
        ∀ (k : Nat), k + 1 < n → c k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Observability.cone_second_rung_W1_full_rank

/--
info: 'Obelisk.Readings.Observability.evenclosure_quartic_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Observability.evenclosure_quartic_residual

/--
info: Obelisk.Readings.Observability.evenclosure_quartic_residual (m : Nat) :
  have n := (↑(m + 5) : Rat);
  have A := -(1 / (2 * (2 * n - 5) * (2 * n - 3)));
  have B := (6 * n - 23) / (2 * (2 * n - 7) * (2 * n - 5) ^ 2);
  have D := -((6 * n - 1) / (2 * (2 * n - 3) ^ 2 * (2 * n - 1)));
  have T := (6 * n - 17) / (2 * (2 * n - 3) ^ 2 * (2 * n - 5));
  have lam := (6 * n - 17) / (2 * n - 3);
  T + lam * A = 0 ∧
    D + lam * B =
        (48 * (↑m : Rat) ^ 4 + 544 * (↑m : Rat) ^ 3 + 2152 * (↑m : Rat) ^ 2 + 3416 * (↑m : Rat) + 1779) /
          ((2 * (↑m : Rat) + 3) * (2 * (↑m : Rat) + 5) ^ 2 * (2 * (↑m : Rat) + 7) ^ 2 * (2 * (↑m : Rat) + 9)) ∧
      0 < D + lam * B
-/
#guard_msgs in
#check Obelisk.Readings.Observability.evenclosure_quartic_residual
