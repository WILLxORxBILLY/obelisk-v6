import ObeliskV6.Bridges.PairingIsingPositivity

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingPositivity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingPositivity — `core/ObeliskV6/Bridges/PairingIsingPositivity.lean` -/

/--
info: inductive ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone : Obelisk.Readings.Pairing.PairingIsing.Scalar → Prop
number of parameters: 0
constructors:
ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone.square : ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Scalar),
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (x * x)
ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone.delta : ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone.add : ∀ {x y : Obelisk.Readings.Pairing.PairingIsing.Scalar},
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone x →
    ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone y →
      ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (x + y)
ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone.mul : ∀ {x y : Obelisk.Readings.Pairing.PairingIsing.Scalar},
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone x →
    ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone y →
      ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (x * y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_zero

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_zero : ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_zero

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_one

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_one : ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_one

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_invDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_invDelta

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_invDelta :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_invDelta

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_metricWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_metricWeight

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_metricWeight (m : Nat) :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_metricWeight

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSum

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSum (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (hf :
    ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n), ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (f x)) :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSum

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopGram_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopGram_in_cone

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopGram_in_cone (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (ObeliskV6.Bridges.PairingIsingLinear.loopGram n c c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopGram_in_cone

/--
info: structure ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.{u} (K : Type u) [Lean.Grind.CommRing K] : Type u
number of parameters: 2
fields:
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.toFun : Obelisk.Readings.Pairing.PairingIsing.Scalar → K
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.map_zero : self.toFun 0 = 0
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.map_one : self.toFun 1 = 1
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.map_add : ∀ (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar),
      self.toFun (x + y) = self.toFun x + self.toFun y
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.map_mul : ∀ (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar),
      self.toFun (x * y) = self.toFun x * self.toFun y
constructor:
  ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap.mk.{u} {K : Type u} [Lean.Grind.CommRing K]
    (toFun : Obelisk.Readings.Pairing.PairingIsing.Scalar → K) (map_zero : toFun 0 = 0) (map_one : toFun 1 = 1)
    (map_add : ∀ (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar), toFun (x + y) = toFun x + toFun y)
    (map_mul : ∀ (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar), toFun (x * y) = toFun x * toFun y) :
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_two

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_two.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) : F.toFun 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_two

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_pow

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_pow.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (x : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (n : Nat) : F.toFun (x ^ n) = F.toFun x ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_pow

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_delta_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_delta_square

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_delta_square.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) :
  F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
      F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_delta_square

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK.{u} : {K : Type u} →
  [Lean.Grind.CommRing K] → (n : Nat) → (Obelisk.Readings.Pairing.PairingIsing.Cube n → K) → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cube x → K) =>
  Nat.brecOn (motive := fun (x : Nat) => (Obelisk.Readings.Pairing.PairingIsing.Cube x → K) → K) x
    ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_zero

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_zero.{u} {K : Type u} [Lean.Grind.CommRing K] (n : Nat) :
  (ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_zero

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_add

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_add.{u} {K : Type u} [Lean.Grind.CommRing K] (n : Nat)
  (f g : Obelisk.Readings.Pairing.PairingIsing.Cube n → K) :
  (ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      f x + g x) =
    ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n f + ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_add

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_smul

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_smul.{u} {K : Type u} [Lean.Grind.CommRing K] (n : Nat) (a : K)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → K) :
  (ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      a * f x) =
    a * ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_smul

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_cubeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_cubeSum

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_cubeSum.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  F.toFun (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f) =
    ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      F.toFun (f x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_cubeSum

/--
info: structure ObeliskV6.Bridges.PairingIsingPositivity.Matching (m : Nat) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.PairingIsingPositivity.Matching.raw : ObeliskV6.Bridges.PairingGram.Pairing
  ObeliskV6.Bridges.PairingIsingPositivity.Matching.valid : ObeliskV6.Bridges.PairingGram.isPairing self.raw = true
  ObeliskV6.Bridges.PairingIsingPositivity.Matching.nc : ObeliskV6.Bridges.PairingGram.nonCrossing self.raw = true
  ObeliskV6.Bridges.PairingIsingPositivity.Matching.size : List.length self.raw = 2 * m
constructor:
  ObeliskV6.Bridges.PairingIsingPositivity.Matching.mk {m : Nat} (raw : ObeliskV6.Bridges.PairingGram.Pairing)
    (valid : ObeliskV6.Bridges.PairingGram.isPairing raw = true)
    (nc : ObeliskV6.Bridges.PairingGram.nonCrossing raw = true) (size : List.length raw = 2 * m) :
    ObeliskV6.Bridges.PairingIsingPositivity.Matching m
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.Matching

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.stateK.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.Matching m → Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
    (p : ObeliskV6.Bridges.PairingIsingPositivity.Matching m)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
  F.toFun (ObeliskV6.Bridges.PairingOperationalJoin.pairingState m p.raw x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.stateK

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.formK.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K →
      (m : Nat) →
        (Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) →
          (Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
    (v w : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) =>
  F.toFun (Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m) *
    ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK (m - 1)
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) => v x * w x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.formK

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_right

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_right.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  (ObeliskV6.Bridges.PairingIsingPositivity.formK F m u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
      0) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_right

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_symm

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_symm.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (u v : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  ObeliskV6.Bridges.PairingIsingPositivity.formK F m u v = ObeliskV6.Bridges.PairingIsingPositivity.formK F m v u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_symm

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_left

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_left.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  ObeliskV6.Bridges.PairingIsingPositivity.formK F m (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) => 0)
      u =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_zero_left

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_add_right

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_add_right.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  (ObeliskV6.Bridges.PairingIsingPositivity.formK F m u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
      v x + w x) =
    ObeliskV6.Bridges.PairingIsingPositivity.formK F m u v + ObeliskV6.Bridges.PairingIsingPositivity.formK F m u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_add_right

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_add_left

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_add_left.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  ObeliskV6.Bridges.PairingIsingPositivity.formK F m
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) => u x + v x) w =
    ObeliskV6.Bridges.PairingIsingPositivity.formK F m u w + ObeliskV6.Bridges.PairingIsingPositivity.formK F m v w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_add_left

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_right

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_right.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat) (a : K)
  (u v : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  (ObeliskV6.Bridges.PairingIsingPositivity.formK F m u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
      a * v x) =
    a * ObeliskV6.Bridges.PairingIsingPositivity.formK F m u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_right

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_left

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_left.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat) (a : K)
  (u v : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) :
  ObeliskV6.Bridges.PairingIsingPositivity.formK F m
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) => a * u x) v =
    a * ObeliskV6.Bridges.PairingIsingPositivity.formK F m u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.formK_smul_left

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.stateK_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.stateK_form

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.stateK_form.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (p q : ObeliskV6.Bridges.PairingIsingPositivity.Matching m) :
  ObeliskV6.Bridges.PairingIsingPositivity.formK F m (ObeliskV6.Bridges.PairingIsingPositivity.stateK F m p)
      (ObeliskV6.Bridges.PairingIsingPositivity.stateK F m q) =
    F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p.raw q.raw
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.stateK_form

/--
info: @[reducible] def ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK.{u} : (K : Type u) →
  [Lean.Grind.CommRing K] → Nat → Type u :=
fun (K : Type u) [Lean.Grind.CommRing K] (m : Nat) => List (K × ObeliskV6.Bridges.PairingIsingPositivity.Matching m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.realizeK.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m →
          Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
    (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
  List.brecOn (motive := fun (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) =>
    Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → K) x (ObeliskV6.Bridges.PairingIsingPositivity.realizeK._f F m)
    x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.realizeK

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m →
          ObeliskV6.Bridges.PairingIsingPositivity.Matching m → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
    (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m)
    (x_1 : ObeliskV6.Bridges.PairingIsingPositivity.Matching m) =>
  List.brecOn (motive := fun (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) =>
    ObeliskV6.Bridges.PairingIsingPositivity.Matching m → K) x
    (ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK._f F m) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.loopGramK.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m →
          ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
    (c x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) =>
  List.brecOn x (ObeliskV6.Bridges.PairingIsingPositivity.loopGramK._f F m c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.loopGramK

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.loopEvalAt.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m →
          ObeliskV6.Bridges.PairingIsingPositivity.Matching m → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (d : K) (m : Nat) (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m)
    (x_1 : ObeliskV6.Bridges.PairingIsingPositivity.Matching m) =>
  List.brecOn (motive := fun (x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) =>
    ObeliskV6.Bridges.PairingIsingPositivity.Matching m → K) x
    (ObeliskV6.Bridges.PairingIsingPositivity.loopEvalAt._f d m) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.loopEvalAt

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt.{u} : {K : Type u} →
  [inst : Lean.Grind.CommRing K] →
    K →
      (m : Nat) →
        ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m →
          ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m → K :=
fun {K : Type u} [Lean.Grind.CommRing K] (d : K) (m : Nat)
    (c x : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) =>
  List.brecOn x (ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt._f d m c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_at

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_at.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m)
  (q : ObeliskV6.Bridges.PairingIsingPositivity.Matching m) :
  ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK F m c q =
    ObeliskV6.Bridges.PairingIsingPositivity.loopEvalAt (F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) m c
      q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_at

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_at

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_at.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (c e : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) :
  ObeliskV6.Bridges.PairingIsingPositivity.loopGramK F m c e =
    ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt (F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) m c
      e
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_at

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive.{u} : {K : Type u} →
  [Lean.Grind.CommRing K] → [LE K] → K → Prop :=
fun {K : Type u} [Lean.Grind.CommRing K] [LE K] (d : K) =>
  ∀ (m : Nat) (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m),
    0 ≤ ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt d m c c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_form

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_form.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m)
  (q : ObeliskV6.Bridges.PairingIsingPositivity.Matching m) :
  ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK F m c q =
    ObeliskV6.Bridges.PairingIsingPositivity.formK F m (ObeliskV6.Bridges.PairingIsingPositivity.realizeK F m c)
      (ObeliskV6.Bridges.PairingIsingPositivity.stateK F m q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopEvalK_eq_form

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_form

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_form.{u} {K : Type u} [Lean.Grind.CommRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) (m : Nat)
  (c d : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) :
  ObeliskV6.Bridges.PairingIsingPositivity.loopGramK F m c d =
    ObeliskV6.Bridges.PairingIsingPositivity.formK F m (ObeliskV6.Bridges.PairingIsingPositivity.realizeK F m c)
      (ObeliskV6.Bridges.PairingIsingPositivity.realizeK F m d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_eq_form

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap
  Obelisk.Readings.Pairing.PairingIsing.Scalar :=
{ toFun := id, map_zero := ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity._proof_1,
  map_one := ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity._proof_2,
  map_add := ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity._proof_3,
  map_mul := ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity._proof_4 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.scalarIdentity

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSumK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSumK

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSumK (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (hf :
    ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n), ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (f x)) :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone (ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_cubeSumK

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt_in_cone

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt_in_cone (m : Nat)
  (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK Obelisk.Readings.Pairing.PairingIsing.Scalar m) :
  ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone
    (ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt Obelisk.Readings.Pairing.PairingIsing.Scalar.delta m c c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt_in_cone

/--
info: def ObeliskV6.Bridges.PairingIsingPositivity.rootMap.{u} : {K : Type u} →
  [inst : Lean.Grind.Field K] →
    [inst_1 : LE K] →
      [inst_2 : LT K] →
        [Std.LawfulOrderLT K] →
          [inst_4 : Std.IsLinearOrder K] →
            [Lean.Grind.OrderedRing K] → (d : K) → d * d = 2 → ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K :=
fun {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K] (d : K) (hd : d * d = 2) =>
  {
    toFun := fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
      Lean.Grind.Field.NormNum.ofRat x.rat + Lean.Grind.Field.NormNum.ofRat x.root * d,
    map_zero := ⋯, map_one := ⋯, map_add := ⋯, map_mul := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingPositivity.rootMap

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.rootMap_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.rootMap_delta

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.rootMap_delta.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (d : K) (hd : d * d = 2) :
  (ObeliskV6.Bridges.PairingIsingPositivity.rootMap d hd).toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta = d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.rootMap_delta

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.square_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.square_nonneg

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.square_nonneg.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (x : K) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.square_nonneg

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cone_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cone_sound

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cone_sound.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K)
  (hdelta : 0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
  {x : Obelisk.Readings.Pairing.PairingIsing.Scalar} (hx : ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone x) :
  0 ≤ F.toFun x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cone_sound

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_invDelta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_invDelta_pos

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_invDelta_pos.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K)
  (hdelta : 0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) :
  0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_invDelta_pos

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.map_metricWeight_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.map_metricWeight_pos

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.map_metricWeight_pos.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K)
  (hdelta : 0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) (m : Nat) :
  0 < F.toFun (Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.map_metricWeight_pos

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_nonneg

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_nonneg.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → K)
  (hf : ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n), 0 ≤ f x) :
  0 ≤ ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.cubeSumK_nonneg

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_nonneg

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_nonneg.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K)
  (hdelta : 0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) (m : Nat)
  (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK K m) :
  0 ≤ ObeliskV6.Bridges.PairingIsingPositivity.loopGramK F m c c
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.loopGramK_nonneg

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K)
  (hdelta : 0 < F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) :
  ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive (F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive_root

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive_root.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (d : K) (hpos : 0 < d) (hsq : d * d = 2) :
  ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.ising_allSizePositive_root

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.two_channel_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.two_channel_det

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.two_channel_det.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) :
  F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^
          ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ *
        F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^
          ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂ -
      F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^
          ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ *
        F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^
          ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.two_channel_det

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.two_channel_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.two_channel_nondegenerate

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.two_channel_nondegenerate.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) :
  F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
      F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ≠
    1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.two_channel_nondegenerate

/--
info: 'ObeliskV6.Bridges.PairingIsingPositivity.ising_memory_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingPositivity.ising_memory_value

/--
info: ObeliskV6.Bridges.PairingIsingPositivity.ising_memory_value.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (F : ObeliskV6.Bridges.PairingIsingPositivity.ScalarMap K) :
  4 /
      (F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        F.toFun Obelisk.Readings.Pairing.PairingIsing.Scalar.delta) =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingPositivity.ising_memory_value
