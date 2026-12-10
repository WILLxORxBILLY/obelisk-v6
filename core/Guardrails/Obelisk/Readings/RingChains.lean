import Obelisk.Readings.RingChains

/-! # Guard entries for `Obelisk.Readings.RingChains`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.RingChains — `Obelisk/Readings/RingChains.lean` -/

/--
info: def Obelisk.Readings.RingChains.ringTE : Nat → Nat → Nat → Rat :=
fun (b r c : Nat) =>
  if b ≤ 1 then if r = 0 ∧ c = 0 then -4 else 0
  else
    if r = c then if r = 0 then -3 else if r + 1 = b then -(2 * (4 * (↑b : Rat) - 1) / (2 * (↑b : Rat) - 1)) else -4
    else if r = c + 1 then 1 else if c = r + 1 then if c + 1 = b then 2 else 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.ringTE

/--
info: def Obelisk.Readings.RingChains.ringTI : Nat → Nat → Nat → Rat :=
fun (b r c : Nat) =>
  if b ≤ 1 then if r = 0 ∧ c = 0 then -2 else 0
  else
    if r = c then if r + 1 = b then -(2 * (4 * (↑b : Rat) - 3) / (2 * (↑b : Rat) - 1)) else -4
    else
      if r = c + 1 then 2 * ((↑c : Rat) + 1) / (2 * (↑c : Rat) + 1)
      else
        if c = r + 1 then
          if c + 1 = b then 4 * ((↑r : Rat) + 1) / (2 * (↑r : Rat) + 3) else 2 * ((↑r : Rat) + 1) / (2 * (↑r : Rat) + 3)
        else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.ringTI

/--
info: def Obelisk.Readings.RingChains.ringSensor : Nat → Nat → Rat :=
fun (b q : Nat) => if q + 1 = b then 1 else 1 / 2
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.ringSensor

/--
info: def Obelisk.Readings.RingChains.dot : Nat → (Nat → Rat) → (Nat → Rat) → Rat :=
fun (b : Nat) (u v : Nat → Rat) => Obelisk.sumTo b fun (q : Nat) => u q * v q
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.dot

/--
info: def Obelisk.Readings.RingChains.matVec : Nat → (Nat → Nat → Rat) → (Nat → Rat) → Nat → Rat :=
fun (b : Nat) (M : Nat → Nat → Rat) (v : Nat → Rat) (r : Nat) => Obelisk.sumTo b fun (c : Nat) => M r c * v c
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.matVec

/--
info: def Obelisk.Readings.RingChains.iterMat : Nat → (Nat → Nat → Rat) → Nat → (Nat → Rat) → Nat → Rat :=
fun (b : Nat) (M : Nat → Nat → Rat) (x : Nat) (x_1 : Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Rat) → Nat → Rat) x (Obelisk.Readings.RingChains.iterMat._f b M) x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.iterMat

/--
info: def Obelisk.Readings.RingChains.shiftMat : (Nat → Nat → Rat) → Rat → Nat → Nat → Rat :=
fun (M : Nat → Nat → Rat) (α : Rat) (r c : Nat) => M r c + if r = c then α else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.shiftMat

/--
info: 'Obelisk.Readings.RingChains.ringTE_eq_colL0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ringTE_eq_colL0

/--
info: Obelisk.Readings.RingChains.ringTE_eq_colL0 (b r c : Nat) (hb : 1 ≤ b) (hr : r < b) (hc : c < b) :
  Obelisk.Readings.RingChains.ringTE b r c =
    Obelisk.Readings.ProductChannel.colL0 true (b + 1) Obelisk.Readings.ProductChannel.Side.E (b - 1) c
      Obelisk.Readings.ProductChannel.Side.E (b - 1) r
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ringTE_eq_colL0

/--
info: 'Obelisk.Readings.RingChains.ringTI_eq_colL0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ringTI_eq_colL0

/--
info: Obelisk.Readings.RingChains.ringTI_eq_colL0 (b r c : Nat) (hb : 1 ≤ b) (hr : r < b) (hc : c < b) :
  Obelisk.Readings.RingChains.ringTI b r c =
    Obelisk.Readings.ProductChannel.colL0 true (b + 1) Obelisk.Readings.ProductChannel.Side.I c (b - 1)
      Obelisk.Readings.ProductChannel.Side.I r (b - 1)
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ringTI_eq_colL0

/--
info: 'Obelisk.Readings.RingChains.ringSensor_eq_finePooled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ringSensor_eq_finePooled

/--
info: Obelisk.Readings.RingChains.ringSensor_eq_finePooled (b : Nat) (hb : 1 ≤ b) (wE wI : Nat → Rat) :
  have v := fun (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
    match s with
    | Obelisk.Readings.ProductChannel.Side.E => if i = b - 1 ∧ j < b then wE j else 0
    | Obelisk.Readings.ProductChannel.Side.I => if j = b - 1 ∧ i < b then wI i else 0;
  Obelisk.Readings.ProductChannel.finePooled (b + 1) v (b - 1) =
    Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b) wE +
      Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b) wI
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ringSensor_eq_finePooled

/--
info: @[reducible] def Obelisk.Readings.RingChains.QPoly : Type :=
List Rat
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.QPoly

/--
info: def Obelisk.Readings.RingChains.qCoeff : Obelisk.Readings.RingChains.QPoly → Nat → Rat :=
fun (x : Obelisk.Readings.RingChains.QPoly) (x_1 : Nat) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.QPoly) => Nat → Rat) x
    Obelisk.Readings.RingChains.qCoeff._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qCoeff

/--
info: def Obelisk.Readings.RingChains.qTrim : Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (x : Obelisk.Readings.RingChains.QPoly) => List.brecOn x Obelisk.Readings.RingChains.qTrim._f
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qTrim

/--
info: def Obelisk.Readings.RingChains.qAdd : Obelisk.Readings.RingChains.QPoly →
  Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (x x_1 : Obelisk.Readings.RingChains.QPoly) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.QPoly) =>
    Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly) x Obelisk.Readings.RingChains.qAdd._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qAdd

/--
info: def Obelisk.Readings.RingChains.qNeg : Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (p : Obelisk.Readings.RingChains.QPoly) => List.map (fun (a : Rat) => -a) p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qNeg

/--
info: def Obelisk.Readings.RingChains.qSub : Obelisk.Readings.RingChains.QPoly →
  Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (p q : Obelisk.Readings.RingChains.QPoly) => Obelisk.Readings.RingChains.qAdd p (Obelisk.Readings.RingChains.qNeg q)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qSub

/--
info: def Obelisk.Readings.RingChains.qScale : Rat → Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (c : Rat) (p : Obelisk.Readings.RingChains.QPoly) => List.map (fun (a : Rat) => c * a) p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qScale

/--
info: def Obelisk.Readings.RingChains.qMulX : Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (p : Obelisk.Readings.RingChains.QPoly) => 0 :: p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qMulX

/--
info: def Obelisk.Readings.RingChains.qMul : Obelisk.Readings.RingChains.QPoly →
  Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (x x_1 : Obelisk.Readings.RingChains.QPoly) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.QPoly) =>
    Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly) x Obelisk.Readings.RingChains.qMul._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qMul

/--
info: def Obelisk.Readings.RingChains.qConst : Rat → Obelisk.Readings.RingChains.QPoly :=
fun (c : Rat) => [c]
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qConst

/--
info: def Obelisk.Readings.RingChains.qX : Obelisk.Readings.RingChains.QPoly :=
[0, 1]
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qX

/--
info: def Obelisk.Readings.RingChains.qEval : Obelisk.Readings.RingChains.QPoly → Rat → Rat :=
fun (p : Obelisk.Readings.RingChains.QPoly) (x : Rat) => List.brecOn p (Obelisk.Readings.RingChains.qEval._f x)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qEval

/--
info: def Obelisk.Readings.RingChains.evalMat : Nat →
  (Nat → Nat → Rat) → Obelisk.Readings.RingChains.QPoly → (Nat → Rat) → Nat → Rat :=
fun (b : Nat) (M : Nat → Nat → Rat) (x : Obelisk.Readings.RingChains.QPoly) (x_1 : Nat → Rat) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.QPoly) => (Nat → Rat) → Nat → Rat) x
    (Obelisk.Readings.RingChains.evalMat._f b M) x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.evalMat

/--
info: def Obelisk.Readings.RingChains.qEq : Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly → Prop :=
fun (p q : Obelisk.Readings.RingChains.QPoly) =>
  ∀ (k : Nat), Obelisk.Readings.RingChains.qCoeff p k = Obelisk.Readings.RingChains.qCoeff q k
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qEq

/--
info: def Obelisk.Readings.RingChains.stdBasis : Nat → Nat → Rat :=
fun (k q : Nat) => if q = k then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.stdBasis

/--
info: def Obelisk.Readings.RingChains.tridiagPoly : (Nat → Rat) →
  (Nat → Rat) → (Nat → Rat) → Nat → Obelisk.Readings.RingChains.QPoly :=
fun (d l u : Nat → Rat) (x : Nat) => Nat.brecOn x (Obelisk.Readings.RingChains.tridiagPoly._f d l u)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.tridiagPoly

/--
info: def Obelisk.Readings.RingChains.subProd : (Nat → Rat) → Nat → Rat :=
fun (l : Nat → Rat) (x : Nat) => Nat.brecOn x (Obelisk.Readings.RingChains.subProd._f l)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.subProd

/--
info: 'Obelisk.Readings.RingChains.tridiag_cayley_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.tridiag_cayley_hamilton

/--
info: Obelisk.Readings.RingChains.tridiag_cayley_hamilton (b : Nat) (hb : 1 ≤ b) (M : Nat → Nat → Rat) (d l u : Nat → Rat)
  (htridiag :
    ∀ (r c : Nat),
      r < b → c < b → M r c = if r = c then d r else if r = c + 1 then l c else if c = r + 1 then u r else 0)
  (hl : ∀ (q : Nat), q + 1 < b → l q ≠ 0) (w : Nat → Rat) (r : Nat) :
  r < b → Obelisk.Readings.RingChains.evalMat b M (Obelisk.Readings.RingChains.tridiagPoly d l u b) w r = 0
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.tridiag_cayley_hamilton

/--
info: 'Obelisk.Readings.RingChains.blind_extend_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.blind_extend_all

/--
info: Obelisk.Readings.RingChains.blind_extend_all (b d : Nat) (M : Nat → Nat → Rat) (p : Obelisk.Readings.RingChains.QPoly)
  (hdeg :
    (∀ (j : Nat), d < j → Obelisk.Readings.RingChains.qCoeff p j = 0) ∧ Obelisk.Readings.RingChains.qCoeff p d = 1)
  (hann : ∀ (w : Nat → Rat) (r : Nat), r < b → Obelisk.Readings.RingChains.evalMat b M p w r = 0) (u w : Nat → Rat)
  (hinit : ∀ (j : Nat), j < d → Obelisk.Readings.RingChains.dot b u (Obelisk.Readings.RingChains.iterMat b M j w) = 0)
  (j : Nat) : Obelisk.Readings.RingChains.dot b u (Obelisk.Readings.RingChains.iterMat b M j w) = 0
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.blind_extend_all

/--
info: 'Obelisk.Readings.RingChains.sensor_TE_plus2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.sensor_TE_plus2

/--
info: Obelisk.Readings.RingChains.sensor_TE_plus2 (b : Nat) (hb : 2 ≤ b) (w : Nat → Rat) :
  Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
      (Obelisk.Readings.RingChains.matVec b
        (Obelisk.Readings.RingChains.shiftMat (Obelisk.Readings.RingChains.ringTE b) 2) w) =
    1 / 2 * w (b - 2) - (2 * (↑b : Rat) + 1) / (2 * (↑b : Rat) - 1) * w (b - 1)
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.sensor_TE_plus2

/--
info: 'Obelisk.Readings.RingChains.sensor_TI_plus2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.sensor_TI_plus2

/--
info: Obelisk.Readings.RingChains.sensor_TI_plus2 (b : Nat) (hb : 2 ≤ b) (w : Nat → Rat) :
  Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
      (Obelisk.Readings.RingChains.matVec b
        (Obelisk.Readings.RingChains.shiftMat (Obelisk.Readings.RingChains.ringTI b) 2) w) =
    ((↑b : Rat) - 1) / (2 * (↑b : Rat) - 3) * w (b - 2) - (2 * (↑b : Rat) - 2) / (2 * (↑b : Rat) - 1) * w (b - 1)
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.sensor_TI_plus2

/--
info: 'Obelisk.Readings.RingChains.ring_TE_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ring_TE_cyclic

/--
info: Obelisk.Readings.RingChains.ring_TE_cyclic (b : Nat) (hb : 1 ≤ b) (w : Nat → Rat)
  (hblind :
    ∀ (j : Nat),
      j < b →
        Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
            (Obelisk.Readings.RingChains.iterMat b (Obelisk.Readings.RingChains.ringTE b) j w) =
          0)
  (q : Nat) : q < b → w q = 0
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ring_TE_cyclic

/--
info: 'Obelisk.Readings.RingChains.ring_TI_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ring_TI_cyclic

/--
info: Obelisk.Readings.RingChains.ring_TI_cyclic (b : Nat) (hb : 1 ≤ b) (w : Nat → Rat)
  (hblind :
    ∀ (j : Nat),
      j < b →
        Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
            (Obelisk.Readings.RingChains.iterMat b (Obelisk.Readings.RingChains.ringTI b) j w) =
          0)
  (q : Nat) : q < b → w q = 0
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ring_TI_cyclic

/--
info: @[reducible] def Obelisk.Readings.RingChains.ZPoly : Type :=
List Int
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.ZPoly

/--
info: def Obelisk.Readings.RingChains.zCoeff : Obelisk.Readings.RingChains.ZPoly → Nat → Int :=
fun (x : Obelisk.Readings.RingChains.ZPoly) (x_1 : Nat) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.ZPoly) => Nat → Int) x
    Obelisk.Readings.RingChains.zCoeff._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zCoeff

/--
info: def Obelisk.Readings.RingChains.zAdd : Obelisk.Readings.RingChains.ZPoly →
  Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (x x_1 : Obelisk.Readings.RingChains.ZPoly) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.ZPoly) =>
    Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly) x Obelisk.Readings.RingChains.zAdd._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zAdd

/--
info: def Obelisk.Readings.RingChains.zNeg : Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (p : Obelisk.Readings.RingChains.ZPoly) => List.map (fun (a : Int) => -a) p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zNeg

/--
info: def Obelisk.Readings.RingChains.zSub : Obelisk.Readings.RingChains.ZPoly →
  Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (p q : Obelisk.Readings.RingChains.ZPoly) => Obelisk.Readings.RingChains.zAdd p (Obelisk.Readings.RingChains.zNeg q)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zSub

/--
info: def Obelisk.Readings.RingChains.zScale : Int → Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (c : Int) (p : Obelisk.Readings.RingChains.ZPoly) => List.map (fun (a : Int) => c * a) p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zScale

/--
info: def Obelisk.Readings.RingChains.zMulX : Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (p : Obelisk.Readings.RingChains.ZPoly) => 0 :: p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zMulX

/--
info: def Obelisk.Readings.RingChains.zMul : Obelisk.Readings.RingChains.ZPoly →
  Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (x x_1 : Obelisk.Readings.RingChains.ZPoly) =>
  List.brecOn (motive := fun (x : Obelisk.Readings.RingChains.ZPoly) =>
    Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly) x Obelisk.Readings.RingChains.zMul._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zMul

/--
info: def Obelisk.Readings.RingChains.zToQ : Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.QPoly :=
fun (p : Obelisk.Readings.RingChains.ZPoly) => List.map (fun (a : Int) => (↑a : Rat)) p
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zToQ

/--
info: def Obelisk.Readings.RingChains.sumToZ : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x Obelisk.Readings.RingChains.sumToZ._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.sumToZ

/--
info: def Obelisk.Readings.RingChains.matAE : Nat → Nat → Nat → Rat :=
fun (b : Nat) => Obelisk.Readings.RingChains.shiftMat (Obelisk.Readings.RingChains.ringTE b) 4
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.matAE

/--
info: def Obelisk.Readings.RingChains.matAI : Nat → Nat → Nat → Rat :=
fun (b : Nat) => Obelisk.Readings.RingChains.shiftMat (Obelisk.Readings.RingChains.ringTI b) 4
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.matAI

/--
info: def Obelisk.Readings.RingChains.dAE : Nat → Nat → Rat :=
fun (b r : Nat) => if r = 0 then 1 else if r + 1 = b then -(2 / (2 * (↑b : Rat) - 1)) else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.dAE

/--
info: def Obelisk.Readings.RingChains.lAE : Nat → Rat :=
fun (x : Nat) => 1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.lAE

/--
info: def Obelisk.Readings.RingChains.uAE : Nat → Nat → Rat :=
fun (b r : Nat) => if r + 2 = b then 2 else 1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.uAE

/--
info: def Obelisk.Readings.RingChains.dAI : Nat → Nat → Rat :=
fun (b r : Nat) => if r + 1 = b then 2 / (2 * (↑b : Rat) - 1) else 0
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.dAI

/--
info: def Obelisk.Readings.RingChains.lAI : Nat → Rat :=
fun (c : Nat) => 2 * ((↑c : Rat) + 1) / (2 * (↑c : Rat) + 1)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.lAI

/--
info: def Obelisk.Readings.RingChains.uAI : Nat → Nat → Rat :=
fun (b r : Nat) =>
  if r + 2 = b then 4 * ((↑r : Rat) + 1) / (2 * (↑r : Rat) + 3) else 2 * ((↑r : Rat) + 1) / (2 * (↑r : Rat) + 3)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.uAI

/--
info: def Obelisk.Readings.RingChains.charpolyAE : Nat → Obelisk.Readings.RingChains.QPoly :=
fun (b : Nat) =>
  if b ≤ 1 then [0, 1]
  else
    Obelisk.Readings.RingChains.tridiagPoly (Obelisk.Readings.RingChains.dAE b) Obelisk.Readings.RingChains.lAE
      (Obelisk.Readings.RingChains.uAE b) b
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.charpolyAE

/--
info: def Obelisk.Readings.RingChains.charpolyAI : Nat → Obelisk.Readings.RingChains.QPoly :=
fun (b : Nat) =>
  if b ≤ 1 then [-2, 1]
  else
    Obelisk.Readings.RingChains.tridiagPoly (Obelisk.Readings.RingChains.dAI b) Obelisk.Readings.RingChains.lAI
      (Obelisk.Readings.RingChains.uAI b) b
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.charpolyAI

/--
info: def Obelisk.Readings.RingChains.zPolyEPrefix : Nat → Obelisk.Readings.RingChains.ZPoly :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.RingChains.zPolyEPrefix._f
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zPolyEPrefix

/--
info: def Obelisk.Readings.RingChains.zPolyE : Nat → Obelisk.Readings.RingChains.ZPoly :=
fun (b : Nat) =>
  Obelisk.Readings.RingChains.zSub
    (Obelisk.Readings.RingChains.zAdd
      (Obelisk.Readings.RingChains.zScale (2 * (↑b : Int) - 1)
        (Obelisk.Readings.RingChains.zMulX (Obelisk.Readings.RingChains.zPolyEPrefix (b - 1))))
      (Obelisk.Readings.RingChains.zScale 2 (Obelisk.Readings.RingChains.zPolyEPrefix (b - 1))))
    (Obelisk.Readings.RingChains.zScale (2 * (2 * (↑b : Int) - 1)) (Obelisk.Readings.RingChains.zPolyEPrefix (b - 2)))
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zPolyE

/--
info: def Obelisk.Readings.RingChains.zPolyMIPrefix : Nat → Obelisk.Readings.RingChains.ZPoly :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.RingChains.zPolyMIPrefix._f
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zPolyMIPrefix

/--
info: def Obelisk.Readings.RingChains.zPolyMI : Nat → Obelisk.Readings.RingChains.ZPoly :=
fun (b : Nat) =>
  Obelisk.Readings.RingChains.zSub
    (Obelisk.Readings.RingChains.zSub
      (Obelisk.Readings.RingChains.zScale (2 * (↑b : Int) - 1)
        (Obelisk.Readings.RingChains.zMulX (Obelisk.Readings.RingChains.zPolyMIPrefix (b - 1))))
      (Obelisk.Readings.RingChains.zPolyMIPrefix (b - 1)))
    (Obelisk.Readings.RingChains.zScale (2 * ((↑b : Int) - 1) * ((↑b : Int) - 1))
      (Obelisk.Readings.RingChains.zPolyMIPrefix (b - 2)))
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zPolyMI

/--
info: def Obelisk.Readings.RingChains.zScalePow2 : Nat →
  Obelisk.Readings.RingChains.ZPoly → Obelisk.Readings.RingChains.ZPoly :=
fun (b : Nat) (p : Obelisk.Readings.RingChains.ZPoly) =>
  List.map (fun (k : Nat) => 2 ^ (b - k) * Obelisk.Readings.RingChains.zCoeff p k) (List.range (b + 1))
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zScalePow2

/--
info: def Obelisk.Readings.RingChains.zPolyI : Nat → Obelisk.Readings.RingChains.ZPoly :=
fun (b : Nat) => Obelisk.Readings.RingChains.zScalePow2 b (Obelisk.Readings.RingChains.zPolyMI b)
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.zPolyI

/--
info: def Obelisk.Readings.RingChains.oddProd : Nat → Int :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.RingChains.oddProd._f
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.oddProd

/--
info: def Obelisk.Readings.RingChains.qShift : Nat → Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly :=
fun (x : Nat) (x_1 : Obelisk.Readings.RingChains.QPoly) =>
  Nat.brecOn (motive := fun (x : Nat) => Obelisk.Readings.RingChains.QPoly → Obelisk.Readings.RingChains.QPoly) x
    Obelisk.Readings.RingChains.qShift._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.RingChains.qShift

/--
info: 'Obelisk.Readings.RingChains.ring_charpoly_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ring_charpoly_coprime

/--
info: Obelisk.Readings.RingChains.ring_charpoly_coprime (b : Nat) (hb : 1 ≤ b) :
  ∃ (U : Obelisk.Readings.RingChains.QPoly),
    ∃ (V : Obelisk.Readings.RingChains.QPoly),
      Obelisk.Readings.RingChains.qEq
        (Obelisk.Readings.RingChains.qAdd
          (Obelisk.Readings.RingChains.qMul U (Obelisk.Readings.RingChains.charpolyAE b))
          (Obelisk.Readings.RingChains.qMul V (Obelisk.Readings.RingChains.charpolyAI b)))
        [1]
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ring_charpoly_coprime

/--
info: 'Obelisk.Readings.RingChains.ring_pair_observable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.RingChains.ring_pair_observable

/--
info: Obelisk.Readings.RingChains.ring_pair_observable (b : Nat) (hb : 1 ≤ b) (wE wI : Nat → Rat)
  (hblind :
    ∀ (j : Nat),
      j < 2 * b →
        Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
              (Obelisk.Readings.RingChains.iterMat b (Obelisk.Readings.RingChains.ringTE b) j wE) +
            Obelisk.Readings.RingChains.dot b (Obelisk.Readings.RingChains.ringSensor b)
              (Obelisk.Readings.RingChains.iterMat b (Obelisk.Readings.RingChains.ringTI b) j wI) =
          0)
  (q : Nat) : q < b → wE q = 0 ∧ wI q = 0
-/
#guard_msgs in
#check Obelisk.Readings.RingChains.ring_pair_observable
