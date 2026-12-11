import ObeliskV6.Analysis.Information.EightEndpointJointRecord

/-! # Guard entries for `ObeliskV6.Analysis.Information.EightEndpointJointRecord`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.EightEndpointJointRecord — `ObeliskV6/Analysis/Information/EightEndpointJointRecord.lean` -/

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 : Fin 8 → Bool :=
fun (x : Fin 8) => decide (4 ≤ (↑x : ℕ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 : Fin 8 → Bool :=
fun (x : Fin 8) => decide ((↑x : ℕ) / 2 % 2 = 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 : Fin 8 → Bool :=
fun (x : Fin 8) => decide ((↑x : ℕ) % 2 = 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI : Matrix Bool Bool ℂ :=
fun (a b : Bool) => if a = b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pX : Matrix Bool Bool ℂ :=
fun (a b : Bool) => if (!a) = b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pX

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pY : Matrix Bool Bool ℂ :=
fun (a b : Bool) => if (!a) = b then if a = true then Complex.I else -Complex.I else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pY

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ : Matrix Bool Bool ℂ :=
fun (a b : Bool) => if a = b then if a = true then -1 else 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3 : Matrix Bool Bool ℂ →
  Matrix Bool Bool ℂ → Matrix Bool Bool ℂ → Matrix (Fin 8) (Fin 8) ℂ :=
fun (A B C : Matrix Bool Bool ℂ) (x y : Fin 8) =>
  A (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x)
        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 y) *
      B (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x)
        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 y) *
    C (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 x)
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 y)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGen : Fin 7 → Matrix (Fin 8) (Fin 8) ℂ :=
fun (x : Fin 7) =>
  match x with
  | ⟨0, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pX
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
  | ⟨1, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pY
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
  | ⟨2, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pX
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
  | ⟨3, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pY
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pI
  | ⟨4, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pX
  | ⟨5, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pY
  | ⟨6, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGen

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.hermPhase : ℕ → ℂ :=
fun (k : ℕ) => Complex.I ^ (k * (k - 1) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.hermPhase

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProd : List (Fin 7) → Matrix (Fin 8) (Fin 8) ℂ :=
fun (x : List (Fin 7)) => List.brecOn x ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProd._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProd

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.monomialOp : Finset (Fin 7) → Matrix (Fin 8) (Fin 8) ℂ :=
fun (S : Finset (Fin 7)) =>
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.hermPhase S.card •
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProd
      (List.filter (fun (x : Fin 7) => decide (x ∈ S)) (List.finRange 7))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.monomialOp

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairSubset : Fin 8 → Fin 8 → Finset (Fin 7) :=
fun (a b : Fin 8) =>
  if hb : (↑b : ℕ) < 7 then if ha : (↑a : ℕ) < 7 then {⟨(↑a : ℕ), ha⟩, ⟨(↑b : ℕ), hb⟩} else ∅
  else if ha : (↑a : ℕ) < 7 then {⟨(↑a : ℕ), ha⟩} else ∅
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairSubset

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairParity : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℂ :=
fun (a b : Fin 8) =>
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.monomialOp
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairSubset a b)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairParity

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.quarticQ : Matrix (Fin 8) (Fin 8) ℂ :=
ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairParity 0 1 *
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairParity 2 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.quarticQ

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.diagQSign : Fin 8 → ℂ :=
fun (x : Fin 8) => if (↑x : ℕ) = 0 ∨ (↑x : ℕ) = 1 ∨ (↑x : ℕ) = 6 ∨ (↑x : ℕ) = 7 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.diagQSign

/--
info: structure ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.re : ℤ
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.im : ℤ
constructor:
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.mk (re im : ℤ) :
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
{ re := 0, im := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
{ re := 1, im := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
{ re := 0, im := 1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.add : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (z w : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => { re := z.re + w.re, im := z.im + w.im }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.add

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.neg : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (z : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => { re := -z.re, im := -z.im }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.neg

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.mul : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (z w : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) =>
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.mul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.star : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (z : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => { re := z.re, im := -z.im }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.star

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.pow : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ℕ → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (x : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) (x_1 : ℕ) =>
  Nat.brecOn (motive := fun (x : ℕ) =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi)
    x_1 ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.pow._f x
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.pow

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ℂ :=
fun (z : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => (↑z.re : ℂ) + (↑z.im : ℂ) * Complex.I
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_zero

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_zero :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero.toComplex = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_zero

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_one

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_one :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.toComplex = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_one

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_I

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_I :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.toComplex = Complex.I
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_I

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_add

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_add
  (z w : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) : (z.add w).toComplex = z.toComplex + w.toComplex
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_add

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_mul

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_mul
  (z w : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) : (z.mul w).toComplex = z.toComplex * w.toComplex
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_mul

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_star' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_star

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_star
  (z : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) : z.star.toComplex = star z.toComplex
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_star

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_pow

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_pow
  (z : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) (n : ℕ) : (z.pow n).toComplex = z.toComplex ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_pow

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_inj

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_inj
  {z w : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi} (h : z.toComplex = w.toComplex) : z = w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.toComplex_inj

/--
info: @[reducible] def ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi : Type :=
Fin 8 → Fin 8 → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (i j : Fin 8) =>
  if i = j then ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Zero : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (x x_1 : Fin 8) => ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Zero

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Add : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) (i j : Fin 8) => (A i j).add (B i j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Add

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Smul : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (c : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi)
    (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) (i j : Fin 8) =>
  c.mul (A i j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Smul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) (i j : Fin 8) => (A j i).star
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) (i j : Fin 8) =>
  List.foldr
    (fun (k : Fin 8) (acc : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) =>
      ((A i k).mul (B k j)).add acc)
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) =>
  List.foldr (fun (i : Fin 8) (acc : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => (A i i).add acc)
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  Matrix (Fin 8) (Fin 8) ℂ :=
fun (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) (i j : Fin 8) => (A i j).toComplex
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.list_finRange_foldr_toComplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.list_finRange_foldr_toComplex

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.list_finRange_foldr_toComplex
  (f : Fin 8 → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) :
  (List.foldr (fun (k : Fin 8) (acc : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) => (f k).add acc)
        ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)).toComplex =
    ∑ k : Fin 8, (f k).toComplex
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.list_finRange_foldr_toComplex

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_id

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_id :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_id

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_zero

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_zero :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Zero =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_zero

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_smul

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_smul
  (c : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi)
  (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Smul c A) =
    c.toComplex • ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_smul

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_conjT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_conjT

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_conjT
  (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT A) =
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex A).conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_conjT

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_mul

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_mul
  (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul A B) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex A *
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_mul

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_trace

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_trace
  (A : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) :
  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace A).toComplex =
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex A).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex_trace

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) =>
  List.foldr
    (fun (i : Fin 8) (acc1 : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) =>
      (List.foldr
            (fun (j : Fin 8) (acc2 : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) =>
              ((A i j).star.mul (B i j)).add acc2)
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)).add
        acc1)
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner_eq_trace_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner_eq_trace_mul

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner_eq_trace_mul
  (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner A B =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT A) B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8HSInner_eq_trace_mul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi : Bool →
  Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (a b : Bool) =>
  if a = b then ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pXQi : Bool →
  Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (a b : Bool) =>
  if (!a) = b then ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pXQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pYQi : Bool →
  Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (a b : Bool) =>
  if (!a) = b then
    if a = true then ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I
    else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.neg
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pYQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi : Bool →
  Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (a b : Bool) =>
  if a = b then
    if a = true then ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
    else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi : (Bool →
    Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) →
  (Bool → Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) →
    (Bool → Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) →
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (A B C : Bool → Bool → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) (x y : Fin 8) =>
  ((A (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x)
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 y)).mul
        (B (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x)
          (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 y))).mul
    (C (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 x)
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 y))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi : Fin 7 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (x : Fin 7) =>
  match x with
  | ⟨0, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pXQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
  | ⟨1, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pYQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
  | ⟨2, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pXQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
  | ⟨3, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pYQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pIQi
  | ⟨4, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pXQi
  | ⟨5, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pYQi
  | ⟨6, isLt⟩ =>
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.kron3Qi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.pZQi
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdQi : List (Fin 7) →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (x : List (Fin 7)) => List.brecOn x ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdQi._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList : Fin 128 → List (Fin 7) :=
fun (mask : Fin 128) => List.filter (fun (i : Fin 7) => (↑mask : ℕ) >>> (↑i : ℕ) % 2 == 1) (List.finRange 7)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi : Fin 128 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (mask : Fin 128) =>
  have L := ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList mask;
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Smul
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.pow (L.length * (L.length - 1) / 2))
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdQi L)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi_relations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi_relations

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi_relations :
  ((List.finRange 7).all fun (a : Fin 7) =>
        decide
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a) =
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a) &&
          decide
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a)
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a) =
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id)) =
      true ∧
    ((List.finRange 7).all fun (a : Fin 7) =>
        (List.finRange 7).all fun (b : Fin 7) =>
          if a = b then true
          else
            decide
              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Add
                  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a)
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi b))
                  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi b)
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a)) =
                ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Zero)) =
      true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi_relations

/--
info: structure ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8.perm : Fin 8 → Fin 8
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8.phase : Fin 8 →
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi
constructor:
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8.mk (perm : Fin 8 → Fin 8)
    (phase : Fin 8 → ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) :
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (S : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) (i j : Fin 8) =>
  if S.perm i = j then S.phase i else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Id : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
{ perm := id, phase := fun (x : Fin 8) => ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Id

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Smul : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
fun (c : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi)
    (S : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) =>
  { perm := S.perm, phase := fun (i : Fin 8) => c.mul (S.phase i) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Smul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 →
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
fun (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) =>
  { perm := fun (i : Fin 8) => B.perm (A.perm i), phase := fun (i : Fin 8) => (A.phase i).mul (B.phase (A.perm i)) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Trace : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi :=
fun (S : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) =>
  List.foldr
    (fun (i : Fin 8) (acc : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi) =>
      (if S.perm i = i then S.phase i else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero).add acc)
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero (List.finRange 8)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Trace

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_id_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_id_eq

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_id_eq :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Id =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_id_eq

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_smul_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_smul_eq

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_smul_eq
  (c : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi)
  (S : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Smul c S) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Smul c
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat S)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_smul_eq

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_mul_eq

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_mul_eq
  (A B : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul A B) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat A)
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_mul_eq

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_trace_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_trace_eq

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_trace_eq
  (S : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Trace S =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat S)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8_trace_eq

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse : Fin 7 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
fun (x : Fin 7) =>
  match x with
  | ⟨0, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 4, ⋯⟩,
      phase := fun (x : Fin 8) => ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one }
  | ⟨1, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 4, ⋯⟩,
      phase := fun (x : Fin 8) =>
        if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I
        else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.neg }
  | ⟨2, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 2, ⋯⟩,
      phase := fun (x : Fin 8) =>
        if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
        else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one }
  | ⟨3, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 2, ⋯⟩,
      phase := fun (x : Fin 8) =>
        (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
            else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one).mul
          (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x = true then
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I
          else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.neg) }
  | ⟨4, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 1, ⋯⟩,
      phase := fun (x : Fin 8) =>
        (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
            else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one).mul
          (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x = true then
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
          else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one) }
  | ⟨5, isLt⟩ =>
    { perm := fun (x : Fin 8) => ⟨(↑x : ℕ) ^^^ 1, ⋯⟩,
      phase := fun (x : Fin 8) =>
        ((if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
                  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
                else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one).mul
              (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x = true then
                ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
              else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one)).mul
          (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 x = true then
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I
          else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.neg) }
  | ⟨6, isLt⟩ =>
    { perm := id,
      phase := fun (x : Fin 8) =>
        ((if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit2 x = true then
                  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
                else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one).mul
              (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit1 x = true then
                ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
              else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one)).mul
          (if ObeliskV6.Analysis.Information.EightEndpointJointRecord.bit0 x = true then
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
          else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_eq

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_eq :
  ((List.finRange 7).all fun (a : Fin 7) =>
      (List.finRange 8).all fun (i : Fin 8) =>
        (List.finRange 8).all fun (j : Fin 8) =>
          decide
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse a) i j =
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a i j)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_eq

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_toMat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_toMat

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_toMat (a : Fin 7) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse a) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenQi a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.cliffGenSparse_toMat

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse : List (Fin 7) →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
fun (x : List (Fin 7)) => List.brecOn x ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse_toMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse_toMat

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse_toMat (L : List (Fin 7)) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse L) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdQi L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse_toMat

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse : Fin 128 →
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.Sparse8 :=
fun (mask : Fin 128) =>
  have L := ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList mask;
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Smul
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.I.pow (L.length * (L.length - 1) / 2))
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.listProdSparse L)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse_toMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse_toMat

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse_toMat (mask : Fin 128) :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse mask) =
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi mask
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse_toMat

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.isBasisMask : Fin 128 → Bool :=
fun (m : Fin 128) =>
  have k := (ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList m).length;
  k == 0 || k == 1 || k == 2 || k == 4
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.isBasisMask

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64 : List (Fin 128) :=
List.filter ObeliskV6.Analysis.Information.EightEndpointJointRecord.isBasisMask (List.finRange 128)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_herm_involution_qi' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_herm_involution_qi

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_herm_involution_qi :
  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64.all fun (m1 : Fin 128) =>
      (List.finRange 8).all fun (i : Fin 8) =>
        (List.finRange 8).all fun (j : Fin 8) =>
          decide
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
                  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1))
                i j =
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8ToMat
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1) i j)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_herm_involution_qi

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_orthogonality_qi' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_orthogonality_qi

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_orthogonality_qi :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64.length = 64 ∧
    (List.filter
            (fun (m : Fin 128) => (ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList m).length == 0)
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64).length =
        1 ∧
      (List.filter
              (fun (m : Fin 128) =>
                have k := (ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList m).length;
                k == 1 || k == 2)
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64).length =
          28 ∧
        (List.filter
                (fun (m : Fin 128) =>
                  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList m).length == 4)
                ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64).length =
            35 ∧
          (ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64.all fun (m1 : Fin 128) =>
              ((List.finRange 8).all fun (i : Fin 8) =>
                  decide
                      ((ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul
                              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)
                              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)).perm
                          i =
                        i) &&
                    decide
                      ((ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul
                              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)
                              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)).phase
                          i =
                        ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one)) &&
                ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64.all fun (m2 : Fin 128) =>
                  if m1 = m2 then
                    decide
                      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Trace
                          (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul
                            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)
                            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m2)) =
                        { re := 8, im := 0 })
                  else
                    decide
                      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Trace
                          (ObeliskV6.Analysis.Information.EightEndpointJointRecord.sparse8Mul
                            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m1)
                            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoSparse m2)) =
                        ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero)) =
            true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_64_orthogonality_qi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairMasks28 : List (Fin 128) :=
List.filter
  (fun (m : Fin 128) =>
    have k := (ObeliskV6.Analysis.Information.EightEndpointJointRecord.maskToList m).length;
    k == 1 || k == 2)
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairMasks28

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi
    ⟨3, ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi._proof_1⟩)
  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi
    ⟨12, ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi._proof_2⟩)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.diagQMatQi : ObeliskV6.Analysis.Information.EightEndpointJointRecord.Mat8Qi :=
fun (i j : Fin 8) =>
  if i = j then
    if (↑i : ℕ) = 0 ∨ (↑i : ℕ) = 1 ∨ (↑i : ℕ) = 6 ∨ (↑i : ℕ) = 7 then
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one
    else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.one.neg
  else ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.diagQMatQi

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_Q_and_pair_blindness_qi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_Q_and_pair_blindness_qi

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_Q_and_pair_blindness_qi :
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi =
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.diagQMatQi ∧
    ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ConjT
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi =
        ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi ∧
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi =
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Id ∧
        ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi =
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero ∧
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi ⟨3, ⋯⟩)
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi ⟨12, ⋯⟩) =
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi ⟨12, ⋯⟩)
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi ⟨3, ⋯⟩) ∧
            (ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairMasks28.all fun (m : Fin 128) =>
                decide
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace
                        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi m) =
                      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero) &&
                  decide
                    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Trace
                        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8Mul
                          ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi
                          (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi m)) =
                      ObeliskV6.Analysis.Information.EightEndpointJointRecord.Qi.zero)) =
              true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_Q_and_pair_blindness_qi

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ :=
fun (i : Fin 64) =>
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisMasks64.getD (↑i : ℕ)
        ⟨0, ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64._proof_1⟩))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairOp28 : Fin 28 → Matrix (Fin 8) (Fin 8) ℂ :=
fun (i : Fin 28) =>
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.monoQi
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairMasks28.getD (↑i : ℕ)
        ⟨0, ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64._proof_1⟩))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairOp28

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ : Matrix (Fin 8) (Fin 8) ℂ :=
ObeliskV6.Analysis.Information.EightEndpointJointRecord.mat8ToComplex
  ObeliskV6.Analysis.Information.EightEndpointJointRecord.qQi
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus : ℝ → Matrix (Fin 8) (Fin 8) ℂ :=
fun (lam : ℝ) => (1 / 8) • (1 + (↑lam : ℂ) • ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus

/--
info: def ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus : ℝ → Matrix (Fin 8) (Fin 8) ℂ :=
fun (lam : ℝ) => (1 / 8) • (1 - (↑lam : ℂ) • ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64_orthonormal_and_spanning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64_orthonormal_and_spanning

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64_orthonormal_and_spanning :
  (∀ (i : Fin 64),
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 i).conjTranspose =
          ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 i ∧
        ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 i *
            ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 i =
          1) ∧
    (∀ (i j : Fin 64),
        ((ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 i).conjTranspose *
              ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64 j).trace =
          if i = j then 8 else 0) ∧
      LinearIndependent ℂ ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.basisOp64_orthonormal_and_spanning

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_pair_blind_joint_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_pair_blind_joint_separates

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_pair_blind_joint_separates (lam : ℝ)
  (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam).conjTranspose =
      ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam ∧
    (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam).conjTranspose =
        ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam ∧
      (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam).trace = 1 ∧
        (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam).trace = 1 ∧
          (∀ (x : Fin 8),
              0 ≤ (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam x x).re ∧
                0 ≤ (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam x x).re) ∧
            (∀ (k : Fin 28),
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam *
                        ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairOp28 k).trace =
                    0 ∧
                  (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam *
                        ObeliskV6.Analysis.Information.EightEndpointJointRecord.pairOp28 k).trace =
                    0) ∧
              (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoPlus lam *
                      ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ).trace =
                  (↑lam : ℂ) ∧
                (ObeliskV6.Analysis.Information.EightEndpointJointRecord.rhoMinus lam *
                      ObeliskV6.Analysis.Information.EightEndpointJointRecord.matQ).trace =
                  -(↑lam : ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.eight_endpoint_pair_blind_joint_separates

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.braidPermWord_preserves_pair' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.braidPermWord_preserves_pair

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.braidPermWord_preserves_pair {m : ℕ}
  (σ : Equiv.Perm (Fin (2 * m))) (S : Finset (Fin (2 * m))) (hcard : S.card = 2) :
  (Finset.map (Equiv.toEmbedding σ) S).card = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.braidPermWord_preserves_pair

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.evenSubsets_card_eq_four_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.evenSubsets_card_eq_four_pow

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.evenSubsets_card_eq_four_pow {m : ℕ} (hm : 1 ≤ m) :
  {S : Finset (Fin (2 * m - 1)) | Even S.card}.card = 4 ^ (m - 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.evenSubsets_card_eq_four_pow

/--
info: 'ObeliskV6.Analysis.Information.EightEndpointJointRecord.even_subset_perm_to_adjacent_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EightEndpointJointRecord.even_subset_perm_to_adjacent_pairs

/--
info: ObeliskV6.Analysis.Information.EightEndpointJointRecord.even_subset_perm_to_adjacent_pairs {m r : ℕ}
  (S : Finset (Fin (2 * m))) (hcard : S.card = 2 * r) :
  have target := {i : Fin (2 * m) | (↑i : ℕ) < 2 * r};
  ∃ (σ : Equiv.Perm (Fin (2 * m))), Finset.map (Equiv.toEmbedding σ) S = target
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EightEndpointJointRecord.even_subset_perm_to_adjacent_pairs
