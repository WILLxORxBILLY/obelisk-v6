import Obelisk.Readings.ConeSpectralPBH

/-! # Guard entries for `Obelisk.Readings.ConeSpectralPBH`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ConeSpectralPBH — `Obelisk/Readings/ConeSpectralPBH.lean` -/

/--
info: def Obelisk.Readings.ConeSpectralPBH.sheetE_Vec : (Nat → Nat → Rat) → Obelisk.Readings.ProductChannel.Vec :=
fun (u : Nat → Nat → Rat) (s : Obelisk.Readings.ProductChannel.Side) (p q : Nat) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E => u p q
  | Obelisk.Readings.ProductChannel.Side.I => 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.sheetE_Vec

/--
info: def Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec : (Nat → Nat → Rat) → Obelisk.Readings.ProductChannel.Vec :=
fun (u : Nat → Nat → Rat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E => 0
  | Obelisk.Readings.ProductChannel.Side.I => u j i
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec

/--
info: def Obelisk.Readings.ConeSpectralPBH.coneDE : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (u : Nat → Nat → Rat) (k : Nat) =>
  Obelisk.Readings.Observability.coneD n (Obelisk.Readings.ConeSpectralPBH.sheetE_Vec u) k
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.coneDE

/--
info: def Obelisk.Readings.ConeSpectralPBH.coneDIT : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (u : Nat → Nat → Rat) (k : Nat) =>
  Obelisk.Readings.Observability.coneD n (Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec u) k
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.coneDIT

/--
info: 'Obelisk.Readings.ConeSpectralPBH.finePooled_sheetE_Vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.finePooled_sheetE_Vec

/--
info: Obelisk.Readings.ConeSpectralPBH.finePooled_sheetE_Vec (n : Nat) (u : Nat → Nat → Rat) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ConeSpectralPBH.sheetE_Vec u) k =
    Obelisk.Readings.ConeReductions.triP (1 / 2) n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.finePooled_sheetE_Vec

/--
info: 'Obelisk.Readings.ConeSpectralPBH.finePooled_sheetIT_Vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.finePooled_sheetIT_Vec

/--
info: Obelisk.Readings.ConeSpectralPBH.finePooled_sheetIT_Vec (n : Nat) (u : Nat → Nat → Rat) (k : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec u) k =
    Obelisk.Readings.ConeReductions.triP (1 / 2) n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.finePooled_sheetIT_Vec

/--
info: 'Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_E

/--
info: Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_E (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (p q : Nat)
  (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.ConeSpectralPBH.sheetE_Vec u)
      Obelisk.Readings.ProductChannel.Side.E p q =
    Obelisk.Readings.ConeReductions.sheetLE n u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_E

/--
info: 'Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_I

/--
info: Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_I (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) :
  Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.ConeSpectralPBH.sheetE_Vec u)
      Obelisk.Readings.ProductChannel.Side.I p q =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.L0_sheetE_Vec_I

/--
info: 'Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_I

/--
info: Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_I (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (p q : Nat)
  (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec u)
      Obelisk.Readings.ProductChannel.Side.I q p =
    Obelisk.Readings.ConeReductions.sheetLIT n u p q
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_I

/--
info: 'Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_E

/--
info: Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_E (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) :
  Obelisk.Readings.ProductChannel.L0 true n (Obelisk.Readings.ConeSpectralPBH.sheetIT_Vec u)
      Obelisk.Readings.ProductChannel.Side.E p q =
    0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.L0_sheetIT_Vec_E

/--
info: 'Obelisk.Readings.ConeSpectralPBH.triP_sheetLE_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.triP_sheetLE_decomp

/--
info: Obelisk.Readings.ConeSpectralPBH.triP_sheetLE_decomp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (k : Nat) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.sheetLE n u) k =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ConeReductions.triP (1 / 2) n u) k +
      Obelisk.Readings.ConeSpectralPBH.coneDE n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.triP_sheetLE_decomp

/--
info: 'Obelisk.Readings.ConeSpectralPBH.triP_sheetLIT_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.triP_sheetLIT_decomp

/--
info: Obelisk.Readings.ConeSpectralPBH.triP_sheetLIT_decomp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (k : Nat) :
  Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeReductions.sheetLIT n u) k =
    Obelisk.Readings.ProductChannel.K1D false n (Obelisk.Readings.ConeReductions.triP (1 / 2) n u) k +
      Obelisk.Readings.ConeSpectralPBH.coneDIT n u k
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.triP_sheetLIT_decomp

/--
info: def Obelisk.Readings.ConeSpectralPBH.schurLift : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (vI : Nat → Nat → Rat) (p q : Nat) =>
  if p + 1 = n then -Obelisk.Readings.ConeReductions.POInvApply n (Obelisk.Readings.ConeReductions.triPI (1 / 2) n vI) q
  else vI p q
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.schurLift

/--
info: 'Obelisk.Readings.ConeSpectralPBH.triP_schurLift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.triP_schurLift_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.triP_schurLift_zero (n : Nat) (hn : 1 ≤ n) (vI : Nat → Nat → Rat) (k : Nat)
  (hk : k < n) : Obelisk.Readings.ConeReductions.triP (1 / 2) n (Obelisk.Readings.ConeSpectralPBH.schurLift n vI) k = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.triP_schurLift_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LE

/--
info: Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LE (n : Nat) (hn : 2 ≤ n) (vI : Nat → Nat → Rat) (lam : Rat)
  (hS :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inIntTri n p q →
        Obelisk.Readings.ConeReductions.schurOp (1 / 2) n (Obelisk.Readings.ConeReductions.sheetLEKernel n) vI p q =
          lam * vI p q) :
  have v := Obelisk.Readings.ConeSpectralPBH.schurLift n vI;
  (∀ (k : Nat),
      k < n →
        Obelisk.Readings.ConeReductions.POApply (1 / 2) n
            (fun (j : Nat) => Obelisk.Readings.ConeReductions.sheetLE n v (n - 1) j - lam * v (n - 1) j) k =
          Obelisk.Readings.ConeSpectralPBH.coneDE n v k) ∧
    ((∀ (p q : Nat),
        Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLE n v p q = lam * v p q) ↔
      ∀ (k : Nat), k < n → Obelisk.Readings.ConeSpectralPBH.coneDE n v k = 0)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LE

/--
info: 'Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LIT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LIT

/--
info: Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LIT (n : Nat) (hn : 2 ≤ n) (vI : Nat → Nat → Rat) (lam : Rat)
  (hS :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inIntTri n p q →
        Obelisk.Readings.ConeReductions.schurOp (1 / 2) n (Obelisk.Readings.ConeReductions.sheetLITKernel n) vI p q =
          lam * vI p q) :
  have v := Obelisk.Readings.ConeSpectralPBH.schurLift n vI;
  (∀ (k : Nat),
      k < n →
        Obelisk.Readings.ConeReductions.POApply (1 / 2) n
            (fun (j : Nat) => Obelisk.Readings.ConeReductions.sheetLIT n v (n - 1) j - lam * v (n - 1) j) k =
          Obelisk.Readings.ConeSpectralPBH.coneDIT n v k) ∧
    ((∀ (p q : Nat),
        Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLIT n v p q = lam * v p q) ↔
      ∀ (k : Nat), k < n → Obelisk.Readings.ConeSpectralPBH.coneDIT n v k = 0)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.schur_outer_defect_compat_LIT

/--
info: 'Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDE_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDE_density

/--
info: Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDE_density (n : Nat) (hn : 2 ≤ n) (u : Nat → Nat → Rat) (j : Nat)
  (hj : j + 1 < n) :
  have x := fun (p q : Nat) => u p q / Obelisk.Readings.ConeReductions.volE n p q;
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.ConeSpectralPBH.coneDE n u) j =
    (Obelisk.sumTo (j + 1) fun (q : Nat) => x j q + x (j + 1) q) / (↑(4 * n) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDE_density

/--
info: 'Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDIT_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDIT_density

/--
info: Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDIT_density (n : Nat) (hn : 2 ≤ n) (u : Nat → Nat → Rat) (j : Nat)
  (hj : j + 1 < n) :
  have y := fun (p q : Nat) => u p q / Obelisk.Readings.ConeReductions.volIT n p q;
  Obelisk.Readings.Observability.bondCoord (Obelisk.Readings.ConeSpectralPBH.coneDIT n u) j =
    (Obelisk.Readings.ProductChannel.sumRange (j + 1) (n - (j + 1)) fun (p : Nat) => y p j + y p (j + 1)) /
      (↑(4 * n) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.bondCoord_coneDIT_density

/--
info: def Obelisk.Readings.ConeSpectralPBH.RatHom.id : Obelisk.Readings.ConeSpectralPBH.RatHom Rat :=
{ toFun := fun (x : Rat) => x, map_zero := Obelisk.Readings.ConeSpectralPBH.RatHom.id._proof_1,
  map_one := Obelisk.Readings.ConeSpectralPBH.RatHom.id._proof_2,
  map_add := Obelisk.Readings.ConeSpectralPBH.RatHom.id._proof_3,
  map_mul := Obelisk.Readings.ConeSpectralPBH.RatHom.id._proof_4 }
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.RatHom.id

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_neg

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_neg {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (a : Rat) : φ.toFun (-a) = -φ.toFun a
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_neg

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_sub

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_sub {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (a b : Rat) : φ.toFun (a - b) = φ.toFun a - φ.toFun b
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_sub

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_half

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_half {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) : φ.toFun 2 * φ.toFun (1 / 2) = 1
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_half

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.mul_inv_cancel

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.mul_inv_cancel {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (r : Rat) (hr : r ≠ 0) : φ.toFun r * φ.toFun (1 / r) = 1
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.mul_inv_cancel

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.reg_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.reg_of_ne_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.reg_of_ne_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (r : Rat) (hr : r ≠ 0) (x : α) (hx : φ.toFun r * x = 0) : x = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.reg_of_ne_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTo

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTo {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (m : Nat) (f : Nat → Rat) :
  φ.toFun (Obelisk.sumTo m f) = Obelisk.Readings.ConeReductions.sumToG m fun (i : Nat) => φ.toFun (f i)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTo

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumRange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumRange

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumRange {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (a len : Nat) (f : Nat → Rat) :
  φ.toFun (Obelisk.Readings.ProductChannel.sumRange a len f) =
    Obelisk.Readings.ConeReductions.sumToG len fun (i : Nat) => φ.toFun (f (a + i))
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumRange

/--
info: 'Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTri

/--
info: Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTri {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (f : Nat → Nat → Rat) :
  φ.toFun (Obelisk.Readings.ConeReductions.sumTri n f) =
    Obelisk.Readings.ConeReductions.sumTri n fun (p q : Nat) => φ.toFun (f p q)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.RatHom.map_sumTri

/--
info: def Obelisk.Readings.ConeSpectralPBH.sumRangeG : {α : Type} → [Lean.Grind.CommRing α] → Nat → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a len : Nat) (f : Nat → α) =>
  Obelisk.Readings.ConeReductions.sumToG len fun (i : Nat) => f (a + i)
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.sumRangeG

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sumRangeG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sumRangeG_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sumRangeG_zero {α : Type} [Lean.Grind.CommRing α] (a len : Nat) (f : Nat → α)
  (h : ∀ (i : Nat), a ≤ i → i < a + len → f i = 0) : Obelisk.Readings.ConeSpectralPBH.sumRangeG a len f = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sumRangeG_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sumRangeG_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sumRangeG_congr

/--
info: Obelisk.Readings.ConeSpectralPBH.sumRangeG_congr {α : Type} [Lean.Grind.CommRing α] (a len : Nat) (f g : Nat → α)
  (h : ∀ (i : Nat), a ≤ i → i < a + len → f i = g i) :
  Obelisk.Readings.ConeSpectralPBH.sumRangeG a len f = Obelisk.Readings.ConeSpectralPBH.sumRangeG a len g
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sumRangeG_congr

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sumRangeG_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sumRangeG_single

/--
info: Obelisk.Readings.ConeSpectralPBH.sumRangeG_single {α : Type} [Lean.Grind.CommRing α] (a len k : Nat) (f : Nat → α)
  (hlo : a ≤ k) (hhi : k < a + len) (hz : ∀ (i : Nat), a ≤ i → i < a + len → i ≠ k → f i = 0) :
  Obelisk.Readings.ConeSpectralPBH.sumRangeG a len f = f k
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sumRangeG_single

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sumToG_split_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sumToG_split_add

/--
info: Obelisk.Readings.ConeSpectralPBH.sumToG_split_add {α : Type} [Lean.Grind.CommRing α] (a b : Nat) (f : Nat → α) :
  Obelisk.Readings.ConeReductions.sumToG (a + b) f =
    Obelisk.Readings.ConeReductions.sumToG a f + Obelisk.Readings.ConeSpectralPBH.sumRangeG a b f
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sumToG_split_add

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sumToG_split_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sumToG_split_at

/--
info: Obelisk.Readings.ConeSpectralPBH.sumToG_split_at {α : Type} [Lean.Grind.CommRing α] (m k : Nat) (hk : k ≤ m)
  (f : Nat → α) :
  Obelisk.Readings.ConeReductions.sumToG m f =
    Obelisk.Readings.ConeReductions.sumToG k f + Obelisk.Readings.ConeSpectralPBH.sumRangeG k (m - k) f
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sumToG_split_at

/--
info: def Obelisk.Readings.ConeSpectralPBH.triBasis : Nat → Nat → Nat → Nat → Rat :=
fun (a b p q : Nat) => if p = a ∧ q = b then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.triBasis

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_eigen_density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_eigen_density_eq

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_eigen_density_eq {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (p q : Nat) (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  have x := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b);
  (if p = q then φ.toFun (1 / 2) else 1) * φ.toFun (↑(2 * p + 1) : Rat) * lam * x p q =
    (((if p + 1 < n then φ.toFun (↑(2 * (p + 1)) : Rat) * (x (p + 1) q - x p q) else 0) +
          if q < p then φ.toFun (↑(2 * p) : Rat) * (x (p - 1) q - x p q) else 0) +
        if q + 1 ≤ p then φ.toFun (↑(2 * p + 1) : Rat) * (x p (q + 1) - x p q) else 0) +
      if 0 < q then φ.toFun (↑(2 * p + 1) : Rat) * (x p (q - 1) - x p q) else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_eigen_density_eq

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_eigen_density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_eigen_density_eq

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_eigen_density_eq {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (p q : Nat) (hpq : Obelisk.Readings.ConeReductions.inTri n p q) :
  have y := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b);
  (if p = q then φ.toFun (1 / 2) else 1) * φ.toFun (↑(2 * q + 1) : Rat) * lam * y p q =
    (((if p + 1 < n then φ.toFun (↑(2 * q + 1) : Rat) * (y (p + 1) q - y p q) else 0) +
          if q < p then φ.toFun (↑(2 * q + 1) : Rat) * (y (p - 1) q - y p q) else 0) +
        if q + 1 ≤ p then φ.toFun (↑(2 * (q + 1)) : Rat) * (y p (q + 1) - y p q) else 0) +
      if 0 < q then φ.toFun (↑(2 * q) : Rat) * (y p (q - 1) - y p q) else 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_eigen_density_eq

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_defect_density_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_defect_density_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_defect_density_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n) :
  have x := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b);
  (Obelisk.Readings.ConeReductions.sumToG (j + 1) fun (q : Nat) => x j q + x (j + 1) q) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_defect_density_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_defect_density_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_defect_density_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_defect_density_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n) :
  have y := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b);
  (Obelisk.Readings.ConeSpectralPBH.sumRangeG (j + 1) (n - (j + 1)) fun (p : Nat) => y p j + y p (j + 1)) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_defect_density_zero

/--
info: def Obelisk.Readings.ConeSpectralPBH.PrefixZero : {α : Type} → [Lean.Grind.CommRing α] → (Nat → Nat → α) → Nat → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (x : Nat → Nat → α) (j : Nat) =>
  (∀ (a b : Nat), a < j → b ≤ a → x a b = 0) ∧ ∀ (q : Nat), q < j → x j q = 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.PrefixZero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_step_of_prefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_step_of_prefix_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_step_of_prefix_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n)
  (hpref :
    Obelisk.Readings.ConeSpectralPBH.PrefixZero
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b)) j) :
  have x := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b);
  (∀ (q : Nat), q + 1 < j → x (j + 1) q = 0) ∧
    (0 < j → φ.toFun (↑(2 * (j + 1)) : Rat) * x (j + 1) (j - 1) = -φ.toFun (↑(2 * j + 1) : Rat) * x j j) ∧
      φ.toFun (↑(2 * (j + 1)) : Rat) * x (j + 1) j =
          (φ.toFun (1 / 2) * φ.toFun (↑(2 * j + 1) : Rat) * lam + φ.toFun (↑(2 * (j + 1)) : Rat) +
              if 0 < j then φ.toFun (↑(2 * j + 1) : Rat) else 0) *
            x j j ∧
        (φ.toFun (↑(8 * (j + 1)) : Rat) + φ.toFun (↑(2 * j + 1) : Rat) * lam) * x j j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_step_of_prefix_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_prefix_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_prefix_zero_succ

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_prefix_zero_succ {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n)
  (hpref :
    Obelisk.Readings.ConeSpectralPBH.PrefixZero
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b)) j)
  (hxjj : v j j * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n j j) = 0) :
  Obelisk.Readings.ConeSpectralPBH.PrefixZero
    (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b)) (j + 1)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_prefix_zero_succ

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_zero_of_prefix_zero_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_zero_of_prefix_zero_last

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_zero_of_prefix_zero_last {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0)
  (hpref :
    Obelisk.Readings.ConeSpectralPBH.PrefixZero
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b)) (n - 1))
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_zero_of_prefix_zero_last

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_no_other_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_no_other_eigenvalue

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_no_other_eigenvalue {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0)
  (hreg :
    ∀ (j : Nat),
      j + 1 < n → ∀ (z : α), (φ.toFun (↑(8 * (j + 1)) : Rat) + φ.toFun (↑(2 * j + 1) : Rat) * lam) * z = 0 → z = 0)
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_no_other_eigenvalue

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_neg8_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_neg8_eq_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_neg8_eq_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          φ.toFun (-8) * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_neg8_eq_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_upper_j_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_upper_j_eq_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_upper_j_eq_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n) (hj_up : n - 1 ≤ 2 * j)
  (hpref :
    Obelisk.Readings.ConeSpectralPBH.PrefixZero
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n a b)) j) :
  v j j * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE n j j) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_upper_j_eq_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_eigenvalue_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_eigenvalue_restriction

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_eigenvalue_restriction {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0)
  (hnonzero : ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ v p q ≠ 0) :
  ∃ (j : Nat), 0 < j ∧ 2 * j < n - 1 ∧ φ.toFun (↑(8 * (j + 1)) : Rat) + φ.toFun (↑(2 * j + 1) : Rat) * lam = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_eigenvalue_restriction

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n2

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n2 {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q →
        Obelisk.Readings.ConeReductions.triOp 2
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel 2)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < 2 → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) 2 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n2

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n3

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n3 {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 3 p q →
        Obelisk.Readings.ConeReductions.triOp 3
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel 3)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < 3 → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) 3 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 3 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_n3

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_rat_eigenvalue_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_rat_eigenvalue_restriction

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_rat_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : Rat)
  (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLE n v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n v k = 0)
  (hnonzero : ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ v p q ≠ 0) :
  ∃ (j : Nat), 0 < j ∧ 2 * j < n - 1 ∧ lam = -((↑(8 * (j + 1)) : Rat) / (↑(2 * j + 1) : Rat))
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_blind_rat_eigenvalue_restriction

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n2

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n2 (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q → Obelisk.Readings.ConeReductions.sheetLE 2 v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < 2 → Obelisk.Readings.ConeReductions.triP (1 / 2) 2 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n2

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n3

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n3 (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 3 p q → Obelisk.Readings.ConeReductions.sheetLE 3 v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < 3 → Obelisk.Readings.ConeReductions.triP (1 / 2) 3 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 3 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_pbh_rat_n3

/--
info: def Obelisk.Readings.ConeSpectralPBH.SuffixZero : {α : Type} →
  [Lean.Grind.CommRing α] → Nat → (Nat → Nat → α) → Nat → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (n : Nat) (y : Nat → Nat → α) (m : Nat) =>
  (∀ (a b : Nat), m ≤ b → b ≤ a → a < n → y a b = 0) ∧ ∀ (p : Nat), m ≤ p → p < n → 0 < m → y p (m - 1) = 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.SuffixZero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_step_of_suffix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_step_of_suffix_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_step_of_suffix_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj : j + 1 < n)
  (hsuf :
    Obelisk.Readings.ConeSpectralPBH.SuffixZero n
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b)) (j + 2)) :
  have y := fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b);
  (∀ (p : Nat), j + 3 ≤ p → p < n → y p j = 0) ∧
    (j + 2 < n → φ.toFun (↑(2 * (j + 1)) : Rat) * y (j + 2) j = -φ.toFun (↑(2 * j + 3) : Rat) * y (j + 1) (j + 1)) ∧
      φ.toFun (↑(2 * (j + 1)) : Rat) * y (j + 1) j =
          (φ.toFun (1 / 2) * φ.toFun (↑(2 * j + 3) : Rat) * lam + φ.toFun (↑(2 * (j + 1)) : Rat) +
              if j + 2 < n then φ.toFun (↑(2 * j + 3) : Rat) else 0) *
            y (j + 1) (j + 1) ∧
        (φ.toFun (↑(8 * (j + 1)) : Rat) + φ.toFun (↑(2 * j + 3) : Rat) * lam) * y (j + 1) (j + 1) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_step_of_suffix_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_suffix_zero_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_suffix_zero_pred

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_suffix_zero_pred {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (j : Nat) (hj : j + 1 < n)
  (hsuf :
    Obelisk.Readings.ConeSpectralPBH.SuffixZero n
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b)) (j + 2))
  (hjj : v (j + 1) (j + 1) * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n (j + 1) (j + 1)) = 0) :
  Obelisk.Readings.ConeSpectralPBH.SuffixZero n
    (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b)) (j + 1)
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_suffix_zero_pred

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_zero_of_suffix_zero_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_zero_of_suffix_zero_one

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_zero_of_suffix_zero_one {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0)
  (hsuf :
    Obelisk.Readings.ConeSpectralPBH.SuffixZero n
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b)) 1)
  (p q : Nat) : Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_zero_of_suffix_zero_one

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_lower_j_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_lower_j_eq_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_lower_j_eq_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (j : Nat)
  (hj_low : 2 * j + 2 < n)
  (hsuf :
    Obelisk.Readings.ConeSpectralPBH.SuffixZero n
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n a b)) (j + 2)) :
  v (j + 1) (j + 1) * φ.toFun (1 / Obelisk.Readings.ConeReductions.volIT n (j + 1) (j + 1)) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_lower_j_eq_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_eigenvalue_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_eigenvalue_restriction

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_eigenvalue_restriction {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0)
  (hnonzero : ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ v p q ≠ 0) :
  ∃ (j : Nat), j + 1 < n ∧ n ≤ 2 * j + 2 ∧ φ.toFun (↑(8 * (j + 1)) : Rat) + φ.toFun (↑(2 * j + 3) : Rat) * lam = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_eigenvalue_restriction

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_n2

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_n2 {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q →
        Obelisk.Readings.ConeReductions.triOp 2
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel 2)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < 2 → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) 2 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_n2

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_rat_eigenvalue_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_rat_eigenvalue_restriction

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_rat_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : Rat)
  (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLIT n v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n v k = 0)
  (hnonzero : ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ v p q ≠ 0) :
  ∃ (j : Nat), j + 1 < n ∧ n ≤ 2 * j + 2 ∧ lam = -((↑(8 * (j + 1)) : Rat) / (↑(2 * j + 3) : Rat))
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_blind_rat_eigenvalue_restriction

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_rat_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_rat_n2

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_rat_n2 (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q → Obelisk.Readings.ConeReductions.sheetLIT 2 v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < 2 → Obelisk.Readings.ConeReductions.triP (1 / 2) 2 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_pbh_rat_n2

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_candidates_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_candidates_disjoint

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_candidates_disjoint {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (h01 : 1 ≠ 0) (j1 j2 : Nat) (lam : α)
  (hE : φ.toFun (↑(8 * (j1 + 1)) : Rat) + φ.toFun (↑(2 * j1 + 1) : Rat) * lam = 0)
  (hI : φ.toFun (↑(8 * (j2 + 1)) : Rat) + φ.toFun (↑(2 * j2 + 3) : Rat) * lam = 0) : False
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_candidates_disjoint

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_rat_candidates_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_rat_candidates_separated

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_rat_candidates_separated (j1 j2 : Nat) :
  -((↑(8 * (j1 + 1)) : Rat) / (↑(2 * j1 + 1) : Rat)) < -4 ∧ -4 < -((↑(8 * (j2 + 1)) : Rat) / (↑(2 * j2 + 3) : Rat))
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_sheetLIT_rat_candidates_separated

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLE_n2_nonzero_eig_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLE_n2_nonzero_eig_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLE_n2_nonzero_eig_zero (lam : Rat) (u : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q → Obelisk.Readings.ConeReductions.sheetLE 2 u p q = lam * u p q)
  (hne0 : lam ≠ 0) (hpoly : 3 * lam * lam + 23 * lam + 40 ≠ 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → u p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLE_n2_nonzero_eig_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.sheetLIT_n2_nonzero_eig_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.sheetLIT_n2_nonzero_eig_zero

/--
info: Obelisk.Readings.ConeSpectralPBH.sheetLIT_n2_nonzero_eig_zero (lam : Rat) (u : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 2 p q → Obelisk.Readings.ConeReductions.sheetLIT 2 u p q = lam * u p q)
  (hne0 : lam ≠ 0) (hpoly : 3 * lam * lam + 19 * lam + 24 ≠ 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 2 p q → u p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.sheetLIT_n2_nonzero_eig_zero

/--
info: 'Obelisk.Readings.ConeSpectralPBH.cone_pbh_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeSpectralPBH.cone_pbh_n2

/--
info: Obelisk.Readings.ConeSpectralPBH.cone_pbh_n2 (lam : Rat) (v : Obelisk.Readings.ProductChannel.Vec)
  (heig :
    ∀ (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat),
      Obelisk.Readings.ProductChannel.validSite 2 s i j →
        Obelisk.Readings.ProductChannel.L0 true 2 v s i j = lam * v s i j)
  (hblind : ∀ (k : Nat), k < 2 → Obelisk.Readings.ProductChannel.finePooled 2 v k = 0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.validSite 2 s i j → v s i j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeSpectralPBH.cone_pbh_n2

/-! ## Obelisk.Readings.ConeSpectralPBH — `Obelisk/Readings/ConeSpectralPBH.lean` -/

/--
info: structure Obelisk.Readings.ConeSpectralPBH.RatHom (α : Type) [Lean.Grind.CommRing α] : Type
number of parameters: 2
fields:
  Obelisk.Readings.ConeSpectralPBH.RatHom.toFun : Rat → α
  Obelisk.Readings.ConeSpectralPBH.RatHom.map_zero : self.toFun 0 = 0
  Obelisk.Readings.ConeSpectralPBH.RatHom.map_one : self.toFun 1 = 1
  Obelisk.Readings.ConeSpectralPBH.RatHom.map_add : ∀ (a b : Rat), self.toFun (a + b) = self.toFun a + self.toFun b
  Obelisk.Readings.ConeSpectralPBH.RatHom.map_mul : ∀ (a b : Rat), self.toFun (a * b) = self.toFun a * self.toFun b
constructor:
  Obelisk.Readings.ConeSpectralPBH.RatHom.mk {α : Type} [Lean.Grind.CommRing α] (toFun : Rat → α)
    (map_zero : toFun 0 = 0) (map_one : toFun 1 = 1) (map_add : ∀ (a b : Rat), toFun (a + b) = toFun a + toFun b)
    (map_mul : ∀ (a b : Rat), toFun (a * b) = toFun a * toFun b) : Obelisk.Readings.ConeSpectralPBH.RatHom α
-/
#guard_msgs in
#print Obelisk.Readings.ConeSpectralPBH.RatHom
