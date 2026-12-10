import Obelisk.Readings.ConeJointPBH

/-! # Guard entries for `Obelisk.Readings.ConeJointPBH`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ConeJointPBH — `Obelisk/Readings/ConeJointPBH.lean` -/

/--
info: def Obelisk.Readings.ConeJointPBH.HasSheetEig : {α : Type} →
  [inst : Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeSpectralPBH.RatHom α → Nat → α → (Nat → Nat → Nat → Nat → Rat) → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (lam : α)
    (K : Nat → Nat → Nat → Nat → Rat) =>
  ∃ (u : Nat → Nat → α),
    (∀ (p q : Nat),
        Obelisk.Readings.ConeReductions.inTri n p q →
          Obelisk.Readings.ConeReductions.triOp n (Obelisk.Readings.ConeReductions.liftKernel φ.toFun K) u p q =
            lam * u p q) ∧
      ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ u p q ≠ 0
-/
#guard_msgs in
#print Obelisk.Readings.ConeJointPBH.HasSheetEig

/--
info: 'Obelisk.Readings.ConeJointPBH.triP_eq_raw_masses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeJointPBH.triP_eq_raw_masses

/--
info: Obelisk.Readings.ConeJointPBH.triP_eq_raw_masses {α : Type} [Lean.Grind.CommRing α] (half : α) (n k : Nat) (hk : k < n)
  (u : Nat → Nat → α) :
  Obelisk.Readings.ConeReductions.triP half n u k =
    half *
      ((Obelisk.Readings.ConeReductions.sumToG (k + 1) fun (q : Nat) => u k q) +
        Obelisk.Readings.ConeSpectralPBH.sumRangeG k (n - k) fun (p : Nat) => u p k)
-/
#guard_msgs in
#check Obelisk.Readings.ConeJointPBH.triP_eq_raw_masses

/--
info: 'Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero

/--
info: Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heigI :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) uI p
            q =
          lam * uI p q)
  (hsum :
    ∀ (k : Nat),
      k < n →
        Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uE k +
            Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uI k =
          0)
  (hE0 : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → uE p q = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → uI p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero

/--
info: 'Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero_E

/--
info: Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero_E {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heigE :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) uE p
            q =
          lam * uE p q)
  (hsum :
    ∀ (k : Nat),
      k < n →
        Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uE k +
            Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uI k =
          0)
  (hI0 : ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → uI p q = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → uE p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeJointPBH.sheets_pbh_of_one_zero_E

/--
info: 'Obelisk.Readings.ConeJointPBH.sheets_pbh_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeJointPBH.sheets_pbh_of_disjoint

/--
info: Obelisk.Readings.ConeJointPBH.sheets_pbh_of_disjoint {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heigE :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) uE p
            q =
          lam * uE p q)
  (heigI :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) uI p
            q =
          lam * uI p q)
  (hsum :
    ∀ (k : Nat),
      k < n →
        Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uE k +
            Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n uI k =
          0)
  (hdisj :
    ¬(Obelisk.Readings.ConeJointPBH.HasSheetEig φ n lam (Obelisk.Readings.ConeReductions.sheetLEKernel n) ∧
        Obelisk.Readings.ConeJointPBH.HasSheetEig φ n lam (Obelisk.Readings.ConeReductions.sheetLITKernel n))) :
  (∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → uE p q = 0) ∧
    ∀ (p q : Nat), Obelisk.Readings.ConeReductions.inTri n p q → uI p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeJointPBH.sheets_pbh_of_disjoint

/--
info: 'Obelisk.Readings.ConeJointPBH.cone_pbh_of_sheet_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConeJointPBH.cone_pbh_of_sheet_disjoint

/--
info: Obelisk.Readings.ConeJointPBH.cone_pbh_of_sheet_disjoint (n : Nat) (hn : 2 ≤ n) (lam : Rat)
  (v : Obelisk.Readings.ProductChannel.Vec)
  (heig :
    ∀ (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat),
      Obelisk.Readings.ProductChannel.validSite n s i j →
        Obelisk.Readings.ProductChannel.L0 true n v s i j = lam * v s i j)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ProductChannel.finePooled n v k = 0)
  (hmode :
    lam = 0 ∨
      ¬((∃ (u : Nat → Nat → Rat),
            (∀ (p q : Nat),
                Obelisk.Readings.ConeReductions.inTri n p q →
                  Obelisk.Readings.ConeReductions.sheetLE n u p q = lam * u p q) ∧
              ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ u p q ≠ 0) ∧
          ∃ (w : Nat → Nat → Rat),
            (∀ (p q : Nat),
                Obelisk.Readings.ConeReductions.inTri n p q →
                  Obelisk.Readings.ConeReductions.sheetLIT n w p q = lam * w p q) ∧
              ∃ (p : Nat), ∃ (q : Nat), Obelisk.Readings.ConeReductions.inTri n p q ∧ w p q ≠ 0))
  (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) :
  Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConeJointPBH.cone_pbh_of_sheet_disjoint
