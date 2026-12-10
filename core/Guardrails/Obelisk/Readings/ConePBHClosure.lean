import Obelisk.Readings.ConePBHClosure

/-! # Guard entries for `Obelisk.Readings.ConePBHClosure`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ConePBHClosure — `Obelisk/Readings/ConePBHClosure.lean` -/

/--
info: def Obelisk.Readings.ConePBHClosure.antiA : Nat → Nat → Rat :=
fun (j d : Nat) =>
  Nat.rec 1 (fun (k : Nat) (prev : Rat) => -((↑(2 * (j + k) + 1) : Rat) / (↑(2 * (j + k + 1)) : Rat)) * prev) d
-/
#guard_msgs in
#print Obelisk.Readings.ConePBHClosure.antiA

/--
info: def Obelisk.Readings.ConePBHClosure.antiB : Nat → Nat → Rat :=
fun (j d : Nat) => (↑(4 * d + 1) : Rat) / (↑(2 * j + 1) : Rat) * Obelisk.Readings.ConePBHClosure.antiA j (d + 1)
-/
#guard_msgs in
#print Obelisk.Readings.ConePBHClosure.antiB

/--
info: def Obelisk.Readings.ConePBHClosure.edgeB : Nat → Rat :=
fun (j : Nat) =>
  -((↑(3 * j + 1) : Rat) * (↑(4 * j + 1) : Rat) / ((↑(2 * j + 1) : Rat) * (↑(2 * j + 1) : Rat))) *
    Obelisk.Readings.ConePBHClosure.antiA j j
-/
#guard_msgs in
#print Obelisk.Readings.ConePBHClosure.edgeB

/--
info: def Obelisk.Readings.ConePBHClosure.edgeSensor : Nat → Rat :=
fun (j : Nat) =>
  (↑(4 * j + 1) : Rat) * Obelisk.Readings.ConePBHClosure.antiA j j +
    (↑(4 * j + 3) : Rat) * Obelisk.Readings.ConePBHClosure.edgeB j
-/
#guard_msgs in
#print Obelisk.Readings.ConePBHClosure.edgeSensor

/--
info: 'Obelisk.Readings.ConePBHClosure.antiA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiA_zero

/--
info: Obelisk.Readings.ConePBHClosure.antiA_zero (j : Nat) : Obelisk.Readings.ConePBHClosure.antiA j 0 = 1
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiA_zero

/--
info: 'Obelisk.Readings.ConePBHClosure.antiA_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiA_succ

/--
info: Obelisk.Readings.ConePBHClosure.antiA_succ (j k : Nat) :
  Obelisk.Readings.ConePBHClosure.antiA j (k + 1) =
    -((↑(2 * (j + k) + 1) : Rat) / (↑(2 * (j + k + 1)) : Rat)) * Obelisk.Readings.ConePBHClosure.antiA j k
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiA_succ

/--
info: 'Obelisk.Readings.ConePBHClosure.antiB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiB_eq

/--
info: Obelisk.Readings.ConePBHClosure.antiB_eq (j d : Nat) :
  Obelisk.Readings.ConePBHClosure.antiB j d =
    (↑(4 * d + 1) : Rat) / (↑(2 * j + 1) : Rat) * Obelisk.Readings.ConePBHClosure.antiA j (d + 1)
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiB_eq

/--
info: 'Obelisk.Readings.ConePBHClosure.antiB_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiB_pred

/--
info: Obelisk.Readings.ConePBHClosure.antiB_pred (j d : Nat) (hd : 1 ≤ d) :
  Obelisk.Readings.ConePBHClosure.antiB j (d - 1) =
    (↑(4 * (d - 1) + 1) : Rat) / (↑(2 * j + 1) : Rat) * Obelisk.Readings.ConePBHClosure.antiA j d
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiB_pred

/--
info: 'Obelisk.Readings.ConePBHClosure.antiA_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiA_ne_zero

/--
info: Obelisk.Readings.ConePBHClosure.antiA_ne_zero (j d : Nat) : Obelisk.Readings.ConePBHClosure.antiA j d ≠ 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiA_ne_zero

/--
info: 'Obelisk.Readings.ConePBHClosure.antiB_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.antiB_zero

/--
info: Obelisk.Readings.ConePBHClosure.antiB_zero (j : Nat) :
  Obelisk.Readings.ConePBHClosure.antiB j 0 = -(1 / (↑(2 * (j + 1)) : Rat))
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.antiB_zero

/--
info: 'Obelisk.Readings.ConePBHClosure.lam_eq_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.lam_eq_candidate

/--
info: Obelisk.Readings.ConePBHClosure.lam_eq_candidate {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (j : Nat) (lam : α)
  (hlam : φ.toFun (↑(2 * j + 1) : Rat) * lam + φ.toFun (↑(8 * (j + 1)) : Rat) = 0) :
  lam = φ.toFun (-((↑(8 * (j + 1)) : Rat) / (↑(2 * j + 1) : Rat)))
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.lam_eq_candidate

/--
info: 'Obelisk.Readings.ConePBHClosure.parallel_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.parallel_identity

/--
info: Obelisk.Readings.ConePBHClosure.parallel_identity (j d : Nat) (hd : 1 ≤ d) (hj : d < j) :
  have p := j + d;
  have δ := (↑(2 * j + 1) : Rat);
  have w := (↑(2 * p + 1) : Rat);
  have s := (↑(2 * (p + 1)) : Rat);
  have u := (↑(2 * p) : Rat);
  have lam := -((↑(8 * (j + 1)) : Rat) / δ);
  have A := Obelisk.Readings.ConePBHClosure.antiA j d;
  have B := Obelisk.Readings.ConePBHClosure.antiB j (d - 1);
  have t := Obelisk.Readings.ConePBHClosure.antiB j d;
  w * lam * A = s * (t - A) + u * (0 - A) + w * (B - A) + w * (0 - A)
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.parallel_identity

/--
info: 'Obelisk.Readings.ConePBHClosure.edge_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.edge_identity

/--
info: Obelisk.Readings.ConePBHClosure.edge_identity (j : Nat) (hj : 1 ≤ j) :
  have p := 2 * j;
  have δ := (↑(2 * j + 1) : Rat);
  have w := (↑(2 * p + 1) : Rat);
  have s := (↑(2 * (p + 1)) : Rat);
  have u := (↑(2 * p) : Rat);
  have lam := -((↑(8 * (j + 1)) : Rat) / δ);
  have A := Obelisk.Readings.ConePBHClosure.antiA j j;
  have B := Obelisk.Readings.ConePBHClosure.antiB j (j - 1);
  have t := Obelisk.Readings.ConePBHClosure.edgeB j;
  w * lam * A = s * (t - A) + u * (0 - A) + w * (B - A)
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.edge_identity

/--
info: 'Obelisk.Readings.ConePBHClosure.edgeSensor_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.edgeSensor_formula

/--
info: Obelisk.Readings.ConePBHClosure.edgeSensor_formula (j : Nat) :
  Obelisk.Readings.ConePBHClosure.edgeSensor j * ((↑(2 * j + 1) : Rat) * (↑(2 * j + 1) : Rat)) =
    Obelisk.Readings.ConePBHClosure.antiA j j * (↑(4 * j + 1) : Rat) * -(↑(8 * j * j + 9 * j + 2) : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.edgeSensor_formula

/--
info: 'Obelisk.Readings.ConePBHClosure.edgeSensor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.edgeSensor_ne_zero

/--
info: Obelisk.Readings.ConePBHClosure.edgeSensor_ne_zero (j : Nat) : Obelisk.Readings.ConePBHClosure.edgeSensor j ≠ 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.edgeSensor_ne_zero

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLE_blind_max_j_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLE_blind_max_j_eq_zero

/--
info: Obelisk.Readings.ConePBHClosure.sheetLE_blind_max_j_eq_zero {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (j : Nat) (hj : 1 ≤ j) (lam : α) (v : Nat → Nat → α)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri (2 * j + 2) p q →
        Obelisk.Readings.ConeReductions.triOp (2 * j + 2)
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun
              (Obelisk.Readings.ConeReductions.sheetLEKernel (2 * j + 2)))
            v p q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < 2 * j + 2 → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) (2 * j + 2) v k = 0)
  (hlam : φ.toFun (↑(2 * j + 1) : Rat) * lam + φ.toFun (↑(8 * (j + 1)) : Rat) = 0)
  (hpref :
    Obelisk.Readings.ConeSpectralPBH.PrefixZero
      (fun (a b : Nat) => v a b * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE (2 * j + 2) a b)) j) :
  v j j * φ.toFun (1 / Obelisk.Readings.ConeReductions.volE (2 * j + 2) j j) = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLE_blind_max_j_eq_zero

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLE_pbh_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLE_pbh_n4

/--
info: Obelisk.Readings.ConePBHClosure.sheetLE_pbh_n4 {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 4 p q →
        Obelisk.Readings.ConeReductions.triOp 4
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel 4)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < 4 → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) 4 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 4 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLE_pbh_n4

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_n4

/--
info: Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_n4 (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri 4 p q → Obelisk.Readings.ConeReductions.sheetLE 4 v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < 4 → Obelisk.Readings.ConeReductions.triP (1 / 2) 4 v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri 4 p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_n4

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLE_pbh_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLE_pbh_all

/--
info: Obelisk.Readings.ConePBHClosure.sheetLE_pbh_all {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLE_pbh_all

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_all

/--
info: Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_all (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLE n v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLE_pbh_rat_all

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_all

/--
info: Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_all {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
  (hdom : ∀ (a b : α), a * b = 0 → a = 0 ∨ b = 0)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q →
        Obelisk.Readings.ConeReductions.triOp n
            (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n)) v p
            q =
          lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_all

/--
info: 'Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_rat_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_rat_all

/--
info: Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_rat_all (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
  (heig :
    ∀ (p q : Nat),
      Obelisk.Readings.ConeReductions.inTri n p q → Obelisk.Readings.ConeReductions.sheetLIT n v p q = lam * v p q)
  (hblind : ∀ (k : Nat), k < n → Obelisk.Readings.ConeReductions.triP (1 / 2) n v k = 0) (p q : Nat) :
  Obelisk.Readings.ConeReductions.inTri n p q → v p q = 0
-/
#guard_msgs in
#check Obelisk.Readings.ConePBHClosure.sheetLIT_pbh_rat_all
