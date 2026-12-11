import ObeliskV6.Analysis.BetheBlock

/-! # Guard entries for `ObeliskV6.Analysis.BetheBlock`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Block-diagonal sums, and Theorem A (if) — `ObeliskV6/Analysis/BetheBlock.lean` -/

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.permanent_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) : (Matrix.blockDiagonal M).permanent = ∏ k : o, (M k).permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_blockDiagonal

/--
info: def ObeliskV6.Analysis.Bethe.blockOf.{u_1, u_2} : {m : Type u_1} →
  {o : Type u_2} → Matrix (m × o) (m × o) ℝ → o → Matrix m m ℝ :=
fun {m : Type u_1} {o : Type u_2} (X : Matrix (m × o) (m × o) ℝ) (k : o) (a b : m) => X (a, k) (b, k)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.blockOf

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.betaN_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  [DecidableEq o] (M : o → Matrix m m ℝ) (X : Matrix (m × o) (m × o) ℝ)
  (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) :
  ObeliskV6.Analysis.Bethe.betaN (Matrix.blockDiagonal M) X =
    ∑ k : o, ObeliskV6.Analysis.Bethe.betaN (M k) (ObeliskV6.Analysis.Bethe.blockOf X k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.sum_row_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_row_block

/--
info: ObeliskV6.Analysis.Bethe.sum_row_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  (X : Matrix (m × o) (m × o) ℝ) (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) (a : m) (k : o) :
  ∑ y : m × o, X (a, k) y = ∑ b : m, X (a, k) (b, k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_row_block

/--
info: 'ObeliskV6.Analysis.Bethe.sum_col_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_col_block

/--
info: ObeliskV6.Analysis.Bethe.sum_col_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  (X : Matrix (m × o) (m × o) ℝ) (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) (b : m) (k : o) :
  ∑ x : m × o, X x (b, k) = ∑ a : m, X (a, k) (b, k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_col_block

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_block

/--
info: ObeliskV6.Analysis.Bethe.feasible_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m] [Fintype o]
  [DecidableEq o] {M : o → Matrix m m ℝ} {X : Matrix (m × o) (m × o) ℝ}
  (hX : ObeliskV6.Analysis.Bethe.Feasible (Matrix.blockDiagonal M) X) :
  (∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) ∧
    ∀ (k : o), ObeliskV6.Analysis.Bethe.Feasible (M k) (ObeliskV6.Analysis.Bethe.blockOf X k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_block

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.feasible_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] {M Y : o → Matrix m m ℝ} (hY : ∀ (k : o), ObeliskV6.Analysis.Bethe.Feasible (M k) (Y k)) :
  ObeliskV6.Analysis.Bethe.Feasible (Matrix.blockDiagonal M) (Matrix.blockDiagonal Y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) (v : o → ℝ)
  (hv : ∀ (k : o), IsGreatest (ObeliskV6.Analysis.Bethe.betheSet (M k)) (v k)) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet (Matrix.blockDiagonal M)) (∏ k : o, v k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.bethe_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ)
  (h : ∀ (k : o), ∃ (X : Matrix m m ℝ), ObeliskV6.Analysis.Bethe.Feasible (M k) X) :
  ObeliskV6.Analysis.Bethe.bethe (Matrix.blockDiagonal M) = ∏ k : o, ObeliskV6.Analysis.Bethe.bethe (M k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_fin_two

/--
info: ObeliskV6.Analysis.Bethe.permanent_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) : B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_fin_two

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_two_iff

/--
info: ObeliskV6.Analysis.Bethe.feasible_two_iff {B X : Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ (i j : Fin 2), 0 < B i j) :
  ObeliskV6.Analysis.Bethe.Feasible B X ↔ ObeliskV6.Analysis.Bethe.DS2 X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_two_iff

/--
info: 'ObeliskV6.Analysis.Bethe.isGreatest_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isGreatest_two

/--
info: ObeliskV6.Analysis.Bethe.isGreatest_two (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : ∀ (i j : Fin 2), 0 < B i j) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet B) (max (B 0 0 * B 1 1) (B 0 1 * B 1 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isGreatest_two

/--
info: def ObeliskV6.Analysis.Bethe.blocks.{u_1} : {ι : Type u_1} →
  {k : ℕ} → Matrix ι ι ℝ → ι ≃ Fin 2 × Fin k → ι ≃ Fin 2 × Fin k → Fin k → Matrix (Fin 2) (Fin 2) ℝ :=
fun {ι : Type u_1} {k : ℕ} (A : Matrix ι ι ℝ) (e₁ e₂ : ι ≃ Fin 2 × Fin k) (t : Fin k) (a b : Fin 2) =>
  A ((e₁.symm : Fin 2 × Fin k → ι) (a, t)) ((e₂.symm : Fin 2 × Fin k → ι) (b, t))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.blocks

/--
info: 'ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe

/--
info: ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Matrix ι ι ℝ) (hA : ∀ (i j : ι), 0 ≤ A i j) (e₁ e₂ : ι ≃ Fin 2 × Fin k)
  (hM :
    ∀ (i j : ι), ObeliskV6.Analysis.Bethe.InM A i j ↔ ((e₁ : ι → Fin 2 × Fin k) i).2 = ((e₂ : ι → Fin 2 × Fin k) j).2)
  (hdet :
    ∀ (t : Fin k),
      ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 0 0 * ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 1 1 =
        ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 0 1 * ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 1 0) :
  A.permanent = 2 ^ k * ObeliskV6.Analysis.Bethe.bethe A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe

/-! ## ObeliskV6.Analysis.BetheBlock — `ObeliskV6/Analysis/BetheBlock.lean` -/

/--
info: def ObeliskV6.Analysis.Bethe.blockMatrix : {Θ : Type} → Obelisk.Pt ℝ Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (pt : Obelisk.Pt ℝ Θ) => !![1 - pt.h, pt.r; pt.r, 1 - pt.h]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.blockMatrix

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_blockMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_blockMatrix

/--
info: ObeliskV6.Analysis.Bethe.permanent_blockMatrix {Θ : Type} (pt : Obelisk.Pt ℝ Θ) :
  (ObeliskV6.Analysis.Bethe.blockMatrix pt).permanent = Obelisk.Readings.Block.perm pt
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_blockMatrix

/--
info: 'ObeliskV6.Analysis.Bethe.isGreatest_blockMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isGreatest_blockMatrix

/--
info: ObeliskV6.Analysis.Bethe.isGreatest_blockMatrix {Θ : Type} (pt : Obelisk.Pt ℝ Θ) (hr : 0 < pt.r) (hh : pt.h < 1) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet (ObeliskV6.Analysis.Bethe.blockMatrix pt))
      (Obelisk.Readings.Block.bethe pt) ∧
    ObeliskV6.Analysis.Bethe.bethe (ObeliskV6.Analysis.Bethe.blockMatrix pt) = Obelisk.Readings.Block.bethe pt
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isGreatest_blockMatrix
