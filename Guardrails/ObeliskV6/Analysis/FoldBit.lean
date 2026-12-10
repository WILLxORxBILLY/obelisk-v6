import ObeliskV6.Analysis.FoldBit

/-! # Guard entries for `ObeliskV6.Analysis.FoldBit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Analysis: the fold bit in the qubit chart (a reading) — `ObeliskV6/Analysis/FoldBit.lean` -/

/--
info: def ObeliskV6.Analysis.FoldBit.loss : ℝ → ℝ → ℝ :=
fun (x y : ℝ) => Real.binEntropy ((1 + x) / 2) - Real.binEntropy ((1 + y) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.loss

/--
info: def ObeliskV6.Analysis.FoldBit.Z : Matrix (Fin 2) (Fin 2) ℝ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.Z

/--
info: def ObeliskV6.Analysis.FoldBit.X : Matrix (Fin 2) (Fin 2) ℝ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.X

/--
info: def ObeliskV6.Analysis.FoldBit.fold : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (ρ : Matrix (Fin 2) (Fin 2) ℝ) => (1 / 2) • (ρ + ObeliskV6.Analysis.FoldBit.Z * ρ * ObeliskV6.Analysis.FoldBit.Z)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.fold

/--
info: def ObeliskV6.Analysis.FoldBit.site : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (x y : ℝ) => (1 / 2) • (1 + x • ObeliskV6.Analysis.FoldBit.Z + √(y ^ 2 - x ^ 2) • ObeliskV6.Analysis.FoldBit.X)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.site

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_nonneg

/--
info: ObeliskV6.Analysis.FoldBit.loss_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  0 ≤ ObeliskV6.Analysis.FoldBit.loss x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_nonneg

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_pos

/--
info: ObeliskV6.Analysis.FoldBit.loss_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
  0 < ObeliskV6.Analysis.FoldBit.loss x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_pos

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff

/--
info: ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  ObeliskV6.Analysis.FoldBit.loss x y = 0 ↔ x = y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_lt_log_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_lt_log_two

/--
info: ObeliskV6.Analysis.FoldBit.loss_lt_log_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
  ObeliskV6.Analysis.FoldBit.loss x y < Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_lt_log_two

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_zero_one

/--
info: ObeliskV6.Analysis.FoldBit.loss_zero_one : ObeliskV6.Analysis.FoldBit.loss 0 1 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_zero_one

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_separates

/--
info: ObeliskV6.Analysis.FoldBit.loss_separates : ∃ (f : ℝ → ℝ), ∀ (x y : ℝ), ObeliskV6.Analysis.FoldBit.loss x y = f x - f y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_separates

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_cell_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_cell_mass

/--
info: ObeliskV6.Analysis.FoldBit.loss_cell_mass (x₁ x₂ y₁ y₂ : ℝ) :
  ObeliskV6.Analysis.FoldBit.loss x₂ y₂ - ObeliskV6.Analysis.FoldBit.loss x₁ y₂ -
        ObeliskV6.Analysis.FoldBit.loss x₂ y₁ +
      ObeliskV6.Analysis.FoldBit.loss x₁ y₁ =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_cell_mass

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_eq

/--
info: ObeliskV6.Analysis.FoldBit.fold_eq (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold ρ = !![ρ 0 0, 0; 0, ρ 1 1]
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_eq

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_offdiag

/--
info: ObeliskV6.Analysis.FoldBit.fold_offdiag (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold ρ 0 1 = 0 ∧ ObeliskV6.Analysis.FoldBit.fold ρ 1 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_offdiag

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_diag

/--
info: ObeliskV6.Analysis.FoldBit.fold_diag (ρ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
  ObeliskV6.Analysis.FoldBit.fold ρ i i = ρ i i
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_diag

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_idem

/--
info: ObeliskV6.Analysis.FoldBit.fold_idem (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold (ObeliskV6.Analysis.FoldBit.fold ρ) = ObeliskV6.Analysis.FoldBit.fold ρ
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_idem

/--
info: 'ObeliskV6.Analysis.FoldBit.site_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_trace

/--
info: ObeliskV6.Analysis.FoldBit.site_trace (x y : ℝ) : (ObeliskV6.Analysis.FoldBit.site x y).trace = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_trace

/--
info: 'ObeliskV6.Analysis.FoldBit.site_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_charpoly

/--
info: ObeliskV6.Analysis.FoldBit.site_charpoly {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (t : ℝ) :
  (t • 1 - ObeliskV6.Analysis.FoldBit.site x y).det = (t - (1 + y) / 2) * (t - (1 - y) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_charpoly

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_site

/--
info: ObeliskV6.Analysis.FoldBit.fold_site (x y : ℝ) :
  ObeliskV6.Analysis.FoldBit.fold (ObeliskV6.Analysis.FoldBit.site x y) = ObeliskV6.Analysis.FoldBit.site x x
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_site

/-! ## ObeliskV6.Analysis.FoldBit — `ObeliskV6/Analysis/FoldBit.lean` -/

/--
info: 'ObeliskV6.Analysis.FoldBit.half_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.half_mem

/--
info: ObeliskV6.Analysis.FoldBit.half_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) / 2 ∈ Set.Icc 2⁻¹ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.half_mem

/--
info: 'ObeliskV6.Analysis.FoldBit.site_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_eq

/--
info: ObeliskV6.Analysis.FoldBit.site_eq (x y : ℝ) :
  ObeliskV6.Analysis.FoldBit.site x y = !![(1 + x) / 2, √(y ^ 2 - x ^ 2) / 2; √(y ^ 2 - x ^ 2) / 2, (1 - x) / 2]
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_eq
