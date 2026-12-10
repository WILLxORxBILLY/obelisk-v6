import ObeliskV6.Analysis.Information.Conditional

/-! # Guard entries for `ObeliskV6.Analysis.Information.Conditional`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.Conditional — `ObeliskV6/Analysis/Information/Conditional.lean` -/

/--
info: def ObeliskV6.Analysis.Information.Conditional.condEnt.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.ent P -
    ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.Shannon.rowTot P)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Conditional.condEnt

/--
info: def ObeliskV6.Analysis.Information.Conditional.coarse.{u_1, u_2, u_3} : {I : Type u_1} →
  {J : Type u_2} → {K : Type u_3} → [Fintype I] → [DecidableEq K] → (I → K) → (I × J → ℝ) → K × J → ℝ :=
fun {I : Type u_1} {J : Type u_2} {K : Type u_3} [Fintype I] [DecidableEq K] (f : I → K) (P : I × J → ℝ) (z : K × J) =>
  ∑ x : I with f x = z.1, P (x, z.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Conditional.coarse

/--
info: def ObeliskV6.Analysis.Information.Conditional.glue.{u_1, u_2, u_3} : {I : Type u_1} →
  {J : Type u_2} → {K : Type u_3} → [Fintype I] → [Fintype J] → [DecidableEq K] → (I → K) → (I × J → ℝ) → I × J → ℝ :=
fun {I : Type u_1} {J : Type u_2} {K : Type u_3} [Fintype I] [Fintype J] [DecidableEq K] (f : I → K) (P : I × J → ℝ)
    (z : I × J) =>
  ObeliskV6.Analysis.Information.Shannon.rowTot P z.1 *
      ObeliskV6.Analysis.Information.Conditional.coarse f P (f z.1, z.2) /
    ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Information.Conditional.coarse f P) (f z.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Conditional.glue

/--
info: 'ObeliskV6.Analysis.Information.Conditional.rowTot_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.rowTot_coarse

/--
info: ObeliskV6.Analysis.Information.Conditional.rowTot_coarse.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) (P : I × J → ℝ) (k : K) :
  ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Information.Conditional.coarse f P) k =
    ∑ x : I with f x = k, ObeliskV6.Analysis.Information.Shannon.rowTot P x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.rowTot_coarse

/--
info: 'ObeliskV6.Analysis.Information.Conditional.sum_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.sum_coarse

/--
info: ObeliskV6.Analysis.Information.Conditional.sum_coarse.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) (P : I × J → ℝ) (g : K × J → ℝ) :
  ∑ z : I × J, P z * g (f z.1, z.2) = ∑ w : K × J, ObeliskV6.Analysis.Information.Conditional.coarse f P w * g w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.sum_coarse

/--
info: 'ObeliskV6.Analysis.Information.Conditional.sum_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.sum_row

/--
info: ObeliskV6.Analysis.Information.Conditional.sum_row.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  (P : I × J → ℝ) (g : I → ℝ) :
  ∑ z : I × J, P z * g z.1 = ∑ x : I, ObeliskV6.Analysis.Information.Shannon.rowTot P x * g x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.sum_row

/--
info: 'ObeliskV6.Analysis.Information.Conditional.sum_row_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.sum_row_coarse

/--
info: ObeliskV6.Analysis.Information.Conditional.sum_row_coarse.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) (P : I × J → ℝ) (g : K → ℝ) :
  ∑ x : I, ObeliskV6.Analysis.Information.Shannon.rowTot P x * g (f x) =
    ∑ k : K,
      ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Information.Conditional.coarse f P) k * g k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.sum_row_coarse

/--
info: 'ObeliskV6.Analysis.Information.Conditional.sum_mul_log_eq_neg_ent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.sum_mul_log_eq_neg_ent

/--
info: ObeliskV6.Analysis.Information.Conditional.sum_mul_log_eq_neg_ent.{u_4} {ι : Type u_4} [Fintype ι] (p : ι → ℝ) :
  ∑ i : ι, p i * Real.log (p i) = -ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.sum_mul_log_eq_neg_ent

/--
info: 'ObeliskV6.Analysis.Information.Conditional.coarse_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.coarse_ge

/--
info: ObeliskV6.Analysis.Information.Conditional.coarse_ge.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z)
  (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Conditional.coarse f P (f z.1, z.2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.coarse_ge

/--
info: 'ObeliskV6.Analysis.Information.Conditional.coarse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.coarse_nonneg

/--
info: ObeliskV6.Analysis.Information.Conditional.coarse_nonneg.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z)
  (w : K × J) : 0 ≤ ObeliskV6.Analysis.Information.Conditional.coarse f P w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.coarse_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Conditional.glue_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.glue_pos_of

/--
info: ObeliskV6.Analysis.Information.Conditional.glue_pos_of.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z)
  {z : I × J} (hz : 0 < P z) : 0 < ObeliskV6.Analysis.Information.Conditional.glue f P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.glue_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Conditional.glue_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.glue_nonneg

/--
info: ObeliskV6.Analysis.Information.Conditional.glue_nonneg.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z)
  (z : I × J) : 0 ≤ ObeliskV6.Analysis.Information.Conditional.glue f P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.glue_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_sub

/--
info: ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_sub.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) :
  ObeliskV6.Analysis.Information.Conditional.condEnt (ObeliskV6.Analysis.Information.Conditional.coarse f P) -
      ObeliskV6.Analysis.Information.Conditional.condEnt P =
    ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.Conditional.glue f P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_sub

/--
info: 'ObeliskV6.Analysis.Information.Conditional.sum_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.sum_glue

/--
info: ObeliskV6.Analysis.Information.Conditional.sum_glue.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) :
  ∑ z : I × J, ObeliskV6.Analysis.Information.Conditional.glue f P z = ∑ z : I × J, P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.sum_glue

/--
info: 'ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_ge

/--
info: ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_ge.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) :
  ObeliskV6.Analysis.Information.Conditional.condEnt P ≤
    ObeliskV6.Analysis.Information.Conditional.condEnt (ObeliskV6.Analysis.Information.Conditional.coarse f P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_ge

/--
info: 'ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_eq_iff

/--
info: ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_eq_iff.{u_1, u_2, u_3} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (f : I → K) {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 < P z) :
  ObeliskV6.Analysis.Information.Conditional.condEnt (ObeliskV6.Analysis.Information.Conditional.coarse f P) =
      ObeliskV6.Analysis.Information.Conditional.condEnt P ↔
    P = ObeliskV6.Analysis.Information.Conditional.glue f P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Conditional.condEnt_coarse_eq_iff
