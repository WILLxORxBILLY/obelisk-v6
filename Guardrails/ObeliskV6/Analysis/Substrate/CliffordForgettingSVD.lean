import ObeliskV6.Analysis.Substrate.CliffordForgettingSVD

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordForgettingSVD`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordForgettingSVD — `ObeliskV6/Analysis/Substrate/CliffordForgettingSVD.lean` -/

/--
info: def Obelisk.Substrate.CliffordSign.traceNorm.{u_1} : {κ : Type u_1} →
  [Fintype κ] → [DecidableEq κ] → {H : Obelisk.Substrate.CliffordCarrier.Mat κ} → Matrix.IsHermitian H → ℝ :=
fun {κ : Type u_1} [Fintype κ] [DecidableEq κ] {H : Obelisk.Substrate.CliffordCarrier.Mat κ}
    (hH : Matrix.IsHermitian H) =>
  ∑ i : κ, |hH.eigenvalues i|
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.traceNorm

/--
info: 'Obelisk.Substrate.CliffordSign.tr_mul_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_mul_diagonal

/--
info: Obelisk.Substrate.CliffordSign.tr_mul_diagonal.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  (R : Obelisk.Substrate.CliffordCarrier.Mat κ) (f : κ → ℝ) :
  Obelisk.Substrate.CliffordCarrier.tr (R * Matrix.diagonal fun (i : κ) => (↑(f i) : ℂ)) = ∑ i : κ, (R i i).re * f i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_mul_diagonal

/--
info: 'Obelisk.Substrate.CliffordSign.proj_diag_re_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.proj_diag_re_mem

/--
info: Obelisk.Substrate.CliffordSign.proj_diag_re_mem.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {R : Obelisk.Substrate.CliffordCarrier.Mat κ} (hR : Obelisk.Substrate.CliffordSign.IsProj R) (i : κ) :
  0 ≤ (R i i).re ∧ (R i i).re ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.proj_diag_re_mem

/--
info: 'Obelisk.Substrate.CliffordSign.tr_proj_mul_diagonal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_proj_mul_diagonal_le

/--
info: Obelisk.Substrate.CliffordSign.tr_proj_mul_diagonal_le.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {R : Obelisk.Substrate.CliffordCarrier.Mat κ} (hR : Obelisk.Substrate.CliffordSign.IsProj R) (f : κ → ℝ) :
  Obelisk.Substrate.CliffordCarrier.tr (R * Matrix.diagonal fun (i : κ) => (↑(f i) : ℂ)) ≤ ∑ i : κ, max 0 (f i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_proj_mul_diagonal_le

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.eU.{u_1} : {κ : Type u_1} →
  [Fintype κ] →
    [DecidableEq κ] →
      {H : Obelisk.Substrate.CliffordCarrier.Mat κ} → Matrix.IsHermitian H → Obelisk.Substrate.CliffordCarrier.Mat κ :=
fun {κ : Type u_1} [Fintype κ] [DecidableEq κ] {H : Obelisk.Substrate.CliffordCarrier.Mat κ}
    (hH : Matrix.IsHermitian H) =>
  (↑hH.eigenvectorUnitary : Matrix κ κ ℂ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.eU

/--
info: 'Obelisk.Substrate.CliffordSign.eU_star_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.eU_star_mul

/--
info: Obelisk.Substrate.CliffordSign.eU_star_mul.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  star (Obelisk.Substrate.CliffordSign.eU hH) * Obelisk.Substrate.CliffordSign.eU hH = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.eU_star_mul

/--
info: 'Obelisk.Substrate.CliffordSign.eU_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.eU_mul_star

/--
info: Obelisk.Substrate.CliffordSign.eU_mul_star.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  Obelisk.Substrate.CliffordSign.eU hH * star (Obelisk.Substrate.CliffordSign.eU hH) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.eU_mul_star

/--
info: 'Obelisk.Substrate.CliffordSign.H_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.H_spectral

/--
info: Obelisk.Substrate.CliffordSign.H_spectral.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  H =
    (Obelisk.Substrate.CliffordSign.eU hH * Matrix.diagonal fun (i : κ) => (↑(hH.eigenvalues i) : ℂ)) *
      star (Obelisk.Substrate.CliffordSign.eU hH)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.H_spectral

/--
info: 'Obelisk.Substrate.CliffordSign.conj_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.conj_proj

/--
info: Obelisk.Substrate.CliffordSign.conj_proj.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H)
  {Q : Obelisk.Substrate.CliffordCarrier.Mat κ} (hQ : Obelisk.Substrate.CliffordSign.IsProj Q) :
  Obelisk.Substrate.CliffordSign.IsProj
    (star (Obelisk.Substrate.CliffordSign.eU hH) * Q * Obelisk.Substrate.CliffordSign.eU hH)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.conj_proj

/--
info: 'Obelisk.Substrate.CliffordSign.tr_proj_mul_le_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_proj_mul_le_pos

/--
info: Obelisk.Substrate.CliffordSign.tr_proj_mul_le_pos.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H)
  {Q : Obelisk.Substrate.CliffordCarrier.Mat κ} (hQ : Obelisk.Substrate.CliffordSign.IsProj Q) :
  Obelisk.Substrate.CliffordCarrier.tr (Q * H) ≤ ∑ i : κ, max 0 (hH.eigenvalues i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_proj_mul_le_pos

/--
info: def Obelisk.Substrate.CliffordSign.posProj.{u_1} : {κ : Type u_1} →
  [Fintype κ] →
    [DecidableEq κ] →
      {H : Obelisk.Substrate.CliffordCarrier.Mat κ} → Matrix.IsHermitian H → Obelisk.Substrate.CliffordCarrier.Mat κ :=
fun {κ : Type u_1} [Fintype κ] [DecidableEq κ] {H : Obelisk.Substrate.CliffordCarrier.Mat κ}
    (hH : Matrix.IsHermitian H) =>
  (Obelisk.Substrate.CliffordSign.eU hH * Matrix.diagonal fun (i : κ) => if 0 < hH.eigenvalues i then 1 else 0) *
    star (Obelisk.Substrate.CliffordSign.eU hH)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.posProj

/--
info: 'Obelisk.Substrate.CliffordSign.posProj_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.posProj_proj

/--
info: Obelisk.Substrate.CliffordSign.posProj_proj.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  Obelisk.Substrate.CliffordSign.IsProj (Obelisk.Substrate.CliffordSign.posProj hH)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.posProj_proj

/--
info: 'Obelisk.Substrate.CliffordSign.tr_posProj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_posProj_mul

/--
info: Obelisk.Substrate.CliffordSign.tr_posProj_mul.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.posProj hH * H) =
    ∑ i : κ, max 0 (hH.eigenvalues i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_posProj_mul

/--
info: 'Obelisk.Substrate.CliffordSign.measuredGap_eq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.measuredGap_eq_pos

/--
info: Obelisk.Substrate.CliffordSign.measuredGap_eq_pos.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {A B : Obelisk.Substrate.CliffordCarrier.Mat κ} (hAB : Matrix.IsHermitian (A - B)) :
  Obelisk.Substrate.CliffordSign.measuredGap A B = ∑ i : κ, max 0 (hAB.eigenvalues i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.measuredGap_eq_pos

/--
info: 'Obelisk.Substrate.CliffordSign.sum_eigenvalues_eq_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_eigenvalues_eq_tr

/--
info: Obelisk.Substrate.CliffordSign.sum_eigenvalues_eq_tr.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {H : Obelisk.Substrate.CliffordCarrier.Mat κ} (hH : Matrix.IsHermitian H) :
  ∑ i : κ, hH.eigenvalues i = Obelisk.Substrate.CliffordCarrier.tr H
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_eigenvalues_eq_tr

/--
info: 'Obelisk.Substrate.CliffordSign.measuredGap_eq_half_traceNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.measuredGap_eq_half_traceNorm

/--
info: Obelisk.Substrate.CliffordSign.measuredGap_eq_half_traceNorm.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {A B : Obelisk.Substrate.CliffordCarrier.Mat κ} (hAB : Matrix.IsHermitian (A - B))
  (htr : Obelisk.Substrate.CliffordCarrier.tr A = Obelisk.Substrate.CliffordCarrier.tr B) :
  Obelisk.Substrate.CliffordSign.measuredGap A B = Obelisk.Substrate.CliffordSign.traceNorm hAB / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.measuredGap_eq_half_traceNorm

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.SVD.RMat : ℕ → Type :=
fun (d : ℕ) => Matrix (Fin d) (Fin d) ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.RMat

/--
info: def Obelisk.Substrate.CliffordSign.SVD.pairing : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.SVD.RMat d → Obelisk.Substrate.CliffordSign.SVD.RMat d → ℝ :=
fun {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.SVD.RMat d) => ∑ i : Fin d, ∑ j : Fin d, O i j * M i j
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.pairing

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.pairing_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.pairing_eq_trace

/--
info: Obelisk.Substrate.CliffordSign.SVD.pairing_eq_trace {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  Obelisk.Substrate.CliffordSign.SVD.pairing O M = (Matrix.transpose O * M).trace
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.pairing_eq_trace

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.gram_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.gram_psd

/--
info: Obelisk.Substrate.CliffordSign.SVD.gram_psd {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  (Matrix.conjTranspose M * M).PosSemidef
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.gram_psd

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.SVD.gramEig : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.SVD.RMat d → Fin d → ℝ :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k : Fin d) => ⋯.eigenvalues k
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.gramEig

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.gramEig_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.gramEig_nonneg

/--
info: Obelisk.Substrate.CliffordSign.SVD.gramEig_nonneg {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k : Fin d) :
  0 ≤ Obelisk.Substrate.CliffordSign.SVD.gramEig M k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.gramEig_nonneg

/--
info: def Obelisk.Substrate.CliffordSign.SVD.singular : {d : ℕ} → Obelisk.Substrate.CliffordSign.SVD.RMat d → Fin d → ℝ :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k : Fin d) =>
  √(Obelisk.Substrate.CliffordSign.SVD.gramEig M k)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.singular

/--
info: def Obelisk.Substrate.CliffordSign.SVD.nuclearNorm : {d : ℕ} → Obelisk.Substrate.CliffordSign.SVD.RMat d → ℝ :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) =>
  ∑ k : Fin d, Obelisk.Substrate.CliffordSign.SVD.singular M k
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.singular_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.singular_sq

/--
info: Obelisk.Substrate.CliffordSign.SVD.singular_sq {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k : Fin d) :
  Obelisk.Substrate.CliffordSign.SVD.singular M k ^ 2 = Obelisk.Substrate.CliffordSign.SVD.gramEig M k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.singular_sq

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.gram_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.gram_entry

/--
info: Obelisk.Substrate.CliffordSign.SVD.gram_entry {d : ℕ} (P : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k l : Fin d) :
  (Matrix.transpose P * P) k l = ∑ i : Fin d, P i k * P i l
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.gram_entry

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.col_sq_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.col_sq_of_orth

/--
info: Obelisk.Substrate.CliffordSign.SVD.col_sq_of_orth {d : ℕ} (P : Obelisk.Substrate.CliffordSign.SVD.RMat d)
  (hP : Matrix.transpose P * P = 1) (k : Fin d) : ∑ i : Fin d, P i k ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.col_sq_of_orth

/--
info: def Obelisk.Substrate.CliffordSign.SVD.rU : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.SVD.RMat d → Obelisk.Substrate.CliffordSign.SVD.RMat d :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) => (↑⋯.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.rU

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.rU_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.rU_tmul

/--
info: Obelisk.Substrate.CliffordSign.SVD.rU_tmul {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  Matrix.transpose (Obelisk.Substrate.CliffordSign.SVD.rU M) * Obelisk.Substrate.CliffordSign.SVD.rU M = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.rU_tmul

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.rU_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.rU_mult

/--
info: Obelisk.Substrate.CliffordSign.SVD.rU_mult {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  Obelisk.Substrate.CliffordSign.SVD.rU M * Matrix.transpose (Obelisk.Substrate.CliffordSign.SVD.rU M) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.rU_mult

/--
info: def Obelisk.Substrate.CliffordSign.SVD.rW : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.SVD.RMat d → Obelisk.Substrate.CliffordSign.SVD.RMat d :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) => M * Obelisk.Substrate.CliffordSign.SVD.rU M
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.rW

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.rW_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.rW_gram

/--
info: Obelisk.Substrate.CliffordSign.SVD.rW_gram {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  Matrix.transpose (Obelisk.Substrate.CliffordSign.SVD.rW M) * Obelisk.Substrate.CliffordSign.SVD.rW M =
    Matrix.diagonal (Obelisk.Substrate.CliffordSign.SVD.gramEig M)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.rW_gram

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.rW_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.rW_col

/--
info: Obelisk.Substrate.CliffordSign.SVD.rW_col {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k l : Fin d) :
  ∑ i : Fin d, Obelisk.Substrate.CliffordSign.SVD.rW M i k * Obelisk.Substrate.CliffordSign.SVD.rW M i l =
    if k = l then Obelisk.Substrate.CliffordSign.SVD.gramEig M k else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.rW_col

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.rW_col_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.rW_col_sq

/--
info: Obelisk.Substrate.CliffordSign.SVD.rW_col_sq {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) (k : Fin d) :
  ∑ i : Fin d, Obelisk.Substrate.CliffordSign.SVD.rW M i k * Obelisk.Substrate.CliffordSign.SVD.rW M i k =
    Obelisk.Substrate.CliffordSign.SVD.gramEig M k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.rW_col_sq

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.M_eq_rW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.M_eq_rW

/--
info: Obelisk.Substrate.CliffordSign.SVD.M_eq_rW {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  M = Obelisk.Substrate.CliffordSign.SVD.rW M * Matrix.transpose (Obelisk.Substrate.CliffordSign.SVD.rU M)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.M_eq_rW

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.pairing_eq_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.pairing_eq_cols

/--
info: Obelisk.Substrate.CliffordSign.SVD.pairing_eq_cols {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  Obelisk.Substrate.CliffordSign.SVD.pairing O M =
    ∑ k : Fin d,
      ∑ i : Fin d, (O * Obelisk.Substrate.CliffordSign.SVD.rU M) i k * Obelisk.Substrate.CliffordSign.SVD.rW M i k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.pairing_eq_cols

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.pairing_le_nuclearNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.pairing_le_nuclearNorm

/--
info: Obelisk.Substrate.CliffordSign.SVD.pairing_le_nuclearNorm {d : ℕ} (M O : Obelisk.Substrate.CliffordSign.SVD.RMat d)
  (hO : Matrix.transpose O * O = 1) :
  Obelisk.Substrate.CliffordSign.SVD.pairing O M ≤ Obelisk.Substrate.CliffordSign.SVD.nuclearNorm M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.pairing_le_nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.exists_pairing_eq_nuclearNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.exists_pairing_eq_nuclearNorm

/--
info: Obelisk.Substrate.CliffordSign.SVD.exists_pairing_eq_nuclearNorm {d : ℕ}
  (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  ∃ (O : Obelisk.Substrate.CliffordSign.SVD.RMat d),
    Matrix.transpose O * O = 1 ∧
      Obelisk.Substrate.CliffordSign.SVD.pairing O M = Obelisk.Substrate.CliffordSign.SVD.nuclearNorm M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.exists_pairing_eq_nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.isGreatest_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.isGreatest_pairing

/--
info: Obelisk.Substrate.CliffordSign.SVD.isGreatest_pairing {d : ℕ} (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  IsGreatest
    {x : ℝ |
      ∃ (O : Obelisk.Substrate.CliffordSign.SVD.RMat d),
        Matrix.transpose O * O = 1 ∧ Obelisk.Substrate.CliffordSign.SVD.pairing O M = x}
    (Obelisk.Substrate.CliffordSign.SVD.nuclearNorm M)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.isGreatest_pairing

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.fromChoi_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.fromChoi_add_apply

/--
info: Obelisk.Substrate.CliffordSign.SVD.fromChoi_add_apply.{u} {ι : Type u} [Fintype ι]
  (J₁ J₂ : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.fromChoi (J₁ + J₂) :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    (Obelisk.Substrate.CliffordSign.fromChoi J₁ :
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
        X +
      (Obelisk.Substrate.CliffordSign.fromChoi J₂ :
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
        X
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.fromChoi_add_apply

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.fromChoi_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.fromChoi_smul_apply

/--
info: Obelisk.Substrate.CliffordSign.SVD.fromChoi_smul_apply.{u} {ι : Type u} [Fintype ι] (r : ℝ)
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.fromChoi (r • J) :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    r •
      (Obelisk.Substrate.CliffordSign.fromChoi J :
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
        X
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.fromChoi_smul_apply

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.fromChoi_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.fromChoi_sum_apply

/--
info: Obelisk.Substrate.CliffordSign.SVD.fromChoi_sum_apply.{u, u_1} {ι : Type u} [Fintype ι] {K : Type u_1} (s : Finset K)
  (J : K → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.fromChoi (∑ k ∈ s, J k) :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    ∑ k ∈ s,
      (Obelisk.Substrate.CliffordSign.fromChoi (J k) :
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
        X
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.fromChoi_sum_apply

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.fromChoi_kron_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.fromChoi_kron_apply

/--
info: Obelisk.Substrate.CliffordSign.SVD.fromChoi_kron_apply.{u} {ι : Type u} [Fintype ι]
  (E ρ X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.fromChoi (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose E) ρ) :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    (E * X).trace • ρ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.fromChoi_kron_apply

/--
info: def Obelisk.Substrate.CliffordSign.SVD.firstMatrix.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordSign.ChannelMap ι → Obelisk.Substrate.CliffordSign.SVD.RMat d :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (i j : Fin d) =>
    (↑(Fintype.card ι) : ℝ)⁻¹ *
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.gen F i *
          (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
            (Obelisk.Substrate.CliffordSign.gen D j))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.firstMatrix

/--
info: def Obelisk.Substrate.CliffordSign.SVD.ErasesHigher.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Obelisk.Substrate.CliffordSign.ChannelMap ι → Prop :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
    Obelisk.Substrate.CliffordSign.Higher a →
      (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
          (Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) a)) =
        0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.ErasesHigher

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.gamma_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.gamma_expand

/--
info: Obelisk.Substrate.CliffordSign.SVD.gamma_expand.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x =
    ∑ i : Fin d, x i • Obelisk.Substrate.CliffordSign.gen D i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.gamma_expand

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.dot_mulVec_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.dot_mulVec_orth

/--
info: Obelisk.Substrate.CliffordSign.SVD.dot_mulVec_orth {d : ℕ} (O : Obelisk.Substrate.CliffordSign.SVD.RMat d)
  (hO : Matrix.transpose O * O = 1) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot (Matrix.mulVec O x) (Matrix.mulVec O x) =
    Obelisk.Substrate.CliffordCarrier.dot x x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.dot_mulVec_orth

/--
info: def Obelisk.Substrate.CliffordSign.SVD.rotate.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          (O : Obelisk.Substrate.CliffordSign.SVD.RMat d) →
            Matrix.transpose O * O = 1 → Obelisk.Substrate.CliffordCarrier.BalancedData d ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (O : Obelisk.Substrate.CliffordSign.SVD.RMat d) (hO : Matrix.transpose O * O = 1) =>
  { gamma := F.gamma ∘ₗ (Matrix.toLin' : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) O, hermitian := ⋯,
    square := ⋯, trace_zero := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.rotate

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.gen_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.gen_rotate

/--
info: Obelisk.Substrate.CliffordSign.SVD.gen_rotate.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (O : Obelisk.Substrate.CliffordSign.SVD.RMat d)
  (hO : Matrix.transpose O * O = 1) (j : Fin d) :
  Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordSign.SVD.rotate F O hO) j =
    ∑ i : Fin d, O i j • Obelisk.Substrate.CliffordSign.gen F i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.gen_rotate

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.transfer_rotate_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.transfer_rotate_single

/--
info: Obelisk.Substrate.CliffordSign.SVD.transfer_rotate_single.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (O : Obelisk.Substrate.CliffordSign.SVD.RMat d) (hO : Matrix.transpose O * O = 1) (j : Fin d) :
  Obelisk.Substrate.CliffordSign.transfer D (Obelisk.Substrate.CliffordSign.SVD.rotate F O hO) L
      (Obelisk.Substrate.CliffordSign.singletonMask j) =
    ∑ i : Fin d, O i j * Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F L i j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.transfer_rotate_single

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.pairing_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.pairing_le_one

/--
info: Obelisk.Substrate.CliffordSign.SVD.pairing_le_one.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) (hE : Obelisk.Substrate.CliffordSign.SVD.ErasesHigher D L)
  (O : Obelisk.Substrate.CliffordSign.SVD.RMat d) (hO : Matrix.transpose O * O = 1) :
  Obelisk.Substrate.CliffordSign.SVD.pairing O (Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F L) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.pairing_le_one

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.nuclearNorm_firstMatrix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.nuclearNorm_firstMatrix_le

/--
info: Obelisk.Substrate.CliffordSign.SVD.nuclearNorm_firstMatrix_le.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) (hE : Obelisk.Substrate.CliffordSign.SVD.ErasesHigher D L) :
  Obelisk.Substrate.CliffordSign.SVD.nuclearNorm (Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F L) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.nuclearNorm_firstMatrix_le

/--
info: def Obelisk.Substrate.CliffordSign.SVD.mpChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            {K : Type} →
              [Fintype K] →
                (K → Obelisk.Substrate.CliffordCarrier.Contrast d) →
                  (K → Obelisk.Substrate.CliffordCarrier.Contrast d) → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    {K : Type} [Fintype K] (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  (↑(Fintype.card ι) : ℝ)⁻¹ •
    (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 1 +
      ∑ k : K,
        Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
          (Matrix.transpose
            ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (v k)))
          ((F.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (w k)))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.mpChoi

/--
info: def Obelisk.Substrate.CliffordSign.SVD.mpChannel.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            {K : Type} →
              [Fintype K] →
                (K → Obelisk.Substrate.CliffordCarrier.Contrast d) →
                  (K → Obelisk.Substrate.CliffordCarrier.Contrast d) → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    {K : Type} [Fintype K] (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  Obelisk.Substrate.CliffordSign.fromChoi (Obelisk.Substrate.CliffordSign.SVD.mpChoi D F v w)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SVD.mpChannel

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_apply

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_apply.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K]
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) (X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    (↑(Fintype.card ι) : ℝ)⁻¹ •
      (Matrix.trace X • 1 +
        ∑ k : K,
          ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (v k) *
                X).trace •
            (F.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (w k))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_apply

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.trace_gamma_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.trace_gamma_mul

/--
info: Obelisk.Substrate.CliffordSign.SVD.trace_gamma_mul.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
        (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) y).trace =
    (↑((↑(Fintype.card ι) : ℝ) * Obelisk.Substrate.CliffordCarrier.dot x y) : ℂ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.trace_gamma_mul

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_tp

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_tp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K]
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordSign.TracePreserving (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_tp

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChoi_separable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChoi_separable

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChoi_separable.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K] (σ : K → ℝ)
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 1 +
      ∑ k : K,
        Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
          (Matrix.transpose
            ((D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (v k)))
          ((F.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) (w k)) =
    (1 - ∑ k : K, σ k) • Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 1 +
      ∑ k : K,
        (1 / 2) •
          (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (D.unnorm 1 (v k)))
              (F.unnorm (σ k) (w k)) +
            Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (D.unnorm 1 (-v k)))
              (F.unnorm (σ k) (-w k)))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChoi_separable

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChoi_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChoi_psd

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChoi_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K] (σ : K → ℝ)
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) (hσ : ∀ (k : K), 0 ≤ σ k)
  (hv : ∀ (k : K), Obelisk.Substrate.CliffordCarrier.dot (v k) (v k) ≤ 1)
  (hw : ∀ (k : K), Obelisk.Substrate.CliffordCarrier.dot (w k) (w k) ≤ σ k ^ 2) (hsum : ∑ k : K, σ k ≤ 1) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.SVD.mpChoi D F v w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChoi_psd

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_cptp

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_cptp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K] (σ : K → ℝ)
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) (hσ : ∀ (k : K), 0 ≤ σ k)
  (hv : ∀ (k : K), Obelisk.Substrate.CliffordCarrier.dot (v k) (v k) ≤ 1)
  (hw : ∀ (k : K), Obelisk.Substrate.CliffordCarrier.dot (w k) (w k) ≤ σ k ^ 2) (hsum : ∑ k : K, σ k ≤ 1) :
  Obelisk.Substrate.CliffordSign.CPTP (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_cptp

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_measure_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_measure_prepare

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_measure_prepare.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K] (σ : K → ℝ)
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) (X : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      X =
    (↑(Fintype.card ι) : ℝ)⁻¹ •
      ((1 - ∑ k : K, σ k) • Matrix.trace X • 1 +
        ∑ k : K,
          (1 / 2) •
            ((D.unnorm 1 (v k) * X).trace • F.unnorm (σ k) (w k) +
              (D.unnorm 1 (-v k) * X).trace • F.unnorm (σ k) (-w k)))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_measure_prepare

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_first

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_first.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K]
  (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w) =
    (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (i j : Fin d) => ∑ k : K, w k i * v k j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_first

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.mpChannel_erases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.mpChannel_erases

/--
info: Obelisk.Substrate.CliffordSign.SVD.mpChannel_erases.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {K : Type} [Fintype K]
  (hD : Obelisk.Substrate.CliffordSign.WordTraceless D) (v w : K → Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordSign.SVD.ErasesHigher D (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F v w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.mpChannel_erases

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.first_order_nuclear_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.first_order_nuclear_iff

/--
info: Obelisk.Substrate.CliffordSign.SVD.first_order_nuclear_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (hD : Obelisk.Substrate.CliffordSign.WordTraceless D) (M : Obelisk.Substrate.CliffordSign.SVD.RMat d) :
  (∃ (L : Obelisk.Substrate.CliffordSign.ChannelMap ι),
      Obelisk.Substrate.CliffordSign.CPTP L ∧
        Obelisk.Substrate.CliffordSign.SVD.ErasesHigher D L ∧
          Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F L = M) ↔
    Obelisk.Substrate.CliffordSign.SVD.nuclearNorm M ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.first_order_nuclear_iff

/--
info: 'Obelisk.Substrate.CliffordSign.SVD.measure_prepare_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SVD.measure_prepare_attains

/--
info: Obelisk.Substrate.CliffordSign.SVD.measure_prepare_attains.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (hD : Obelisk.Substrate.CliffordSign.WordTraceless D) (M : Obelisk.Substrate.CliffordSign.SVD.RMat d)
  (h : Obelisk.Substrate.CliffordSign.SVD.nuclearNorm M ≤ 1) :
  Obelisk.Substrate.CliffordSign.CPTP
      (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F
        (fun (k j : Fin d) => Obelisk.Substrate.CliffordSign.SVD.rU M j k) fun (k i : Fin d) =>
        Obelisk.Substrate.CliffordSign.SVD.rW M i k) ∧
    Obelisk.Substrate.CliffordSign.SVD.ErasesHigher D
        (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F
          (fun (k j : Fin d) => Obelisk.Substrate.CliffordSign.SVD.rU M j k) fun (k i : Fin d) =>
          Obelisk.Substrate.CliffordSign.SVD.rW M i k) ∧
      Obelisk.Substrate.CliffordSign.SVD.firstMatrix D F
          (Obelisk.Substrate.CliffordSign.SVD.mpChannel D F
            (fun (k j : Fin d) => Obelisk.Substrate.CliffordSign.SVD.rU M j k) fun (k i : Fin d) =>
            Obelisk.Substrate.CliffordSign.SVD.rW M i k) =
        M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SVD.measure_prepare_attains

/--
info: 'Obelisk.Substrate.CliffordSign.J₁_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.J₁_hermitian

/--
info: Obelisk.Substrate.CliffordSign.J₁_hermitian (d : ℕ) : Matrix.IsHermitian (Obelisk.Substrate.CliffordSign.J₁ d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.J₁_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.tr_J₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_J₁

/--
info: Obelisk.Substrate.CliffordSign.tr_J₁ (d : ℕ) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.J₁ d) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_J₁

/--
info: 'Obelisk.Substrate.CliffordSign.measuredGap_choi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.measuredGap_choi_eq

/--
info: Obelisk.Substrate.CliffordSign.measuredGap_choi_eq (d : ℕ)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) :
  Obelisk.Substrate.CliffordSign.measuredGap (Obelisk.Substrate.CliffordSign.normalizedChoi L)
      (Obelisk.Substrate.CliffordSign.J₁ d) =
    Obelisk.Substrate.CliffordSign.traceNorm ⋯ / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.measuredGap_choi_eq

/--
info: 'Obelisk.Substrate.CliffordSign.forgetting_defect_traceNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.forgetting_defect_traceNorm

/--
info: Obelisk.Substrate.CliffordSign.forgetting_defect_traceNorm (d : ℕ) :
  IsLeast
      {δ : ℝ |
        ∃ (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) (hL :
          Obelisk.Substrate.CliffordSign.CPTP L), Obelisk.Substrate.CliffordSign.traceNorm ⋯ / 2 = δ}
      (Obelisk.Substrate.CliffordSign.negMass d) ∧
    Obelisk.Substrate.CliffordSign.traceNorm ⋯ / 2 = Obelisk.Substrate.CliffordSign.negMass d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.forgetting_defect_traceNorm
