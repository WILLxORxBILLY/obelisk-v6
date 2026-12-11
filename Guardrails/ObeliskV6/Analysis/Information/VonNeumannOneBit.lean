import ObeliskV6.Analysis.Information.VonNeumannOneBit

/-! # Guard entries for `ObeliskV6.Analysis.Information.VonNeumannOneBit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.VonNeumannOneBit — `ObeliskV6/Analysis/Information/VonNeumannOneBit.lean` -/

/--
info: def ObeliskV6.Analysis.Information.VonNeumannOneBit.eta : ℝ → ℝ :=
fun (x : ℝ) => -(x * Real.log x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.VonNeumannOneBit.eta

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_zero

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_zero : ObeliskV6.Analysis.Information.VonNeumannOneBit.eta 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_zero

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_mul

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_mul {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.eta (c * x) =
    c * ObeliskV6.Analysis.Information.VonNeumannOneBit.eta x - c * Real.log c * x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.eta_mul

/--
info: def ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → {A : Matrix d d ℝ} → A.IsHermitian → ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsHermitian) =>
  ∑ i : d, ObeliskV6.Analysis.Information.VonNeumannOneBit.eta (hA.eigenvalues i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy

/--
info: def ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → {A : Matrix d d ℝ} → A.PosSemidef → Matrix d d ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ} (hA : A.PosSemidef) =>
  ((↑⋯.eigenvectorUnitary : Matrix d d ℝ) * Matrix.diagonal fun (i : d) => √(⋯.eigenvalues i)) *
    star (↑⋯.eigenvectorUnitary : Matrix d d ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_isHermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_isHermitian

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_isHermitian.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.PosSemidef) : (ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat hA).IsHermitian
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_isHermitian

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_mul_self

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_mul_self.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.PosSemidef) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat hA *
      ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat hA =
    A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat_mul_self

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_eq_of_charpoly_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_eq_of_charpoly_eq

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_eq_of_charpoly_eq.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy hA =
    ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy hB
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_eq_of_charpoly_eq

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_mul_transpose_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_mul_transpose_comm

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_mul_transpose_comm.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (B : Matrix d d ℝ) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ =
    ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_mul_transpose_comm

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_add_of_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_add_of_mul_eq_zero

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_add_of_mul_eq_zero.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ =
    ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy hA +
      ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy hB
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_add_of_mul_eq_zero

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.isHermitian_smul_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.isHermitian_smul_real

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.isHermitian_smul_real.{u_1} {d : Type u_1} {A : Matrix d d ℝ}
  (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.isHermitian_smul_real

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_smul

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_smul.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ =
    c * ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ - c * Real.log c * A.trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy_smul

/--
info: def ObeliskV6.Analysis.Information.VonNeumannOneBit.logMat.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → {A : Matrix d d ℝ} → A.IsHermitian → Matrix d d ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ} (hA : A.IsHermitian) =>
  ((↑hA.eigenvectorUnitary : Matrix d d ℝ) * Matrix.diagonal fun (i : d) => Real.log (hA.eigenvalues i)) *
    star (↑hA.eigenvectorUnitary : Matrix d d ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.VonNeumannOneBit.logMat

/--
info: def ObeliskV6.Analysis.Information.VonNeumannOneBit.qRelEnt.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → {A B : Matrix d d ℝ} → A.IsHermitian → B.IsHermitian → ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) =>
  -ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy hA -
    (A * ObeliskV6.Analysis.Information.VonNeumannOneBit.logMat hB).trace
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.VonNeumannOneBit.qRelEnt

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.trace_mul_logMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.trace_mul_logMat

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.trace_mul_logMat.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
  (A * ObeliskV6.Analysis.Information.VonNeumannOneBit.logMat hB).trace =
    ∑ i : d,
      ∑ j : d,
        hA.eigenvalues i *
            (star (↑hA.eigenvectorUnitary : Matrix d d ℝ) * (↑hB.eigenvectorUnitary : Matrix d d ℝ)) i j ^ 2 *
          Real.log (hB.eigenvalues j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.trace_mul_logMat

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.klein_nonneg_and_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.klein_nonneg_and_eq_iff

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.klein_nonneg_and_eq_iff.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : A.trace = B.trace)
  (hsupp :
    ∀ (i j : d),
      ⋯.eigenvalues j = 0 →
        ⋯.eigenvalues i *
            (star (↑⋯.eigenvectorUnitary : Matrix d d ℝ) * (↑⋯.eigenvectorUnitary : Matrix d d ℝ)) i j ^ 2 =
          0) :
  0 ≤ ObeliskV6.Analysis.Information.VonNeumannOneBit.qRelEnt ⋯ ⋯ ∧
    (ObeliskV6.Analysis.Information.VonNeumannOneBit.qRelEnt ⋯ ⋯ = 0 ↔ A = B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.klein_nonneg_and_eq_iff

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.luders_isHermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.luders_isHermitian

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.luders_isHermitian.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {ρ Q : Matrix d d ℝ} (hρ : ρ.IsHermitian) (hQs : Q.IsHermitian) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q ρ).IsHermitian
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.luders_isHermitian

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {ρ Q : Matrix d d ℝ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hQ : Q * Q = Q) (hQs : Q.IsHermitian) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ -
        ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ ≤
      Real.log 2 ∧
    (ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ -
          ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ =
        Real.log 2 ↔
      ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat hρ * Q *
          ObeliskV6.Analysis.Information.VonNeumannOneBit.sqrtMat hρ =
        (1 / 2) • ρ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit

/--
info: 'ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit_faithful_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit_faithful_iff

/--
info: ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit_faithful_iff.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] {ρ P Q : Matrix d d ℝ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hP : P * P = P) (hPs : P.IsHermitian)
  (hPρ : P * ρ = ρ) (hfaith : ∃ (C : Matrix d d ℝ), P = ρ * C) (hQ : Q * Q = Q) (hQs : Q.IsHermitian) :
  ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ -
        ObeliskV6.Analysis.Information.VonNeumannOneBit.vnEntropy ⋯ =
      Real.log 2 ↔
    P * (2 • Q - 1) * P = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.VonNeumannOneBit.vonNeumann_one_bit_faithful_iff
