import ObeliskV6.Analysis.HermitianHilbert

/-! # Guard entries for `ObeliskV6.Analysis.HermitianHilbert`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.HermitianHilbert — `ObeliskV6/Analysis/HermitianHilbert.lean` -/

/--
info: structure ObeliskV6.Analysis.HermitianHilbert.HForm : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.HermitianHilbert.HForm.t : ℝ
  ObeliskV6.Analysis.HermitianHilbert.HForm.x : ℝ
  ObeliskV6.Analysis.HermitianHilbert.HForm.y : ℝ
  ObeliskV6.Analysis.HermitianHilbert.HForm.z : ℝ
constructor:
  ObeliskV6.Analysis.HermitianHilbert.HForm.mk (t x y z : ℝ) : ObeliskV6.Analysis.HermitianHilbert.HForm
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.det : ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) => Q.t ^ 2 - Q.x ^ 2 - Q.y ^ 2 - Q.z ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.det

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.Interior : ObeliskV6.Analysis.HermitianHilbert.HForm → Prop :=
fun (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) => 0 < Q.t ∧ 0 < Q.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.Interior

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.sub : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ℝ → ObeliskV6.Analysis.HermitianHilbert.HForm → ObeliskV6.Analysis.HermitianHilbert.HForm :=
fun (A : ObeliskV6.Analysis.HermitianHilbert.HForm) (l : ℝ) (B : ObeliskV6.Analysis.HermitianHilbert.HForm) =>
  { t := A.t - l * B.t, x := A.x - l * B.x, y := A.y - l * B.y, z := A.z - l * B.z }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.sub

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.lor : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => A.t * B.t - A.x * B.x - A.y * B.y - A.z * B.z
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.lor

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.disc : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => A.lor B ^ 2 - A.det * B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.disc

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => (A.lor B - √(A.disc B)) / B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => (A.lor B + √(A.disc B)) / B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.dmax : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => Real.log (A.lamHi B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.dmax

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert : ObeliskV6.Analysis.HermitianHilbert.HForm →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ℝ :=
fun (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) => Real.log (A.lamHi B / A.lamLo B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.omega : ObeliskV6.Analysis.HermitianHilbert.HForm :=
{ t := 1 / 2, x := 0, y := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.omega

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.J_form : ObeliskV6.Analysis.HermitianHilbert.HForm :=
{ t := 0, x := 0, y := 0, z := 1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.J_form

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.X_form : ObeliskV6.Analysis.HermitianHilbert.HForm :=
{ t := 0, x := 1, y := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.X_form

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.pencil_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.pencil_det

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.pencil_det (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) (l : ℝ) :
  (A.sub l B).det = B.det * l ^ 2 - 2 * A.lor B * l + A.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.pencil_det

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lor_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lor_comm

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lor_comm (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) : B.lor A = A.lor B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lor_comm

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.disc_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.disc_comm

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.disc_comm (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  B.disc A = A.disc B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.disc_comm

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.quad_at_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.quad_at_ratio

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.quad_at_ratio (A B : ObeliskV6.Analysis.HermitianHilbert.HForm)
  (hB : 0 < B.t) : (A.sub (A.t / B.t) B).det ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.quad_at_ratio

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.disc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.disc_nonneg

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.disc_nonneg {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hB : B.Interior) : 0 ≤ A.disc B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.disc_nonneg

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lor_pos

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lor_pos {A B : ObeliskV6.Analysis.HermitianHilbert.HForm} (hA : A.Interior)
  (hB : B.Interior) : 0 < A.lor B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lor_pos

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.sqrt_disc_lt_lor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.sqrt_disc_lt_lor

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.sqrt_disc_lt_lor {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hA : A.Interior) (hB : B.Interior) : √(A.disc B) < A.lor B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.sqrt_disc_lt_lor

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_pos

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_pos {A B : ObeliskV6.Analysis.HermitianHilbert.HForm} (hA : A.Interior)
  (hB : B.Interior) : 0 < A.lamLo B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_pos

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_le_lamHi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_le_lamHi

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_le_lamHi {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hB : B.Interior) : A.lamLo B ≤ A.lamHi B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_le_lamHi

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_pos

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_pos {A B : ObeliskV6.Analysis.HermitianHilbert.HForm} (hA : A.Interior)
  (hB : B.Interior) : 0 < A.lamHi B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_pos

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_mul_lamHi_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_mul_lamHi_swap

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_mul_lamHi_swap {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hA : A.Interior) (hB : B.Interior) : A.lamLo B * B.lamHi A = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamLo_mul_lamHi_swap

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_mul_lamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_mul_lamLo

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_mul_lamLo {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hB : B.Interior) : A.lamHi B * A.lamLo B = A.det / B.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_mul_lamLo

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_add_lamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_add_lamLo

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_add_lamLo (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  A.lamHi B + A.lamLo B = 2 * A.lor B / B.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.lamHi_add_lamLo

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_nonneg

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_nonneg {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hA : A.Interior) (hB : B.Interior) : 0 ≤ A.hilbert B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_nonneg

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_eq_dmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_eq_dmax

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_eq_dmax {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hA : A.Interior) (hB : B.Interior) : A.hilbert B = A.dmax B + B.dmax A
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.hilbert_eq_dmax

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert {A B : ObeliskV6.Analysis.HermitianHilbert.HForm}
  (hA : A.Interior) (hB : B.Interior) : Real.cosh (A.hilbert B / 2) = A.lor B / √(A.det * B.det)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.omega_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.omega_interior

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.omega_interior : ObeliskV6.Analysis.HermitianHilbert.HForm.omega.Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.omega_interior

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.J_form_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.J_form_det

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.J_form_det : ObeliskV6.Analysis.HermitianHilbert.HForm.J_form.det = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.J_form_det

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.toMat : ObeliskV6.Analysis.HermitianHilbert.HForm →
  Matrix (Fin 2) (Fin 2) ℂ :=
fun (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) =>
  !![(↑Q.t : ℂ) + (↑Q.z : ℂ), (↑Q.x : ℂ) - (↑Q.y : ℂ) * Complex.I;
    (↑Q.x : ℂ) + (↑Q.y : ℂ) * Complex.I, (↑Q.t : ℂ) - (↑Q.z : ℂ)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.toMat

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat : Matrix (Fin 2) (Fin 2) ℂ →
  ObeliskV6.Analysis.HermitianHilbert.HForm :=
fun (M : Matrix (Fin 2) (Fin 2) ℂ) =>
  { t := (M 0 0 + M 1 1).re / 2, x := (M 0 1 + M 1 0).re / 2, y := (M 1 0 - M 0 1).im / 2, z := (M 0 0 - M 1 1).re / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_hermitian

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_hermitian (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  Q.toMat.conjTranspose = Q.toMat
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_hermitian

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_det

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_det (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  Q.toMat.det = (↑Q.det : ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_det

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat_toMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat_toMat

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat_toMat (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat Q.toMat = Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat_toMat

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_ofMat_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_ofMat_herm

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_ofMat_herm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.conjTranspose = M) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat M).toMat = M
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_ofMat_herm

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.act : Matrix (Fin 2) (Fin 2) ℂ →
  ObeliskV6.Analysis.HermitianHilbert.HForm → ObeliskV6.Analysis.HermitianHilbert.HForm :=
fun (W : Matrix (Fin 2) (Fin 2) ℂ) (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) =>
  ObeliskV6.Analysis.HermitianHilbert.HForm.ofMat (W * Q.toMat * W.conjTranspose)
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.act

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_herm

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_herm (W : Matrix (Fin 2) (Fin 2) ℂ)
  (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  (W * Q.toMat * W.conjTranspose).conjTranspose = W * Q.toMat * W.conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_herm

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_act

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_act (W : Matrix (Fin 2) (Fin 2) ℂ)
  (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act W Q).toMat = W * Q.toMat * W.conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_act

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_sub

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_sub (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) (l : ℝ) :
  (A.sub l B).toMat = A.toMat - (↑l : ℂ) • B.toMat
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.toMat_sub

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_sub

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_sub (W : Matrix (Fin 2) (Fin 2) ℂ)
  (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) (l : ℝ) :
  ObeliskV6.Analysis.HermitianHilbert.HForm.act W (A.sub l B) =
    (ObeliskV6.Analysis.HermitianHilbert.HForm.act W A).sub l (ObeliskV6.Analysis.HermitianHilbert.HForm.act W B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_sub

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_det

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_det {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
  (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) : (ObeliskV6.Analysis.HermitianHilbert.HForm.act W Q).det = Q.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_det

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_lor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_lor

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_lor {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
  (A B : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act W A).lor (ObeliskV6.Analysis.HermitianHilbert.HForm.act W B) = A.lor B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_lor

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_interior

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_interior {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
  {Q : ObeliskV6.Analysis.HermitianHilbert.HForm} (hQ : Q.Interior) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act W Q).Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_interior

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.act_hilbert_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.act_hilbert_isometry

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.act_hilbert_isometry {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
  {A B : ObeliskV6.Analysis.HermitianHilbert.HForm} :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act W A).hilbert (ObeliskV6.Analysis.HermitianHilbert.HForm.act W B) =
      A.hilbert B ∧
    (ObeliskV6.Analysis.HermitianHilbert.HForm.act W A).dmax (ObeliskV6.Analysis.HermitianHilbert.HForm.act W B) =
      A.dmax B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.act_hilbert_isometry

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert_act_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert_act_omega

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert_act_omega {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1) :
  Real.cosh
      ((ObeliskV6.Analysis.HermitianHilbert.HForm.act W ObeliskV6.Analysis.HermitianHilbert.HForm.omega).hilbert
          ObeliskV6.Analysis.HermitianHilbert.HForm.omega /
        2) =
    (W * W.conjTranspose).trace.re / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.cosh_half_hilbert_act_omega

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane : ObeliskV6.Analysis.HermitianHilbert.HForm → Prop :=
fun (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) => Q.lor ObeliskV6.Analysis.HermitianHilbert.HForm.J_form = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane_iff

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane_iff (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) :
  Q.inPlane ↔ Q.z = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.inPlane_iff

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.HermitianHilbert.HForm :=
fun (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) => { t := Q.t, x := Q.x, y := Q.z, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.HermitianHilbert.HForm :=
fun (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) => { t := Q.t, x := Q.x, y := 0, z := Q.z }
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_inPlane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_inPlane

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_inPlane (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ Q).inPlane
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_inPlane

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_hilbert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_hilbert

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_hilbert (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ A).hilbert
        (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ B) =
      ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B ∧
    (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ A).dmax
        (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ B) =
      ObeliskV6.Analysis.Information.HilbertDisk.dmax A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceZ_hilbert

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY_hilbert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY_hilbert

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY_hilbert (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY A).hilbert
        (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY B) =
      ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B ∧
    (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY A).dmax
        (ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY B) =
      ObeliskV6.Analysis.Information.HilbertDisk.dmax A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.embedSliceY_hilbert

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.su11_preserves_J_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.su11_preserves_J_plane

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.su11_preserves_J_plane {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.det = 1)
  (hJ :
    ObeliskV6.Analysis.HermitianHilbert.HForm.act W ObeliskV6.Analysis.HermitianHilbert.HForm.J_form =
      ObeliskV6.Analysis.HermitianHilbert.HForm.J_form)
  {Q : ObeliskV6.Analysis.HermitianHilbert.HForm} (hQ : Q.inPlane) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act W Q).inPlane
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.su11_preserves_J_plane

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (r θ : ℝ) =>
  !![(↑r : ℂ) * Complex.exp ((↑θ : ℂ) * Complex.I), 0; 0, (↑r : ℂ)⁻¹ * Complex.exp (-(↑θ : ℂ) * Complex.I)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_det

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_det {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag r θ).det = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_det

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_boost

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_boost {r : ℝ} (hr : 0 < r) (θ : ℝ) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act (ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag r θ)
            ObeliskV6.Analysis.HermitianHilbert.HForm.omega).dmax
        ObeliskV6.Analysis.HermitianHilbert.HForm.omega =
      2 * |Real.log r| ∧
    (ObeliskV6.Analysis.HermitianHilbert.HForm.act (ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag r θ)
            ObeliskV6.Analysis.HermitianHilbert.HForm.omega).hilbert
        ObeliskV6.Analysis.HermitianHilbert.HForm.omega =
      4 * |Real.log r|
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_boost

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_twist

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_twist {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
  ObeliskV6.Analysis.HermitianHilbert.HForm.act (ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag r θ)
      ObeliskV6.Analysis.HermitianHilbert.HForm.X_form =
    { t := 0, x := Real.cos (2 * θ), y := -Real.sin (2 * θ), z := 0 }
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.W_diag_twist

/--
info: def ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
fun (x : ℂ) =>
  have a := x⁻¹;
  have b := (↑√(1 - ((Complex.normSq : ℂ → ℝ) x)⁻¹) : ℂ);
  !![a, 0, b, 0; 0, a, 0, b; b, 0, -(starRingEnd ℂ : ℂ → ℂ) a, 0; 0, b, 0, -(starRingEnd ℂ : ℂ → ℂ) a]
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_unitary

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_unitary {x : ℂ} (hx : 1 ≤ (Complex.normSq : ℂ → ℝ) x) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x).conjTranspose *
        ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x =
      1 ∧
    ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x *
        (ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x).conjTranspose =
      1
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_unitary

/--
info: 'ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_flux_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_flux_balance

/--
info: ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_flux_balance {x : ℂ} (hx : 1 ≤ (Complex.normSq : ℂ → ℝ) x) :
  (Complex.normSq : ℂ → ℝ) (ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x 0 0) +
        (Complex.normSq : ℂ → ℝ) (ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x 2 0) =
      1 ∧
    (1 < (Complex.normSq : ℂ → ℝ) x →
      0 < (Complex.normSq : ℂ → ℝ) (ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation x 2 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianHilbert.HForm.halmosDilation_flux_balance
