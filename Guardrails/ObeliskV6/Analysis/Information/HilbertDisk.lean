import ObeliskV6.Analysis.Information.HilbertDisk

/-! # Guard entries for `ObeliskV6.Analysis.Information.HilbertDisk`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.HilbertDisk — `ObeliskV6/Analysis/Information/HilbertDisk.lean` -/

/--
info: structure ObeliskV6.Analysis.Information.HilbertDisk.F : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Information.HilbertDisk.F.t : ℝ
  ObeliskV6.Analysis.Information.HilbertDisk.F.x : ℝ
  ObeliskV6.Analysis.Information.HilbertDisk.F.z : ℝ
constructor:
  ObeliskV6.Analysis.Information.HilbertDisk.F.mk (t x z : ℝ) : ObeliskV6.Analysis.Information.HilbertDisk.F
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.F

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.F.val : ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ → ℝ → ℝ :=
fun (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) (u v : ℝ) =>
  (Q.t + Q.z) * u ^ 2 + 2 * Q.x * u * v + (Q.t - Q.z) * v ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.F.val

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.F.det : ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) => Q.t ^ 2 - Q.x ^ 2 - Q.z ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.F.det

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.F.Interior : ObeliskV6.Analysis.Information.HilbertDisk.F → Prop :=
fun (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) => 0 < Q.t ∧ 0 < Q.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.F.Interior

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.F.sub : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ℝ → ObeliskV6.Analysis.Information.HilbertDisk.F → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (A : ObeliskV6.Analysis.Information.HilbertDisk.F) (l : ℝ) (B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  { t := A.t - l * B.t, x := A.x - l * B.x, z := A.z - l * B.z }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.F.sub

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.lor : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) => A.t * B.t - A.x * B.x - A.z * B.z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.lor

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.pencil_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.pencil_det

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.pencil_det (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) (l : ℝ) :
  (A.sub l B).det = B.det * l ^ 2 - 2 * ObeliskV6.Analysis.Information.HilbertDisk.lor A B * l + A.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.pencil_det

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.val_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.val_sub

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.val_sub (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) (l u v : ℝ) :
  (A.sub l B).val u v = A.val u v - l * B.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.val_sub

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.complete

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.complete (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) (u v : ℝ) :
  (Q.t + Q.z) * Q.val u v = ((Q.t + Q.z) * u + Q.x * v) ^ 2 + Q.det * v ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.complete

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.tz_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.tz_pos

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.tz_pos {Q : ObeliskV6.Analysis.Information.HilbertDisk.F} (h : Q.Interior) :
  0 < Q.t + Q.z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.tz_pos

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.val_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.val_pos

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.val_pos {Q : ObeliskV6.Analysis.Information.HilbertDisk.F} (h : Q.Interior)
  {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) : 0 < Q.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.val_pos

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.disc : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  ObeliskV6.Analysis.Information.HilbertDisk.lor A B ^ 2 - A.det * B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.disc

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.quad_nonpos_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.quad_nonpos_root

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.quad_nonpos_root {a b c l : ℝ} (hc : 0 < c)
  (h : c * l ^ 2 - 2 * b * l + a ≤ 0) : a * c ≤ b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.quad_nonpos_root

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.quad_at_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.quad_at_ratio

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.quad_at_ratio (A B : ObeliskV6.Analysis.Information.HilbertDisk.F)
  (hB : 0 < B.t) : (A.sub (A.t / B.t) B).det ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.quad_at_ratio

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.disc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.disc_nonneg

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.disc_nonneg {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) : 0 ≤ ObeliskV6.Analysis.Information.HilbertDisk.disc A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.disc_nonneg

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lor_pos

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lor_pos {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) : 0 < ObeliskV6.Analysis.Information.HilbertDisk.lor A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lor_pos

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.lamLo : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  (ObeliskV6.Analysis.Information.HilbertDisk.lor A B - √(ObeliskV6.Analysis.Information.HilbertDisk.disc A B)) / B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.lamLo

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.lamHi : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  (ObeliskV6.Analysis.Information.HilbertDisk.lor A B + √(ObeliskV6.Analysis.Information.HilbertDisk.disc A B)) / B.det
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.lamHi

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.sqrt_disc_lt_lor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.sqrt_disc_lt_lor

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.sqrt_disc_lt_lor {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  √(ObeliskV6.Analysis.Information.HilbertDisk.disc A B) < ObeliskV6.Analysis.Information.HilbertDisk.lor A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.sqrt_disc_lt_lor

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamLo_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamLo_pos

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamLo_pos {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) : 0 < ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamLo_pos

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamLo_le_lamHi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamLo_le_lamHi

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamLo_le_lamHi {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B ≤ ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamLo_le_lamHi

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamHi_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamHi_pos

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamHi_pos {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) : 0 < ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamHi_pos

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.pencil_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.pencil_factor

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.pencil_factor {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) (l : ℝ) :
  (A.sub l B).det =
    B.det * (l - ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B) *
      (l - ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.pencil_factor

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamHi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamHi

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamHi {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) : (A.sub (ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B) B).det = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamHi

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamLo

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamLo {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) : (A.sub (ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B) B).det = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.det_at_lamLo

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.ratio_between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.ratio_between

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.ratio_between {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B ≤ A.t / B.t ∧
    A.t / B.t ≤ ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.ratio_between

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.nonpos_of_det_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.nonpos_of_det_zero

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.nonpos_of_det_zero {C : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hd : C.det = 0) (ht : C.t ≤ 0) (u v : ℝ) : C.val u v ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.nonpos_of_det_zero

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.le_lamHi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.le_lamHi

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.le_lamHi {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) (u v : ℝ) : A.val u v ≤ ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B * B.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.le_lamHi

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.exists_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.exists_root

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.exists_root (C : ObeliskV6.Analysis.Information.HilbertDisk.F)
  (hd : C.det = 0) : ∃ (u : ℝ) (v : ℝ), (u ≠ 0 ∨ v ≠ 0) ∧ C.val u v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.exists_root

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamHi_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamHi_attained

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamHi_attained {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) :
  ∃ (u : ℝ) (v : ℝ), (u ≠ 0 ∨ v ≠ 0) ∧ A.val u v = ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B * B.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamHi_attained

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamHi_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamHi_isLeast

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamHi_isLeast {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) :
  IsLeast {l : ℝ | ∀ (u v : ℝ), A.val u v ≤ l * B.val u v} (ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamHi_isLeast

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.dmax : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  Real.log (ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.dmax

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lor_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lor_comm

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lor_comm (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.lor B A = ObeliskV6.Analysis.Information.HilbertDisk.lor A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lor_comm

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.disc_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.disc_comm

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.disc_comm (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.disc B A = ObeliskV6.Analysis.Information.HilbertDisk.disc A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.disc_comm

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamLo_mul_lamHi_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamLo_mul_lamHi_swap

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamLo_mul_lamHi_swap {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B * ObeliskV6.Analysis.Information.HilbertDisk.lamHi B A = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamLo_mul_lamHi_swap

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.hilbert : ObeliskV6.Analysis.Information.HilbertDisk.F →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  Real.log (ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B / ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.hilbert

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_nonneg

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_nonneg {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) : 0 ≤ ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_nonneg

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_eq_dmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_eq_dmax

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_eq_dmax {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B =
    ObeliskV6.Analysis.Information.HilbertDisk.dmax A B + ObeliskV6.Analysis.Information.HilbertDisk.dmax B A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_eq_dmax

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.state : ℝ → ℝ → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (x z : ℝ) => { t := 1 / 2, x := x / 2, z := z / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.state

/--
info: def ObeliskV6.Analysis.Information.HilbertDisk.omega : ObeliskV6.Analysis.Information.HilbertDisk.F :=
{ t := 1 / 2, x := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HilbertDisk.omega

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.omega_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.omega_interior

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.omega_interior : ObeliskV6.Analysis.Information.HilbertDisk.omega.Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.omega_interior

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.state_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.state_interior

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.state_interior {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) : (ObeliskV6.Analysis.Information.HilbertDisk.state x z).Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.state_interior

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.state_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.state_lam

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.state_lam {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
        ObeliskV6.Analysis.Information.HilbertDisk.omega =
      1 + r ∧
    ObeliskV6.Analysis.Information.HilbertDisk.lamLo (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
        ObeliskV6.Analysis.Information.HilbertDisk.omega =
      1 - r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.state_lam

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_state_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_state_omega

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_state_omega {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
        ObeliskV6.Analysis.Information.HilbertDisk.omega =
      Real.log ((2 - (1 - r)) / (1 - r)) ∧
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
        ObeliskV6.Analysis.Information.HilbertDisk.omega =
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_state_omega

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.dmax_omega_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.dmax_omega_state

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.dmax_omega_state {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax ObeliskV6.Analysis.Information.HilbertDisk.omega
      (ObeliskV6.Analysis.Information.HilbertDisk.state x z) =
    -Real.log (1 - r)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.dmax_omega_state

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.no_dmax_to_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.no_dmax_to_boundary

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.no_dmax_to_boundary {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hd : B.det = 0) (l : ℝ) : ¬∀ (u v : ℝ), A.val u v ≤ l * B.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.no_dmax_to_boundary

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_tendsto_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_tendsto_boundary

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_tendsto_boundary :
  Filter.Tendsto ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (nhdsWithin 1 (Set.Iio 1)) Filter.atTop
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_tendsto_boundary
