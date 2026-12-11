import ObeliskV6.Bridges.ConeFieldTranspose

/-! # Guard entries for `ObeliskV6.Bridges.ConeFieldTranspose`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeFieldTranspose — `core/ObeliskV6/Bridges/ConeFieldTranspose.lean` -/

/--
info: def ObeliskV6.Bridges.ConeFieldTranspose.transpose : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.a, b := M.c, c := M.b, d := M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.transpose

/--
info: def ObeliskV6.Bridges.ConeFieldTranspose.conjM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.a.conj, b := M.b.conj, c := M.c.conj, d := M.d.conj }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.conjM

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_involutive' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_involutive

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_involutive (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.ConeFieldTranspose.transpose M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_involutive

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.conjM_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.conjM_involutive

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.conjM_involutive (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.conjM (ObeliskV6.Bridges.ConeFieldTranspose.conjM M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.conjM_involutive

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.dagger_eq_transpose_conjM' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.dagger_eq_transpose_conjM

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.dagger_eq_transpose_conjM (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.dagger M =
    ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.ConeFieldTranspose.conjM M)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.dagger_eq_transpose_conjM

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_mul

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B) =
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.ConeFieldTranspose.transpose B)
      (ObeliskV6.Bridges.ConeFieldTranspose.transpose A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_mul

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.conjM_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.conjM_mul

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.conjM_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.conjM (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B) =
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.ConeFieldTranspose.conjM A)
      (ObeliskV6.Bridges.ConeFieldTranspose.conjM B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.conjM_mul

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_dagger' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_dagger

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_dagger (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.LorentzCone.dagger M) =
    ObeliskV6.Bridges.ConeFieldTranspose.conjM M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_dagger

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.dagger_conjM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.dagger_conjM

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.dagger_conjM (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.dagger (ObeliskV6.Bridges.ConeFieldTranspose.conjM M) =
    ObeliskV6.Bridges.ConeFieldTranspose.transpose M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.dagger_conjM

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.isHerm_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.isHerm_transpose

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.isHerm_transpose (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.IsHerm (ObeliskV6.Bridges.ConeFieldTranspose.transpose Q) ↔
    ObeliskV6.Forms.Hermitian.IsHerm Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.isHerm_transpose

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.det_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.det_transpose

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.det_transpose (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.ConeFieldTranspose.transpose Q) = ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.det_transpose

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_herm

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_herm (t x y z : Rat) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Forms.Hermitian.herm t x y z) =
    ObeliskV6.Forms.Hermitian.herm t x (-y) z
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_herm

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_eq_lorentz_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_eq_lorentz_adj

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_eq_lorentz_adj (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose Q =
    ObeliskV6.Bridges.LorentzCone.lorentz ObeliskV6.Forms.Hermitian.Yc (ObeliskV6.Bridges.SpinorTwoForms.adjM Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_eq_lorentz_adj

/--
info: @[reducible] def ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin : Type :=
ObeliskV6.Forms.Hermitian.MC × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin

/--
info: def ObeliskV6.Bridges.ConeFieldTranspose.joinGraded : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (u : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin) (Q : ObeliskV6.Forms.Hermitian.MC) =>
  ObeliskV6.Bridges.LorentzCone.lorentz u.fst
    (if u.snd = true then ObeliskV6.Bridges.ConeFieldTranspose.transpose Q else Q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.joinGraded

/--
info: def ObeliskV6.Bridges.ConeFieldTranspose.mulGraded : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin →
  ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin → ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin :=
fun (u v : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin) =>
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul u.fst
      (if u.snd = true then ObeliskV6.Bridges.ConeFieldTranspose.conjM v.fst else v.fst),
    u.snd ^^ v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.mulGraded

/--
info: def ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin → Rat :=
fun (u : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin) => ObeliskV6.Bridges.ConeField.scale u.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_lorentz

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_lorentz (h Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.LorentzCone.lorentz h Q) =
    ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.ConeFieldTranspose.conjM h)
      (ObeliskV6.Bridges.ConeFieldTranspose.transpose Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_lorentz

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_mul

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_mul (u v : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin)
  (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeFieldTranspose.joinGraded (ObeliskV6.Bridges.ConeFieldTranspose.mulGraded u v) Q =
    ObeliskV6.Bridges.ConeFieldTranspose.joinGraded u (ObeliskV6.Bridges.ConeFieldTranspose.joinGraded v Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_mul

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_herm

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_herm (u : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin)
  (Q : ObeliskV6.Forms.Hermitian.MC) (hQ : ObeliskV6.Forms.Hermitian.IsHerm Q) :
  ObeliskV6.Forms.Hermitian.IsHerm (ObeliskV6.Bridges.ConeFieldTranspose.joinGraded u Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_herm

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.scale_conjM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.scale_conjM

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.scale_conjM (h : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeField.scale (ObeliskV6.Bridges.ConeFieldTranspose.conjM h) = ObeliskV6.Bridges.ConeField.scale h
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.scale_conjM

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded_mul

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded_mul (u v : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin) :
  ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded (ObeliskV6.Bridges.ConeFieldTranspose.mulGraded u v) =
    ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded u * ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded v
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded_mul

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_det

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_det (u : ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin)
  (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.ConeFieldTranspose.joinGraded u Q) =
    ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded u) * ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.joinGraded_det

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.graded_joins_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.graded_joins_integrable

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.graded_joins_integrable
  (uA uB : Nat → Nat → ObeliskV6.Bridges.ConeFieldTranspose.GradedJoin)
  (ha : ∀ (x y : Nat), ObeliskV6.Forms.Hermitian.detM (uA x y).fst ≠ 0)
  (hb : ∀ (x y : Nat), ObeliskV6.Forms.Hermitian.detM (uB x y).fst ≠ 0) :
  (ObeliskV6.Bridges.ConeField.Flat (fun (x y : Nat) => ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded (uA x y))
      fun (x y : Nat) => ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded (uB x y)) ↔
    ∃ (Ω : Nat → Nat → Rat),
      ObeliskV6.Bridges.ConeField.Potential
        (fun (x y : Nat) => ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded (uA x y))
        (fun (x y : Nat) => ObeliskV6.Bridges.ConeFieldTranspose.scaleGraded (uB x y)) Ω
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.graded_joins_integrable

/--
info: 'ObeliskV6.Bridges.ConeFieldTranspose.transpose_swaps_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFieldTranspose.transpose_swaps_halves

/--
info: ObeliskV6.Bridges.ConeFieldTranspose.transpose_swaps_halves (P Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SpinorTwoForms.pairM (ObeliskV6.Bridges.ConeFieldTranspose.transpose P)
        (ObeliskV6.Bridges.ConeFieldTranspose.transpose Q) =
      ObeliskV6.Forms.HarmonicQuadruple.M2.neg
        (ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.SpinorTwoForms.dualPair P Q)) ∧
    ObeliskV6.Bridges.SpinorTwoForms.dualPair (ObeliskV6.Bridges.ConeFieldTranspose.transpose P)
        (ObeliskV6.Bridges.ConeFieldTranspose.transpose Q) =
      ObeliskV6.Forms.HarmonicQuadruple.M2.neg
        (ObeliskV6.Bridges.ConeFieldTranspose.transpose (ObeliskV6.Bridges.SpinorTwoForms.pairM P Q))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFieldTranspose.transpose_swaps_halves
