import ObeliskV6.Bridges.SelfDualHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.SelfDualHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SelfDualHolonomy — `core/ObeliskV6/Bridges/SelfDualHolonomy.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.SelfDualHolonomy.P : Type :=
Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.P

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.e1 : ObeliskV6.Bridges.SelfDualHolonomy.P :=
{ u := 1, v := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.e1

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.e2 : ObeliskV6.Bridges.SelfDualHolonomy.P :=
{ u := 0, v := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.e2

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.mat : (ObeliskV6.Bridges.SelfDualHolonomy.P →
    ObeliskV6.Bridges.SelfDualHolonomy.P) →
  ObeliskV6.Forms.Hermitian.MC :=
fun (f : ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P) =>
  { a := (f ObeliskV6.Bridges.SelfDualHolonomy.e1).u, b := (f ObeliskV6.Bridges.SelfDualHolonomy.e2).u,
    c := (f ObeliskV6.Bridges.SelfDualHolonomy.e1).v, d := (f ObeliskV6.Bridges.SelfDualHolonomy.e2).v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.mat

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.app : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P :=
fun (M : ObeliskV6.Forms.Hermitian.MC) (v : ObeliskV6.Bridges.SelfDualHolonomy.P) =>
  { u := M.a * v.u + M.b * v.v, v := M.c * v.u + M.d * v.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.app

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.Lin : (ObeliskV6.Bridges.SelfDualHolonomy.P →
    ObeliskV6.Bridges.SelfDualHolonomy.P) →
  Prop :=
fun (f : ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P) =>
  ∀ (v : ObeliskV6.Bridges.SelfDualHolonomy.P),
    f v = ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.SelfDualHolonomy.mat f) v
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.Lin

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.transport_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.transport_lin

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.transport_lin (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Bridges.SelfDualHolonomy.Lin (ObeliskV6.Bridges.PortTransport.transport x s y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.transport_lin

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.app_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.app_mul

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.app_mul (M N : ObeliskV6.Forms.Hermitian.MC)
  (v : ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Forms.HarmonicQuadruple.M2.mul M N) v =
    ObeliskV6.Bridges.SelfDualHolonomy.app M (ObeliskV6.Bridges.SelfDualHolonomy.app N v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.app_mul

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.mat_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.mat_app

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.mat_app (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.SelfDualHolonomy.app M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.mat_app

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.mat_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.mat_comp

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.mat_comp
  {f g : ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P}
  (hf : ObeliskV6.Bridges.SelfDualHolonomy.Lin f) (hg : ObeliskV6.Bridges.SelfDualHolonomy.Lin g) :
  (ObeliskV6.Bridges.SelfDualHolonomy.mat fun (v : ObeliskV6.Bridges.SelfDualHolonomy.P) => f (g v)) =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SelfDualHolonomy.mat f)
        (ObeliskV6.Bridges.SelfDualHolonomy.mat g) ∧
    ObeliskV6.Bridges.SelfDualHolonomy.Lin fun (v : ObeliskV6.Bridges.SelfDualHolonomy.P) => f (g v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.mat_comp

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.det_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.det_mat

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.det_mat
  (f : ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.SelfDualHolonomy.mat f) =
    Obelisk.ExteriorField.bracket (f ObeliskV6.Bridges.SelfDualHolonomy.e1) (f ObeliskV6.Bridges.SelfDualHolonomy.e2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.det_mat

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.det_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.det_transport

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.det_transport (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) (hy : Obelisk.ExteriorField.bracket y s ≠ 0) :
  ObeliskV6.Forms.Hermitian.detM
      (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y)) =
    1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.det_transport

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.transport_keeps_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.transport_keeps_det

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.transport_keeps_det (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) (hy : Obelisk.ExteriorField.bracket y s ≠ 0)
  (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM
      (ObeliskV6.Bridges.LorentzCone.lorentz
        (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y)) Q) =
    ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.transport_keeps_det

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.lorentz_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.lorentz_outer

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.lorentz_outer (g : ObeliskV6.Forms.Hermitian.MC)
  (w : ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.outer w.u w.v) =
    ObeliskV6.Forms.Hermitian.outer (ObeliskV6.Bridges.SelfDualHolonomy.app g w).u
      (ObeliskV6.Bridges.SelfDualHolonomy.app g w).v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.lorentz_outer

/--
info: def ObeliskV6.Bridges.SelfDualHolonomy.triangleMat : ObeliskV6.Bridges.SelfDualHolonomy.P →
  ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Forms.Hermitian.MC :=
fun (a b c : ObeliskV6.Bridges.SelfDualHolonomy.P) =>
  ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.triangleHol a b c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SelfDualHolonomy.triangleMat

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.triangle_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.triangle_lin

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.triangle_lin (a b c : ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Bridges.SelfDualHolonomy.Lin (ObeliskV6.Bridges.PortTransport.triangleHol a b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.triangle_lin

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.triangle_mat_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.triangle_mat_sq

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.triangle_mat_sq (a b c : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c)
      (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c) =
    ObeliskV6.Bridges.LorentzCone.negM ObeliskV6.Bridges.ConeField.idM
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.triangle_mat_sq

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.triangle_on_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.triangle_on_forms

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.triangle_on_forms (a b c : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c)
      (ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c) Q) =
    Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.triangle_on_forms

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.triangle_moves_null_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.triangle_moves_null_ray

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.triangle_moves_null_ray (a b c : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.ExteriorField.bracket
        (ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c) a) b =
      0 ∧
    ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c)
        (ObeliskV6.Forms.Hermitian.outer a.u a.v) =
      ObeliskV6.Forms.Hermitian.outer
        (ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c) a).u
        (ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.SelfDualHolonomy.triangleMat a b c) a).v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.triangle_moves_null_ray

/--
info: 'ObeliskV6.Bridges.SelfDualHolonomy.square_flat_on_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SelfDualHolonomy.square_flat_on_forms

/--
info: ObeliskV6.Bridges.SelfDualHolonomy.square_flat_on_forms (a b c d : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0)
  (hx :
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d =
      Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c)
  (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.lorentz
      (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.squareHol a b c d)) Q =
    Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SelfDualHolonomy.square_flat_on_forms
