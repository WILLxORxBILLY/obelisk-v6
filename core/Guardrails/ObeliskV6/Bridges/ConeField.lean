import ObeliskV6.Bridges.ConeField

/-! # Guard entries for `ObeliskV6.Bridges.ConeField`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeField — `core/ObeliskV6/Bridges/ConeField.lean` -/

/--
info: def ObeliskV6.Bridges.ConeField.scale : ObeliskV6.Forms.Hermitian.MC → Rat :=
fun (g : ObeliskV6.Forms.Hermitian.MC) => (ObeliskV6.Forms.Hermitian.detM g).normSq
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.scale

/--
info: 'ObeliskV6.Bridges.ConeField.normSq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.normSq_mul

/--
info: ObeliskV6.Bridges.ConeField.normSq_mul (a b : ObeliskV6.Forms.Gauss.GQ) : (a * b).normSq = a.normSq * b.normSq
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.normSq_mul

/--
info: 'ObeliskV6.Bridges.ConeField.scale_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.scale_mul

/--
info: ObeliskV6.Bridges.ConeField.scale_mul (g h : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeField.scale (ObeliskV6.Forms.HarmonicQuadruple.M2.mul g h) =
    ObeliskV6.Bridges.ConeField.scale g * ObeliskV6.Bridges.ConeField.scale h
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.scale_mul

/--
info: 'ObeliskV6.Bridges.ConeField.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.scale_pos

/--
info: ObeliskV6.Bridges.ConeField.scale_pos (g : ObeliskV6.Forms.Hermitian.MC) (hg : ObeliskV6.Forms.Hermitian.detM g ≠ 0) :
  0 < ObeliskV6.Bridges.ConeField.scale g
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.scale_pos

/--
info: 'ObeliskV6.Bridges.ConeField.join_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.join_det

/--
info: ObeliskV6.Bridges.ConeField.join_det (g Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.lorentz g Q) =
    ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Bridges.ConeField.scale g) * ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.join_det

/--
info: 'ObeliskV6.Bridges.ConeField.lorentz_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.lorentz_comp

/--
info: ObeliskV6.Bridges.ConeField.lorentz_comp (g h Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Forms.HarmonicQuadruple.M2.mul g h) Q =
    ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Bridges.LorentzCone.lorentz h Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.lorentz_comp

/--
info: def ObeliskV6.Bridges.ConeField.idM : ObeliskV6.Forms.Hermitian.MC :=
{ a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.idM

/--
info: def ObeliskV6.Bridges.ConeField.hol : List ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (x : List ObeliskV6.Forms.Hermitian.MC) => List.brecOn x ObeliskV6.Bridges.ConeField.hol._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.hol

/--
info: def ObeliskV6.Bridges.ConeField.scaleProd : List ObeliskV6.Forms.Hermitian.MC → Rat :=
fun (x : List ObeliskV6.Forms.Hermitian.MC) => List.brecOn x ObeliskV6.Bridges.ConeField.scaleProd._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.scaleProd

/--
info: 'ObeliskV6.Bridges.ConeField.scale_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.scale_id

/--
info: ObeliskV6.Bridges.ConeField.scale_id : ObeliskV6.Bridges.ConeField.scale ObeliskV6.Bridges.ConeField.idM = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.scale_id

/--
info: 'ObeliskV6.Bridges.ConeField.hol_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.hol_scale

/--
info: ObeliskV6.Bridges.ConeField.hol_scale (l : List ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.ConeField.scale (ObeliskV6.Bridges.ConeField.hol l) = ObeliskV6.Bridges.ConeField.scaleProd l
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.hol_scale

/--
info: 'ObeliskV6.Bridges.ConeField.hol_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.hol_det

/--
info: ObeliskV6.Bridges.ConeField.hol_det (l : List ObeliskV6.Forms.Hermitian.MC) (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.ConeField.hol l) Q) =
    ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Bridges.ConeField.scaleProd l) * ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.hol_det

/--
info: 'ObeliskV6.Bridges.ConeField.rq_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.rq_one

/--
info: ObeliskV6.Bridges.ConeField.rq_one : ObeliskV6.Forms.Hermitian.rq 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.rq_one

/--
info: 'ObeliskV6.Bridges.ConeField.hol_keeps_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.hol_keeps_det

/--
info: ObeliskV6.Bridges.ConeField.hol_keeps_det (l : List ObeliskV6.Forms.Hermitian.MC)
  (h1 : ObeliskV6.Bridges.ConeField.scaleProd l = 1) (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.ConeField.hol l) Q) =
    ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.hol_keeps_det

/--
info: def ObeliskV6.Bridges.ConeField.Flat : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Prop :=
fun (a b : Nat → Nat → Rat) => ∀ (x y : Nat), a x y * b (x + 1) y = b x y * a x (y + 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.Flat

/--
info: def ObeliskV6.Bridges.ConeField.Potential : (Nat → Nat → Rat) → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Prop :=
fun (a b Ω : Nat → Nat → Rat) =>
  (∀ (x y : Nat), Ω x y ≠ 0) ∧ ∀ (x y : Nat), Ω (x + 1) y = Ω x y * a x y ∧ Ω x (y + 1) = Ω x y * b x y
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.Potential

/--
info: def ObeliskV6.Bridges.ConeField.row : (Nat → Nat → Rat) → Nat → Rat :=
fun (a : Nat → Nat → Rat) (x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.ConeField.row._f a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.row

/--
info: def ObeliskV6.Bridges.ConeField.omega : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (a b : Nat → Nat → Rat) (x x_1 : Nat) => Nat.brecOn x_1 (ObeliskV6.Bridges.ConeField.omega._f a b x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.omega

/--
info: 'ObeliskV6.Bridges.ConeField.omega_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.omega_right

/--
info: ObeliskV6.Bridges.ConeField.omega_right (a b : Nat → Nat → Rat) (hf : ObeliskV6.Bridges.ConeField.Flat a b)
  (x y : Nat) : ObeliskV6.Bridges.ConeField.omega a b (x + 1) y = ObeliskV6.Bridges.ConeField.omega a b x y * a x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.omega_right

/--
info: 'ObeliskV6.Bridges.ConeField.row_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.row_ne

/--
info: ObeliskV6.Bridges.ConeField.row_ne (a : Nat → Nat → Rat) (ha : ∀ (x y : Nat), a x y ≠ 0) (x : Nat) :
  ObeliskV6.Bridges.ConeField.row a x ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.row_ne

/--
info: 'ObeliskV6.Bridges.ConeField.omega_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.omega_ne

/--
info: ObeliskV6.Bridges.ConeField.omega_ne (a b : Nat → Nat → Rat) (ha : ∀ (x y : Nat), a x y ≠ 0)
  (hb : ∀ (x y : Nat), b x y ≠ 0) (x y : Nat) : ObeliskV6.Bridges.ConeField.omega a b x y ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.omega_ne

/--
info: 'ObeliskV6.Bridges.ConeField.flat_of_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.flat_of_potential

/--
info: ObeliskV6.Bridges.ConeField.flat_of_potential (a b Ω : Nat → Nat → Rat)
  (h : ObeliskV6.Bridges.ConeField.Potential a b Ω) : ObeliskV6.Bridges.ConeField.Flat a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.flat_of_potential

/--
info: 'ObeliskV6.Bridges.ConeField.weyl_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.weyl_integrable

/--
info: ObeliskV6.Bridges.ConeField.weyl_integrable (a b : Nat → Nat → Rat) (ha : ∀ (x y : Nat), a x y ≠ 0)
  (hb : ∀ (x y : Nat), b x y ≠ 0) :
  ObeliskV6.Bridges.ConeField.Flat a b ↔ ∃ (Ω : Nat → Nat → Rat), ObeliskV6.Bridges.ConeField.Potential a b Ω
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.weyl_integrable

/--
info: 'ObeliskV6.Bridges.ConeField.potential_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.potential_pos

/--
info: ObeliskV6.Bridges.ConeField.potential_pos (a b : Nat → Nat → Rat) (ha : ∀ (x y : Nat), 0 < a x y)
  (hb : ∀ (x y : Nat), 0 < b x y) (x y : Nat) : 0 < ObeliskV6.Bridges.ConeField.omega a b x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.potential_pos

/--
info: 'ObeliskV6.Bridges.ConeField.potential_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.potential_unique

/--
info: ObeliskV6.Bridges.ConeField.potential_unique (a b Ω Ω' : Nat → Nat → Rat)
  (h : ObeliskV6.Bridges.ConeField.Potential a b Ω) (h' : ObeliskV6.Bridges.ConeField.Potential a b Ω')
  (h0 : Ω 0 0 = Ω' 0 0) (x y : Nat) : Ω x y = Ω' x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.potential_unique

/--
info: def ObeliskV6.Bridges.ConeField.gaugeA : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (a Ω : Nat → Nat → Rat) (x y : Nat) => Ω (x + 1) y * a x y * (Ω x y)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.gaugeA

/--
info: def ObeliskV6.Bridges.ConeField.gaugeB : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (b Ω : Nat → Nat → Rat) (x y : Nat) => Ω x (y + 1) * b x y * (Ω x y)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeField.gaugeB

/--
info: 'ObeliskV6.Bridges.ConeField.plaq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.plaq_gauge

/--
info: ObeliskV6.Bridges.ConeField.plaq_gauge (a b Ω : Nat → Nat → Rat) (hΩ : ∀ (x y : Nat), Ω x y ≠ 0) (x y : Nat) :
  ObeliskV6.Bridges.ConeField.gaugeA a Ω x y * ObeliskV6.Bridges.ConeField.gaugeB b Ω (x + 1) y =
      Ω (x + 1) (y + 1) * (Ω x y)⁻¹ * (a x y * b (x + 1) y) ∧
    ObeliskV6.Bridges.ConeField.gaugeB b Ω x y * ObeliskV6.Bridges.ConeField.gaugeA a Ω x (y + 1) =
      Ω (x + 1) (y + 1) * (Ω x y)⁻¹ * (b x y * a x (y + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.plaq_gauge

/--
info: 'ObeliskV6.Bridges.ConeField.flat_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.flat_gauge

/--
info: ObeliskV6.Bridges.ConeField.flat_gauge (a b Ω : Nat → Nat → Rat) (hΩ : ∀ (x y : Nat), Ω x y ≠ 0) :
  ObeliskV6.Bridges.ConeField.Flat (ObeliskV6.Bridges.ConeField.gaugeA a Ω) (ObeliskV6.Bridges.ConeField.gaugeB b Ω) ↔
    ObeliskV6.Bridges.ConeField.Flat a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.flat_gauge

/--
info: 'ObeliskV6.Bridges.ConeField.joins_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeField.joins_integrable

/--
info: ObeliskV6.Bridges.ConeField.joins_integrable (gA gB : Nat → Nat → ObeliskV6.Forms.Hermitian.MC)
  (ha : ∀ (x y : Nat), ObeliskV6.Forms.Hermitian.detM (gA x y) ≠ 0)
  (hb : ∀ (x y : Nat), ObeliskV6.Forms.Hermitian.detM (gB x y) ≠ 0) :
  (ObeliskV6.Bridges.ConeField.Flat (fun (x y : Nat) => ObeliskV6.Bridges.ConeField.scale (gA x y)) fun (x y : Nat) =>
      ObeliskV6.Bridges.ConeField.scale (gB x y)) ↔
    ∃ (Ω : Nat → Nat → Rat),
      ObeliskV6.Bridges.ConeField.Potential (fun (x y : Nat) => ObeliskV6.Bridges.ConeField.scale (gA x y))
        (fun (x y : Nat) => ObeliskV6.Bridges.ConeField.scale (gB x y)) Ω
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeField.joins_integrable
