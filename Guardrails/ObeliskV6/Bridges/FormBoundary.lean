import ObeliskV6.Bridges.FormBoundary

/-! # Guard entries for `ObeliskV6.Bridges.FormBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FormBoundary — `ObeliskV6/Bridges/FormBoundary.lean` -/

/--
info: def ObeliskV6.Bridges.FormBoundary.remainderAt : {Θ : Type} →
  Obelisk.Pt Rat Θ → Rat → Rat → ObeliskV6.Forms.BinaryForm.Form :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat) => ObeliskV6.Forms.BinaryForm.remainder x z p.h
-/
#guard_msgs in
#print ObeliskV6.Bridges.FormBoundary.remainderAt

/--
info: def ObeliskV6.Bridges.FormBoundary.Reads : {Θ : Type} → Obelisk.Pt Rat Θ → Rat → Rat → Prop :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat) => 0 ≤ p.r ∧ p.r * p.r = x * x + z * z
-/
#guard_msgs in
#print ObeliskV6.Bridges.FormBoundary.Reads

/--
info: 'ObeliskV6.Bridges.FormBoundary.det_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.det_at

/--
info: ObeliskV6.Bridges.FormBoundary.det_at {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  4 * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = (1 - p.h) * (1 - p.h) - p.r * p.r
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.det_at

/--
info: 'ObeliskV6.Bridges.FormBoundary.four_det_eq_detAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.four_det_eq_detAt

/--
info: ObeliskV6.Bridges.FormBoundary.four_det_eq_detAt {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  4 * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = Obelisk.Readings.MatrixChart.detAt p
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.four_det_eq_detAt

/--
info: 'ObeliskV6.Bridges.FormBoundary.lt_iff_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.lt_iff_sq

/--
info: ObeliskV6.Bridges.FormBoundary.lt_iff_sq (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.lt_iff_sq

/--
info: 'ObeliskV6.Bridges.FormBoundary.eq_iff_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.eq_iff_sq

/--
info: ObeliskV6.Bridges.FormBoundary.eq_iff_sq (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a * a = b * b
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.eq_iff_sq

/--
info: 'ObeliskV6.Bridges.FormBoundary.sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.sq_zero

/--
info: ObeliskV6.Bridges.FormBoundary.sq_zero (a : Rat) (h : a * a = 0) : a = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.sq_zero

/--
info: 'ObeliskV6.Bridges.FormBoundary.pointA_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.pointA_iff

/--
info: ObeliskV6.Bridges.FormBoundary.pointA_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  p.r = 0 ∧ p.h = 1 ↔ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).IsZero
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.pointA_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.interior_iff

/--
info: ObeliskV6.Bridges.FormBoundary.interior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.InInterior p ↔ 0 ≤ p.h ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).PosDef
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.interior_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.interface_iff

/--
info: ObeliskV6.Bridges.FormBoundary.interface_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.OnLateralInterface p ↔
    0 ≤ p.h ∧
      p.h ≤ 1 ∧
        (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = 0 ∧
          ¬(ObeliskV6.Bridges.FormBoundary.remainderAt p x z).IsZero
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.interface_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.rank_one_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.rank_one_psd

/--
info: ObeliskV6.Bridges.FormBoundary.rank_one_psd {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat) (h1 : p.h ≤ 1)
  (hd : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = 0) :
  (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).PSD
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.rank_one_psd

/--
info: 'ObeliskV6.Bridges.FormBoundary.exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.exterior_iff

/--
info: ObeliskV6.Bridges.FormBoundary.exterior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.exterior_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.strict_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.strict_exterior_iff

/--
info: ObeliskV6.Bridges.FormBoundary.strict_exterior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (h1 : p.h ≤ 1) :
  1 - p.h < p.r ↔ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).Indefinite
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.strict_exterior_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.inCone_iff

/--
info: ObeliskV6.Bridges.FormBoundary.inCone_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).PSD
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.inCone_iff

/--
info: def ObeliskV6.Bridges.FormBoundary.StateOK : Rat → Rat → Prop :=
fun (x z : Rat) => (ObeliskV6.Forms.BinaryForm.remainder x z 0).PSD
-/
#guard_msgs in
#print ObeliskV6.Bridges.FormBoundary.StateOK

/--
info: 'ObeliskV6.Bridges.FormBoundary.stateOK_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.stateOK_iff

/--
info: ObeliskV6.Bridges.FormBoundary.stateOK_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) : ObeliskV6.Bridges.FormBoundary.StateOK x z ↔ p.r ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.stateOK_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.isCell_iff

/--
info: ObeliskV6.Bridges.FormBoundary.isCell_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.IsCell p ↔
    0 ≤ p.h ∧
      p.h < 1 ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det ≤ 0 ∧ ObeliskV6.Bridges.FormBoundary.StateOK x z
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.isCell_iff

/--
info: 'ObeliskV6.Bridges.FormBoundary.vertical_is_hmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.vertical_is_hmax

/--
info: ObeliskV6.Bridges.FormBoundary.vertical_is_hmax {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  (Obelisk.verticalSetpoint p).h = 1 - p.r ∧
    (Obelisk.verticalSetpoint p).r = p.r ∧
      (ObeliskV6.Bridges.FormBoundary.remainderAt (Obelisk.verticalSetpoint p) x z).det = 0 ∧
        ∀ (h : Rat), (ObeliskV6.Forms.BinaryForm.remainder x z h).PSD ↔ h ≤ (Obelisk.verticalSetpoint p).h
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.vertical_is_hmax

/--
info: 'ObeliskV6.Bridges.FormBoundary.radial_is_level_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.radial_is_level_boundary

/--
info: ObeliskV6.Bridges.FormBoundary.radial_is_level_boundary {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (hr : 0 < p.r) (h1 : p.h ≤ 1) :
  ObeliskV6.Bridges.FormBoundary.Reads (Obelisk.radialSetpoint p) ((1 - p.h) / p.r * x) ((1 - p.h) / p.r * z) ∧
    (ObeliskV6.Bridges.FormBoundary.remainderAt (Obelisk.radialSetpoint p) ((1 - p.h) / p.r * x)
            ((1 - p.h) / p.r * z)).det =
        0 ∧
      (Obelisk.radialSetpoint p).h = p.h
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.radial_is_level_boundary

/--
info: def ObeliskV6.Bridges.FormBoundary.contactPt : {Θ : Type} → Obelisk.Pt Rat Θ → Rat → Rat → Rat → Rat → Rat × Rat :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z u v : Rat) =>
  (2 * (ObeliskV6.Forms.BinaryForm.contact (ObeliskV6.Bridges.FormBoundary.remainderAt p x z) u v).x,
    2 * (ObeliskV6.Forms.BinaryForm.contact (ObeliskV6.Bridges.FormBoundary.remainderAt p x z) u v).z)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FormBoundary.contactPt

/--
info: 'ObeliskV6.Bridges.FormBoundary.contact_on_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.contact_on_level

/--
info: ObeliskV6.Bridges.FormBoundary.contact_on_level {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z u v : Rat) (he : u ≠ 0 ∨ v ≠ 0)
  (hr : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).val u v = 0) :
  (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).fst * (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).fst +
        (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).snd *
          (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).snd =
      (1 - p.h) * (1 - p.h) ∧
    x * (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).fst +
        z * (ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).snd =
      (1 - p.h) * (1 - p.h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.contact_on_level

/--
info: 'ObeliskV6.Bridges.FormBoundary.contact_off_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.contact_off_meridian

/--
info: ObeliskV6.Bridges.FormBoundary.contact_off_meridian {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z u v : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (h1 : p.h < 1) (hs : 1 - p.h < p.r) (he : u ≠ 0 ∨ v ≠ 0)
  (hr : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).val u v = 0) (k : Rat) (hk : 0 ≤ k) :
  ObeliskV6.Bridges.FormBoundary.contactPt p x z u v ≠ (k * x, k * z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.contact_off_meridian

/--
info: 'ObeliskV6.Bridges.FormBoundary.contacts_straddle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.contacts_straddle

/--
info: ObeliskV6.Bridges.FormBoundary.contacts_straddle {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z u v u' v' : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (hr0 : 0 < p.r) (he : u ≠ 0 ∨ v ≠ 0) (he' : u' ≠ 0 ∨ v' ≠ 0)
  (hr : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).val u v = 0)
  (hr' : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).val u' v' = 0)
  (hne : ObeliskV6.Bridges.FormBoundary.contactPt p x z u v ≠ ObeliskV6.Bridges.FormBoundary.contactPt p x z u' v') :
  p.r *
        ((ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).fst +
          (ObeliskV6.Bridges.FormBoundary.contactPt p x z u' v').fst) =
      2 * (1 - p.h) * ((1 - p.h) / p.r * x) ∧
    p.r *
        ((ObeliskV6.Bridges.FormBoundary.contactPt p x z u v).snd +
          (ObeliskV6.Bridges.FormBoundary.contactPt p x z u' v').snd) =
      2 * (1 - p.h) * ((1 - p.h) / p.r * z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.contacts_straddle

/--
info: 'ObeliskV6.Bridges.FormBoundary.boundary_all_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.boundary_all_one

/--
info: ObeliskV6.Bridges.FormBoundary.boundary_all_one {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z u v : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (hb : p.r = 1 - p.h) (he : u ≠ 0 ∨ v ≠ 0)
  (hr : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).val u v = 0) :
  ObeliskV6.Bridges.FormBoundary.contactPt p x z u v = (x, z) ∧
    Obelisk.radialSetpoint p = p ∧ Obelisk.verticalSetpoint p = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.boundary_all_one

/--
info: 'ObeliskV6.Bridges.FormBoundary.cell_contacts_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.cell_contacts_witness

/--
info: ObeliskV6.Bridges.FormBoundary.cell_contacts_witness :
  have p := { r := 1, θ := (), h := 1 / 5 };
  ObeliskV6.Bridges.FormBoundary.Reads p 1 0 ∧
    Obelisk.IsCell p ∧
      Obelisk.radialSetpoint p = { r := 4 / 5, θ := (), h := 1 / 5 } ∧
        Obelisk.verticalSetpoint p = { r := 1, θ := (), h := 0 } ∧
          (ObeliskV6.Bridges.FormBoundary.remainderAt p 1 0).val 1 (-2) = 0 ∧
            (ObeliskV6.Bridges.FormBoundary.remainderAt p 1 0).val 2 (-1) = 0 ∧
              ObeliskV6.Bridges.FormBoundary.contactPt p 1 0 1 (-2) = (16 / 25, 12 / 25) ∧
                ObeliskV6.Bridges.FormBoundary.contactPt p 1 0 2 (-1) = (16 / 25, -12 / 25)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.cell_contacts_witness

/--
info: 'ObeliskV6.Bridges.FormBoundary.det_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.det_contract

/--
info: ObeliskV6.Bridges.FormBoundary.det_contract {Θ : Type} (c : Rat) (p : Obelisk.Pt Rat Θ) (x z : Rat) :
  ObeliskV6.Bridges.FormBoundary.remainderAt (Obelisk.contract c p) (c * x) (c * z) =
      { t := c * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t,
        x := c * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).x,
        z := c * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).z } ∧
    (ObeliskV6.Bridges.FormBoundary.remainderAt (Obelisk.contract c p) (c * x) (c * z)).det =
      c * c * (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.det_contract

/--
info: 'ObeliskV6.Bridges.FormBoundary.reads_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.reads_contract

/--
info: ObeliskV6.Bridges.FormBoundary.reads_contract {Θ : Type} (c : Rat) (hc : 0 ≤ c) (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  ObeliskV6.Bridges.FormBoundary.Reads (Obelisk.contract c p) (c * x) (c * z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.reads_contract

/--
info: 'ObeliskV6.Bridges.FormBoundary.boundary_is_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FormBoundary.boundary_is_ray

/--
info: ObeliskV6.Bridges.FormBoundary.boundary_is_ray {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (h1 : p.h ≤ 1) :
  ((ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = 0 ↔ p.r = (fun (d : Rat) => d) (1 - p.h)) ∧
    Obelisk.ScaleGauge.ContractionInvariant fun (d : Rat) => d
-/
#guard_msgs in
#check ObeliskV6.Bridges.FormBoundary.boundary_is_ray
