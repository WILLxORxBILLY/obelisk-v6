import ObeliskV6.Bridges.OneForm

/-! # Guard entries for `ObeliskV6.Bridges.OneForm`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.OneForm — `core/ObeliskV6/Bridges/OneForm.lean` -/

/--
info: def ObeliskV6.Bridges.OneForm.val : {F : Type} → [Lean.Grind.Field F] → F → F → F → F → F → F :=
fun {F : Type} [Lean.Grind.Field F] (t x z u v : F) => (t + x) * (u * u) + 2 * z * (u * v) + (t - x) * (v * v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneForm.val

/--
info: def ObeliskV6.Bridges.OneForm.det : {F : Type} → [Lean.Grind.Field F] → F → F → F → F :=
fun {F : Type} [Lean.Grind.Field F] (t x z : F) => t * t - x * x - z * z
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneForm.det

/--
info: def ObeliskV6.Bridges.OneForm.Isotropic : {F : Type} → [Lean.Grind.Field F] → F → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (t x z : F) =>
  ∃ (u : F), ∃ (v : F), (u ≠ 0 ∨ v ≠ 0) ∧ ObeliskV6.Bridges.OneForm.val t x z u v = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneForm.Isotropic

/--
info: def ObeliskV6.Bridges.OneForm.assoc : {F : Type} → [Lean.Grind.Field F] → F → F → F → ObeliskV6.Forms.SquareClass.T F :=
fun {F : Type} [Lean.Grind.Field F] (t x z : F) => { a := -z, b := x - t, c := t + x }
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneForm.assoc

/--
info: 'ObeliskV6.Bridges.OneForm.assoc_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.assoc_fix

/--
info: ObeliskV6.Bridges.OneForm.assoc_fix {F : Type} [Lean.Grind.Field F] (t x z u v : F) :
  (ObeliskV6.Bridges.OneForm.assoc t x z).fixPoly u v = ObeliskV6.Bridges.OneForm.val t x z u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.assoc_fix

/--
info: 'ObeliskV6.Bridges.OneForm.assoc_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.assoc_sq

/--
info: ObeliskV6.Bridges.OneForm.assoc_sq {F : Type} [Lean.Grind.Field F] (t x z : F) :
  (ObeliskV6.Bridges.OneForm.assoc t x z).sq = -ObeliskV6.Bridges.OneForm.det t x z
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.assoc_sq

/--
info: 'ObeliskV6.Bridges.OneForm.isotropic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.isotropic_iff

/--
info: ObeliskV6.Bridges.OneForm.isotropic_iff {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (t x z : F) :
  ObeliskV6.Bridges.OneForm.Isotropic t x z ↔
    ObeliskV6.Forms.SquareClass.IsSquare (-ObeliskV6.Bridges.OneForm.det t x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.isotropic_iff

/--
info: 'ObeliskV6.Bridges.OneForm.nappe_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.nappe_invisible

/--
info: ObeliskV6.Bridges.OneForm.nappe_invisible {F : Type} [Lean.Grind.Field F] (t x z : F) :
  ObeliskV6.Bridges.OneForm.det (-t) (-x) (-z) = ObeliskV6.Bridges.OneForm.det t x z ∧
    (ObeliskV6.Bridges.OneForm.Isotropic (-t) (-x) (-z) ↔ ObeliskV6.Bridges.OneForm.Isotropic t x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.nappe_invisible

/--
info: 'ObeliskV6.Bridges.OneForm.scale_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.scale_invisible

/--
info: ObeliskV6.Bridges.OneForm.scale_invisible {F : Type} [Lean.Grind.Field F] (k t x z : F) (hk : k ≠ 0) :
  ObeliskV6.Bridges.OneForm.Isotropic (k * t) (k * x) (k * z) ↔ ObeliskV6.Bridges.OneForm.Isotropic t x z
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.scale_invisible

/--
info: 'ObeliskV6.Bridges.OneForm.euclid_interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.euclid_interior_iff

/--
info: ObeliskV6.Bridges.OneForm.euclid_interior_iff {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (t x z : F) :
  ¬ObeliskV6.Bridges.OneForm.Isotropic t x z ↔ ObeliskV6.Forms.SquareOrder.Lt 0 (ObeliskV6.Bridges.OneForm.det t x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.euclid_interior_iff

/--
info: def ObeliskV6.Bridges.OneForm.mdet : Rat → Rat → Rat :=
fun (r h : Rat) => ObeliskV6.Bridges.OneForm.det ((1 - h) / 2) (r / 2) 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.OneForm.mdet

/--
info: 'ObeliskV6.Bridges.OneForm.mdet_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.mdet_eq

/--
info: ObeliskV6.Bridges.OneForm.mdet_eq (r h : Rat) : 4 * ObeliskV6.Bridges.OneForm.mdet r h = (1 - h) * (1 - h) - r * r
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.mdet_eq

/--
info: 'ObeliskV6.Bridges.OneForm.sq_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.sq_lt_iff

/--
info: ObeliskV6.Bridges.OneForm.sq_lt_iff (r s : Rat) (hr : 0 ≤ r) (hs : 0 < s) : r < s ↔ r * r < s * s
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.sq_lt_iff

/--
info: 'ObeliskV6.Bridges.OneForm.sq_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.sq_eq_iff

/--
info: ObeliskV6.Bridges.OneForm.sq_eq_iff (r s : Rat) (hr : 0 ≤ r) (hs : 0 < s) : r = s ↔ r * r = s * s
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.sq_eq_iff

/--
info: 'ObeliskV6.Bridges.OneForm.rat_interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.rat_interior_iff

/--
info: ObeliskV6.Bridges.OneForm.rat_interior_iff {Θ : Type} (r h : Rat) (θ : Θ) :
  Obelisk.InInterior { r := r, θ := θ, h := h } ↔ 0 ≤ h ∧ h < 1 ∧ 0 ≤ r ∧ 0 < ObeliskV6.Bridges.OneForm.mdet r h
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.rat_interior_iff

/--
info: 'ObeliskV6.Bridges.OneForm.rat_interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.rat_interface_iff

/--
info: ObeliskV6.Bridges.OneForm.rat_interface_iff {Θ : Type} (r h : Rat) (θ : Θ) (hr : 0 ≤ r) :
  Obelisk.OnLateralInterface { r := r, θ := θ, h := h } ↔ 0 ≤ h ∧ h < 1 ∧ ObeliskV6.Bridges.OneForm.mdet r h = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.rat_interface_iff

/--
info: 'ObeliskV6.Bridges.OneForm.rat_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.rat_exterior_iff

/--
info: ObeliskV6.Bridges.OneForm.rat_exterior_iff {Θ : Type} (r h : Rat) (θ : Θ) (hr : 0 ≤ r) :
  Obelisk.IsExteriorSite { r := r, θ := θ, h := h } ↔ 0 ≤ h ∧ h < 1 ∧ ObeliskV6.Bridges.OneForm.mdet r h ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.rat_exterior_iff

/--
info: 'ObeliskV6.Bridges.OneForm.radial_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.radial_form

/--
info: ObeliskV6.Bridges.OneForm.radial_form {Θ : Type} (r h : Rat) (θ : Θ) :
  (Obelisk.radialSetpoint { r := r, θ := θ, h := h }).r / 2 = (1 - h) / 2 ∧
    (Obelisk.radialSetpoint { r := r, θ := θ, h := h }).h = h
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.radial_form

/--
info: 'ObeliskV6.Bridges.OneForm.vertical_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.vertical_form

/--
info: ObeliskV6.Bridges.OneForm.vertical_form {Θ : Type} (r h : Rat) (θ : Θ) :
  (1 - (Obelisk.verticalSetpoint { r := r, θ := θ, h := h }).h) / 2 = r / 2 ∧
    (Obelisk.verticalSetpoint { r := r, θ := θ, h := h }).r = r
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.vertical_form

/--
info: 'ObeliskV6.Bridges.OneForm.rat_isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.rat_isCell_iff

/--
info: ObeliskV6.Bridges.OneForm.rat_isCell_iff {Θ : Type} (r h : Rat) (θ : Θ) :
  Obelisk.IsCell { r := r, θ := θ, h := h } ↔
    Obelisk.IsExteriorSite { r := r, θ := θ, h := h } ∧
      (0 ≤ (1 - h) / 2 ∧ (1 - h) / 2 ≤ 1 / 2) ∧ 0 ≤ r / 2 ∧ r / 2 ≤ 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.rat_isCell_iff

/--
info: 'ObeliskV6.Bridges.OneForm.apex_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.apex_zero

/--
info: ObeliskV6.Bridges.OneForm.apex_zero : (1 - 1) / 2 = 0 ∧ 0 / 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.apex_zero

/--
info: 'ObeliskV6.Bridges.OneForm.rat_sample_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OneForm.rat_sample_cell

/--
info: ObeliskV6.Bridges.OneForm.rat_sample_cell :
  Obelisk.IsCell { r := 3 / 4, θ := (), h := 1 / 2 } ∧
    ObeliskV6.Bridges.OneForm.mdet (3 / 4) (1 / 2) < 0 ∧
      ¬ObeliskV6.Bridges.OneForm.Isotropic ((1 - 1 / 2) / 2) (3 / 4 / 2) 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OneForm.rat_sample_cell
