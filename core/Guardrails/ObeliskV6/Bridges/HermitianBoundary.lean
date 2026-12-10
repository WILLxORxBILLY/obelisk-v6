import ObeliskV6.Bridges.HermitianBoundary

/-! # Guard entries for `ObeliskV6.Bridges.HermitianBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.HermitianBoundary — `core/ObeliskV6/Bridges/HermitianBoundary.lean` -/

/--
info: def ObeliskV6.Bridges.HermitianBoundary.Reads3 : {Θ : Type} → Obelisk.Pt Rat Θ → Rat → Rat → Rat → Prop :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat) => 0 ≤ p.r ∧ p.r * p.r = x * x + y * y + z * z
-/
#guard_msgs in
#print ObeliskV6.Bridges.HermitianBoundary.Reads3

/--
info: def ObeliskV6.Bridges.HermitianBoundary.remainderH : Rat → Rat → Rat → Rat → ObeliskV6.Forms.Hermitian.MC :=
fun (x y z h : Rat) => ObeliskV6.Forms.Hermitian.herm ((1 - h) / 2) (x / 2) (y / 2) (z / 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.HermitianBoundary.remainderH

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.four_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.four_det

/--
info: ObeliskV6.Bridges.HermitianBoundary.four_det (x y z h : Rat) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.HermitianBoundary.remainderH x y z h) =
    ObeliskV6.Forms.Hermitian.rq (((1 - h) * (1 - h) - x * x - y * y - z * z) / 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.four_det

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.four_det_eq_detAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.four_det_eq_detAt

/--
info: ObeliskV6.Bridges.HermitianBoundary.four_det_eq_detAt {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  (1 - p.h) * (1 - p.h) - x * x - y * y - z * z = Obelisk.Readings.MatrixChart.detAt p
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.four_det_eq_detAt

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.interior_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.interior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) (hh : p.h ≤ 1) :
  0 < (1 - p.h) * (1 - p.h) - x * x - y * y - z * z ↔ p.r < 1 - p.h
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.interior_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.boundary_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.boundary_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) (hh : p.h ≤ 1) :
  (1 - p.h) * (1 - p.h) - x * x - y * y - z * z = 0 ↔ p.r = 1 - p.h
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.boundary_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.exterior_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.exterior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) (hh : p.h ≤ 1) :
  (1 - p.h) * (1 - p.h) - x * x - y * y - z * z < 0 ↔ 1 - p.h < p.r
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.exterior_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.psd_iff_hmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.psd_iff_hmax

/--
info: ObeliskV6.Bridges.HermitianBoundary.psd_iff_hmax (x y z h r : Rat) (hr : 0 ≤ r) (hrr : r * r = x * x + y * y + z * z) :
  ObeliskV6.Forms.Hermitian.PSD ((1 - h) / 2) (x / 2) (y / 2) (z / 2) ↔ h ≤ 1 - r
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.psd_iff_hmax

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.inCone_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.inCone_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  Obelisk.InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ ObeliskV6.Forms.Hermitian.PSD ((1 - p.h) / 2) (x / 2) (y / 2) (z / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.inCone_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.pointA_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.pointA_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.pointA_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) : p.r = 0 ∧ p.h = 1 ↔ 1 - p.h = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.pointA_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.isCell_iff

/--
info: ObeliskV6.Bridges.HermitianBoundary.isCell_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  Obelisk.IsCell p ↔
    0 ≤ p.h ∧
      p.h < 1 ∧
        (1 - p.h) * (1 - p.h) - x * x - y * y - z * z ≤ 0 ∧
          ObeliskV6.Forms.Hermitian.PSD (1 / 2) (x / 2) (y / 2) (z / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.isCell_iff

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.slice

/--
info: ObeliskV6.Bridges.HermitianBoundary.slice (x z h : Rat) :
  ObeliskV6.Bridges.HermitianBoundary.remainderH x 0 z h =
      ObeliskV6.Forms.Hermitian.herm ((1 - h) / 2) (x / 2) 0 (z / 2) ∧
    ObeliskV6.Forms.BinaryForm.remainder x z h = { t := (1 - h) / 2, x := x / 2, z := z / 2 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.slice

/--
info: 'ObeliskV6.Bridges.HermitianBoundary.contact_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianBoundary.contact_tangent

/--
info: ObeliskV6.Bridges.HermitianBoundary.contact_tangent (x y z px py pz t : Rat) (h1 : px * px + py * py + pz * pz = t * t)
  (h2 : x * px + y * py + z * pz = t * t) : (x - px) * px + (y - py) * py + (z - pz) * pz = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianBoundary.contact_tangent
