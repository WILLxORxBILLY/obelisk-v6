import Obelisk.Readings.VolumeLaws

/-! # Guard entries for `Obelisk.Readings.VolumeLaws`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/VolumeLaws.lean` -/

/--
info: def Obelisk.Volume.annulus : Rat → Rat → Rat :=
fun (a b : Rat) => b ^ 2 - a ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.annulus

/--
info: def Obelisk.Volume.affineIntegral : Rat → Rat → Rat → Rat → Rat :=
fun (a b c m : Rat) => (b - a) * (2 * c + m * (a + b)) / 2
-/
#guard_msgs in
#print Obelisk.Volume.affineIntegral

/--
info: 'Obelisk.Volume.cylindrical_ratio_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cylindrical_ratio_slices

/--
info: Obelisk.Volume.cylindrical_ratio_slices (y t : Rat) :
  Obelisk.Volume.affineIntegral 0 (t * y) y 0 = t * y ^ 2 ∧
    Obelisk.Volume.affineIntegral 0 (t * y) 0 1 = t ^ 2 * y ^ 2 / 2
-/
#guard_msgs in
#check Obelisk.Volume.cylindrical_ratio_slices

/--
info: def Obelisk.Volume.exteriorMass : Rat → Rat → Rat :=
fun (t y : Rat) => t * y ^ 3 / 3
-/
#guard_msgs in
#print Obelisk.Volume.exteriorMass

/--
info: def Obelisk.Volume.interiorMass : Rat → Rat → Rat :=
fun (t y : Rat) => t ^ 2 * y ^ 3 / 6
-/
#guard_msgs in
#print Obelisk.Volume.interiorMass

/--
info: 'Obelisk.Volume.radial_primitives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.radial_primitives

/--
info: Obelisk.Volume.radial_primitives (t y s : Rat) :
  Obelisk.Volume.exteriorMass t (y + s) - Obelisk.Volume.exteriorMass t y = s * t * (y ^ 2 + y * s + s ^ 2 / 3) ∧
    Obelisk.Volume.interiorMass t (y + s) - Obelisk.Volume.interiorMass t y =
      s * t ^ 2 * (y ^ 2 + y * s + s ^ 2 / 3) / 2
-/
#guard_msgs in
#check Obelisk.Volume.radial_primitives

/--
info: 'Obelisk.Volume.ratio_cdfs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_cdfs

/--
info: Obelisk.Volume.ratio_cdfs (t : Rat) :
  Obelisk.Volume.exteriorMass t 1 / Obelisk.Volume.exteriorMass 1 1 = t ∧
    Obelisk.Volume.interiorMass t 1 / Obelisk.Volume.interiorMass 1 1 = t ^ 2
-/
#guard_msgs in
#check Obelisk.Volume.ratio_cdfs

/--
info: 'Obelisk.Volume.ratio_mass_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_mass_increment

/--
info: Obelisk.Volume.ratio_mass_increment (u s : Rat) :
  Obelisk.Volume.exteriorMass (u + s) 1 / Obelisk.Volume.exteriorMass 1 1 -
        Obelisk.Volume.exteriorMass u 1 / Obelisk.Volume.exteriorMass 1 1 =
      s ∧
    Obelisk.Volume.interiorMass (u + s) 1 / Obelisk.Volume.interiorMass 1 1 -
        Obelisk.Volume.interiorMass u 1 / Obelisk.Volume.interiorMass 1 1 =
      s * (2 * u + s)
-/
#guard_msgs in
#check Obelisk.Volume.ratio_mass_increment

/--
info: 'Obelisk.Volume.folded_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.folded_odds

/--
info: Obelisk.Volume.folded_odds {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.InStrictExterior p) :
  have prob := p.r / (p.r + (Obelisk.swap p).r);
  prob / (1 - prob) = p.r / (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Volume.folded_odds

/--
info: 'Obelisk.Volume.hemisphere_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.hemisphere_slice

/--
info: Obelisk.Volume.hemisphere_slice (h s : Rat) (sphere : s ^ 2 + (1 - h) ^ 2 = 1) :
  Obelisk.Volume.annulus (1 - h) 1 = Obelisk.Volume.annulus 0 s
-/
#guard_msgs in
#check Obelisk.Volume.hemisphere_slice

/--
info: 'Obelisk.Volume.departure_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_density

/--
info: Obelisk.Volume.departure_density (d : Rat) : Obelisk.Volume.annulus d 1 = 1 - d ^ 2
-/
#guard_msgs in
#check Obelisk.Volume.departure_density

/--
info: 'Obelisk.Volume.departure_slice_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_slice_integral

/--
info: Obelisk.Volume.departure_slice_integral (d : Rat) :
  2 * Obelisk.Volume.affineIntegral d 1 0 1 = Obelisk.Volume.annulus d 1
-/
#guard_msgs in
#check Obelisk.Volume.departure_slice_integral

/--
info: 'Obelisk.Volume.ratio_cut_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_cut_domains

/--
info: Obelisk.Volume.ratio_cut_domains {Θ : Type} (θ : Θ) (y x t : Rat) (hy : 0 < y) (hy1 : y ≤ 1) (ht : t ≤ 1) :
  (Obelisk.IsCell { r := y, θ := θ, h := 1 - x } ∧ x / y ≤ t ↔ 0 < x ∧ x ≤ t * y) ∧
    (Obelisk.InCone { r := x, θ := θ, h := 1 - y } ∧ x / y ≤ t ↔ 0 ≤ x ∧ x ≤ t * y)
-/
#guard_msgs in
#check Obelisk.Volume.ratio_cut_domains

/--
info: 'Obelisk.Volume.hemisphere_squared_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.hemisphere_squared_slice

/--
info: Obelisk.Volume.hemisphere_squared_slice (D q : Rat) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
  0 ≤ Obelisk.Volume.annulus D 1 ∧ (0 ≤ q ∧ q + D ^ 2 ≤ 1 ↔ 0 ≤ q ∧ q ≤ Obelisk.Volume.annulus D 1)
-/
#guard_msgs in
#check Obelisk.Volume.hemisphere_squared_slice

/--
info: 'Obelisk.Volume.departure_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_fibre

/--
info: Obelisk.Volume.departure_fibre {Θ : Type} (p : Obelisk.Pt Rat Θ) (d : Rat) :
  Obelisk.IsCell p ∧ Obelisk.departure p = d ↔ 0 ≤ d ∧ d < p.r ∧ p.r ≤ 1 ∧ p.h = 1 + d - p.r
-/
#guard_msgs in
#check Obelisk.Volume.departure_fibre

/--
info: def Obelisk.Volume.archimedesRadiusSq : Rat → Rat → Rat :=
fun (D q : Rat) => q - D ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.archimedesRadiusSq

/--
info: def Obelisk.Volume.archimedesInverseSq : Rat → Rat → Rat :=
fun (D w : Rat) => w + D ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.archimedesInverseSq

/--
info: 'Obelisk.Volume.archimedes_slice_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.archimedes_slice_equivalence

/--
info: Obelisk.Volume.archimedes_slice_equivalence (D q w : Rat) :
  (D ^ 2 ≤ q ∧ q ≤ 1 ↔ 0 ≤ Obelisk.Volume.archimedesRadiusSq D q ∧ Obelisk.Volume.archimedesRadiusSq D q + D ^ 2 ≤ 1) ∧
    Obelisk.Volume.archimedesInverseSq D (Obelisk.Volume.archimedesRadiusSq D q) = q ∧
      Obelisk.Volume.archimedesRadiusSq D (Obelisk.Volume.archimedesInverseSq D w) = w
-/
#guard_msgs in
#check Obelisk.Volume.archimedes_slice_equivalence

/--
info: 'Obelisk.Volume.cell_iff_archimedes_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cell_iff_archimedes_disk

/--
info: Obelisk.Volume.cell_iff_archimedes_disk {Θ : Type} (θ : Θ) (D r : Rat) (hr : 0 ≤ r) :
  Obelisk.IsCell { r := r, θ := θ, h := 1 - D } ↔
    0 < D ∧
      D ≤ 1 ∧ 0 ≤ Obelisk.Volume.archimedesRadiusSq D (r ^ 2) ∧ Obelisk.Volume.archimedesRadiusSq D (r ^ 2) + D ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.Volume.cell_iff_archimedes_disk

/--
info: 'Obelisk.Volume.archimedes_area_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.archimedes_area_increment

/--
info: Obelisk.Volume.archimedes_area_increment (D a b : Rat) :
  Obelisk.Volume.archimedesRadiusSq D (b ^ 2) - Obelisk.Volume.archimedesRadiusSq D (a ^ 2) = Obelisk.Volume.annulus a b
-/
#guard_msgs in
#check Obelisk.Volume.archimedes_area_increment

/--
info: def Obelisk.Volume.exteriorHeightMass : Rat → Rat :=
fun (h : Rat) => h ^ 2 - h ^ 3 / 3
-/
#guard_msgs in
#print Obelisk.Volume.exteriorHeightMass

/--
info: def Obelisk.Volume.exteriorHeightMoment : Rat → Rat :=
fun (h : Rat) => 2 * h ^ 3 / 3 - h ^ 4 / 4
-/
#guard_msgs in
#print Obelisk.Volume.exteriorHeightMoment

/--
info: 'Obelisk.Volume.exterior_height_primitives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.exterior_height_primitives

/--
info: Obelisk.Volume.exterior_height_primitives (h s : Rat) :
  Obelisk.Volume.exteriorHeightMass (h + s) - Obelisk.Volume.exteriorHeightMass h =
      s * (Obelisk.Volume.annulus (1 - h) 1 + s * (1 - h) - s ^ 2 / 3) ∧
    Obelisk.Volume.exteriorHeightMoment (h + s) - Obelisk.Volume.exteriorHeightMoment h =
      s * (h * Obelisk.Volume.annulus (1 - h) 1 + s * (2 * h - 3 * h ^ 2 / 2) + s ^ 2 * (2 / 3 - h) - s ^ 3 / 4)
-/
#guard_msgs in
#check Obelisk.Volume.exterior_height_primitives

/--
info: 'Obelisk.Volume.exterior_height_centroid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.exterior_height_centroid

/--
info: Obelisk.Volume.exterior_height_centroid :
  Obelisk.Volume.exteriorHeightMass 1 - Obelisk.Volume.exteriorHeightMass 0 = 2 / 3 ∧
    Obelisk.Volume.exteriorHeightMoment 1 - Obelisk.Volume.exteriorHeightMoment 0 = 5 / 12 ∧
      (Obelisk.Volume.exteriorHeightMoment 1 - Obelisk.Volume.exteriorHeightMoment 0) /
          (Obelisk.Volume.exteriorHeightMass 1 - Obelisk.Volume.exteriorHeightMass 0) =
        5 / 8
-/
#guard_msgs in
#check Obelisk.Volume.exterior_height_centroid

/--
info: 'Obelisk.Volume.cone_exterior_cylinder_volumes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cone_exterior_cylinder_volumes

/--
info: Obelisk.Volume.cone_exterior_cylinder_volumes :
  Obelisk.Volume.interiorMass 1 1 = 1 / 6 ∧
    Obelisk.Volume.exteriorMass 1 1 = 2 * Obelisk.Volume.interiorMass 1 1 ∧
      Obelisk.Volume.affineIntegral 0 1 0 1 = 3 * Obelisk.Volume.interiorMass 1 1 ∧
        Obelisk.Volume.interiorMass 1 1 + Obelisk.Volume.exteriorMass 1 1 = Obelisk.Volume.affineIntegral 0 1 0 1
-/
#guard_msgs in
#check Obelisk.Volume.cone_exterior_cylinder_volumes

/-! ## Obelisk.Readings.VolumeLaws — `Obelisk/Readings/VolumeLaws.lean` -/

/--
info: 'Obelisk.Volume.partition_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.partition_ratio

/--
info: Obelisk.Volume.partition_ratio (t y : Rat) :
  Obelisk.Volume.interiorMass t y * 2 = Obelisk.Volume.exteriorMass t y * t ∧
    (Obelisk.Volume.interiorMass t y + Obelisk.Volume.exteriorMass t y) * 2 = Obelisk.Volume.exteriorMass t y * (2 + t)
-/
#guard_msgs in
#check Obelisk.Volume.partition_ratio

/--
info: 'Obelisk.Volume.partition_scale_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.partition_scale_free

/--
info: Obelisk.Volume.partition_scale_free (t y : Rat) (hy : y ≠ 0) :
  Obelisk.Volume.interiorMass t y / y ^ 3 = Obelisk.Volume.interiorMass t 1 ∧
    Obelisk.Volume.exteriorMass t y / y ^ 3 = Obelisk.Volume.exteriorMass t 1
-/
#guard_msgs in
#check Obelisk.Volume.partition_scale_free

/--
info: 'Obelisk.Volume.sum_meets_unit_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.sum_meets_unit_cylinder

/--
info: Obelisk.Volume.sum_meets_unit_cylinder (t : Rat) :
  Obelisk.Volume.interiorMass t 1 + Obelisk.Volume.exteriorMass t 1 = Obelisk.Volume.affineIntegral 0 1 0 1 ↔
    t = 1 ∨ t = -3
-/
#guard_msgs in
#check Obelisk.Volume.sum_meets_unit_cylinder
