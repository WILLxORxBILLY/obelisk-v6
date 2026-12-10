import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/VolumeLaws.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds the volume `r dr dθ dh`: exterior and interior mass ratios, ratio distributions, the Archimedes slice equivalence, and the volumes of the closed region `C`, the exterior and the cylinder. -/

namespace Obelisk.Volume
/-- Radial integral of r dr between radii a and b, after the angular integral,
in units of π. -/
def annulus (a b : Rat) := b^2 - a^2

/-- Exact rational integral of the affine density c + m x on [a,b]. -/
def affineIntegral (a b c m : Rat) := (b-a)*(2*c+m*(a+b))/2

/-- At the larger folded coordinate y, the ratio cutoff t selects [0,ty].
On the exterior we integrate in depth with constant radial weight y.
On the interior we integrate in radius with weight equal to radius. -/
theorem cylindrical_ratio_slices (y t : Rat) :
    affineIntegral 0 (t*y) y 0 = t*y^2 ∧
    affineIntegral 0 (t*y) 0 1 = t^2*y^2/2 := by
  simp only [affineIntegral, Rat.div_def]; grind

/-- Polynomial antiderivatives at radius y, per unit angle. For folded ratio
u in [0,t], the exterior integrates y dy times the depth width ty.
The interior integrates r dr from 0 to ty at depth y. -/
def exteriorMass (t y : Rat) := t*y^3/3
def interiorMass (t y : Rat) := t^2*y^3/6

/-- Exact difference quotients after cancelling the radius increment. At increment
zero the right sides are the two cylindrical slice integrands. -/
theorem radial_primitives (t y s : Rat) :
    exteriorMass t (y+s) - exteriorMass t y = s*t*(y^2+y*s+s^2/3) ∧
    interiorMass t (y+s) - interiorMass t y = s*t^2*(y^2+y*s+s^2/3)/2 := by
  simp [exteriorMass, interiorMass, Rat.div_def]; grind

theorem ratio_cdfs (t : Rat) :
    exteriorMass t 1 / exteriorMass 1 1 = t ∧
    interiorMass t 1 / interiorMass 1 1 = t^2 := by
  simp [exteriorMass, interiorMass, Rat.div_def]; grind

/-- The normalized interior CDF increment is s(2u+s), hence density 2u. -/
theorem ratio_mass_increment (u s : Rat) :
    exteriorMass (u+s) 1 / exteriorMass 1 1 - exteriorMass u 1 / exteriorMass 1 1 = s ∧
    interiorMass (u+s) 1 / interiorMass 1 1 - interiorMass u 1 / interiorMass 1 1 =
      s*(2*u+s) := by
  rw [(ratio_cdfs _).1, (ratio_cdfs _).1, (ratio_cdfs _).2, (ratio_cdfs _).2]; grind

/-- The two preimages of a strict folded address contribute r and 1−h per
unit meridional area and angle. Their odds use the common volume measure. -/
theorem folded_odds {Θ : Type} (p : Pt Rat Θ) (hp : InStrictExterior p) :
    let prob := p.r / (p.r + (swap p).r)
    prob / (1-prob) = p.r / (1-p.h) := by
  simp only [swap]
  have hd : 0 < 1-p.h := by unfold InStrictExterior at hp; grind
  have ht : 0 < p.r + (1-p.h) := by unfold InStrictExterior at hp; grind
  have h := Rat.div_mul_cancel (a := p.r) (b := p.r+(1-p.h)) (by grind)
  have hq : 1 - p.r / (p.r+(1-p.h)) ≠ 0 := by
    intro hz
    have : p.r / (p.r+(1-p.h)) = 1 := by grind
    rw [this] at h; grind
  have e := Rat.div_mul_cancel (a := p.r / (p.r+(1-p.h))) hq
  have f := Rat.div_mul_cancel (a := p.r) (b := 1-p.h) (by grind)
  grind

/-- At depth D the hemisphere disk has squared radius 1−D². The exterior
annulus has exactly its area in units of π. -/
theorem hemisphere_slice (h s : Rat) (sphere : s^2 + (1-h)^2 = 1) :
    annulus (1-h) 1 = annulus 0 s := by simp [annulus]; grind

/-- Holding departure d=r−D fixed leaves d ≤ r ≤ 1 with unit meridional
Jacobian. The angular integral of r dr gives the density in units of π. -/
theorem departure_density (d : Rat) : annulus d 1 = 1-d^2 := by unfold annulus; grind

theorem departure_slice_integral (d : Rat) :
    2*affineIntegral d 1 0 1 = annulus d 1 := by
  simp only [affineIntegral,annulus,Rat.div_def]; grind

private theorem ratio_cut (x y t : Rat) (hy : 0 < y) :
    x/y ≤ t ↔ x ≤ t*y := by
  have cancel := Rat.div_mul_cancel (a := x) (b := y) (by grind)
  rw [← Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right (a := x/y) (b := t) hy,
    cancel]

/-- At fixed larger coordinate y, the two cutoff intervals follow from the
locked file's domains. Exterior depth zero is excluded. The closed region `C` gives
the same interior integral, including its zero-volume boundary. -/
theorem ratio_cut_domains {Θ : Type} (θ : Θ) (y x t : Rat)
    (hy : 0 < y) (hy1 : y ≤ 1) (ht : t ≤ 1) :
    (IsCell (⟨y, θ, 1-x⟩ : Pt Rat Θ) ∧ x/y ≤ t ↔ 0 < x ∧ x ≤ t*y) ∧
    (InCone (⟨x, θ, 1-y⟩ : Pt Rat Θ) ∧ x/y ≤ t ↔ 0 ≤ x ∧ x ≤ t*y) := by
  have bound : t*y ≤ y := by
    have := (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right (a := t) (b := 1) hy).2 ht
    grind
  rw [isCell_iff_inCellDomain, ratio_cut x y t hy]
  simp only [InCellDomain, InCone]
  grind

/-- The squared radial coordinate q of the hemisphere disk needs no square
root in Rat. Its entire interval is determined by the cell annulus area. -/
theorem hemisphere_squared_slice (D q : Rat) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    0 ≤ annulus D 1 ∧
    ((0 ≤ q ∧ q + D^2 ≤ 1) ↔ (0 ≤ q ∧ q ≤ annulus D 1)) := by
  have := Rat.mul_nonneg h0 (show 0 ≤ 1-D by grind)
  simp only [annulus]
  grind

/-- On a fixed meridian at departure d, height is determined by radius.
The open lower endpoint is the excluded top face. -/
theorem departure_fibre {Θ : Type} (p : Pt Rat Θ) (d : Rat) :
    IsCell p ∧ departure p = d ↔
      0 ≤ d ∧ d < p.r ∧ p.r ≤ 1 ∧ p.h = 1 + d - p.r := by
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, departure]
  grind

/-- At depth D, shift the exterior squared radius to the disk squared radius. -/
def archimedesRadiusSq (D q : Rat) := q - D^2
def archimedesInverseSq (D w : Rat) := w + D^2

/-- On each depth slice these shifts are mutual inverses. The exterior
squared-radius interval and hemisphere disk interval correspond. Actual cells
have 0 < D ≤ 1. The polynomial identity also covers the closure slice D=0. -/
theorem archimedes_slice_equivalence (D q w : Rat) :
    ((D^2 ≤ q ∧ q ≤ 1) ↔ (0 ≤ archimedesRadiusSq D q ∧ archimedesRadiusSq D q + D^2 ≤ 1)) ∧
    archimedesInverseSq D (archimedesRadiusSq D q) = q ∧
    archimedesRadiusSq D (archimedesInverseSq D w) = w := by
  simp only [archimedesRadiusSq, archimedesInverseSq]
  grind

/-- For nonnegative source radius, the locked file's cell condition singles out
exactly the annular interval at this depth. -/
theorem cell_iff_archimedes_disk {Θ : Type} (θ : Θ) (D r : Rat) (hr : 0 ≤ r) :
    IsCell (⟨r, θ, 1-D⟩ : Pt Rat Θ) ↔
      0 < D ∧ D ≤ 1 ∧ 0 ≤ archimedesRadiusSq D (r^2) ∧
        archimedesRadiusSq D (r^2) + D^2 ≤ 1 := by
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, archimedesRadiusSq]
  constructor
  · intro h
    have hD : 0 < D := by grind
    have hdiff : 0 ≤ r-D := by grind
    have hsum : 0 ≤ r+D := by grind
    have hhi : 0 ≤ 1-r := by grind
    have hsum1 : 0 ≤ 1+r := by grind
    have := Rat.mul_nonneg hdiff hsum
    have := Rat.mul_nonneg hhi hsum1
    grind
  · rintro ⟨hD, hD1, hlo, hhi⟩
    have hlo' : D ≤ r := by
      apply Classical.byContradiction
      intro hn
      have h := Rat.mul_pos (show 0 < D-r by grind) (show 0 < D+r by grind)
      grind
    have hhi' : r ≤ 1 := by
      apply Classical.byContradiction
      intro hn
      have h := Rat.mul_pos (show 0 < r-1 by grind) (show 0 < r+1 by grind)
      grind
    grind

/-- The image annular area in units of π is the increment in squared disk
radius. It equals the exterior annular area for every radial band. -/
theorem archimedes_area_increment (D a b : Rat) :
    archimedesRadiusSq D (b^2) - archimedesRadiusSq D (a^2) = annulus a b := by
  simp only [archimedesRadiusSq, annulus]
  grind

/-- Cumulative exterior volume and its first height moment, in units of π,
measured from the base up to height h. -/
def exteriorHeightMass (h : Rat) := h^2 - h^3/3
def exteriorHeightMoment (h : Rat) := 2*h^3/3 - h^4/4

/-- The coefficients of s are the exterior slice area and its height moment.
These are polynomial increment identities on rationals. -/
theorem exterior_height_primitives (h s : Rat) :
    exteriorHeightMass (h+s) - exteriorHeightMass h =
      s*(annulus (1-h) 1 + s*(1-h) - s^2/3) ∧
    exteriorHeightMoment (h+s) - exteriorHeightMoment h =
      s*(h*annulus (1-h) 1 + s*(2*h - 3*h^2/2) + s^2*(2/3-h) - s^3/4) := by
  simp only [exteriorHeightMass, exteriorHeightMoment, annulus, Rat.div_def]
  grind

theorem exterior_height_centroid :
    exteriorHeightMass 1 - exteriorHeightMass 0 = 2/3 ∧
    exteriorHeightMoment 1 - exteriorHeightMoment 0 = 5/12 ∧
    (exteriorHeightMoment 1 - exteriorHeightMoment 0) /
      (exteriorHeightMass 1 - exteriorHeightMass 0) = 5/8 := by
  simp only [exteriorHeightMass, exteriorHeightMoment, Rat.div_def]
  grind

/-- Integrating over the unit depth interval at ratio cutoff one gives the closed region `C`,
exterior, and cylinder volumes per unit angle in the proportions 1:2:3. -/
theorem cone_exterior_cylinder_volumes :
    interiorMass 1 1 = 1/6 ∧ exteriorMass 1 1 = 2*(interiorMass 1 1) ∧
      (affineIntegral 0 1 0 1 = 3*(interiorMass 1 1)) ∧
      interiorMass 1 1 + exteriorMass 1 1 = affineIntegral 0 1 0 1 := by
  simp only [exteriorMass, interiorMass, affineIntegral, Rat.div_def]
  grind

/-- At every scale the two masses and their sum stand in `t : 2 : (2+t)`.
Cross-multiplied, so the identity holds when either mass is zero. -/
theorem partition_ratio (t y : Rat) :
    interiorMass t y * 2 = exteriorMass t y * t ∧
    (interiorMass t y + exteriorMass t y) * 2 =
      exteriorMass t y * (2 + t) := by
  simp only [interiorMass, exteriorMass, Rat.div_def]
  grind

/-- Dividing out `y³` leaves a function of the cutoff alone. -/
theorem partition_scale_free (t y : Rat) (hy : y ≠ 0) :
    interiorMass t y / y ^ 3 = interiorMass t 1 ∧
    exteriorMass t y / y ^ 3 = exteriorMass t 1 := by
  simp only [interiorMass, exteriorMass, Rat.div_def]
  grind

/-- The sum of the two fields equals the unit cylinder iff `t = 1` or `t = -3`.
A nonnegative cutoff keeps only the shared unit. -/
theorem sum_meets_unit_cylinder (t : Rat) :
    interiorMass t 1 + exteriorMass t 1 = affineIntegral 0 1 0 1 ↔
      t = 1 ∨ t = -3 := by
  simp only [interiorMass, exteriorMass, affineIntegral, Rat.div_def]
  grind

end Obelisk.Volume
