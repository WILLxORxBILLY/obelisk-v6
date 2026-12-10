import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/DualNorms.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Built from sums and maxima of the coordinates only (no metric): the closed region `C` and the cylinder as unit balls of the sum norm and the max norm, which are dual. -/

namespace Obelisk
/-- Upper half of the closed cylinder, including its limiting top face. -/
def InClosedCylinder {Θ : Type} (p : Pt Rat Θ) : Prop :=
  0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1

theorem cone_unit_ball {Θ : Type} (p : Pt Rat Θ) :
    InCone p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ p.r + p.h ≤ 1 := by
  unfold InCone; grind

theorem cylinder_unit_ball {Θ : Type} (p : Pt Rat Θ) :
    InClosedCylinder p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ max p.r p.h ≤ 1 := by
  unfold InClosedCylinder; grind

section Magnitudes
open Lean.Grind
variable {α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [OrderedRing α] [Max α] [Std.LawfulOrderMax α]

/-- With horizontal magnitude a and vertical magnitude b, the support of
the sum ball is max(a,b). The upper bound uses aligned components, and is
attained by a horizontal or vertical unit vector, with signs aligned. -/
theorem sum_ball_support (a b : α) (ha : 0 ≤ a) (_hb : 0 ≤ b) (k : α) :
    (∀ r h : α, 0 ≤ r → 0 ≤ h → r+h ≤ 1 → a*r+b*h ≤ k) ↔ max a b ≤ k := by
  constructor
  · intro bound
    have := bound 1 0 (by grind) (by grind) (by grind)
    have := bound 0 1 (by grind) (by grind) (by grind)
    apply Std.max_le_iff.mpr
    grind
  · intro bound r h hr hh ball
    have m : 0 ≤ max a b := Std.le_trans ha Std.left_le_max
    have ar := OrderedRing.mul_le_mul_of_nonneg_right (Std.left_le_max (a := a) (b := b)) hr
    have bh := OrderedRing.mul_le_mul_of_nonneg_right (Std.right_le_max (a := a) (b := b)) hh
    have last := OrderedRing.mul_le_mul_of_nonneg_left ball m
    grind

/-- Conversely the product ball attains a+b by taking both aligned components. -/
theorem max_ball_support (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : α) :
    (∀ r h : α, 0 ≤ r → 0 ≤ h → max r h ≤ 1 → a*r+b*h ≤ k) ↔ a+b ≤ k := by
  constructor
  · intro bound
    have := bound 1 1 (by grind) (by grind) (by grind)
    grind
  · intro bound r h _ _ ball
    have ar := OrderedRing.mul_le_mul_of_nonneg_left (Std.max_le_iff.mp ball).1 ha
    have bh := OrderedRing.mul_le_mul_of_nonneg_left (Std.max_le_iff.mp ball).2 hb
    grind

end Magnitudes

section Spatial
open Lean.Grind
variable {α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [OrderedRing α]

/-- Full Euclidean pairing in cylindrical coordinates. The horizontal unit
directions are (u,v) and (x,y); e and s are vertical signs. -/
def spatialPair (a b u v e r h x y s : α) : α :=
  a*r*(u*x+v*y) + b*h*(e*s)

/-- Aligning both directions attains the upper bound in every meridian. -/
theorem spatial_pair_bound (a b u v e r h x y s : α)
    (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) (hh : 0≤h)
    (cov : u^2+v^2=1) (point : x^2+y^2=1) (es : e^2=1) (ss : s^2=1) :
    spatialPair a b u v e r h x y s ≤ a*r+b*h := by
  have dx := OrderedRing.sq_nonneg (a := u-x)
  have dy := OrderedRing.sq_nonneg (a := v-y)
  have dz := OrderedRing.sq_nonneg (a := e-s)
  have hd : u*x+v*y ≤ 1 := by
    have identity : (u-x)^2+(v-y)^2 = 2*(1-(u*x+v*y)) := by grind
    grind
  have vd : e*s ≤ 1 := by
    have identity : (e-s)^2 = 2*(1-e*s) := by grind
    grind
  have ar := OrderedRing.mul_le_mul_of_nonneg_left hd (OrderedRing.mul_nonneg ha hr)
  have bh := OrderedRing.mul_le_mul_of_nonneg_left vd (OrderedRing.mul_nonneg hb hh)
  unfold spatialPair; grind

/-- Reduction of the full signed three-dimensional polar inequality to the
two magnitudes. The reverse test uses the actual aligned direction, even at
zero radius or height where the corresponding direction label is immaterial. -/
theorem spatial_support_iff (a b u v e k : α) (body : α → α → Prop)
    (ha : 0≤a) (hb : 0≤b) (cov : u^2+v^2=1) (es : e^2=1) :
    (∀ r h x y s, 0≤r → 0≤h → body r h → x^2+y^2=1 → s^2=1 →
      spatialPair a b u v e r h x y s ≤ k) ↔
    (∀ r h, 0≤r → 0≤h → body r h → a*r+b*h ≤ k) := by
  constructor
  · intro support r h hr hh inside
    have aligned := support r h u v e hr hh inside cov es
    have eq : spatialPair a b u v e r h u v e = a*r+b*h := by
      unfold spatialPair; grind
    rwa [eq] at aligned
  · intro support r h x y s hr hh inside point ss
    exact Std.le_trans (spatial_pair_bound _ _ _ _ _ _ _ _ _ _ ha hb hr hh cov point es ss)
      (support r h hr hh inside)

/-- Sharp polar bounds of the signed three-dimensional sum and maximum balls.
The covector has radius a, vertical magnitude b, azimuth (u,v), vertical sign e. -/
theorem spatial_dual_norms [Max α] [Std.LawfulOrderMax α]
    (a b u v e k : α) (ha : 0≤a) (hb : 0≤b) (cov : u^2+v^2=1) (es : e^2=1) :
    ((∀ r h x y s, 0≤r → 0≤h → r+h≤1 → x^2+y^2=1 → s^2=1 →
      spatialPair a b u v e r h x y s ≤ k) ↔ max a b ≤ k) ∧
    ((∀ r h x y s, 0≤r → 0≤h → max r h≤1 → x^2+y^2=1 → s^2=1 →
      spatialPair a b u v e r h x y s ≤ k) ↔ a+b ≤ k) := by
  exact ⟨(spatial_support_iff _ _ _ _ _ _ _ ha hb cov es).trans (sum_ball_support a b ha hb k),
         (spatial_support_iff _ _ _ _ _ _ _ ha hb cov es).trans (max_ball_support a b ha hb k)⟩

end Spatial
/-- Below the top face, the closed region `C` and all two-setpoint cells fill the cylinder. -/
theorem cylinder_below_top {Θ : Type} (p : Pt Rat Θ) (below : p.h < 1) :
    InClosedCylinder p ↔ InCone p ∨ IsCell p := by
  rw [isCell_iff_inCellDomain]
  unfold InClosedCylinder InCone InCellDomain
  grind

/-- The top disk is the only face to add to the closed region `C` and the cells. -/
theorem cylinder_from_cells {Θ : Type} (p : Pt Rat Θ) :
    InClosedCylinder p ↔
      InCone p ∨ IsCell p ∨ (p.h = 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1) := by
  rw [isCell_iff_inCellDomain]
  unfold InClosedCylinder InCone InCellDomain
  grind

/-- Every point of the top disk is approached at fixed radius and azimuth.
The vertical distance equals the Euclidean distance on this line. -/
theorem top_disk_approached {Θ : Type} (r : Rat) (θ : Θ) (hr : 0≤r) (hr1 : r≤1)
    (ε : Rat) (hε : 0<ε) :
    ∃ q : Pt Rat Θ, q.r=r ∧ q.θ=θ ∧ (InCone q ∨ IsCell q) ∧
      0 < 1-q.h ∧ 1-q.h < ε := by
  let t := min (ε/2) (1/2 : Rat)
  have hp : 0<ε/2 := (Rat.lt_div_iff (by decide +kernel)).2 (by grind)
  have halfPos : (0 : Rat)<1/2 := by decide +kernel
  have ht : 0<t := by unfold t; grind
  have hhalf : t≤1/2 := Std.min_le_right
  have htε : t≤ε/2 := Std.min_le_left
  have eq := Rat.div_mul_cancel (a := ε) (b := 2) (by decide +kernel)
  let q : Pt Rat Θ := ⟨r, θ, 1-t⟩
  have below : q.h < 1 := by dsimp [q]; grind
  have inside : InClosedCylinder q := by simp only [InClosedCylinder,q]; grind
  exact ⟨q, rfl, rfl, (cylinder_below_top q below).1 inside, by dsimp [q]; grind⟩

end Obelisk
