import Obelisk.Geometry

/-! m is radial length per unit depth and k its reciprocal. Writing m*k=1
allows ordered-ring proofs with no division, including over any ordered field.
All points are expressed in physical radius and height. -/
namespace Obelisk.Slope
open Lean.Grind
variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

def radial (m : α) (p : Pt α Θ) : Pt α Θ := ⟨m*(1-p.h),p.θ,p.h⟩
def vertical (k : α) (p : Pt α Θ) : Pt α Θ := ⟨p.r,p.θ,1-k*p.r⟩
def cone (m : α) (p : Pt α Θ) := 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m*(1-p.h)
def cell (m k : α) (p : Pt α Θ) := 0 ≤ p.h ∧ p.h < 1 ∧ m*(1-p.h) ≤ p.r ∧
  cone m (radial m p) ∧ cone m (vertical k p)
def partner (m k : α) (p : Pt α Θ) : Pt α Θ := ⟨m*(1-p.h), p.θ, 1-k*p.r⟩
def fromDepths (m x y : α) (θ : Θ) : Pt α Θ := ⟨m*y,θ,1-x⟩

theorem cell_depths (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m*k=1) (p : Pt α Θ) :
    cell m k p ↔ 0 < 1-p.h ∧ 1-p.h ≤ k*p.r ∧ k*p.r ≤ 1 := by
  have km (a : α) : k*(m*a) = a := by grind
  have mk (a : α) : m*(k*a) = a := by grind
  have cancel (a : α) : m*(1-(1-k*a)) = a := by grind
  have scale (a b : α) : m*a ≤ b ↔ a ≤ k*b := by
    constructor
    · intro h; have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hk); rwa [km] at this
    · intro h; have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hm); rwa [mk] at this
  have rz (a : α) (h : 0 ≤ a) := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hm)
  have kz (a : α) (h : 0 ≤ a) := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hk)
  simp only [cell, cone, radial, vertical]
  rw [cancel, scale]
  have hzero : m*0 = 0 := by grind
  have kzero : k*0 = 0 := by grind
  grind [rz (1-p.h), kz p.r, scale 0 p.r]

theorem pair_bijection (m k : α) (inv : m*k=1) (p : Pt α Θ) (x y : α) (θ : Θ) :
    fromDepths m (1-p.h) (k*p.r) p.θ = p ∧
    (1-(fromDepths m x y θ).h, k*(fromDepths m x y θ).r, (fromDepths m x y θ).θ) = (x,y,θ) := by
  cases p; simp only [fromDepths, Pt.mk.injEq, Prod.mk.injEq]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem partner_involution (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    partner m k (partner m k p) = p := by
  cases p; simp only [partner, Pt.mk.injEq]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- The ratio x/y of the setpoint depths is the ratio of their apex
distances: each squared distance is (1+m²) times the squared depth. -/
theorem setpoint_ratio (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    sqDistApex (radial m p) = (1+m^2)*(1-p.h)^2 ∧
    sqDistApex (vertical k p) = (1+m^2)*(k*p.r)^2 := by
  simp only [sqDistApex, radial, vertical]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem arm_ratio (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    p.r-(radial m p).r = m*(p.h-(vertical k p).h) := by
  simp only [radial,vertical]; grind

theorem cancel_positive (a b : α) (hb : 0<b) (zero : a*b=0) : a=0 := by
  by_cases neg : a<0
  · have := OrderedRing.mul_neg_of_neg_of_pos neg hb; grind
  · by_cases pos : 0<a
    · have := OrderedRing.mul_pos pos hb; grind
    · grind

/-- At a nonunit positive slope, either the slope or its reciprocal supplies
a strictly intermediate depth for the off-interface witness. -/
theorem equal_arms_iff (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m*k=1)
    (θ : Θ) :
    (∀ p : Pt α Θ, cell m k p → p.r-(radial m p).r = p.h-(vertical k p).h) ↔ m=1 := by
  constructor
  · intro all
    by_cases unit : m=1
    · exact unit
    have small : ∃ t : α, 0<t ∧ t<1 := by
      by_cases less : m<1
      · exact ⟨m,hm,less⟩
      · refine ⟨k,hk,?_⟩
        apply Classical.byContradiction
        intro bad
        have scaled := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤k by grind) (Std.le_of_lt hm)
        grind
    obtain ⟨t,ht,ht1⟩ := small
    let p := fromDepths m t 1 θ
    have hp : cell m k p := (cell_depths m k hm hk inv p).2 (by simp [p,fromDepths]; grind)
    have eq := all p hp
    simp only [p, fromDepths, radial, vertical] at eq
    have prod : (m-1)*(1-t)=0 := by grind
    have := cancel_positive (m-1) (1-t) (by grind) prod
    grind
  · intro h p _; have := arm_ratio m k inv p; grind

theorem canonical_cells_iff (m k : α) (hm : 0<m) (hk : 0<k) (inv : m*k=1) (θ : Θ) :
    (∀ p : Pt α Θ, cell m k p ↔ IsCell p) ↔ m=1 := by
  constructor
  · intro same
    let p : Pt α Θ := ⟨m,θ,0⟩
    have hp : cell m k p := (cell_depths m k hm hk inv p).2 (by simp only [p]; grind)
    have bounds := (isCell_iff_inCellDomain p).1 ((same p).1 hp)
    simp only [InCellDomain,p] at bounds; grind
  · intro h p
    have k1 : k = 1 := by grind
    rw [cell_depths m k hm hk inv, isCell_iff_inCellDomain]
    unfold InCellDomain; rw [k1]; grind

def distanceSq (p q : Pt α Θ) := (p.r-q.r)^2 + (p.h-q.h)^2

theorem isometry_iff (m k : α) (hm : 0<m) (inv : m*k=1) (θ : Θ) :
    (∀ p q : Pt α Θ, distanceSq (partner m k p) (partner m k q) = distanceSq p q) ↔ m=1 := by
  constructor
  · intro all
    have eq := all ⟨0,θ,0⟩ ⟨0,θ,1⟩
    simp only [distanceSq,partner] at eq
    have : (m-1)*(m+1)=0 := by grind
    have := cancel_positive (m-1) (m+1) (by grind) this
    grind
  · intro h p q
    simp only [partner, distanceSq]; grind

/-- The midpoint lies on the surface and the joining segment is perpendicular
to the tangent (-m,1). These equations characterize Euclidean reflection. -/
def reflected (m : α) (p q : Pt α Θ) := q.θ = p.θ ∧
  p.r+q.r = m*(2-p.h-q.h) ∧ -m*(p.r-q.r)+(p.h-q.h)=0

theorem reflection_iff (m k : α) (hm : 0<m) (inv : m*k=1) (θ : Θ) :
    (∀ p : Pt α Θ, reflected m p (partner m k p)) ↔ m=1 := by
  constructor
  · intro all
    have eq := (all ⟨0,θ,0⟩).2.2
    simp only [partner] at eq
    have : (m-1)*(m+1)=0 := by grind
    have := cancel_positive (m-1) (m+1) (by grind) this
    grind
  · intro h p; simp only [reflected,partner]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- At a fixed slope the swap exchanges normalized endpoint depths, so sorting
them keeps the smaller-to-larger ratio on the two branches. -/
theorem partner_depths (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    1-(partner m k p).h = k*p.r ∧ k*(partner m k p).r = 1-p.h := by
  simp only [partner]; grind

theorem equal_arms_rational (m : Rat) (hm : 0<m) (θ : Θ) :
    (∀ p : Pt Rat Θ, cell m m⁻¹ p → p.r-(radial m p).r = p.h-(vertical m⁻¹ p).h) ↔ m=1 := by
  exact equal_arms_iff m m⁻¹ hm (Rat.inv_pos.mpr hm)
    (Rat.mul_inv_cancel m (by grind)) θ

/-- The strict exterior consists of admissible points off the surface. -/
def strictOuter (m k : α) (p : Pt α Θ) := cell m k p ∧ m*(1-p.h) < p.r

/-- The strict interior excludes the axis and the surface. -/
def strictInner (m : α) (p : Pt α Θ) :=
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m*(1-p.h)

theorem partner_exchanges (m k : α) (hm : 0<m) (hk : 0<k) (inv : m*k=1) (p : Pt α Θ) :
    (strictOuter m k p ↔ strictInner m (partner m k p)) ∧
    (strictInner m p ↔ strictOuter m k (partner m k p)) := by
  have km (a : α) : k*(m*a)=a := by grind
  have mk (a : α) : m*(k*a)=a := by grind
  have ltScale (a b : α) : m*a < b ↔ a < k*b := by
    constructor
    · intro h
      have H := OrderedRing.mul_lt_mul_of_pos_left h hk
      rw [km] at H
      exact H
    · intro h
      have H := OrderedRing.mul_lt_mul_of_pos_left h hm
      rw [mk] at H
      exact H
  have zeroScale (a : α) : 0<m*a ↔ 0<a := by
    constructor
    · intro h
      have H := OrderedRing.mul_lt_mul_of_pos_left h hk
      rw [km] at H
      grind
    · exact OrderedRing.mul_pos hm
  have convert (q : Pt α Θ) : strictOuter m k q ↔ strictInner m (partner m k q) := by
    simp only [strictOuter, cell_depths m k hm hk inv, strictInner, partner]
    have reverse : m*(1-(1-k*q.r))=q.r := by grind
    rw [reverse, zeroScale]
    have S := ltScale (1-q.h) q.r
    grind
  have back := convert (partner m k p)
  rw [partner_involution m k inv p] at back
  exact ⟨convert p, back.symm⟩

/-- The two depths are in the same physical units. -/
def foldedRatio {Θ : Type} (k : Rat) (p : Pt Rat Θ) : Rat :=
  min (1-p.h) (k*p.r) / max (1-p.h) (k*p.r)

theorem partner_preserves_ratio {Θ : Type} (m k : Rat) (inv : m*k=1) (p : Pt Rat Θ) :
    foldedRatio k (partner m k p) = foldedRatio k p := by
  obtain ⟨h₁,h₂⟩ := partner_depths m k inv p
  unfold foldedRatio
  rw [h₁,h₂]
  congr 1 <;> grind

/-- Euclidean reflection in the line r+m*h=m, in the same meridian. -/
def reflectLine {Θ : Type} (m : Rat) (p : Pt Rat Θ) : Pt Rat Θ :=
  let δ := (p.r - m*(1-p.h)) / (1+m^2)
  ⟨p.r - 2*δ, p.θ, p.h - 2*m*δ⟩

theorem reflected_iff_eq_reflectLine {Θ : Type} (m : Rat) (p q : Pt Rat Θ) :
    reflected m p q ↔ q=reflectLine m p := by
  have hs := Lean.Grind.OrderedRing.sq_nonneg (a := m)
  have nz : 1+m^2≠0 := by grind
  have mul := Rat.div_mul_cancel (a := p.r-m*(1-p.h)) (b := 1+m^2) nz
  cases p with | mk r θ h =>
    cases q with | mk s φ j =>
      simp only [reflected, reflectLine, Pt.mk.injEq] at *
      constructor
      · rintro ⟨hθ,mid,perp⟩
        have eq₁ : (s-(r-2*((r-m*(1-h))/(1+m^2))))*(1+m^2)=0 := by grind
        have eq₂ : (j-(h-2*m*((r-m*(1-h))/(1+m^2))))*(1+m^2)=0 := by grind
        rcases Rat.mul_eq_zero.mp eq₁ with H|H <;> try contradiction
        rcases Rat.mul_eq_zero.mp eq₂ with P|P <;> try contradiction
        grind
      · rintro ⟨rfl,rfl,rfl⟩
        grind

theorem partner_eq_reflectLine_iff {Θ : Type} (m k : Rat) (hm : 0<m)
    (inv : m*k=1) (θ : Θ) :
    (∀ p : Pt Rat Θ, partner m k p = reflectLine m p) ↔ m=1 := by
  simp only [← reflected_iff_eq_reflectLine]
  exact reflection_iff m k hm inv θ

/-- The full signed meridional cone with origin at the apex; D is depth. -/
def signedSlice (m r D : Rat) : Prop := 0≤D ∧ -(m*D)≤r ∧ r≤m*D

/-- Positive dual under the pairing r*s+c*D*E. -/
def dualSlice (c m s E : Rat) : Prop :=
  ∀ r D, signedSlice m r D → 0 ≤ r*s+c*D*E

theorem cone_iff_signedSlice {Θ : Type} (m : Rat) (hm : 0<m)
    (p : Pt Rat Θ) (hr : 0≤p.r) :
    cone m p ↔ 0≤p.h ∧ signedSlice m p.r (1-p.h) := by
  unfold cone signedSlice
  have pos (D : Rat) (h : 0≤D) := Rat.mul_nonneg (Rat.le_of_lt hm) h
  grind [pos (1-p.h)]

/-- Both signed extreme rays of the slice determine its positive dual. -/
theorem dual_signed_slice (c m : Rat) (hc : 0<c) (hm : 0<m) (s E : Rat) :
    dualSlice c m s E ↔ signedSlice (c/m) s E := by
  have cancel : (c/m)*m=c := Rat.div_mul_cancel (a := c) (b := m) (by grind)
  have scaled : m*((c/m)*E) = c*E := by grind
  have scaledNeg : m*(-((c/m)*E)) = -(c*E) := by grind
  constructor
  · intro all
    have axis := all 0 1 (by unfold signedSlice; grind)
    have left := all (-m) 1 (by unfold signedSlice; grind)
    have right := all m 1 (by unfold signedSlice; grind)
    refine ⟨Rat.le_of_mul_le_mul_left (c := c) ?_ hc,
      Rat.le_of_mul_le_mul_left (c := m) ?_ hm, Rat.le_of_mul_le_mul_left (c := m) ?_ hm⟩ <;> grind
  · rintro ⟨_,ls,rs⟩ r D ⟨_,lr,rr⟩
    have left := Rat.mul_le_mul_of_nonneg_left ls (Rat.le_of_lt hm)
    have right := Rat.mul_le_mul_of_nonneg_left rs (Rat.le_of_lt hm)
    have a : 0≤(m*D-r)*(c*E-m*s) := Rat.mul_nonneg (by grind) (by grind)
    have b : 0≤(m*D+r)*(c*E+m*s) := Rat.mul_nonneg (by grind) (by grind)
    have expand : (m*D-r)*(c*E-m*s) + (m*D+r)*(c*E+m*s) =
        (2*m)*(r*s+c*D*E) := by grind
    apply Rat.le_of_mul_le_mul_left (c := 2*m) (hc := by grind)
    grind

/-- The same signed cone is its positive dual precisely when m²=c. -/
theorem signed_slice_self_dual_iff (c m : Rat) (hc : 0<c) (hm : 0<m) :
    (∀ r D, dualSlice c m r D ↔ signedSlice m r D) ↔ m^2=c := by
  have cancel := Rat.div_mul_cancel (a := c) (b := m) (by grind)
  have pos : 0<c/m := (Rat.lt_div_iff hm).2 (by grind)
  simp only [dual_signed_slice c m hc hm]
  constructor
  · intro same
    have a := (same m 1).2 (by unfold signedSlice; grind)
    have b := (same (c/m) 1).1 (by unfold signedSlice; grind)
    unfold signedSlice at a b
    have eq : c/m=m := by grind
    rw [eq] at cancel
    grind
  · intro sq
    have eq : (c/m-m)*m=0 := by grind
    rcases Rat.mul_eq_zero.mp eq with h|h
    · have slope : c/m=m := by grind
      simp [slope]
    · grind

theorem euclidean_slice_self_dual_iff (m : Rat) (hm : 0<m) :
    (∀ r D, dualSlice 1 m r D ↔ signedSlice m r D) ↔ m=1 := by
  rw [signed_slice_self_dual_iff 1 m (by decide +kernel) hm]
  constructor
  · intro h
    have eq : (m-1)*(m+1)=0 := by grind
    rcases Rat.mul_eq_zero.mp eq with h|h <;> grind
  · intro h; grind

end Obelisk.Slope
