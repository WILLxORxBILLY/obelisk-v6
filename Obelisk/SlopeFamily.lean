import Obelisk.Geometry

/-!
# The cone at every slope

Lean core only. Uses plus, minus, times and order; no distance or angle.

`m` is radius per unit depth and `k` its reciprocal (`m * k = 1`), so no division is needed.
`m = 1` is the cone of `Obelisk/Primitives.lean`.

* `cell_depths`: at every slope the cells are `0 < x ≤ y ≤ 1` in the two setpoint depths.
* `slopeSwap_involution`, `slopeSwap_exchanges`: at every slope the swap of the two depths is an
  involution exchanging the strict exterior and the strict interior.
* `equal_arms_iff`: the two arms of every cell are equal exactly when `m = 1`.
* `canonical_cells_iff`: the slope-`m` cells are the locked file's cells exactly when `m = 1`.

Source: obelisk-v5 `Obelisk/SlopeFamily.lean` (main, cfbdb4f): lines up to `canonical_cells_iff`
and `partner_depths` to `partner_exchanges`, with `partner` renamed `slopeSwap`. Proofs unchanged.
The squared-distance, reflection and slice-duality theorems of that file are not in v6.
-/
namespace Obelisk.Slope
open Lean.Grind
variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

def radial (m : α) (p : Pt α Θ) : Pt α Θ := ⟨m*(1-p.h),p.θ,p.h⟩
def vertical (k : α) (p : Pt α Θ) : Pt α Θ := ⟨p.r,p.θ,1-k*p.r⟩
def cone (m : α) (p : Pt α Θ) := 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m*(1-p.h)
def cell (m k : α) (p : Pt α Θ) := 0 ≤ p.h ∧ p.h < 1 ∧ m*(1-p.h) ≤ p.r ∧
  cone m (radial m p) ∧ cone m (vertical k p)
def slopeSwap (m k : α) (p : Pt α Θ) : Pt α Θ := ⟨m*(1-p.h), p.θ, 1-k*p.r⟩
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
theorem slopeSwap_involution (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    slopeSwap m k (slopeSwap m k p) = p := by
  cases p; simp only [slopeSwap, Pt.mk.injEq]; grind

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

theorem slopeSwap_depths (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    1-(slopeSwap m k p).h = k*p.r ∧ k*(slopeSwap m k p).r = 1-p.h := by
  simp only [slopeSwap]; grind

theorem equal_arms_rational (m : Rat) (hm : 0<m) (θ : Θ) :
    (∀ p : Pt Rat Θ, cell m m⁻¹ p → p.r-(radial m p).r = p.h-(vertical m⁻¹ p).h) ↔ m=1 := by
  exact equal_arms_iff m m⁻¹ hm (Rat.inv_pos.mpr hm)
    (Rat.mul_inv_cancel m (by grind)) θ

/-- The strict exterior consists of admissible points off the surface. -/
def strictOuter (m k : α) (p : Pt α Θ) := cell m k p ∧ m*(1-p.h) < p.r

/-- The strict interior excludes the axis and the surface. -/
def strictInner (m : α) (p : Pt α Θ) :=
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m*(1-p.h)

theorem slopeSwap_exchanges (m k : α) (hm : 0<m) (hk : 0<k) (inv : m*k=1) (p : Pt α Θ) :
    (strictOuter m k p ↔ strictInner m (slopeSwap m k p)) ∧
    (strictInner m p ↔ strictOuter m k (slopeSwap m k p)) := by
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
  have convert (q : Pt α Θ) : strictOuter m k q ↔ strictInner m (slopeSwap m k q) := by
    simp only [strictOuter, cell_depths m k hm hk inv, strictInner, slopeSwap]
    have reverse : m*(1-(1-k*q.r))=q.r := by grind
    rw [reverse, zeroScale]
    have S := ltScale (1-q.h) q.r
    grind
  have back := convert (slopeSwap m k p)
  rw [slopeSwap_involution m k inv p] at back
  exact ⟨convert p, back.symm⟩

end Obelisk.Slope
