import Obelisk.SlopeFamily

/-!
# Reading: the slope family with a Euclidean metric — isometry, reflection, slice duality

Lean core only. Carried from obelisk-v5, branch `claude/combine-65-68` (PR #69),
`Obelisk/SlopeFamily.lean`: the declarations that v6's `Obelisk/SlopeFamily.lean` does not keep,
because they use a squared Euclidean distance, a Euclidean reflection or a Euclidean pairing.
Proofs unchanged; `slopeSwap` is renamed `slopeSwap` as in v6.

This is a reading: the invariants give no metric. Under the Euclidean metric:
* `isometry_iff`, `reflection_iff`: the swap at slope `m` is an isometry of the meridian, and a
  reflection across the boundary, exactly when `m = 1`.
* `slopeSwap_eq_reflectLine_iff`, `euclidean_slice_self_dual_iff`: over ℚ, the swap is the
  reflection in the line `r + m h = m`, and the signed slice is its own dual, exactly when
  `m = 1`; `signed_slice_self_dual_iff`: under the pairing `r s + c D E`, exactly when `m² = c`.
* `one_fortyfive_rule`, `one_fortyfive_rule_rat`: equal arms, the locked cell domain, isometry
  and reflection are one condition on the slope.
* `arms_orthogonal_any_slope`, `projections_on_one_line`, `projections_at_unit_slope`: hold at
  every slope.

Without a metric the same slope is a choice of unit (`Obelisk.ScaleGauge`); these theorems say
which unit a Euclidean metric picks, not that the invariants pick one. The name
`one_fortyfive_rule` is v5's.
-/

namespace Obelisk.Slope
open Lean.Grind
variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

def distanceSq (p q : Pt α Θ) := (p.r-q.r)^2 + (p.h-q.h)^2

theorem isometry_iff (m k : α) (hm : 0<m) (inv : m*k=1) (θ : Θ) :
    (∀ p q : Pt α Θ, distanceSq (slopeSwap m k p) (slopeSwap m k q) = distanceSq p q) ↔ m=1 := by
  constructor
  · intro all
    have eq := all ⟨0,θ,0⟩ ⟨0,θ,1⟩
    simp only [distanceSq,slopeSwap] at eq
    have : (m-1)*(m+1)=0 := by grind
    have := cancel_positive (m-1) (m+1) (by grind) this
    grind
  · intro h p q
    simp only [slopeSwap, distanceSq]; grind

/-- The midpoint lies on the boundary and the joining segment is perpendicular
to the tangent (-m,1). These equations characterize Euclidean reflection. -/
def reflected (m : α) (p q : Pt α Θ) := q.θ = p.θ ∧
  p.r+q.r = m*(2-p.h-q.h) ∧ -m*(p.r-q.r)+(p.h-q.h)=0

theorem reflection_iff (m k : α) (hm : 0<m) (inv : m*k=1) (θ : Θ) :
    (∀ p : Pt α Θ, reflected m p (slopeSwap m k p)) ↔ m=1 := by
  constructor
  · intro all
    have eq := (all ⟨0,θ,0⟩).2.2
    simp only [slopeSwap] at eq
    have : (m-1)*(m+1)=0 := by grind
    have := cancel_positive (m-1) (m+1) (by grind) this
    grind
  · intro h p; simp only [reflected,slopeSwap]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Both projections land on the one line `k*r + h = 1`. -/
theorem projections_on_one_line (m k : α) (inv : m * k = 1) (p : Pt α Θ) :
    k * (radial m p).r + (radial m p).h = 1 ∧
      k * (vertical k p).r + (vertical k p).h = 1 := by
  simp only [radial, vertical]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- The arms are the coordinate directions, so they meet at a right angle at every slope. -/
theorem arms_orthogonal_any_slope (m k : α) (p : Pt α Θ) :
    (p.r - (radial m p).r) * (p.r - (vertical k p).r) +
      (p.h - (radial m p).h) * (p.h - (vertical k p).h) = 0 := by
  simp only [radial, vertical]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- At unit slope the projections are the setpoints of the locked file. -/
theorem projections_at_unit_slope (p : Pt α Θ) :
    radial (1 : α) p = radialSetpoint p ∧ vertical (1 : α) p = verticalSetpoint p := by
  cases p
  simp only [radial, vertical, radialSetpoint, verticalSetpoint, Pt.mk.injEq]
  grind

/-- Equal arms, the canonical cell domain, meridional isometry, and Euclidean reflection
are one condition on the slope. This bundles `equal_arms_iff`, `canonical_cells_iff`,
`isometry_iff` and `reflection_iff`. Lengths and reflection are Euclidean, so the statement
holds under primitive 2's Euclidean metric, which is provisional pending decision 19. The four
conditions in one metric were first signed in v1 (W-103, `FoldCondition.four_conditions`, for
every depth weight) and checked again in v3's `FortyFive.lean`. -/
theorem one_fortyfive_rule (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
    ((∀ p : Pt α Θ, cell m k p → p.r - (radial m p).r = p.h - (vertical k p).h) ↔ m = 1) ∧
    ((∀ p : Pt α Θ, cell m k p ↔ IsCell p) ↔ m = 1) ∧
    ((∀ p q : Pt α Θ, distanceSq (slopeSwap m k p) (slopeSwap m k q) = distanceSq p q) ↔ m = 1) ∧
    ((∀ p : Pt α Θ, reflected m p (slopeSwap m k p)) ↔ m = 1) := by
  exact ⟨equal_arms_iff m k hm hk inv θ, canonical_cells_iff m k hm hk inv θ,
    isometry_iff m k hm inv θ, reflection_iff m k hm inv θ⟩
/-- The two depths are in the same physical units. -/
def foldedRatio {Θ : Type} (k : Rat) (p : Pt Rat Θ) : Rat :=
  min (1-p.h) (k*p.r) / max (1-p.h) (k*p.r)

theorem slopeSwap_preserves_ratio {Θ : Type} (m k : Rat) (inv : m*k=1) (p : Pt Rat Θ) :
    foldedRatio k (slopeSwap m k p) = foldedRatio k p := by
  obtain ⟨h₁,h₂⟩ := slopeSwap_depths m k inv p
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

theorem slopeSwap_eq_reflectLine_iff {Θ : Type} (m k : Rat) (hm : 0<m)
    (inv : m*k=1) (θ : Θ) :
    (∀ p : Pt Rat Θ, slopeSwap m k p = reflectLine m p) ↔ m=1 := by
  simp only [← reflected_iff_eq_reflectLine]
  exact reflection_iff m k hm inv θ

/-- The full signed meridional cone with origin at `A`; D is depth. -/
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

/-- Over the rationals the same condition is equal arms, Euclidean reflection in coordinates,
and self-duality of the signed slice under the Euclidean pairing. -/
theorem one_fortyfive_rule_rat (m : Rat) (hm : 0 < m) (θ : Θ) :
    ((∀ p : Pt Rat Θ, cell m m⁻¹ p →
        p.r - (radial m p).r = p.h - (vertical m⁻¹ p).h) ↔ m = 1) ∧
    ((∀ p : Pt Rat Θ, slopeSwap m m⁻¹ p = reflectLine m p) ↔ m = 1) ∧
    ((∀ r D : Rat, dualSlice 1 m r D ↔ signedSlice m r D) ↔ m = 1) := by
  have hk : 0 < m⁻¹ := Rat.inv_pos.mpr hm
  have inv : m * m⁻¹ = 1 := Rat.mul_inv_cancel m (by grind)
  exact ⟨equal_arms_iff m m⁻¹ hm hk inv θ,
    slopeSwap_eq_reflectLine_iff m m⁻¹ hm inv θ,
    euclidean_slice_self_dual_iff m hm⟩

end Obelisk.Slope
