import Obelisk.Contraction
import Obelisk.SlopeFamily
import Obelisk.ThreeOrders

/-!
# `A` as the centre of a scale gauge: the conical boundary, its slope and the cylinder

Lean core only. Uses plus, minus, times and order; no distance, angle or measure.

*Reading (not proved):* a gauge is a choice with no physical meaning. Here the choice is the unit
of length, measured from `A`. Rescaling about `A` is `contract c` (`Obelisk/Contraction.lean`):
depth and radius both multiplied by `c`. What follows is proved.

**1. A single-meridian boundary invariant under common dilation about `A` is a straight ray.**
A boundary in one meridian is given as a single-valued radius `φ d` at depth `d` below a
distinguished point `A`.
* `contraction_invariant_is_cone`: if `contract c` (common scalar dilation of radius and depth
  about `A`) maps the meridian into itself for every `0 < c ≤ 1`, then `φ d = φ 1 · d` for every
  depth `0 < d ≤ 1`: a straight ray from `A` in that meridian.
* `contraction_invariant_at_A`: at `d = 0` (the point `A` itself) the rescalings fix nothing
  unless some `0 < c < 1` exists; when one does, `φ 0 = 0`.
* `cone_is_contraction_invariant`: conversely, every ray `φ d = m · d` is invariant.

*Scope note:* this theorem establishes a homogeneous meridional profile (`φ_θ(d) = m(θ) · d`)
under four explicit inputs (a single-valued radial graph, a distinguished point `A`, a common
scalar dilation of radius and depth, and exact invariance under it). It does **not** force `m(θ)`
to be constant across meridians `θ`, nor does it derive a circular 3D cone from the bare existence
of two fields and a boundary alone (`Primitives.lean` already fixes `r = 1 − h`).

**2. The slope is a choice of unit.** Change the unit of radius by `k` (`m · k = 1`):
* `unitChange_cell`: the cells of the slope-`m` boundary are exactly the cells of the locked file
  in the new unit.
* `unitChange_slopeSwap`: the swap of setpoint depths at slope `m` becomes the swap `Φ` of
  `Obelisk/Geometry.lean`.
So no slope and no angle is a property of the geometry: every such boundary is the locked file's boundary in its own
unit, and in its own norm its arms are equal at every slope (`Obelisk/BaseNorm.lean`). The locked
file's `r = 1 − h` is the boundary written in its own unit.

**3. The cylinder is where the unit is fixed.** For `0 < c ≤ 1` with `c · c' = 1`:
* `contract_cell_iff`: a point is the image of a cell under `contract c` exactly when it is a
  cell with vertical setpoint depth `y ≤ c`. The whole system, with its cylinder at `1`, is one
  copy of itself inside the cells with `y ≤ c`, whose implied cylinder is at `c`.
* `swap_contract` (`Obelisk/Contraction.lean`): the copy is taken together with the swap.
* `contract_fixed_iff_apex` (`Obelisk/Contraction.lean`): `A` is the only point every proper
  rescaling fixes.
-/
namespace Obelisk.ScaleGauge

open Obelisk Obelisk.ThreeOrders Lean.Grind

variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The boundary point at depth `d`: radius `φ d`, height `1 - d`. -/
def bdryPt (φ : α → α) (θ : Θ) (d : α) : Pt α Θ := ⟨φ d, θ, 1 - d⟩

/-- `contract c` maps the boundary `r = φ (1 - h)` into itself, for depths in `[0, 1]`. -/
def ContractionInvariant (φ : α → α) : Prop :=
  ∀ c d : α, 0 < c → c ≤ 1 → 0 ≤ d → d ≤ 1 → φ (c * d) = c * φ d

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem contractionInvariant_iff_points (φ : α → α) (θ : Θ) :
    ContractionInvariant φ ↔
      ∀ c d : α, 0 < c → c ≤ 1 → 0 ≤ d → d ≤ 1 →
        contract c (bdryPt φ θ d) = bdryPt φ θ (c * d) := by
  simp only [ContractionInvariant, contract, bdryPt, Pt.mk.injEq]
  constructor
  · intro h c d c0 c1 d0 d1
    refine ⟨(h c d c0 c1 d0 d1).symm, trivial, by grind⟩
  · intro h c d c0 c1 d0 d1
    exact (h c d c0 c1 d0 d1).1.symm

/-- **A rescaling-invariant boundary is a ray from `A`.** -/
theorem contraction_invariant_is_cone (φ : α → α) (h : ContractionInvariant φ) :
    ∀ d : α, 0 < d → d ≤ 1 → φ d = φ 1 * d := by
  intro d d0 d1
  have := h d 1 d0 d1 (by grind) (by grind)
  rw [show d * 1 = d by grind] at this
  rw [this]; grind

/-- At `A` itself (`d = 0`): if some `0 < c < 1` exists, `φ 0 = 0`. -/
theorem contraction_invariant_at_A (φ : α → α) (h : ContractionInvariant φ)
    (c : α) (c0 : 0 < c) (c1 : c < 1) : φ 0 = 0 := by
  have e := h c 0 c0 (Std.le_of_lt c1) (by grind) (by grind)
  rw [show c * 0 = 0 by grind] at e
  have pos : 0 < 1 - c := by grind
  rcases Std.lt_trichotomy (φ 0) 0 with hn | hz | hp
  · have := OrderedRing.mul_lt_mul_of_pos_left hn pos
    grind
  · exact hz
  · have := OrderedRing.mul_lt_mul_of_pos_left hp pos
    grind

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Every ray from `A` is rescaling-invariant. -/
theorem cone_is_contraction_invariant (m : α) : ContractionInvariant (fun d => m * d) := by
  intro c d _ _ _ _; grind

/-! ## The slope is a unit -/

/-- Change the unit of radius by the factor `k`. -/
def unitChange (k : α) (p : Pt α Θ) : Pt α Θ := ⟨k * p.r, p.θ, p.h⟩

/-- **The slope-`m` cells are the locked cells in the unit `k = 1/m`.** -/
theorem unitChange_cell (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (p : Pt α Θ) :
    Slope.cell m k p ↔ IsCell (unitChange k p) := by
  rw [Slope.cell_depths m k hm hk inv, cell_iff]
  simp only [x, y, radialSetpoint, verticalSetpoint, unitChange]

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- **The slope-`m` swap is the locked swap in the unit `k = 1/m`.** -/
theorem unitChange_slopeSwap (m k : α) (inv : m * k = 1) (p : Pt α Θ) :
    unitChange k (Slope.slopeSwap m k p) = swap (unitChange k p) := by
  simp only [unitChange, Slope.slopeSwap, swap, Pt.mk.injEq]
  refine ⟨?_, trivial, trivial⟩
  have : k * (m * (1 - p.h)) = (m * k) * (1 - p.h) := by grind
  rw [this, inv]; grind

/-! ## The system is a copy of itself inside the cells with `y ≤ c` -/

/-- **Image of the cells under `contract c` = the cells with `y ≤ c`.** -/
theorem contract_cell_iff (c c' : α) (c0 : 0 < c) (c1 : c ≤ 1) (hc : c * c' = 1)
    (q : Pt α Θ) :
    (∃ p, IsCell p ∧ contract c p = q) ↔ (IsCell q ∧ y q ≤ c) := by
  have c'0 : 0 < c' := inverse_pos c c' c0 hc
  constructor
  · rintro ⟨p, hp, rfl⟩
    have cp := (cell_iff p).1 hp
    have e1 := scale_lt c 0 (x p) c0 cp.1
    have e2 := scale_le c (x p) (y p) (Std.le_of_lt c0) cp.2.1
    have e3 := scale_le c (y p) 1 (Std.le_of_lt c0) cp.2.2
    have hx : x (contract c p) = c * x p := by
      simp only [x, radialSetpoint, contract]; grind
    have hy : y (contract c p) = c * y p := by
      simp only [y, verticalSetpoint, contract]
    refine ⟨(cell_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [hx, hy] <;> grind
  · rintro ⟨hq, hyc⟩
    refine ⟨contract c' q, ?_, contract_inverse c c' hc q⟩
    have cq := (cell_iff q).1 hq
    have e1 := scale_lt c' 0 (x q) c'0 cq.1
    have e2 := scale_le c' (x q) (y q) (Std.le_of_lt c'0) cq.2.1
    have e3 := scale_le c' (y q) c (Std.le_of_lt c'0) hyc
    have hx : x (contract c' q) = c' * x q := by
      simp only [x, radialSetpoint, contract]; grind
    have hy : y (contract c' q) = c' * y q := by
      simp only [y, verticalSetpoint, contract]
    have cc : c' * c = 1 := by grind
    refine (cell_iff _).2 ⟨?_, ?_, ?_⟩ <;> simp only [hx, hy] <;> grind

end Obelisk.ScaleGauge
