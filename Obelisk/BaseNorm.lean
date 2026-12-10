import Obelisk.SlopeFamily

/-!
# The base norm: the convex cone's own norm

Lean core only. Uses plus, minus, times and order. No metric is chosen: the norm below is built
from the convex cone `K` and the depth function alone.

In one meridian write a point as `(D, v)`: depth `D = 1 − h` below `A` and a signed horizontal
coordinate `v` (`|v| = r`). The convex cone of slope `m` is `K = {|v| ≤ m D}`; `k` is `1 / m`
(`m · k = 1`). The *base norm* of `x` is the least value of `D_a + D_b` over all ways of writing
`x = a − b` with `a, b ∈ K`.

**Proved:**
1. `baseNorm_le_split` (any ordered ring) and `baseNorm_attained` (over `ℚ`): that least value is
   `max(|D|, k |v|)` (`baseNorm`).
2. `setpoints_land_iff`: both setpoints of a point land in the closed region at slope `m` exactly when
   `D, r ≥ 0` and `baseNorm (D, r) ≤ 1`. The two-setpoint rule cuts out the unit ball of the
   convex cone's own norm; with the convex cone `K`, that ball is the implied cylinder.
3. `arms_equal_baseNorm`: the radial arm and the vertical arm of every point have the same base
   norm, `|k r − D|`, at every slope.
4. `slopeSwap_isometry`: the swap of the two setpoint depths (`Slope.slopeSwap`) preserves the base
   norm of differences in a meridian, at every slope.
5. Already proved: `Obelisk.ScaleGauge.unitChange_cell`, `unitChange_slopeSwap`. A change of the
   unit of radius carries every slope to slope 1. With 1–4, nothing made from the convex cone `K`, `A` and
   the setpoint rule singles out a slope.

Source: obelisk-v5 branch `claude/combine-65-68` (PR 69),
`reviews/research-frontiers/metric-free-core.md`, statements 1 to 5, which were hand proofs.
Statements 6 (volume ratios) and 7 (a Euclidean metric from the log-barrier) need a measure and
calculus and are not here.
-/
namespace Obelisk.BaseNorm

open Obelisk Lean.Grind Classical

section Defs
variable {α : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

noncomputable def absA (x : α) : α := if 0 ≤ x then x else -x
noncomputable def maxA (x y : α) : α := if x ≤ y then y else x

/-- The convex cone of slope `m` in one meridian, signed `v`. -/
def InK (m D v : α) : Prop := -(m * D) ≤ v ∧ v ≤ m * D

/-- The convex cone's own norm (the base norm), `max(|D|, k |v|)`. -/
noncomputable def baseNorm (k D v : α) : α := maxA (absA D) (k * absA v)

theorem absA_nonneg (x : α) : 0 ≤ absA x := by
  simp only [absA]; split <;> grind

theorem le_absA (x : α) : x ≤ absA x ∧ -x ≤ absA x := by
  simp only [absA]; split <;> grind

theorem absA_le_iff (x c : α) : absA x ≤ c ↔ x ≤ c ∧ -x ≤ c := by
  simp only [absA]; split <;> grind

theorem maxA_le_iff (x y c : α) : maxA x y ≤ c ↔ x ≤ c ∧ y ≤ c := by
  simp only [maxA]; split <;> grind

theorem maxA_comm (x y : α) : maxA x y = maxA y x := by
  simp only [maxA]; split <;> split <;> grind

theorem mul_absA (k x : α) (hk : 0 ≤ k) : k * absA x = absA (k * x) := by
  simp only [absA]
  by_cases hx : 0 ≤ x
  · have := OrderedRing.mul_le_mul_of_nonneg_left hx hk
    simp only [hx, ↓reduceIte]
    split <;> grind
  · have hx' : x ≤ 0 := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hx' hk
    simp only [hx, ↓reduceIte]
    split <;> grind

end Defs

/-! ## 1. The least value of `D_a + D_b` is `max(|D|, k |v|)` -/

section Lower
variable {α : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **Lower bound:** every split `x = a − b` with `a, b` in the convex cone has `D_a + D_b ≥ baseNorm x`. -/
theorem baseNorm_le_split (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
    (Da va Db vb : α) (ha : InK m Da va) (hb : InK m Db vb) :
    baseNorm k (Da - Db) (va - vb) ≤ Da + Db := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have Da0 : 0 ≤ Da := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_lt_mul_of_pos_left (show Da < 0 by grind) hm
    grind
  have Db0 : 0 ≤ Db := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_lt_mul_of_pos_left (show Db < 0 by grind) hm
    grind
  rw [baseNorm, maxA_le_iff, mul_absA k _ (by grind), absA_le_iff, absA_le_iff]
  have km (a : α) : k * (m * a) = a := by
    have : k * (m * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  have s1 : va - vb ≤ m * (Da + Db) := by grind
  have s2 : -(va - vb) ≤ m * (Da + Db) := by grind
  have t1 := OrderedRing.mul_le_mul_of_nonneg_left s1 (Std.le_of_lt hk)
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left s2 (Std.le_of_lt hk)
  rw [km] at t1 t2
  refine ⟨⟨by grind, by grind⟩, by grind, by grind⟩

end Lower

/-- The two edges of the convex cone through the origin, at depth `a ≥ 0`. -/
theorem edge_inK (m a : Rat) (hm : 0 < m) (ha : 0 ≤ a) : InK m a (m * a) ∧ InK m a (-(m * a)) := by
  have : 0 ≤ m * a := Rat.mul_nonneg (Std.le_of_lt hm) ha
  simp only [InK]; grind

/-- **Attained (over `ℚ`):** some split reaches `baseNorm x`. So `baseNorm` is the least value. -/
theorem baseNorm_attained (m k : Rat) (hm : 0 < m) (inv : m * k = 1) (D v : Rat) :
    ∃ Da va Db vb : Rat, InK m Da va ∧ InK m Db vb ∧ Da - Db = D ∧ va - vb = v ∧
      Da + Db = baseNorm k D v := by
  have hk : 0 < k := by
    apply Classical.byContradiction; intro h
    have : m * k ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (show k ≤ 0 by grind) (Std.le_of_lt hm)
      grind
    grind
  have km (a : Rat) : k * (m * a) = a := by
    have : k * (m * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  have mk (a : Rat) : m * (k * a) = a := by
    have : m * (k * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  simp only [baseNorm, maxA, absA, InK]
  by_cases hD : 0 ≤ D <;> by_cases hv : 0 ≤ v
  · by_cases hc : D ≤ k * v
    · -- split along the two edges of the convex cone
      have e1 := edge_inK m ((D + k * v) / 2) hm (by grind)
      have e2 := edge_inK m ((k * v - D) / 2) hm (by grind)
      refine ⟨(D + k * v) / 2, m * ((D + k * v) / 2), (k * v - D) / 2, -(m * ((k * v - D) / 2)),
        e1.1, e2.2, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte]) <;> grind
    · refine ⟨D, v, 0, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte])
      · have : m * (k * v) ≤ m * D :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (Std.le_of_lt hm)
        rw [mk] at this; grind
      · grind
      · grind
      · grind
      · grind
  · by_cases hc : D ≤ k * -v
    · have e1 := edge_inK m ((D + k * -v) / 2) hm (by grind)
      have e2 := edge_inK m ((k * -v - D) / 2) hm (by grind)
      refine ⟨(D + k * -v) / 2, -(m * ((D + k * -v) / 2)), (k * -v - D) / 2,
        m * ((k * -v - D) / 2), e1.2, e2.1, ?_, ?_, ?_⟩ <;>
        (try simp only [hD, hv, hc, ↓reduceIte]) <;> grind
    · refine ⟨D, v, 0, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte])
      · have : m * (k * -v) ≤ m * D :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (Std.le_of_lt hm)
        rw [mk] at this; grind
      · grind
      · grind
      · grind
      · grind
  · by_cases hc : -D ≤ k * v
    · have e1 := edge_inK m ((D + k * v) / 2) hm (by grind)
      have e2 := edge_inK m ((k * v - D) / 2) hm (by grind)
      refine ⟨(D + k * v) / 2, m * ((D + k * v) / 2), (k * v - D) / 2, -(m * ((k * v - D) / 2)),
        e1.1, e2.2, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte]) <;> grind
    · refine ⟨0, 0, -D, -v, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte])
      · grind
      · have : m * (k * v) ≤ m * -D :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (Std.le_of_lt hm)
        rw [mk] at this; grind
      · grind
      · grind
      · grind
  · by_cases hc : -D ≤ k * -v
    · have e1 := edge_inK m ((D + k * -v) / 2) hm (by grind)
      have e2 := edge_inK m ((k * -v - D) / 2) hm (by grind)
      refine ⟨(D + k * -v) / 2, -(m * ((D + k * -v) / 2)), (k * -v - D) / 2,
        m * ((k * -v - D) / 2), e1.2, e2.1, ?_, ?_, ?_⟩ <;>
        (try simp only [hD, hv, hc, ↓reduceIte]) <;> grind
    · refine ⟨0, 0, -D, -v, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hD, hv, hc, ↓reduceIte])
      · grind
      · have : m * (k * -v) ≤ m * -D :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (Std.le_of_lt hm)
        rw [mk] at this; grind
      · grind
      · grind
      · grind

/-! ## 2–4. Setpoints, arms and the swap, in the base norm -/

section Points
variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **2. Both setpoints land in the closed region ⇔ `D, r ≥ 0` and `baseNorm ≤ 1`.** -/
theorem setpoints_land_iff (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (p : Pt α Θ) :
    (Slope.cone m (Slope.radial m p) ∧ Slope.cone m (Slope.vertical k p)) ↔
      (0 ≤ 1 - p.h ∧ 0 ≤ p.r ∧ baseNorm k (1 - p.h) p.r ≤ 1) := by
  have mk (a : α) : m * (k * a) = a := by
    have : m * (k * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  have kr0 : 0 ≤ p.r → 0 ≤ k * p.r := fun h =>
    by have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hk); grind
  have r0 : 0 ≤ k * p.r → 0 ≤ p.r := fun h =>
    by have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hm); rw [mk] at this; grind
  have mD : 0 ≤ 1 - p.h → 0 ≤ m * (1 - p.h) := fun h =>
    by have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hm); grind
  simp only [Slope.cone, Slope.radial, Slope.vertical]
  rw [show m * (1 - (1 - k * p.r)) = p.r by rw [show 1 - (1 - k * p.r) = k * p.r by grind, mk]]
  rw [baseNorm, maxA_le_iff, mul_absA k _ (Std.le_of_lt hk), absA_le_iff, absA_le_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    have := kr0 h7
    refine ⟨by grind, h7, ⟨by grind, by grind⟩, by grind, by grind⟩
  · rintro ⟨d0, r0', ⟨d1, _⟩, kr1, _⟩
    have := kr0 r0'
    have := mD d0
    refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, r0', by grind⟩⟩

/-- **3. The two arms have the same norm, `|k r − D|`, at every slope.** The radial arm is
`(0, r − m D)`; the vertical arm is `(D − k r, 0)`. -/
theorem arms_equal_baseNorm (m k : α) (hk : 0 < k) (inv : m * k = 1) (p : Pt α Θ) :
    baseNorm k 0 (p.r - (Slope.radial m p).r) =
      baseNorm k ((1 - p.h) - (1 - (Slope.vertical k p).h)) 0 := by
  have km (a : α) : k * (m * a) = a := by
    have : k * (m * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  simp only [baseNorm, Slope.radial, Slope.vertical]
  rw [mul_absA k _ (Std.le_of_lt hk), mul_absA k 0 (Std.le_of_lt hk)]
  have e : k * (p.r - m * (1 - p.h)) = -((1 - p.h) - (1 - (1 - k * p.r))) := by
    have := km (1 - p.h); grind
  rw [e]
  simp only [maxA, absA]
  repeat' split
  all_goals grind

/-- **4. The swap of the two setpoint depths preserves the base norm**, at every slope. -/
theorem slopeSwap_isometry (m k : α) (hk : 0 < k) (inv : m * k = 1) (p q : Pt α Θ) :
    baseNorm k ((1 - (Slope.slopeSwap m k p).h) - (1 - (Slope.slopeSwap m k q).h))
        ((Slope.slopeSwap m k p).r - (Slope.slopeSwap m k q).r) =
      baseNorm k ((1 - p.h) - (1 - q.h)) (p.r - q.r) := by
  have km (a : α) : k * (m * a) = a := by
    have : k * (m * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  simp only [baseNorm, Slope.slopeSwap]
  rw [mul_absA k _ (Std.le_of_lt hk), mul_absA k _ (Std.le_of_lt hk)]
  have e1 : k * (m * (1 - p.h) - m * (1 - q.h)) = (1 - p.h) - (1 - q.h) := by
    have := km (1 - p.h); have := km (1 - q.h); grind
  have e2 : (1 - (1 - k * p.r)) - (1 - (1 - k * q.r)) = k * (p.r - q.r) := by grind
  rw [e1, e2, maxA_comm]

end Points

end Obelisk.BaseNorm
