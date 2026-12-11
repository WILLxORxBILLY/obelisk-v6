import Obelisk.SwapFields
import ObeliskV6.Bridges.FormBoundary

/-!
# The chart is forced, by the predicates, the swap, mixtures and the comparison with `ω`

Lean core only, over `ℚ`. The main theorem reads a point `(r, θ, h)` of the invariants as the
remainder `D = ρ − hω` through a stated chart: `h` enters linearly as the weight of `ω`, and `r` is the
length of `(x, z)` (`Bridges.FormBoundary`). Under the chart the boundary `r = 1 − h` is the rank-one
locus. Here: which conditions force that chart.

On one meridian a reading sends a point at radius `r` and depth `d = 1 − h` to the magnitudes
`(t, m)` of a form `D = tI + v·(X, Z)`, `m = |v|` (the direction of `v` is the meridian's). The
signature conditions in magnitudes are: positive definite `m < t`, rank one or zero `m = t`
(`Respects`: interior `r < d` and boundary `r = d` go to them). The swap of the two fields exchanges
the two magnitudes (`Swaps`: `(r, d) ↦ (d, r)` and `(t, m) ↦ (m, t)`; `Bridges.SwapShadow`).

**1. The theorem.** `chart_forced`: a reading that is compatible with mixtures (`Linear` in
`(r, d)`), respects the predicates, commutes with the swap and reads the axis `r = 0` as a multiple
of `ω` (`AxisOmega`) is `(t, m) = k (d, r)` with `k > 0`: the stated chart up to a positive scale.
`chart_works`: the chart has all these properties and commutes with rescaling toward `A`.

**2. Each condition is needed.**
* `boost_witness`: without the comparison with `ω`, `(t, m) = (r/2 + d, r + d/2)` (and in general
  `(a r + b d, b r + a d)`, `0 ≤ a < b`) is linear, respects the predicates and commutes with the
  swap: a Lorentz boost of the `(t, m)` plane, a symmetry of the cone.
* `curved_witness`: without mixtures, `(t, m) = (d², r²)/(r + d)` rescales toward `A`, commutes with
  the swap, reads the axis as `ω` and respects the predicates, yet is not the chart. So "the
  predicates, rescaling toward `A` and the swap force the chart" is false; mixtures are needed.

So the chart's two choices are forced by two operational requirements: compatibility with mixtures
(which makes `h` enter linearly) and the comparison with `ω` (which fixes the axis). The direction of
`v` on each meridian is free (`O(2)` when the meridians are joined continuously; not used by the
locked predicates).

**Prior work.** Affine maps preserving a cone and its boundary are its linear automorphisms
(here the `1 + 1` Lorentz group times scale); this module adds the operational conditions that
select the chart among them, and the two witnesses.
-/
namespace ObeliskV6.Bridges.ChartForced

/-! A reading on one meridian: a point at radius `r` and depth `d = 1 − h` below `A` goes to the
magnitudes `(t, m)` of a form `D = tI + v·(X, Z)` with `m = |v|`. -/

/-- The signature conditions in magnitudes (`m ≥ 0`): positive definite `m < t`, rank one or zero
`m = t`. The locked predicates on a meridian: interior `r < d`, boundary `r = d`. -/
def Respects (Φ : Rat → Rat → Rat × Rat) : Prop :=
  ∀ r d, 0 ≤ r → 0 < d →
    ((r < d ↔ (Φ r d).2 < (Φ r d).1) ∧ (r = d ↔ (Φ r d).2 = (Φ r d).1))

/-- Rescaling toward `A`. -/
def Rescales (Φ : Rat → Rat → Rat × Rat) : Prop :=
  ∀ l r d, 0 < l → Φ (l * r) (l * d) = (l * (Φ r d).1, l * (Φ r d).2)

/-- The swap of the two fields exchanges the magnitudes: `(r, d) ↦ (d, r)` and `(t, m) ↦ (m, t)`. -/
def Swaps (Φ : Rat → Rat → Rat × Rat) : Prop := ∀ r d, Φ d r = ((Φ r d).2, (Φ r d).1)

/-- The axis `r = 0` is read as a multiple of `ω` (`v = 0`). -/
def AxisOmega (Φ : Rat → Rat → Rat × Rat) : Prop := ∀ d, (Φ 0 d).2 = 0

/-- The reading is compatible with mixtures: linear in `(r, d)`. -/
def Linear (Φ : Rat → Rat → Rat × Rat) : Prop :=
  ∃ a b c e, ∀ r d, Φ r d = (a * r + b * d, c * r + e * d)

/-- The stated reading, up to a positive scale `k`: `(t, m) = k (d, r)`. -/
def Chart (k : Rat) : Rat → Rat → Rat × Rat := fun r d => (k * d, k * r)

/-! ## 1. With mixtures and the comparison with `ω`, the chart is forced -/

theorem chart_forced (Φ : Rat → Rat → Rat × Rat) (hL : Linear Φ) (hR : Respects Φ)
    (hS : Swaps Φ) (hA : AxisOmega Φ) : ∃ k, 0 < k ∧ ∀ r d, Φ r d = Chart k r d := by
  obtain ⟨a, b, c, e, hΦ⟩ := hL
  -- the swap: `a d + b r = c r + e d` and `c d + e r = a r + b d`
  have s1 := hS 1 0; have s2 := hS 0 1
  rw [hΦ, hΦ] at s1 s2
  simp only [Prod.mk.injEq] at s1 s2
  -- the axis: `e d = 0`
  have ax := hA 1
  rw [hΦ] at ax; simp only at ax
  -- the interior: `(0, 1)` has `m < t`
  have hi := ((hR 0 1 (by decide) (by decide)).1).mp (by decide)
  rw [hΦ] at hi; simp only at hi
  refine ⟨b, by grind, fun r d => ?_⟩
  rw [hΦ]; simp only [Chart, Prod.mk.injEq]
  constructor <;> grind

theorem chart_works (k : Rat) (hk : 0 < k) :
    Linear (Chart k) ∧ Respects (Chart k) ∧ Swaps (Chart k) ∧ AxisOmega (Chart k) ∧
      Rescales (Chart k) := by
  refine ⟨⟨0, k, k, 0, fun r d => by simp only [Chart, Prod.mk.injEq]; constructor <;> grind⟩,
    fun r d _ _ => ?_, fun r d => rfl, fun d => by simp [Chart], fun l r d _ => ?_⟩
  · simp only [Chart]
    constructor
    · constructor
      · intro h; have := Rat.mul_pos hk (show 0 < d - r by grind); grind
      · intro h
        refine Classical.byContradiction fun hn => ?_
        have := Rat.mul_nonneg (Rat.le_of_lt hk) (show 0 ≤ r - d by grind); grind
    · constructor
      · intro h; rw [h]
      · intro h
        have : k * (r - d) = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with z | z <;> grind
  · simp only [Chart, Prod.mk.injEq]; constructor <;> grind

/-! ## 2. Each extra condition is needed -/

/-- **Without the comparison with `ω`: the boosts.** `(t, m) = (a r + b d, b r + a d)` with
`0 ≤ a < b` is linear, respects the predicates and commutes with the swap: a Lorentz boost of the
`(t, m)` plane after a scale. Here `a = 1/2`, `b = 1`. -/
def boosted : Rat → Rat → Rat × Rat := fun r d => (r / 2 + d, r + d / 2)

theorem boost_witness :
    Linear boosted ∧ Respects boosted ∧ Swaps boosted ∧ ¬ AxisOmega boosted := by
  refine ⟨⟨1 / 2, 1, 1, 1 / 2, fun r d => by simp only [boosted, Prod.mk.injEq]; constructor <;> grind⟩,
    fun r d _ _ => ?_, fun r d => by simp only [boosted, Prod.mk.injEq]; constructor <;> grind,
    fun h => ?_⟩
  · simp only [boosted]
    constructor
    · constructor <;> intro h <;> grind
    · constructor <;> intro h <;> grind
  · have := h 1; simp only [boosted] at this; grind

/-- **Without mixtures: a curved reading.** `(t, m) = (d², r²)/(r + d)` rescales, commutes with the
swap, reads the axis as `ω` and respects the predicates, but is not the chart. -/
def curved : Rat → Rat → Rat × Rat := fun r d => (d * d / (r + d), r * r / (r + d))

theorem sq_lt (r d : Rat) (hr : 0 ≤ r) (hd : 0 < d) : r < d ↔ r * r < d * d := by
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < d - r by grind) (show 0 < d + r by grind); grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := Rat.mul_nonneg (show 0 ≤ r - d by grind) (show 0 ≤ r + d by grind); grind

theorem curved_witness :
    Rescales curved ∧ Swaps curved ∧ AxisOmega curved ∧ Respects curved ∧
      curved 1 2 ≠ Chart (2 / 3) 1 2 ∧ (∀ k, curved 1 2 = Chart k 1 2 → curved 1 4 ≠ Chart k 1 4) := by
  refine ⟨fun l r d hl => ?_, fun r d => ?_, fun d => by simp only [curved]; grind, fun r d hr hd => ?_, ?_, ?_⟩
  · simp only [curved, Prod.mk.injEq]
    by_cases h : r + d = 0
    · have : l * r + l * d = 0 := by grind
      rw [h, this]; constructor <;> grind
    · have hl' : l ≠ 0 := by grind
      constructor <;> grind
  · simp only [curved, Prod.mk.injEq]
    constructor <;> grind
  · have hpos : 0 < r + d := by grind
    simp only [curved]
    have key : ∀ x y : Rat, x / (r + d) < y / (r + d) ↔ x < y := fun x y => by
      constructor
      · intro h
        refine Classical.byContradiction fun hn => ?_
        have : y / (r + d) ≤ x / (r + d) := by
          have := Rat.mul_nonneg (show 0 ≤ x - y by grind)
            (show 0 ≤ 1 / (r + d) by
              refine Classical.byContradiction fun hc => ?_
              have := Rat.mul_nonneg (Rat.le_of_lt hpos) (show 0 ≤ -(1 / (r + d)) by grind)
              have e : (r + d) * (1 / (r + d)) = 1 := by grind
              grind)
          grind
        grind
      · intro h
        have := Rat.mul_pos (show 0 < y - x by grind)
          (show 0 < 1 / (r + d) by
            refine Classical.byContradiction fun hc => ?_
            have := Rat.mul_nonneg (Rat.le_of_lt hpos) (show 0 ≤ -(1 / (r + d)) by grind)
            have e : (r + d) * (1 / (r + d)) = 1 := by grind
            grind)
        grind
    have keq : ∀ x y : Rat, x / (r + d) = y / (r + d) ↔ x = y := fun x y => by
      constructor
      · intro h; have : r + d ≠ 0 := by grind
        grind
      · intro h; rw [h]
    rw [key, keq, ← sq_lt r d hr hd]
    refine ⟨Iff.rfl, ?_⟩
    constructor
    · intro h; rw [h]
    · intro h
      have : (r - d) * (r + d) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with z | z <;> grind
  · simp only [curved, Chart]; intro h; simp only [Prod.mk.injEq] at h; grind
  · intro k hk h2
    simp only [curved, Chart, Prod.mk.injEq] at hk h2
    grind

/-! ## 3. The forced chart on `Obelisk/Primitives.lean` and `FormBoundary` -/

/-- A meridian reading `Φ` evaluated on a point `p = (r, θ, h)` of the invariants, at radius
`p.r` and depth `1 - p.h` below `A`. -/
def ptReading {Θ : Type} (Φ : Rat → Rat → Rat × Rat) (p : Obelisk.Pt Rat Θ) : Rat × Rat :=
  Φ p.r (1 - p.h)

/-- The forced chart `Chart k` on points `p : Obelisk.Pt Rat Θ`. -/
def ptChart {Θ : Type} (k : Rat) (p : Obelisk.Pt Rat Θ) : Rat × Rat :=
  Chart k p.r (1 - p.h)

/-- At the point `A` (`r = 0`, `h = 1`), `ptChart k` vanishes. -/
theorem ptChart_pointA {Θ : Type} (k : Rat) (θ : Θ) :
    ptChart k (Obelisk.apex θ) = (0, 0) := by
  simp only [ptChart, Chart, Obelisk.apex, Prod.mk.injEq]
  constructor <;> grind

/-- `Obelisk.swap` on points induces `Swaps` on `ptReading Φ`: `Swaps Φ` holds if and only if
`ptReading Φ` exchanges its two components under `Obelisk.swap`. -/
theorem swaps_iff_ptSwap (Φ : Rat → Rat → Rat × Rat) :
    Swaps Φ ↔ ∀ p : Obelisk.Pt Rat Unit,
      ptReading Φ (Obelisk.swap p) = ((ptReading Φ p).2, (ptReading Φ p).1) := by
  constructor
  · intro hS p
    simp only [ptReading, Obelisk.swap]
    have hd : 1 - (1 - p.r) = p.r := by grind
    rw [hd]
    exact hS p.r (1 - p.h)
  · intro hp r d
    have h := hp ⟨r, (), 1 - d⟩
    simp only [ptReading, Obelisk.swap] at h
    have hd1 : 1 - (1 - d) = d := by grind
    have hr1 : 1 - (1 - r) = r := by grind
    rw [hd1, hr1] at h
    exact h

/-- At scale `k = 1 / 2`, `ptChart` gives the trace and determinant of `FormBoundary.remainderAt`. -/
theorem ptChart_half_remainder {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
    (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
    (ptChart (1 / 2) p).1 = (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t ∧
      (ptChart (1 / 2) p).1 * (ptChart (1 / 2) p).1 -
          (ptChart (1 / 2) p).2 * (ptChart (1 / 2) p).2 =
        (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det := by
  have hd := ObeliskV6.Bridges.FormBoundary.det_at p x z hv
  have ht : (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t = (1 - p.h) / 2 := rfl
  simp only [ptChart, Chart, ht]
  constructor <;> grind

/-- Every reading forced by `chart_forced` coincides with `ptChart k` for some `k > 0` and reads
`Obelisk.InInterior` and `Obelisk.OnLateralInterface` directly on `Obelisk.Pt Rat Θ`. -/
theorem forced_reads_invariants {Θ : Type} (Φ : Rat → Rat → Rat × Rat)
    (hL : Linear Φ) (hR : Respects Φ) (hS : Swaps Φ) (hA : AxisOmega Φ) :
    ∃ k, 0 < k ∧ (∀ p : Obelisk.Pt Rat Θ, ptReading Φ p = ptChart k p) ∧
      ∀ p : Obelisk.Pt Rat Θ, 0 ≤ p.h → p.h < 1 → 0 ≤ p.r →
        (Obelisk.InInterior p ↔ (ptReading Φ p).2 < (ptReading Φ p).1) ∧
          (Obelisk.OnLateralInterface p ↔ (ptReading Φ p).2 = (ptReading Φ p).1) := by
  obtain ⟨k, hk, hΦ⟩ := chart_forced Φ hL hR hS hA
  refine ⟨k, hk, fun p => hΦ p.r (1 - p.h), fun p hh0 hh1 hr0 => ?_⟩
  have hd : 0 < 1 - p.h := by grind
  obtain ⟨h1, h2⟩ := hR p.r (1 - p.h) hr0 hd
  simp only [Obelisk.InInterior, Obelisk.OnLateralInterface, ptReading]
  exact ⟨⟨fun ⟨_, _, _, h⟩ => h1.mp h, fun h => ⟨hh0, hh1, hr0, h1.mpr h⟩⟩,
    ⟨fun ⟨_, _, h⟩ => h2.mp h, fun h => ⟨hh0, hh1, h2.mpr h⟩⟩⟩

end ObeliskV6.Bridges.ChartForced
