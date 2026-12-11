import Obelisk.Contraction
import Obelisk.ExteriorField
import Obelisk.ThreeOrders

/-!
# The two-rung foundation: squares over any ring, order and nappe grading on top

Lean core only. Builds the two-rung stratification of the invariants around `Obelisk/Primitives.lean`
(which is not edited):

* **Rung 0 (algebraic core, `[CommRing α]`, no order and no division by `2`).**
  In setpoint coordinates `x p = 1 − p.h` (`radialSetpoint`) and `y p = p.r` (`verticalSetpoint`),
  every point `p : Pt α Θ` carries the division-free meridian discriminant
  `disc p = y p² − x p² = (y p − x p)(y p + x p)` and meridian port form
  `meridianForm p w = (y p + x p) w.u² − (y p − x p) w.v²` on `ExteriorField.Port α`.
  - `disc_apex`, `setpoints_on_nullLocus`, `disc_contract`: `A` vanishes on both arms (`x = y = 0`),
    both setpoints land on the null locus `disc = 0` in every commutative ring, and rescaling by `c`
    scales `disc` by `c²` (preserving squareness `IsSquare`).
  - `hasMeridianPort_iff_isSquare`: over **every** field `F` (of any characteristic, including
    characteristic `2`), `HasMeridianPort p ↔ IsSquare (disc p)` holds unconditionally for all `p`.
  - `flipNappe`, `nappe_invisible_rung0`: the involution `(r, h) ↦ (−r, 2 − h)` negates `(x, y)`
    while leaving `disc` and `HasMeridianPort` invariant, so squares alone do not separate the two
    nappes; an explicit `Bool` nappe tag (`GradedPt α Θ`) records that `ℤ/2` datum when no order is
    present.

* **Rung 1 (ordered extension, `[OrderedRing α]`).**
  Every ordered ring satisfies `IsSquare a → 0 ≤ a` (`squares_sub_nonneg`), giving the inclusion
  `Sq(α) ⊆ α_{≥ 0}` and recovering the locked predicates of `Obelisk/Primitives.lean` on the positive
  nappe (`0 < x p`, `0 ≤ y p`):
  - `inInterior_iff_disc_neg`, `onLateralInterface_iff_disc_zero`, `isExteriorSite_iff_disc_nonneg`,
    `isCell_iff_disc_nonneg`: the interior field, boundary, exterior field, and admissible cells are
    `disc < 0`, `disc = 0`, and `0 ≤ disc` on the positive unit nappe.
  - `interior_not_square`, `interior_no_meridianPort`: no interior point has a square discriminant or
    a meridian port over an ordered field.
  - `order_separates_nappes`: `InCone` fixes one nappe (`p ≠ apex p.θ → ¬ InCone (flipNappe p)`).

* **Three regimes of `Sq(F) ⊆ F_{≥ 0}`.**
  1. *Strict arithmetic gap (`ℚ`)* (`rat_cell_port_split`): `sampleCell = (3/4, (), 1/2)` is an
     admissible cell (`0 < disc = 5/16`) with **no** rational meridian port, whereas
     `pythagoreanCell = (5/6, (), 1/2)` is an admissible cell (`disc = 16/36 = (2/3)²`) **with** a
     rational meridian port.
  2. *Real-closed / Euclidean equality (`∀ a, 0 ≤ a → IsSquare a`)* (`euclidean_cell_has_port`,
     `euclidean_exterior_iff_port`): every admissible cell and site of the exterior field acquires a
     meridian port.
  3. *Unordered rings where `−1` is a square (`RingZi = ℤ[i]`)* (`no_order_when_neg_one_square`,
     `zi_rung0_witness`): no `OrderedRing` structure can exist whenever `IsSquare (−1)` and `1 ≠ 0`,
     yet Rung 0 instantiates directly on `ℤ[i]` and supplies an explicit meridian port even at
     `disc = −1`.
-/
namespace Obelisk.SquareFoundation

open Obelisk Obelisk.ExteriorField Obelisk.ThreeOrders Lean.Grind

/-! ## 1. Rung 0 — Algebraic core over any commutative ring (`[CommRing α]`) -/

section Rung0

variable {α Θ : Type} [CommRing α]

/-- `a` is a square in `α`. Defined from multiplication alone, in any ring. -/
def IsSquare (a : α) : Prop := ∃ s : α, a = s * s

/-- Division-free meridian discriminant `y² − x² = r² − (1 − h)²`. -/
def disc (p : Pt α Θ) : α := y p * y p - x p * x p

/-- Division-free meridian port quadratic form `(y + x) u² − (y − x) v²`. -/
def meridianForm (p : Pt α Θ) (w : Port α) : α :=
  (y p + x p) * (w.u * w.u) - (y p - x p) * (w.v * w.v)

/-- A point `p` has a meridian port when `meridianForm p` vanishes on a nonzero direction. -/
def HasMeridianPort (p : Pt α Θ) : Prop :=
  ∃ w : Port α, IsDirection w ∧ meridianForm p w = 0

/-- Algebraic null locus (`disc p = 0`), defined without order. -/
def OnNullLocus (p : Pt α Θ) : Prop := disc p = 0

/-- The nappe-flip involution `(r, h) ↦ (−r, 2 − h)`, which negates both setpoint arms `(x, y)`. -/
def flipNappe (p : Pt α Θ) : Pt α Θ := ⟨-p.r, p.θ, 2 - p.h⟩

/-- Point equipped with an explicit `ℤ/2` nappe orientation bit for unordered rings. -/
abbrev GradedPt (α Θ : Type) := Pt α Θ × Bool

/-- Flipping the nappe on a `GradedPt` toggles the explicit `ℤ/2` orientation bit. -/
def flipGraded (q : GradedPt α Θ) : GradedPt α Θ := (flipNappe q.1, !q.2)

theorem disc_factor (p : Pt α Θ) : disc p = (y p - x p) * (y p + x p) := by
  simp only [disc]; grind

theorem disc_eq_coords (p : Pt α Θ) : disc p = p.r * p.r - (1 - p.h) * (1 - p.h) := rfl

/-- At `A` (`r = 0, h = 1`), both setpoint arms and the discriminant vanish. -/
theorem disc_apex (θ : Θ) :
    x (apex θ : Pt α Θ) = 0 ∧ y (apex θ : Pt α Θ) = 0 ∧ disc (apex θ : Pt α Θ) = 0 := by
  simp only [apex, x, y, radialSetpoint, verticalSetpoint, disc]; grind

/-- Both setpoints land on the algebraic null locus `disc = 0` in every commutative ring. -/
theorem setpoints_on_nullLocus (p : Pt α Θ) :
    OnNullLocus (radialSetpoint p) ∧ OnNullLocus (verticalSetpoint p) := by
  simp only [OnNullLocus, disc, x, y, radialSetpoint, verticalSetpoint]; grind

/-- Contraction about `A` scales `disc` by `c²` and preserves squareness of `disc`. -/
theorem disc_contract (c : α) (p : Pt α Θ) :
    disc (contract c p) = (c * c) * disc p ∧
      (IsSquare (disc p) → IsSquare (disc (contract c p))) := by
  have hd : disc (contract c p) = (c * c) * disc p := by
    simp only [disc, x, y, radialSetpoint, verticalSetpoint, contract]; grind
  refine ⟨hd, ?_⟩
  rintro ⟨s, hs⟩
  exact ⟨c * s, by rw [hd, hs]; grind⟩

theorem flipNappe_arms (p : Pt α Θ) :
    x (flipNappe p) = -x p ∧ y (flipNappe p) = -y p ∧ flipNappe (flipNappe p) = p := by
  cases p
  simp only [flipNappe, x, y, radialSetpoint, verticalSetpoint, Pt.mk.injEq]; grind

/-- **Nappe invisibility on Rung 0:** `flipNappe` preserves `disc`, negates `meridianForm`, and
leaves `HasMeridianPort` invariant, whereas `flipGraded` has no fixed points. -/
theorem nappe_invisible_rung0 (p : Pt α Θ) :
    disc (flipNappe p) = disc p ∧
      (∀ w : Port α, meridianForm (flipNappe p) w = -meridianForm p w) ∧
      (HasMeridianPort (flipNappe p) ↔ HasMeridianPort p) ∧
      ∀ b : Bool, flipGraded (p, b) ≠ (p, b) := by
  refine ⟨by simp only [disc, flipNappe, x, y, radialSetpoint, verticalSetpoint]; grind,
    fun w => by simp only [meridianForm, flipNappe, x, y, radialSetpoint, verticalSetpoint]; grind,
    ?_, fun b h => ?_⟩
  · have hform : ∀ w : Port α, meridianForm (flipNappe p) w = -meridianForm p w :=
      fun w => by simp only [meridianForm, flipNappe, x, y, radialSetpoint, verticalSetpoint]; grind
    simp only [HasMeridianPort, hform]
    constructor <;> rintro ⟨w, hw, hz⟩ <;> exact ⟨w, hw, by grind⟩
  · cases b <;> simp [flipGraded] at h

end Rung0

/-! ## 2. Rung 0 over any field (characteristic-free `HasMeridianPort ↔ IsSquare ∘ disc`) -/

section AnyField

variable {F Θ : Type} [Field F]

private theorem field_mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun z => a⁻¹ * z) h
    have hinv : a⁻¹ * a = 1 := by
      have := Field.mul_inv_cancel ha
      grind
    have h2 : (a⁻¹ * a) * b = 0 := by grind
    rw [hinv] at h2
    grind

/-- **Characteristic-free port criterion:** over any field `F` (including characteristic `2`),
`p` has a meridian port if and only if `disc p` is a square in `F`. -/
theorem hasMeridianPort_iff_isSquare (p : Pt F Θ) :
    HasMeridianPort p ↔ IsSquare (disc p) := by
  constructor
  · rintro ⟨w, hdir, hform⟩
    by_cases hu : w.u = 0
    · have hv : w.v ≠ 0 := by
        rcases hdir with h1 | h2
        · exact absurd hu h1
        · exact h2
      have hsub : (y p - x p) * (w.v * w.v) = 0 := by
        simp only [meridianForm, hu] at hform
        grind
      rcases field_mul_eq_zero hsub with hyx | hvv
      · refine ⟨0, ?_⟩
        rw [disc_factor, hyx]; grind
      · rcases field_mul_eq_zero hvv with hv0 | hv0 <;> exact absurd hv0 hv
    · refine ⟨((y p - x p) * w.v) * w.u⁻¹, ?_⟩
      have huinv : w.u * w.u⁻¹ = 1 := Field.mul_inv_cancel hu
      have hrel : (y p + x p) * (w.u * w.u) = (y p - x p) * (w.v * w.v) := by
        simp only [meridianForm] at hform; grind
      have hmul : disc p * (w.u * w.u) = ((y p - x p) * w.v) * ((y p - x p) * w.v) := by
        rw [disc_factor]
        calc
          ((y p - x p) * (y p + x p)) * (w.u * w.u)
              = (y p - x p) * ((y p + x p) * (w.u * w.u)) := by grind
          _ = (y p - x p) * ((y p - x p) * (w.v * w.v)) := by rw [hrel]
          _ = ((y p - x p) * w.v) * ((y p - x p) * w.v) := by grind
      have hmul2 := congrArg (fun z => z * (w.u⁻¹ * w.u⁻¹)) hmul
      calc
        disc p = disc p * ((w.u * w.u⁻¹) * (w.u * w.u⁻¹)) := by rw [huinv]; grind
        _ = (disc p * (w.u * w.u)) * (w.u⁻¹ * w.u⁻¹) := by grind
        _ = (((y p - x p) * w.v) * ((y p - x p) * w.v)) * (w.u⁻¹ * w.u⁻¹) := hmul2
        _ = (((y p - x p) * w.v) * w.u⁻¹) * (((y p - x p) * w.v) * w.u⁻¹) := by grind
  · rintro ⟨s, hs⟩
    by_cases hyx : y p - x p = 0
    · refine ⟨⟨0, 1⟩, Or.inr Field.zero_ne_one.symm, ?_⟩
      simp only [meridianForm, hyx]; grind
    · refine ⟨⟨y p - x p, s⟩, Or.inl hyx, ?_⟩
      simp only [meridianForm]
      have hdf := disc_factor p
      grind

end AnyField

/-! ## 3. Rung 1 — Ordered extension (`Sq(α) ⊆ α_{≥ 0}`) and recovery of `Obelisk/Primitives.lean` -/

section Rung1

variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **Artin–Schreier inclusion (`Sq(α) ⊆ α_{≥ 0}`):** every square in an ordered ring is nonnegative. -/
theorem squares_sub_nonneg (a : α) (ha : IsSquare a) : 0 ≤ a := by
  rcases ha with ⟨s, rfl⟩
  rcases Std.lt_trichotomy s 0 with hneg | rfl | hpos
  · have hpos' : 0 < -s := by grind
    have hm := OrderedRing.mul_lt_mul_of_pos_left hpos' hpos'
    grind
  · grind
  · have hm := OrderedRing.mul_lt_mul_of_pos_left hpos hpos
    grind

private theorem nonneg_lt_iff_sq_lt {u v : α} (hu : 0 ≤ u) (hv : 0 < v) :
    u < v ↔ u * u < v * v := by
  constructor
  · intro hlt
    have h1 : 0 < v - u := by grind
    have h2 : 0 < v + u := by grind
    have hm := OrderedRing.mul_lt_mul_of_pos_left h2 h1
    grind
  · intro hsq
    rcases Std.lt_trichotomy u v with hlt | rfl | hgt
    · exact hlt
    · exfalso; grind
    · exfalso
      have h1 : 0 < u - v := by grind
      have h2 : 0 < u + v := by grind
      have hm := OrderedRing.mul_lt_mul_of_pos_left h2 h1
      grind

private theorem nonneg_eq_iff_sq_eq {u v : α} (hu : 0 ≤ u) (hv : 0 < v) :
    u = v ↔ u * u = v * v := by
  constructor
  · intro h; rw [h]
  · intro hsq
    rcases Std.lt_trichotomy u v with hlt | heq | hgt
    · have := (nonneg_lt_iff_sq_lt hu hv).mp hlt
      exfalso; grind
    · exact heq
    · have := (nonneg_lt_iff_sq_lt (Std.le_of_lt hv) (Std.lt_trans hv hgt)).mp hgt
      exfalso; grind

private theorem nonneg_le_iff_sq_le {u v : α} (hu : 0 < u) (hv : 0 ≤ v) :
    u ≤ v ↔ u * u ≤ v * v := by
  constructor
  · intro hle
    rcases Std.lt_trichotomy u v with hlt | rfl | hgt
    · have := (nonneg_lt_iff_sq_lt (Std.le_of_lt hu) (Std.lt_of_lt_of_le hu hle)).mp hlt
      grind
    · grind
    · exfalso; grind
  · intro hsq
    rcases Std.lt_trichotomy v u with hlt | rfl | hgt
    · have := (nonneg_lt_iff_sq_lt hv hu).mp hlt
      exfalso; grind
    · grind
    · grind

/-- **`InInterior` is `disc p < 0` on the positive unit nappe (`0 < x p ≤ 1`, `0 ≤ y p`).** -/
theorem inInterior_iff_disc_neg (p : Pt α Θ) :
    InInterior p ↔ 0 < x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ disc p < 0 := by
  rw [interior_iff]
  constructor
  · rintro ⟨hy, hyx, hx1⟩
    have hxpos : 0 < x p := Std.lt_of_le_of_lt hy hyx
    have hsq := (nonneg_lt_iff_sq_lt hy hxpos).mp hyx
    exact ⟨hxpos, hx1, hy, by simp only [disc]; grind⟩
  · rintro ⟨hxpos, hx1, hy, hdisc⟩
    have hsq : y p * y p < x p * x p := by simp only [disc] at hdisc; grind
    exact ⟨hy, (nonneg_lt_iff_sq_lt hy hxpos).mpr hsq, hx1⟩

/-- **`OnLateralInterface` is `disc p = 0` on the positive unit nappe (`0 < x p ≤ 1`, `0 ≤ y p`).** -/
theorem onLateralInterface_iff_disc_zero (p : Pt α Θ) :
    OnLateralInterface p ↔ 0 < x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ disc p = 0 := by
  rw [interface_iff]
  constructor
  · rintro ⟨hxpos, hxy, hx1⟩
    have hy : 0 ≤ y p := by rw [← hxy]; exact Std.le_of_lt hxpos
    exact ⟨hxpos, hx1, hy, by simp only [disc, hxy]; grind⟩
  · rintro ⟨hxpos, hx1, hy, hdisc⟩
    have hsq : y p * y p = x p * x p := by simp only [disc] at hdisc; grind
    have hxy := (nonneg_eq_iff_sq_eq hy hxpos).mpr hsq
    exact ⟨hxpos, hxy.symm, hx1⟩

/-- **`IsExteriorSite` is `0 ≤ disc p` on the positive unit nappe (`0 < x p ≤ 1`, `0 ≤ y p`).** -/
theorem isExteriorSite_iff_disc_nonneg (p : Pt α Θ) :
    IsExteriorSite p ↔ 0 < x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ 0 ≤ disc p := by
  simp only [IsExteriorSite, x, y, radialSetpoint, verticalSetpoint]
  constructor
  · rintro ⟨hh0, hh1, hle⟩
    have hxpos : 0 < 1 - p.h := by grind
    have hy : 0 ≤ p.r := by grind
    have hsq := (nonneg_le_iff_sq_le hxpos hy).mp hle
    exact ⟨hxpos, by grind, hy, by simp only [disc, x, y, radialSetpoint, verticalSetpoint]; grind⟩
  · rintro ⟨hxpos, hx1, hy, hdisc⟩
    have hsq : (1 - p.h) * (1 - p.h) ≤ p.r * p.r := by
      simp only [disc, x, y, radialSetpoint, verticalSetpoint] at hdisc; grind
    have hle := (nonneg_le_iff_sq_le hxpos hy).mpr hsq
    exact ⟨by grind, by grind, hle⟩

/-- **`IsCell` is `0 ≤ disc p` on `0 < x p` and `0 ≤ y p ≤ 1`.** -/
theorem isCell_iff_disc_nonneg (p : Pt α Θ) :
    IsCell p ↔ 0 < x p ∧ 0 ≤ y p ∧ y p ≤ 1 ∧ 0 ≤ disc p := by
  rw [cell_iff]
  constructor
  · rintro ⟨hxpos, hxy, hy1⟩
    have hy : 0 ≤ y p := Std.le_trans (Std.le_of_lt hxpos) hxy
    have hsq := (nonneg_le_iff_sq_le hxpos hy).mp hxy
    exact ⟨hxpos, hy, hy1, by simp only [disc]; grind⟩
  · rintro ⟨hxpos, hy, hy1, hdisc⟩
    have hsq : x p * x p ≤ y p * y p := by simp only [disc] at hdisc; grind
    exact ⟨hxpos, (nonneg_le_iff_sq_le hxpos hy).mpr hsq, hy1⟩

/-- **No interior point has a square discriminant (`Sq(α) ⊆ α_{≥ 0}`).** -/
theorem interior_not_square (p : Pt α Θ) (hi : InInterior p) : ¬ IsSquare (disc p) := by
  have hneg := (inInterior_iff_disc_neg p).mp hi
  intro hsq
  have hnn := squares_sub_nonneg (disc p) hsq
  grind

/-- **Order canonically separates the two nappes:** `InCone` cannot hold on both `p` and
`flipNappe p` away from `A`. -/
theorem order_separates_nappes (p : Pt α Θ) (hc : InCone p) (hne : p ≠ apex p.θ) :
    ¬ InCone (flipNappe p) := by
  intro hcf
  simp only [InCone, flipNappe] at hc hcf
  have hr0 : p.r = 0 := by grind
  have hh1 : p.h = 1 := by grind
  apply hne
  cases p
  simp only [apex, Pt.mk.injEq] at hr0 hh1 ⊢
  exact ⟨hr0, trivial, hh1⟩

/-- **Incompatibility of order with level `≤ 1`:** no nontrivial ordered ring has `IsSquare (−1)`. -/
theorem no_order_when_neg_one_square (h10 : (1 : α) ≠ 0) (hm1 : IsSquare (-1 : α)) : False := by
  have hnn := squares_sub_nonneg (-1 : α) hm1
  have h1sq : IsSquare (1 : α) := ⟨1, by grind⟩
  have h1nn := squares_sub_nonneg (1 : α) h1sq
  have h1eq : (1 : α) = 0 := by grind
  exact h10 h1eq

end Rung1

/-! ## 4. Ordered fields and the Three Regimes of `Sq(F) ⊆ F_{≥ 0}` -/

section OrderedFieldRegimes

variable {F Θ : Type}
  [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Over any ordered field, no interior point has a meridian port. -/
theorem interior_no_meridianPort (p : Pt F Θ) (hi : InInterior p) : ¬ HasMeridianPort p := by
  rw [hasMeridianPort_iff_isSquare]
  exact interior_not_square p hi

/-- **Regime II (Euclidean / real-closed equality `Sq(F) = F_{≥ 0}`):** when every nonnegative
element is a square, every admissible cell acquires a meridian port. -/
theorem euclidean_cell_has_port (hE : ∀ a : F, 0 ≤ a → IsSquare a)
    (p : Pt F Θ) (hc : IsCell p) : HasMeridianPort p := by
  rw [hasMeridianPort_iff_isSquare]
  exact hE (disc p) ((isCell_iff_disc_nonneg p).mp hc).2.2.2

/-- **Regime II (Euclidean exterior characterization):** when `Sq(F) = F_{≥ 0}`, `IsExteriorSite`
on the positive unit nappe is equivalent to `HasMeridianPort`. -/
theorem euclidean_exterior_iff_port (hE : ∀ a : F, 0 ≤ a → IsSquare a) (p : Pt F Θ) :
    IsExteriorSite p ↔ 0 < x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ HasMeridianPort p := by
  rw [isExteriorSite_iff_disc_nonneg, hasMeridianPort_iff_isSquare]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, hE (disc p) h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, squares_sub_nonneg (disc p) h4⟩

end OrderedFieldRegimes

/-! ### Regime I witness (`ℚ`: strict gap `Sq(ℚ) ⊂neq ℚ_{≥ 0}`) -/

/-- A rational admissible cell `(5/6, (), 1/2)` whose discriminant `16/36 = (2/3)²` is a square. -/
def pythagoreanCell : Pt Rat Unit := ⟨5 / 6, (), 1 / 2⟩

private theorem five_not_rat_square : ¬ ∃ q : Rat, q * q = 5 := by
  rintro ⟨q, hq⟩
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e; apply this; exact_mod_cast e
  rw [hself] at hq
  have h5 : (5 : Rat) * ((q.den : Rat) * (q.den : Rat)) = (q.num : Rat) * (q.num : Rat) := by
    grind
  have hint : (5 : Int) * ((q.den : Int) * (q.den : Int)) = q.num * q.num := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    have : ((5 : Int) : Rat) = 5 := rfl
    rw [this]; exact h5
  -- Mod 5: squares mod 5 are 0, 1, 4, so 5 | q.num, hence 5 | q.den, contradicting q.reduced!
  have hdiv5_num : (5 : Int) ∣ q.num := by
    have hm : (q.num * q.num) % 5 = 0 := by omega
    have hr : q.num % 5 = 0 ∨ q.num % 5 = 1 ∨ q.num % 5 = 2 ∨ q.num % 5 = 3 ∨ q.num % 5 = 4 := by
      omega
    rcases hr with h | h | h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso
      have : (q.num * q.num) % 5 = ((q.num % 5) * (q.num % 5)) % 5 := Int.mul_emod q.num q.num 5
      rw [h] at this; omega
    · exfalso
      have : (q.num * q.num) % 5 = ((q.num % 5) * (q.num % 5)) % 5 := Int.mul_emod q.num q.num 5
      rw [h] at this; omega
    · exfalso
      have : (q.num * q.num) % 5 = ((q.num % 5) * (q.num % 5)) % 5 := Int.mul_emod q.num q.num 5
      rw [h] at this; omega
    · exfalso
      have : (q.num * q.num) % 5 = ((q.num % 5) * (q.num % 5)) % 5 := Int.mul_emod q.num q.num 5
      rw [h] at this; omega
  rcases hdiv5_num with ⟨k, hk⟩
  rw [hk] at hint
  have hden2 : ((q.den : Int) * (q.den : Int)) = 5 * (k * k) := by grind
  have hdiv5_den : 5 ∣ q.den := by
    have hm : (q.den * q.den) % 5 = 0 := by omega
    have hr : q.den % 5 = 0 ∨ q.den % 5 = 1 ∨ q.den % 5 = 2 ∨ q.den % 5 = 3 ∨ q.den % 5 = 4 := by
      omega
    rcases hr with h | h | h | h | h
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      have : (q.den * q.den) % 5 = ((q.den % 5) * (q.den % 5)) % 5 := Nat.mul_mod q.den q.den 5
      rw [h] at this; omega
    · exfalso
      have : (q.den * q.den) % 5 = ((q.den % 5) * (q.den % 5)) % 5 := Nat.mul_mod q.den q.den 5
      rw [h] at this; omega
    · exfalso
      have : (q.den * q.den) % 5 = ((q.den % 5) * (q.den % 5)) % 5 := Nat.mul_mod q.den q.den 5
      rw [h] at this; omega
    · exfalso
      have : (q.den * q.den) % 5 = ((q.den % 5) * (q.den % 5)) % 5 := Nat.mul_mod q.den q.den 5
      rw [h] at this; omega
  have hdiv5_abs : 5 ∣ q.num.natAbs := by
    rcases hdiv5_den with ⟨m, _⟩
    have : q.num.natAbs = 5 * k.natAbs := by rw [hk, Int.natAbs_mul]; rfl
    exact ⟨k.natAbs, this⟩
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  have hdvd_gcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdiv5_abs hdiv5_den
  rw [hcop] at hdvd_gcd
  omega

/-- **Regime I (`ℚ` strict gap):** `sampleCell` (`(3/4, (), 1/2)`) and `pythagoreanCell`
(`(5/6, (), 1/2)`) are both admissible rational cells with `0 < disc`, yet `pythagoreanCell` has a
rational meridian port while `sampleCell` has none. -/
theorem rat_cell_port_split :
    IsCell sampleCell ∧ 0 < disc sampleCell ∧ ¬ HasMeridianPort sampleCell ∧
      IsCell pythagoreanCell ∧ 0 < disc pythagoreanCell ∧ HasMeridianPort pythagoreanCell := by
  have hsc : IsCell sampleCell := by
    simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
      verticalSetpoint, sampleCell]; grind
  have hpc : IsCell pythagoreanCell := by
    simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
      verticalSetpoint, pythagoreanCell]; grind
  have hd1 : disc sampleCell = 5 / 16 := by
    simp only [disc, x, y, radialSetpoint, verticalSetpoint, sampleCell]; decide +kernel
  have hd2 : disc pythagoreanCell = 4 / 9 := by
    simp only [disc, x, y, radialSetpoint, verticalSetpoint, pythagoreanCell]; decide +kernel
  refine ⟨hsc, by rw [hd1]; decide +kernel, ?_, hpc, by rw [hd2]; decide +kernel, ?_⟩
  · rw [hasMeridianPort_iff_isSquare, hd1]
    rintro ⟨s, hs⟩
    apply five_not_rat_square
    refine ⟨4 * s, ?_⟩
    grind
  · rw [hasMeridianPort_iff_isSquare, hd2]
    exact ⟨2 / 3, by decide +kernel⟩

/-! ### Regime III witness (`RingZi = ℤ[i]`: unordered `[CommRing]` instantiating Rung 0 directly) -/

/-- Gaussian integers `ℤ[i]`, a Lean-core `CommRing` in which `−1 = i²` is a square (so no
compatible `OrderedRing` structure can exist), instantiating Rung 0 directly. -/
@[ext] structure RingZi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace RingZi

def iUnit : RingZi := ⟨0, 1⟩

instance : Add RingZi := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub RingZi := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Neg RingZi := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul RingZi := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast RingZi := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast RingZi := ⟨fun z => ⟨z, 0⟩⟩
instance (n : Nat) : OfNat RingZi n := ⟨⟨n, 0⟩⟩
instance : SMul Nat RingZi := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
instance : SMul Int RingZi := ⟨fun z a => ⟨z * a.re, z * a.im⟩⟩

def powZi : Nat → RingZi → RingZi
  | 0, _ => ⟨1, 0⟩
  | n + 1, a => powZi n a * a

instance : HPow RingZi Nat RingZi := ⟨fun a n => powZi n a⟩

@[simp] theorem add_re (a b : RingZi) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : RingZi) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : RingZi) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : RingZi) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : RingZi) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : RingZi) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : RingZi) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : RingZi) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : RingZi).re = n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : RingZi).im = 0 := rfl
@[simp] theorem zero_re : (0 : RingZi).re = 0 := rfl
@[simp] theorem zero_im : (0 : RingZi).im = 0 := rfl
@[simp] theorem one_re : (1 : RingZi).re = 1 := rfl
@[simp] theorem one_im : (1 : RingZi).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : RingZi).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : RingZi).im = 0 := rfl
@[simp] theorem intCast_re (z : Int) : (z : RingZi).re = z := rfl
@[simp] theorem intCast_im (z : Int) : (z : RingZi).im = 0 := rfl

instance instCommRing : CommRing RingZi where
  add_zero a := by ext <;> simp <;> omega
  add_comm a b := by ext <;> simp <;> omega
  add_assoc a b c := by ext <;> simp <;> omega
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp <;> omega
  one_mul a := by ext <;> simp <;> omega
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by ext <;> simp <;> omega
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul n a := by ext <;> simp [HSMul.hSMul, SMul.smul]
  neg_add_cancel a := by ext <;> simp <;> omega
  sub_eq_add_neg a b := by ext <;> simp <;> omega
  neg_zsmul i a := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  zsmul_natCast_eq_nsmul n a := by ext <;> simp [HSMul.hSMul, SMul.smul]
  intCast_ofNat _ := by ext <;> simp <;> rfl
  intCast_neg _ := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> grind

end RingZi

/-- Axis point `(r = 0, h = 0)` over `ℤ[i]`, where `x = 1, y = 0` and `disc = −1`. -/
def ziAxisPt : Pt RingZi Unit := ⟨0, (), 0⟩

/-- **Regime III (`ℤ[i]` unordered instantiation of Rung 0):** `−1` is a square in `RingZi`
(ruling out any `OrderedRing RingZi`), yet Rung 0's `Pt`, setpoints, `disc`, and `HasMeridianPort`
instantiate directly on `RingZi` and give `ziAxisPt` (`disc = −1`) an explicit meridian port
`⟨1, i⟩`. -/
theorem zi_rung0_witness :
    IsSquare (-1 : RingZi) ∧
      (1 : RingZi) ≠ 0 ∧
      OnNullLocus (radialSetpoint ziAxisPt) ∧
      disc ziAxisPt = -1 ∧
      HasMeridianPort ziAxisPt := by
  refine ⟨⟨RingZi.iUnit, by ext <;> simp [RingZi.iUnit]⟩,
    by intro h; have := congrArg RingZi.re h; simp at this,
    (setpoints_on_nullLocus ziAxisPt).1,
    by ext <;> simp [disc, ziAxisPt, x, y, radialSetpoint, verticalSetpoint], ?_⟩
  refine ⟨⟨1, RingZi.iUnit⟩, Or.inl (by intro h; have := congrArg RingZi.re h; simp at this), ?_⟩
  ext <;> simp [meridianForm, ziAxisPt, x, y, radialSetpoint, verticalSetpoint, RingZi.iUnit]

end Obelisk.SquareFoundation
