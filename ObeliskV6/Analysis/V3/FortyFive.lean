import Mathlib
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/FortyFive.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Why 45°: what holds for every straight cone, and what holds only at slope one

Not canon. Written from two modules of the old repository (old-repository `main` at commit
`3a067ad6`), read for their mathematics only:

* `theory/proofs/lean/Obelisk/TheWall.lean` ("the 45° wall: where the two arms are tied, and the
  fold");
* `theory/proofs/lean/Obelisk/FoldCondition.lean` ("the four 45° conditions in one metric, and the
  fold condition exactly").

## How the objects are represented

* Points are the canon library's `Obelisk.Pt ℝ Θ`: real radius `r`, real height `h`, an angle of
  any type `Θ` that nothing here changes. Squared distances in a half-plane of constant angle are
  sums of squares of coordinate differences, as in the canon library.
* The family of straight cones is indexed by the slope `m > 0`: the cone `0 ≤ h ≤ 1`,
  `0 ≤ r ≤ m·(1 − h)`, with surface `r = m·(1 − h)`. At `m = 1` this is the canonical cone, and every
  definition below with a suffix `M` is proved to be the canon library's definition at `m = 1`
  (`inConeM_one`, `setpointsM_one`, `armsM_one`, `isCellM_one`, `regionsM_one`, `swapM_one`,
  and `reflectM_one` for the reflection).
* The setpoints at slope `m` are the two points of the surface reached from `P` along one
  coordinate: the radial setpoint keeps `h` (`r = m·(1 − h)`), the vertical setpoint keeps `r`
  (`h = 1 − r/m`).
* Section "One metric" works, as the old module did, in one vertical slice through the axis with
  signed distance from the axis and depth `D = 1 − h` below the apex, and with a metric that weights
  depth by `c > 0`. The link to the points is `inConeM_iff_slice` and `swapM_slice`.

## What is proved

1. The arms. At every slope the vertical arm is the radial arm divided by `m` and the two arms are
   perpendicular. The arms of an outside point are equal exactly when `m = 1`; the foot of the
   perpendicular from a point to the surface is the midpoint of its two setpoints exactly when
   `m = 1`.
2. The envelope. For an exterior site at slope `m`, both setpoints are points of the cone exactly
   when `r ≤ m`: the envelope is the cone's base radius, at every slope. (The two "exactly when
   `m = 1`" facts about the envelope are about normalisation, not 45°; see "Normalisation" below.)
3. The exchange and the fold. The map that exchanges the two arm coordinates, `swapM`, is defined
   at every slope; it sends a point to the far corner of the rectangle spanned by its two arms. At
   every slope it is its own inverse, fixes the surface, preserves meridional area (its linear part
   has determinant `−1`) and exchanges the outside region with the inside region. It preserves
   meridional distance exactly when `m = 1`. The mirror reflection across the surface, `reflectM`,
   preserves distance and fixes the surface at every slope, but it is the exchange of the two arm
   coordinates exactly when `m = 1`, and it sends the closed outside region into the cone exactly
   when `m = 1`. Read together: at slope one, and only there, the exchange of coordinates is the
   fold of the half-plane across the surface.
4. One metric. In a slice with depth weighted by `c`, three conditions are each equivalent to
   `k² = c`, where `k` is the slope: the cone is its own dual, the two arms from every outside point
   have equal metric length, and the arm-exchanging map preserves the quadratic form. At `c = 1`
   all three hold exactly at slope one.
5. The angle. `arctan m = π/4` exactly when `m = 1`.

**Normalisation, not 45°.** In this family the apex height is fixed at `1`, so the slope `m` is
also the base radius: slope and base radius are tied. `envelope_unit_iff` (the envelope `r ≤ m` is
the unit bound `r ≤ 1` exactly when `m = 1`) and `cells_eq_canon_iff` (the slope-`m` cells are the
canon's cells exactly when `m = 1`) say only that the base radius is one; they would hold for any
family with base radius `m`, whatever its slope. The results of items 1, 3 and 4 concern the slope:
they compare lengths, angles or the metric in one half-plane and do not use the base radius. That
separation is not proved here: a family with base radius `R` and apex height `H` (slope `R/H`) is
not formalised in this file.

## What is not covered, and why

* From `FoldCondition.lean`, the fourth of its "four conditions": the across/down rate ratio of a
  medium whose rate on a link is one over its length squared. It is a statement about rates of a
  chosen medium, a law of change (rule 2).
* From `FoldCondition.lean`, part (b), "the fold condition exactly": tangency of a law's rate of
  change to products (`tangent_iff_flux`, `tangent_all_iff`, the isotropic case), the coefficient
  `kappa`, the adding measure and its derivative along a step. All of these are stated for a
  chosen law of change on a lattice, with forward and back rates and steps (rule 2). Its geometric
  counterpart, that at slope one and only there the exchange of coordinates is the fold across the
  surface, is item 3 above; that counterpart is this file's statement, not the old one's.
* From `TheWall.lean`, everything: rates and local sums, the first-order rates at the wall,
  reciprocity, readings, the valve, the fold of the half-cell law, the added arrivals and their
  counterexamples. All are stated for a law of change with rates and steps on the old lattice
  encoding (rule 2, and the old encodings). The continuum section there (`mixed_eq_quarter_s_sub_d`,
  `wall_split`) is a change of variables for second derivatives and a characterization of functions
  that split as a sum, made for the continuum of that law; it does not involve the slope of the
  cone and is not carried.
* Nothing here concerns volume, limits, the apex as a limit, the centerline degeneracy, or the
  angle `θ`.
-/

namespace ObeliskV3M.FortyFive

open ObeliskV3

noncomputable section

variable {Θ : Type}

/-! ## The straight cone of slope `m` -/

/-- The solid cone of slope `m`: `0 ≤ h ≤ 1` and `0 ≤ r ≤ m·(1 − h)`. -/
def InConeM (m : ℝ) (p : Pt ℝ Θ) : Prop :=
  0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m * (1 - p.h)

/-- An exterior site of the cone of slope `m`: `0 ≤ h < 1` and `r ≥ m·(1 − h)`. -/
def IsExteriorSiteM (m : ℝ) (p : Pt ℝ Θ) : Prop :=
  0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) ≤ p.r

/-- The radial setpoint at slope `m`: the point of the surface at the same height,
`(m·(1 − h), θ, h)`. -/
def radialSetpointM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ := ⟨m * (1 - p.h), p.θ, p.h⟩

/-- The vertical setpoint at slope `m`: the point of the surface at the same radius,
`(r, θ, 1 − r/m)`. -/
def verticalSetpointM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ := ⟨p.r, p.θ, 1 - p.r / m⟩

/-- Both setpoints at slope `m` are points of the cone of slope `m`. -/
def TwoSetpointAdmissibleM (m : ℝ) (p : Pt ℝ Θ) : Prop :=
  InConeM m (radialSetpointM m p) ∧ InConeM m (verticalSetpointM m p)

/-- A cell at slope `m`: an exterior site whose two setpoints are valid. -/
def IsCellM (m : ℝ) (p : Pt ℝ Θ) : Prop := IsExteriorSiteM m p ∧ TwoSetpointAdmissibleM m p

/-- Departure at slope `m`: `r − m·(1 − h)`, how far `P` is outside the surface along `r`. -/
def departureM (m : ℝ) (p : Pt ℝ Θ) : ℝ := p.r - m * (1 - p.h)

/-- Signed radial arm at slope `m`: the radius of `P` minus that of its radial setpoint. -/
def radialArmM (m : ℝ) (p : Pt ℝ Θ) : ℝ := p.r - (radialSetpointM m p).r

/-- Signed vertical arm at slope `m`: the height of `P` minus that of its vertical setpoint. -/
def verticalArmM (m : ℝ) (p : Pt ℝ Θ) : ℝ := p.h - (verticalSetpointM m p).h

/-! ### At `m = 1` these are the canon's definitions -/

theorem inConeM_one (p : Pt ℝ Θ) : InConeM 1 p ↔ ObeliskV3.InCone p := by
  simp only [InConeM, ObeliskV3.InCone, one_mul]

/-- At `m = 1` the two setpoints are the canon's radial and vertical setpoints. -/
theorem setpointsM_one (p : Pt ℝ Θ) :
    radialSetpointM 1 p = ObeliskV3.radialSetpoint p ∧
      verticalSetpointM 1 p = ObeliskV3.verticalSetpoint p := by
  simp only [radialSetpointM, ObeliskV3.radialSetpoint, verticalSetpointM,
    ObeliskV3.verticalSetpoint, one_mul, div_one, and_self]

/-- At `m = 1` the departure and the two arms are the canon's. -/
theorem armsM_one (p : Pt ℝ Θ) :
    departureM 1 p = ObeliskV3.departure p ∧ radialArmM 1 p = ObeliskV3.radialArm p ∧
      verticalArmM 1 p = ObeliskV3.verticalArm p := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [departureM, ObeliskV3.departure, one_mul]; ring
  · simp only [radialArmM, ObeliskV3.radialArm, (setpointsM_one p).1]
  · simp only [verticalArmM, ObeliskV3.verticalArm, (setpointsM_one p).2]

/-- At `m = 1` the cells at slope `m` are the canon's cells. -/
theorem isCellM_one (p : Pt ℝ Θ) : IsCellM 1 p ↔ ObeliskV3.IsCell p := by
  simp only [IsCellM, ObeliskV3.IsCell, IsExteriorSiteM, ObeliskV3.IsExteriorSite,
    TwoSetpointAdmissibleM, ObeliskV3.TwoSetpointAdmissible, (setpointsM_one p).1,
    (setpointsM_one p).2, inConeM_one, one_mul]

/-- A tool only. A positive number whose square is one is one. -/
theorem eq_one_of_sq {m : ℝ} (hm : 0 < m) (h : m ^ 2 = 1) : m = 1 := by
  have h' : (m - 1) * (m + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h' with h'' | h''
  · linarith
  · linarith

/-! ## 1. The arms -/

/-- At every slope the radial arm is the departure `r − m·(1 − h)`. -/
theorem radialArmM_eq (m : ℝ) (p : Pt ℝ Θ) : radialArmM m p = departureM m p := by
  simp only [radialArmM, radialSetpointM, departureM]

/-- At every nonzero slope the vertical arm is the departure divided by the slope: the arms are
tied in the fixed ratio `1 : 1/m`. -/
theorem verticalArmM_eq {m : ℝ} (hm : m ≠ 0) (p : Pt ℝ Θ) :
    verticalArmM m p = departureM m p / m := by
  simp only [verticalArmM, verticalSetpointM, departureM]
  field_simp
  ring

/-- At every slope the two arm displacements are perpendicular in the half-plane: the radial arm
moves only `r`, the vertical arm only `h`. So perpendicularity is not what singles out 45°. -/
theorem arms_orthogonalM (m : ℝ) (p : Pt ℝ Θ) :
    (p.r - (radialSetpointM m p).r) * (p.r - (verticalSetpointM m p).r) +
      (p.h - (radialSetpointM m p).h) * (p.h - (verticalSetpointM m p).h) = 0 := by
  simp only [radialSetpointM, verticalSetpointM]; ring

/-- **The arms are equal exactly at 45°.** For a slope `m > 0` and a point strictly outside the
surface (`r > m·(1 − h)`), the radial arm equals the vertical arm exactly when `m = 1`. -/
theorem arms_equal_iff {m : ℝ} (hm : 0 < m) {p : Pt ℝ Θ} (hout : m * (1 - p.h) < p.r) :
    radialArmM m p = verticalArmM m p ↔ m = 1 := by
  rw [radialArmM_eq, verticalArmM_eq hm.ne']
  have hd : departureM m p ≠ 0 := by simp only [departureM]; linarith
  rw [eq_div_iff hm.ne']
  constructor
  · intro h
    exact mul_left_cancel₀ hd (h.trans (mul_one _).symm)
  · rintro rfl; ring

/-- **The arms are equal at every exterior site exactly at 45°.** For `m > 0`, the radial and
vertical arms at slope `m` are equal at every exterior site of the cone of slope `m` exactly when
`m = 1`. (Any type of angle with at least one element.) -/
theorem arms_equal_everywhere_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p : Pt ℝ Θ, IsExteriorSiteM m p → radialArmM m p = verticalArmM m p) ↔ m = 1 := by
  constructor
  · intro h
    let p : Pt ℝ Θ := ⟨m + 1, default, 0⟩
    have hout : m * (1 - p.h) < p.r := by simp only [p]; linarith
    exact (arms_equal_iff hm hout).1
      (h p ⟨le_refl _, by simp only [p]; norm_num, hout.le⟩)
  · rintro rfl p _
    rw [(armsM_one p).2.1, (armsM_one p).2.2]
    exact ObeliskV3.arms_equal p

/-- The foot of the perpendicular from `P` to the surface line `r + m·h = m` of the cone of
slope `m`, in the half-plane of `P`'s angle. -/
def footM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ :=
  ⟨p.r - departureM m p / (1 + m ^ 2), p.θ, p.h - m * departureM m p / (1 + m ^ 2)⟩

/-- The midpoint of the two setpoints at slope `m`. -/
def midSetpointsM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ :=
  ⟨((radialSetpointM m p).r + (verticalSetpointM m p).r) / 2, p.θ,
    ((radialSetpointM m p).h + (verticalSetpointM m p).h) / 2⟩

/-- `footM` is the foot of the perpendicular: it lies on the surface line `r = m·(1 − h)`, and the
displacement from it to `P` is perpendicular to the surface direction `(−m, 1)`. -/
theorem footM_spec (m : ℝ) (p : Pt ℝ Θ) :
    (footM m p).r = m * (1 - (footM m p).h) ∧
      (p.r - (footM m p).r) * (-m) + (p.h - (footM m p).h) * 1 = 0 := by
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  simp only [footM, departureM]
  constructor <;> field_simp <;> ring

/-- **The perpendicular from a point to the surface lands midway between its setpoints exactly at
45°.** For `m > 0` and a point off the surface, the foot of the perpendicular to the surface is the
midpoint of the two setpoints exactly when `m = 1`. -/
theorem foot_eq_midpoint_iff {m : ℝ} (hm : 0 < m) {p : Pt ℝ Θ} (hoff : departureM m p ≠ 0) :
    footM m p = midSetpointsM m p ↔ m = 1 := by
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  constructor
  · intro h
    have hr := congrArg Pt.r h
    simp only [footM, midSetpointsM, radialSetpointM, verticalSetpointM] at hr
    have key : departureM m p * (m ^ 2 - 1) = 0 := by
      have e : p.r - departureM m p / (1 + m ^ 2) - (m * (1 - p.h) + p.r) / 2
          = departureM m p * (m ^ 2 - 1) / (2 * (1 + m ^ 2)) := by
        simp only [departureM]; field_simp; ring
      have e2 : departureM m p * (m ^ 2 - 1) / (2 * (1 + m ^ 2)) = 0 := by
        rw [← e, hr]; ring
      rcases div_eq_zero_iff.1 e2 with h' | h'
      · exact h'
      · exfalso; have : 0 < 2 * (1 + m ^ 2) := by positivity
        linarith
    rcases mul_eq_zero.1 key with h' | h'
    · exact absurd h' hoff
    · exact eq_one_of_sq hm (by linarith)
  · rintro rfl
    simp only [footM, midSetpointsM, radialSetpointM, verticalSetpointM, departureM]
    congr 1 <;> ring

/-! ## 2. The envelope -/

/-- At every slope `m ≥ 0` the radial setpoint of an exterior site is a point of the cone, on its
surface. -/
theorem radialSetpointM_valid {m : ℝ} (hm : 0 ≤ m) {p : Pt ℝ Θ} (hp : IsExteriorSiteM m p) :
    InConeM m (radialSetpointM m p) ∧
      (radialSetpointM m p).r = m * (1 - (radialSetpointM m p).h) := by
  obtain ⟨h0, h1, _⟩ := hp
  refine ⟨⟨h0, h1.le, mul_nonneg hm (by linarith), le_refl _⟩, rfl⟩

/-- At every slope `m > 0` the vertical setpoint is a point of the cone exactly when
`0 ≤ r ≤ m`; when it is, it is on the surface. -/
theorem verticalSetpointM_valid_iff {m : ℝ} (hm : 0 < m) (p : Pt ℝ Θ) :
    InConeM m (verticalSetpointM m p) ↔ (0 ≤ p.r ∧ p.r ≤ m) := by
  simp only [InConeM, verticalSetpointM]
  have e : m * (1 - (1 - p.r / m)) = p.r := by field_simp; ring
  rw [e, sub_nonneg, div_le_one hm, sub_le_self_iff, div_nonneg_iff]
  constructor
  · rintro ⟨h1, h2 | h2, -, -⟩
    · exact ⟨h2.1, h1⟩
    · exact absurd h2.2 (not_le.2 hm)
  · rintro ⟨h1, h2⟩
    exact ⟨h2, Or.inl ⟨h1, hm.le⟩, h1, le_refl _⟩

/-- **The envelope at slope `m`.** For `m > 0` and an exterior site, both setpoints are points of
the cone exactly when `r ≤ m`. -/
theorem admissibleM_iff {m : ℝ} (hm : 0 < m) {p : Pt ℝ Θ} (hp : IsExteriorSiteM m p) :
    TwoSetpointAdmissibleM m p ↔ p.r ≤ m := by
  have hr : 0 ≤ p.r := le_trans (mul_nonneg hm.le (by linarith [hp.2.1])) hp.2.2
  rw [TwoSetpointAdmissibleM, verticalSetpointM_valid_iff hm]
  exact ⟨fun h => h.2.2, fun h => ⟨(radialSetpointM_valid hm.le hp).1, hr, h⟩⟩

/-- The cells at slope `m > 0` are the points with `0 ≤ h < 1` and `m·(1 − h) ≤ r ≤ m`. -/
theorem isCellM_iff {m : ℝ} (hm : 0 < m) (p : Pt ℝ Θ) :
    IsCellM m p ↔ (0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) ≤ p.r ∧ p.r ≤ m) := by
  constructor
  · rintro ⟨hp, ha⟩
    exact ⟨hp.1, hp.2.1, hp.2.2, (admissibleM_iff hm hp).1 ha⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h0, h1, h2⟩, (admissibleM_iff hm ⟨h0, h1, h2⟩).2 h3⟩

/-- **Normalisation: the envelope is the unit bound exactly when the base radius is one.** For
`m > 0`: at every exterior site of slope `m`, "both setpoints are valid" is the same condition as
`r ≤ 1`, exactly when `m = 1`. In this family `m` is both the slope and the base radius (the apex
height is fixed at one), so this is a fact about the base radius, not about 45°. -/
theorem envelope_unit_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p : Pt ℝ Θ, IsExteriorSiteM m p → (TwoSetpointAdmissibleM m p ↔ p.r ≤ 1)) ↔ m = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy m 1 with hlt | heq | hgt
    · exfalso
      let p : Pt ℝ Θ := ⟨1, default, 0⟩
      have hp : IsExteriorSiteM m p := ⟨le_refl _, by norm_num, by simp only [p]; linarith⟩
      have := ((h p hp).2 (le_refl _))
      rw [admissibleM_iff hm hp] at this
      exact absurd this (not_le.2 hlt)
    · exact heq
    · exfalso
      let p : Pt ℝ Θ := ⟨m, default, 0⟩
      have hp : IsExteriorSiteM m p := ⟨le_refl _, by norm_num, by simp only [p]; linarith⟩
      have := (h p hp).1 ((admissibleM_iff hm hp).2 (le_refl _))
      exact absurd this (not_le.2 hgt)
  · rintro rfl p hp
    exact admissibleM_iff one_pos hp

/-- **Normalisation: the cells are the canon's cells exactly when the base radius is one.** For
`m > 0`, the cells at slope `m` are the canon's cells (`Obelisk.IsCell`) exactly when `m = 1`. In
this family `m` is both the slope and the base radius, so this is a fact about the base radius
(the canon's normalisation), not about 45°. -/
theorem cells_eq_canon_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p : Pt ℝ Θ, IsCellM m p ↔ ObeliskV3.IsCell p) ↔ m = 1 := by
  constructor
  · intro h
    let p : Pt ℝ Θ := ⟨1, default, 0⟩
    have hc : IsCellM m p := (h p).2 ((isCellM_one p).1
      ((isCellM_iff one_pos p).2 ⟨le_refl _, by norm_num, by simp only [p]; norm_num,
        le_refl _⟩))
    obtain ⟨-, -, h2, h3⟩ := (isCellM_iff hm p).1 hc
    simp only [p] at h2 h3
    linarith
  · rintro rfl p
    exact isCellM_one p

/-! ## 3. The exchange of the arm coordinates, and the fold -/

/-- The exchange of the two arm coordinates at slope `m`: `(r, θ, h) ↦ (m·(1 − h), θ, 1 − r/m)`.
In the coordinates `(r, D)` with `D = 1 − h` it is `(r, D) ↦ (m·D, r/m)` (`swapM_slice`). -/
def swapM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ := ⟨m * (1 - p.h), p.θ, 1 - p.r / m⟩

/-- At `m = 1` it is the canon's meridional swap. -/
theorem swapM_one (p : Pt ℝ Θ) : swapM 1 p = ObeliskV3.swap p := by
  simp only [swapM, ObeliskV3.swap, one_mul, div_one]

/-- At every slope the image of `P` is the far corner of the rectangle spanned by its arms: the
radius of its radial setpoint and the height of its vertical setpoint. -/
theorem swapM_corner (m : ℝ) (p : Pt ℝ Θ) :
    swapM m p = ⟨(radialSetpointM m p).r, p.θ, (verticalSetpointM m p).h⟩ := rfl

/-- At every nonzero slope the exchange is its own inverse. -/
theorem swapM_swapM {m : ℝ} (hm : m ≠ 0) (p : Pt ℝ Θ) : swapM m (swapM m p) = p := by
  obtain ⟨r, θ, h⟩ := p
  simp only [swapM]
  congr 1 <;> field_simp <;> ring

/-- At every nonzero slope the exchange fixes every point of the surface line. -/
theorem swapM_fixes_surface {m : ℝ} (hm : m ≠ 0) {p : Pt ℝ Θ} (hs : p.r = m * (1 - p.h)) :
    swapM m p = p := by
  obtain ⟨r, θ, h⟩ := p
  simp only at hs
  simp only [swapM, hs]
  congr 1
  field_simp
  ring

/-- At every nonzero slope the exchange is affine with linear part `[[0, −m], [−1/m, 0]]`, whose
determinant is `−1`: it preserves meridional area at every slope. -/
theorem swapM_affine_det {m : ℝ} (hm : m ≠ 0) (p : Pt ℝ Θ) :
    (swapM m p).r = 0 * p.r + (-m) * p.h + m ∧
      (swapM m p).h = (-1 / m) * p.r + 0 * p.h + 1 ∧
      (0 : ℝ) * 0 - (-m) * (-1 / m) = -1 := by
  simp only [swapM]
  refine ⟨by ring, by ring, ?_⟩
  rw [show (0 : ℝ) * 0 - (-m) * (-1 / m) = -(m * (1 / m)) by ring, mul_one_div_cancel hm]

/-- The outside region without the surface at slope `m`: `0 ≤ h < 1`, `m·(1 − h) < r ≤ m`. -/
def InEoM (m : ℝ) (p : Pt ℝ Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) < p.r ∧ p.r ≤ m

/-- The inside region without the surface and the centerline at slope `m`: `0 ≤ h < 1`,
`0 < r < m·(1 − h)`. -/
def InIoM (m : ℝ) (p : Pt ℝ Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m * (1 - p.h)

/-- At `m = 1` the two open regions are the canon's `E°` and `I°`. -/
theorem regionsM_one (p : Pt ℝ Θ) :
    (InEoM 1 p ↔ ObeliskV3.InEo p) ∧ (InIoM 1 p ↔ ObeliskV3.InIo p) := by
  simp only [InEoM, ObeliskV3.InEo, InIoM, ObeliskV3.InIo, one_mul, and_self]

/-- **The exchange swaps outside and inside at every slope.** For `m > 0`, a point is in the
outside region exactly when its image is in the inside region, and in the inside region exactly
when its image is in the outside region. So this exchange alone does not single out 45°. -/
theorem swapM_exchanges {m : ℝ} (hm : 0 < m) (p : Pt ℝ Θ) :
    (InEoM m p ↔ InIoM m (swapM m p)) ∧ (InIoM m p ↔ InEoM m (swapM m p)) := by
  obtain ⟨r, θ, h⟩ := p
  simp only [InEoM, InIoM, swapM]
  have e : m * (1 - (1 - r / m)) = r := by field_simp; ring
  rw [e, sub_nonneg, div_le_one hm, sub_lt_self_iff, div_pos_iff_of_pos_right hm]
  constructor
  · constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h3, lt_of_le_of_lt (mul_nonneg hm.le (by linarith)) h2,
        mul_pos hm (by linarith), h2⟩
    · rintro ⟨h3, hr, h1, h2⟩
      have hh1 : h < 1 := by nlinarith
      have hh0 : 0 ≤ h := by nlinarith
      exact ⟨hh0, hh1, h2, h3⟩
  · constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have hlt : r < m := by nlinarith
      refine ⟨hlt.le, h2, h3, ?_⟩
      nlinarith
    · rintro ⟨h0, h1, h2, h3⟩
      have hpos : 0 < 1 - h := by
        rcases lt_or_ge 0 (1 - h) with hc | hc
        · exact hc
        · nlinarith
      have hh0 : 0 ≤ h := by nlinarith
      exact ⟨hh0, by linarith, h1, h2⟩

/-- Squared distance in the half-plane between two points (their angles are not read). -/
def sqDist (p q : Pt ℝ Θ) : ℝ := (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2

/-- **The exchange is an isometry exactly at 45°.** For `m > 0`, the exchange of the two arm
coordinates preserves squared meridional distance between every two points exactly when `m = 1`. -/
theorem swapM_isometry_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p q : Pt ℝ Θ, sqDist (swapM m p) (swapM m q) = sqDist p q) ↔ m = 1 := by
  constructor
  · intro h
    have := h ⟨0, default, 0⟩ ⟨0, default, 1⟩
    simp only [sqDist, swapM] at this
    ring_nf at this
    exact eq_one_of_sq hm (by linarith)
  · rintro rfl p q
    simp only [sqDist, swapM_one]
    exact ObeliskV3.swap_meridional_isometry p q

/-- The mirror reflection across the surface line `r + m·h = m` of the cone of slope `m`, in the
half-plane of the point's angle. -/
def reflectM (m : ℝ) (p : Pt ℝ Θ) : Pt ℝ Θ :=
  ⟨p.r - 2 * departureM m p / (1 + m ^ 2), p.θ, p.h - 2 * m * departureM m p / (1 + m ^ 2)⟩

/-- At every slope the reflection preserves squared meridional distance. -/
theorem reflectM_isometry (m : ℝ) (p q : Pt ℝ Θ) :
    sqDist (reflectM m p) (reflectM m q) = sqDist p q := by
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  simp only [sqDist, reflectM, departureM]
  field_simp
  ring

/-- At every slope the reflection fixes every point of the surface line. -/
theorem reflectM_fixes_surface (m : ℝ) {p : Pt ℝ Θ} (hs : p.r = m * (1 - p.h)) :
    reflectM m p = p := by
  have hd : departureM m p = 0 := by simp only [departureM]; linarith
  obtain ⟨r, θ, h⟩ := p
  simp only [reflectM, hd, mul_zero, zero_div, sub_zero]

/-- At every slope the reflection is its own inverse. -/
theorem reflectM_reflectM (m : ℝ) (p : Pt ℝ Θ) : reflectM m (reflectM m p) = p := by
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  obtain ⟨r, θ, h⟩ := p
  simp only [reflectM, departureM]
  congr 1 <;> field_simp <;> ring

/-- At `m = 1` the reflection is the canon's swap. -/
theorem reflectM_one (p : Pt ℝ Θ) : reflectM 1 p = ObeliskV3.swap p := by
  obtain ⟨r, θ, h⟩ := p
  simp only [reflectM, departureM, ObeliskV3.swap]
  congr 1 <;> ring

/-- **The fold condition at slope `m`.** For `m > 0`, the exchange of the two arm coordinates is
the mirror reflection across the surface at every point exactly when `m = 1`. -/
theorem swapM_eq_reflectM_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p : Pt ℝ Θ, swapM m p = reflectM m p) ↔ m = 1 := by
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  constructor
  · intro h
    have hh := congrArg Pt.h (h ⟨0, default, 0⟩)
    simp only [swapM, reflectM, departureM] at hh
    field_simp at hh
    nlinarith
  · rintro rfl p
    rw [swapM_one, reflectM_one]

/-- The closed outside region at slope `m`: `0 ≤ h ≤ 1`, `m·(1 − h) ≤ r ≤ m`. -/
def InClosedOutM (m : ℝ) (p : Pt ℝ Θ) : Prop :=
  0 ≤ p.h ∧ p.h ≤ 1 ∧ m * (1 - p.h) ≤ p.r ∧ p.r ≤ m

/-- **The mirror folds the outside onto the inside exactly at 45°.** For `m > 0`, the reflection
across the surface sends every point of the closed outside region into the cone exactly when
`m = 1`. (The proof's witness for `m ≠ 1` is the corner `(m, θ, 1)` of the closed outside
region.) -/
theorem reflect_closed_iff [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
    (∀ p : Pt ℝ Θ, InClosedOutM m p → InConeM m (reflectM m p)) ↔ m = 1 := by
  have h1 : 0 < 1 + m ^ 2 := by positivity
  constructor
  · intro h
    have hc := h ⟨m, default, 1⟩ ⟨by norm_num, le_refl _, by norm_num; exact hm.le, le_refl _⟩
    obtain ⟨hh, -, hr, -⟩ := hc
    simp only [reflectM, departureM] at hh hr
    norm_num at hh hr
    rw [div_le_one h1] at hh
    rw [div_le_iff₀ h1] at hr
    have hm2 : m ^ 2 = 1 := by nlinarith
    nlinarith
  · rintro rfl p hp
    rw [reflectM_one, inConeM_one]
    obtain ⟨h0, h1, h2, h3⟩ := hp
    simp only [ObeliskV3.InCone, ObeliskV3.swap]
    simp only [one_mul] at h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## 4. One metric: three conditions that each hold exactly when `k² = c` -/

section Slice

/-- In one vertical slice through the axis, with signed distance from the axis `q.1` (both sides)
and depth below the apex `q.2`, the cone of slope `k`: `0 ≤ D` and `|r| ≤ k·D`. -/
def Kslice (k : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ |q.1| ≤ k * q.2}

/-- The dual of a set in the slice under the pairing that weights depth by `c`:
`r·r′ + c·D·D′`. -/
def dualSlice (c : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | ∀ p ∈ S, 0 ≤ p.1 * q.1 + c * p.2 * q.2}

/-- The slice and the points: a point with `r ≥ 0` is in the cone of slope `m` exactly when
`h ≥ 0` and `(r, D) = (r, 1 − h)` is in the slice cone of slope `m`. -/
theorem inConeM_iff_slice (m : ℝ) (p : Pt ℝ Θ) (hr : 0 ≤ p.r) :
    InConeM m p ↔ (0 ≤ p.h ∧ (p.r, ObeliskV3.D p.h) ∈ Kslice m) := by
  simp only [InConeM, Kslice, ObeliskV3.D, Set.mem_ofPred_eq, abs_of_nonneg hr, sub_nonneg]
  constructor
  · rintro ⟨h0, h1, -, h3⟩; exact ⟨h0, h1, h3⟩
  · rintro ⟨h0, h1, h3⟩; exact ⟨h0, h1, hr, h3⟩

/-- For `k > 0` and `c > 0`, the dual of the slope-`k` cone under the pairing that weights depth by
`c` is the slope-`c/k` cone. -/
theorem dualSlice_K {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    dualSlice c (Kslice k) = Kslice (c / k) := by
  ext q
  constructor
  · intro hq
    have h0 := hq (0, 1) ⟨zero_le_one, by simpa using hk.le⟩
    have h1 := hq (k, 1) ⟨zero_le_one, by simp [abs_of_pos hk]⟩
    have h2 := hq (-k, 1) ⟨zero_le_one, by simp [abs_of_pos hk]⟩
    simp only [zero_mul, mul_one, zero_add] at h0 h1 h2
    have hq2 : 0 ≤ q.2 := (mul_nonneg_iff_of_pos_left hc).1 h0
    refine ⟨hq2, ?_⟩
    have e : c / k * q.2 = (c * q.2) / k := by ring
    rw [e, abs_le]
    constructor
    · have e2 : -(c * q.2 / k) = (-(c * q.2)) / k := by ring
      rw [e2, div_le_iff₀ hk]
      nlinarith
    · rw [le_div_iff₀ hk]
      nlinarith
  · rintro ⟨hq2, hq1⟩ p ⟨hp2, hp1⟩
    have hm : |p.1| * |q.1| ≤ (k * p.2) * (c / k * q.2) :=
      mul_le_mul hp1 hq1 (abs_nonneg _) (mul_nonneg hk.le hp2)
    have e : (k * p.2) * (c / k * q.2) = c * p.2 * q.2 := by field_simp
    have hab : |p.1 * q.1| = |p.1| * |q.1| := abs_mul _ _
    have hneg := neg_abs_le (p.1 * q.1)
    linarith

/-- Cones of different positive slopes are different sets. -/
theorem Kslice_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Kslice a = Kslice b) : a = b := by
  have h1 : ((a, 1) : ℝ × ℝ) ∈ Kslice a := ⟨zero_le_one, by simp [abs_of_pos ha]⟩
  have h2 : ((b, 1) : ℝ × ℝ) ∈ Kslice b := ⟨zero_le_one, by simp [abs_of_pos hb]⟩
  rw [h] at h1
  rw [← h] at h2
  have e1 := h1.2
  have e2 := h2.2
  simp only [abs_of_pos ha, abs_of_pos hb, mul_one] at e1 e2
  exact le_antisymm e1 e2

/-- **Condition 1, self-duality.** The slope-`k` cone is its own dual under the pairing that weights
depth by `c` exactly when `k² = c`. -/
theorem selfDual_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    dualSlice c (Kslice k) = Kslice k ↔ k ^ 2 = c := by
  rw [dualSlice_K hk hc]
  constructor
  · intro h
    have h' := Kslice_inj (div_pos hc hk) hk h
    field_simp at h'
    nlinarith
  · intro h
    rw [← h, sq, mul_div_assoc, div_self hk.ne', mul_one]

/-- **Condition 2, equal arms in the metric.** From an outside point (`r > k·D`), the vertical arm
(straight to the surface at the same distance from the axis, metric length `√c·(r/k − D)`) equals
the radial arm (straight to the surface at the same depth, length `r − k·D`) exactly when
`k = √c`. -/
theorem metric_arms_equal_iff {k c r D : ℝ} (hk : 0 < k) (hout : k * D < r) :
    √c * (r / k - D) = r - k * D ↔ k = √c := by
  have e : √c * (r / k - D) = (√c / k) * (r - k * D) := by field_simp
  have hs : 0 < r - k * D := by linarith
  rw [e]
  constructor
  · intro h
    have h1 : √c / k = 1 := mul_right_cancel₀ hs.ne' (h.trans (one_mul _).symm)
    field_simp at h1
    exact h1.symm
  · intro h
    rw [← h, div_self hk.ne', one_mul]

/-- **Condition 2, at every outside point.** The two arms have equal metric length from every
outside point (`D ≥ 0`, `r > k·D`) exactly when `k = √c`. -/
theorem metric_arms_all_iff {k c : ℝ} (hk : 0 < k) :
    (∀ r D : ℝ, 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D) ↔ k = √c := by
  constructor
  · intro h
    exact (metric_arms_equal_iff hk (by norm_num : k * 0 < 1)).1 (h 1 0 le_rfl (by norm_num))
  · intro h r D _ hout
    exact (metric_arms_equal_iff hk hout).2 h

/-- The arm-exchanging map of the slice, matrix `[[0, k], [1/k, 0]]` on (distance from the axis,
depth). -/
def mirror (k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (k * q.2, q.1 / k)

/-- The slice and the points: in the coordinates `(r, D)` the exchange `swapM m` is `mirror m`. -/
theorem swapM_slice (m : ℝ) (p : Pt ℝ Θ) :
    ((swapM m p).r, ObeliskV3.D (swapM m p).h) = mirror m (p.r, ObeliskV3.D p.h) := by
  refine Prod.ext rfl ?_
  simp only [swapM, mirror, ObeliskV3.D]
  ring

/-- The quadratic form of the metric that weights depth by `c`. -/
def Q (c : ℝ) (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + c * q.2 ^ 2

/-- A tool only. For `k > 0`, `c ≥ 0`: `k² = c` exactly when `k = √c`. -/
theorem sq_eq_iff_eq_sqrt {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) : k ^ 2 = c ↔ k = √c := by
  constructor
  · intro h; rw [← h, Real.sqrt_sq hk.le]
  · intro h; rw [h, Real.sq_sqrt hc]

/-- **Condition 3, the exchange preserves the metric.** The arm-exchanging map preserves the
quadratic form `r² + c·D²` exactly when `k = √c`. -/
theorem mirror_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    (∀ q : ℝ × ℝ, Q c (mirror k q) = Q c q) ↔ k = √c := by
  rw [← sq_eq_iff_eq_sqrt hk hc.le]
  constructor
  · intro h
    have := h (0, 1)
    simp only [Q, mirror] at this
    norm_num at this
    linarith
  · intro h q
    simp only [Q, mirror]
    rw [← h]
    field_simp
    ring

/-- **The three conditions in one metric.** For slope `k > 0` and depth weight `c > 0`: the cone is
its own dual, the two arms from every outside point have equal metric length, and the
arm-exchanging map preserves the quadratic form, each exactly when `k² = c`; so they are
equivalent to each other. With one free slope, conditions that each pick one value are equivalent
trivially; what the statement adds is that all three are read in one metric and move together to
`k = √c` when depth is reweighted. -/
theorem three_conditions {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    List.TFAE [dualSlice c (Kslice k) = Kslice k,
      ∀ r D : ℝ, 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D,
      ∀ q : ℝ × ℝ, Q c (mirror k q) = Q c q,
      k ^ 2 = c] := by
  tfae_have 1 ↔ 4 := selfDual_iff hk hc
  tfae_have 2 ↔ 4 := (metric_arms_all_iff hk).trans (sq_eq_iff_eq_sqrt hk hc.le).symm
  tfae_have 3 ↔ 4 := (mirror_iff hk hc).trans (sq_eq_iff_eq_sqrt hk hc.le).symm
  tfae_finish

/-- **The three conditions at `c = 1`.** When depth and distance from the axis share one unit, each
of the three conditions holds exactly at slope one (45°). -/
theorem three_conditions_one {k : ℝ} (hk : 0 < k) :
    (dualSlice 1 (Kslice k) = Kslice k ↔ k = 1)
      ∧ ((∀ r D : ℝ, 0 ≤ D → k * D < r → √1 * (r / k - D) = r - k * D) ↔ k = 1)
      ∧ ((∀ q : ℝ × ℝ, Q 1 (mirror k q) = Q 1 q) ↔ k = 1) := by
  have e : k = √1 ↔ k = 1 := by rw [Real.sqrt_one]
  refine ⟨?_, (metric_arms_all_iff hk).trans e, (mirror_iff hk one_pos).trans e⟩
  rw [selfDual_iff hk one_pos]
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

end Slice

/-! ## 5. The angle -/

/-- **Slope one is the 45° cone.** The angle `arctan m` between the surface and the vertical, for
the cone `r = m·(1 − h)`, is `π/4` exactly when `m = 1`. -/
theorem arctan_eq_quarter_pi_iff (m : ℝ) : Real.arctan m = Real.pi / 4 ↔ m = 1 := by
  rw [← Real.arctan_one]
  exact Real.arctan_injective.eq_iff

end

end ObeliskV3M.FortyFive

#print axioms ObeliskV3M.FortyFive.arms_equal_everywhere_iff
#print axioms ObeliskV3M.FortyFive.foot_eq_midpoint_iff
#print axioms ObeliskV3M.FortyFive.envelope_unit_iff
#print axioms ObeliskV3M.FortyFive.cells_eq_canon_iff
#print axioms ObeliskV3M.FortyFive.swapM_exchanges
#print axioms ObeliskV3M.FortyFive.swapM_isometry_iff
#print axioms ObeliskV3M.FortyFive.swapM_eq_reflectM_iff
#print axioms ObeliskV3M.FortyFive.reflect_closed_iff
#print axioms ObeliskV3M.FortyFive.three_conditions
#print axioms ObeliskV3M.FortyFive.arctan_eq_quarter_pi_iff
