import Obelisk.Readings.MatrixChart
import Obelisk.ScaleGauge
import ObeliskV6.Forms.BinaryForm

/-!
# Join: the invariants are the signatures of one remainder form

Lean core only. Joins `Obelisk.Primitives` (the invariants) to `ObeliskV6.Forms.BinaryForm`
(one symmetric binary form built from the two swaps of the harmonic quadruple).

**The stated choice of this join.** A point `p = (r, θ, h)` is read with a pair `(x, z)` of
rationals and `r ≥ 0`, `r² = x² + z²` (the dictionary of `Obelisk.Readings.MatrixChart`, with the
meridian `θ` carried along and not used). Its form is the remainder
`D(p) = ρ − hω`, `ρ = ½(I + xX + zZ)`, `ω = ½I` (`remainderAt`). The other choices are those of
`Forms.HarmonicQuadruple` and `Forms.BinaryForm`.

**What this proves, and what it does not.** The locked predicates are definitions, and the
statements below are equivalences between them and signature conditions on `D(p)`, under the
chart above. The chart puts the shape in: `h` enters `D` linearly, as the weight of `ω`, and `r`
is the Euclidean length of `(x, z)`. Under that chart the boundary `r = 1 − h` is the rank-one
locus of the remainder; with another chart (say `t = (1 − h²)/2`) the same strata would be a
paraboloid and would not match the locked file. The chart is also partial over `ℚ`: a state with
`x² + z²` not a rational square is read by no point. `ChartForced.chart_forced` has closed the
forcing: a reading linear in `(r, d)`, respecting the signature predicates, commuting with the
swap and reading the axis `r = 0` as a multiple of `ω` is `(t, m) = k (d, r)` for some `k > 0`.

**Proved: under the chart, each invariant of `Obelisk/Primitives.lean` is equivalent to a
signature condition on `D(p)`.**
* `pointA_iff`: `p` is the point `A` (`r = 0`, `h = 1`) ⟺ `D(p)` is the zero form.
* `interior_iff`: `InInterior p` ⟺ `0 ≤ h` and `D(p)` is positive definite.
* `interface_iff`: `OnLateralInterface p` ⟺ `0 ≤ h`, `h ≤ 1` and `D(p)` has determinant zero and
  is not zero (rank one; `rank_one_psd`: it is then positive semidefinite, and a square `λℓ²`).
* `exterior_iff`: `IsExteriorSite p` ⟺ `0 ≤ h < 1` and `det D(p) ≤ 0`;
  `strict_exterior_iff`: off the boundary (`r > 1 − h`) ⟺ `D(p)` is indefinite.
* `inCone_iff`: `InCone p` ⟺ `0 ≤ h ≤ 1` and `D(p)` is positive semidefinite.
* `four_det_eq_detAt`: `4 det D(p)` is `MatrixChart.detAt p = (1 − h)² − r²`. So the reading of
  that module (positive semidefinite region, rank one boundary, `A` the zero matrix, one negative
  eigenvalue outside) is now proved, from the two swaps.

**The fourth invariant, two-setpoint admissibility.**
* `isCell_iff`: `IsCell p` ⟺ `0 ≤ h < 1`, `det D(p) ≤ 0`, and `ρ` is a state (positive
  semidefinite). The radial setpoint is admissible for every exterior site; the vertical one
  exactly when `ρ` is a state (`r ≤ 1`).
* `vertical_is_hmax`: the vertical setpoint `(r, 1 − r)` is the comparison at `h_max(ρ) = 1 − r`,
  the largest share of `ω` that leaves a positive remainder (`BinaryForm.remainder_psd_iff`); its
  remainder has determinant zero.
* `radial_is_level_boundary`: the radial setpoint `(1 − h, h)` is the boundary point at the
  cell's own level and meridian: its form, read with `((1 − h)/r)(x, z)`, has determinant zero.
* **The two contacts.** A root of `D(p)` gives a contact (`BinaryForm.contact`), read as the point
  `P = 2(p_x, p_z)` at height `h`. `contact_on_level`: `|P|² = (1 − h)²`, so every contact lies on
  `Γ₀` at the cell's height, the same circle as the radial setpoint. `contact_off_meridian`: for
  a strict exterior site no contact lies in the cell's own meridian (`P` is never `k(x, z)` with
  `k ≥ 0`). `contacts_straddle`: two distinct contacts satisfy `r(P₁ + P₂) = 2(1 − h)·R`, with
  `R = ((1 − h)/r)(x, z)` the radial setpoint: the contacts sit symmetrically on either side of
  it. `boundary_all_one`: on `Γ₀` every contact is the point itself, which is also its radial
  and its vertical setpoint.
* **The first attempt, and its boundary.** "A cell's two setpoints are its two contacts" is
  false. `cell_contacts_witness`: the cell `(x, z) = (1, 0)`, `h = 1/5` has radial setpoint
  `(4/5, 0)` at height `1/5`, vertical setpoint at height `0`, and contacts `(16/25, ±12/25)` at
  height `1/5`. The exact boundary is `boundary_all_one`: the four coincide exactly on `Γ₀`. The
  true statement is the one above: the radial setpoint is the midpoint direction of the two
  contacts on the cell's level circle, and the vertical setpoint is the comparison at `h_max`.

**Against the pairing space.** `Analysis.Substrate.PairingInvariants` reaches the same determinant
`(1 − h)² − r²` and the same cell condition from the pairing space of the Ising line; here they come
from the two swaps of the harmonic quadruple, with no fusion data, in core Lean. The contacts and
setpoints above are the "cell with its two setpoints as three operators" that module names next,
with the two contacts as the fourth and fifth.

**Two derivations, one boundary.** `Obelisk.ScaleGauge.contraction_invariant_is_cone` derives a
ray from invariance under rescaling about `A`. Here: `det_contract`: rescaling about `A` by `c`
multiplies `D` by `c` and its determinant by `c²`, so the zero set is rescaling-invariant;
`boundary_is_ray`: in each meridian that zero set is the graph of `φ(d) = d` (`d = 1 − h`, the
depth below `A`), and `φ` is `ScaleGauge.ContractionInvariant` with `φ 1 = 1`. The same ray, from
the sandwich side's data.

**Prior work.** Hermitian or real symmetric `2 × 2` forms as Minkowski space, with definite,
indefinite and degenerate forms as timelike, spacelike and null, and the Bloch ball as a slice of the
future cone, are classical (Penrose–Rindler, *Spinors and Space-Time*, vol. 1 (Cambridge University Press, 1984); Bengtsson–Życzkowski, *Geometry of Quantum States: An Introduction to Quantum Entanglement* (Cambridge University Press, 2nd ed. 2017); derived from operational axioms in Masanes–Mueller,
arXiv:1004.1483, New J. Phys. 13 (2011) 063001). This module adds the dictionary from the four
invariants of `Obelisk/Primitives.lean` to the signature strata of the remainder, and the contact
and setpoint statements.
-/
namespace ObeliskV6.Bridges.FormBoundary

open Obelisk
open ObeliskV6.Forms.BinaryForm
open ObeliskV6.Forms.BinaryForm.Form

variable {Θ : Type}

/-- The remainder form of a point read with `(x, z)`. -/
def remainderAt (p : Pt Rat Θ) (x z : Rat) : Form := remainder x z p.h

/-- The dictionary: `r ≥ 0` and `r² = x² + z²`. -/
def Reads (p : Pt Rat Θ) (x z : Rat) : Prop := 0 ≤ p.r ∧ p.r * p.r = x * x + z * z

theorem det_at (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    4 * (remainderAt p x z).det = (1 - p.h) * (1 - p.h) - p.r * p.r := by
  rw [remainderAt, four_det_remainder, hv.2]; grind

theorem four_det_eq_detAt (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    4 * (remainderAt p x z).det = Obelisk.Readings.MatrixChart.detAt p := by
  rw [det_at p x z hv]; simp only [Obelisk.Readings.MatrixChart.detAt]; grind

/-- For `a, b ≥ 0`: `a < b ⟺ a² < b²`. -/
theorem lt_iff_sq (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b := by
  constructor
  · intro h
    have := mul_pos' (b - a) (b + a) (by grind) (by grind)
    grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := Rat.mul_nonneg (show 0 ≤ a - b by grind) (show 0 ≤ a + b by grind)
    grind

theorem eq_iff_sq (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a * a = b * b := by
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 := (lt_iff_sq a b ha hb)
    have h2 := (lt_iff_sq b a hb ha)
    grind

theorem sq_zero (a : Rat) (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with e | e <;> exact e

/-! ## The invariants as cases of one form -/

theorem pointA_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    (p.r = 0 ∧ p.h = 1) ↔ (remainderAt p x z).IsZero := by
  obtain ⟨hr, hrr⟩ := hv
  simp only [IsZero, remainderAt, remainder]
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0] at hrr
    have a := sq_nn x; have b := sq_nn z
    have hx := sq_zero x (by grind); have hz := sq_zero z (by grind)
    refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := by grind
    have hz : z = 0 := by grind
    subst hx hz
    exact ⟨sq_zero _ (by grind), by grind⟩

theorem interior_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    InInterior p ↔ 0 ≤ p.h ∧ (remainderAt p x z).PosDef := by
  have hd := det_at p x z hv
  rw [posDef_iff]
  simp only [InInterior]
  have ht : (remainderAt p x z).t = (1 - p.h) / 2 := rfl
  rw [ht]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have := (lt_iff_sq p.r (1 - p.h) h2 (by grind)).mp h3
    refine ⟨h0, by grind, by grind⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by grind, hv.1, ?_⟩
    exact (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mpr (by grind)

theorem interface_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    OnLateralInterface p ↔
      0 ≤ p.h ∧ p.h ≤ 1 ∧ (remainderAt p x z).det = 0 ∧ ¬ (remainderAt p x z).IsZero := by
  have hd := det_at p x z hv
  have hA := pointA_iff p x z hv
  simp only [OnLateralInterface]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by grind, by rw [h2] at hd; grind, fun hz => ?_⟩
    have := hA.mpr hz; grind
  · rintro ⟨h0, h1, h2, h3⟩
    have e : p.r = 1 - p.h := (eq_iff_sq _ _ hv.1 (by grind)).mpr (by grind)
    refine ⟨h0, ?_, e⟩
    refine Classical.byContradiction fun hn => h3 (hA.mp ⟨by grind, by grind⟩)

/-- A rank-one remainder with `h ≤ 1` is positive semidefinite. -/
theorem rank_one_psd (p : Pt Rat Θ) (x z : Rat) (h1 : p.h ≤ 1) (hd : (remainderAt p x z).det = 0) :
    (remainderAt p x z).PSD := by
  rw [psd_iff]; refine ⟨?_, by rw [hd]; decide⟩
  show 0 ≤ (1 - p.h) / 2; grind

theorem exterior_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (remainderAt p x z).det ≤ 0 := by
  have hd := det_at p x z hv
  simp only [IsExteriorSite]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind))
    refine ⟨h0, h1, ?_⟩
    refine Classical.byContradiction fun hn => ?_
    have : p.r < 1 - p.h := this.mpr (by grind)
    grind
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, ?_⟩
    refine Classical.byContradiction fun hn => ?_
    have := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mp (by grind)
    grind

theorem strict_exterior_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) (h1 : p.h ≤ 1) :
    1 - p.h < p.r ↔ (remainderAt p x z).Indefinite := by
  have hd := det_at p x z hv
  rw [indefinite_iff]
  rw [lt_iff_sq _ _ (by grind) hv.1]
  grind

theorem inCone_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ (remainderAt p x z).PSD := by
  rw [remainderAt, remainder_psd_iff x z p.h p.r hv.1 hv.2]
  simp only [InCone]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by grind⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, hv.1, by grind⟩

/-- `ρ` is a state: the remainder at `h = 0` is positive semidefinite. -/
def StateOK (x z : Rat) : Prop := (remainder x z 0).PSD

theorem stateOK_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) : StateOK x z ↔ p.r ≤ 1 := by
  rw [StateOK, remainder_psd_iff x z 0 p.r hv.1 hv.2]; grind

/-- **Cells.** An exterior site is a cell exactly when `ρ` is a state. -/
theorem isCell_iff (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    IsCell p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (remainderAt p x z).det ≤ 0 ∧ StateOK x z := by
  rw [stateOK_iff p x z hv, IsCell, exterior_iff p x z hv]
  simp only [TwoSetpointAdmissible, InCone, radialSetpoint, verticalSetpoint]
  have := hv.1
  constructor
  · rintro ⟨⟨a, b, c⟩, _, ⟨_, _, _, d⟩⟩; exact ⟨a, b, c, by grind⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, b, c⟩, ⟨a, by grind, by grind, by grind⟩, ⟨by grind, by grind, this, by grind⟩⟩

/-- **The vertical setpoint is the comparison at `h_max = 1 − r`.** -/
theorem vertical_is_hmax (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    (verticalSetpoint p).h = 1 - p.r ∧ (verticalSetpoint p).r = p.r ∧
      (remainderAt (verticalSetpoint p) x z).det = 0 ∧
      (∀ h, (remainder x z h).PSD ↔ h ≤ (verticalSetpoint p).h) := by
  refine ⟨rfl, rfl, remainder_at_max x z p.r hv.2, fun h => ?_⟩
  exact remainder_psd_iff x z h p.r hv.1 hv.2

/-- **The radial setpoint is the boundary at the cell's own level and meridian.** -/
theorem radial_is_level_boundary (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) (hr : 0 < p.r)
    (h1 : p.h ≤ 1) :
    Reads (radialSetpoint p) ((1 - p.h) / p.r * x) ((1 - p.h) / p.r * z) ∧
      (remainderAt (radialSetpoint p) ((1 - p.h) / p.r * x) ((1 - p.h) / p.r * z)).det = 0 ∧
      (radialSetpoint p).h = p.h := by
  have hk : (1 - p.h) / p.r * p.r = 1 - p.h := by grind
  have rd : Reads (radialSetpoint p) ((1 - p.h) / p.r * x) ((1 - p.h) / p.r * z) := by
    refine ⟨?_, ?_⟩
    · show 0 ≤ 1 - p.h; grind
    · show (1 - p.h) * (1 - p.h) = _
      have := hv.2
      generalize (1 - p.h) / p.r = k at *
      rw [← hk]; grind
  refine ⟨rd, ?_, rfl⟩
  have := det_at _ _ _ rd
  have e : (radialSetpoint p).r = 1 - (radialSetpoint p).h := rfl
  rw [e] at this; grind

/-! ## The two contacts -/

/-- The contact of the root `(u, v)` of `D(p)`, read as a point of the plane at height `h`. -/
def contactPt (p : Pt Rat Θ) (x z u v : Rat) : Rat × Rat :=
  (2 * (contact (remainderAt p x z) u v).x, 2 * (contact (remainderAt p x z) u v).z)

/-- **Every contact is on `Γ₀` at the cell's height**, and pairs with `(x, z)` to `(1 − h)²`. -/
theorem contact_on_level (p : Pt Rat Θ) (x z u v : Rat) (he : u ≠ 0 ∨ v ≠ 0)
    (hr : (remainderAt p x z).val u v = 0) :
    (contactPt p x z u v).1 * (contactPt p x z u v).1 +
        (contactPt p x z u v).2 * (contactPt p x z u v).2 = (1 - p.h) * (1 - p.h) ∧
      x * (contactPt p x z u v).1 + z * (contactPt p x z u v).2 = (1 - p.h) * (1 - p.h) := by
  have c := (contact_circle (remainderAt p x z) u v he).2
  have d := root_contact (remainderAt p x z) u v he hr
  simp only [contactPt]
  have ht : (remainderAt p x z).t = (1 - p.h) / 2 := rfl
  have hx : (remainderAt p x z).x = x / 2 := rfl
  have hz : (remainderAt p x z).z = z / 2 := rfl
  rw [ht] at c d; rw [hx, hz] at d
  constructor <;> grind

/-- **No contact of a strict exterior site lies in its own meridian.** -/
theorem contact_off_meridian (p : Pt Rat Θ) (x z u v : Rat) (hv : Reads p x z) (h1 : p.h < 1)
    (hs : 1 - p.h < p.r) (he : u ≠ 0 ∨ v ≠ 0) (hr : (remainderAt p x z).val u v = 0) (k : Rat)
    (hk : 0 ≤ k) : contactPt p x z u v ≠ (k * x, k * z) := by
  intro e
  obtain ⟨c, d⟩ := contact_on_level p x z u v he hr
  rw [e] at c d
  simp only at c d
  have h2 := hv.2
  -- `k r² = (1 − h)²` and `k² r² = (1 − h)²`.
  have a : k * (p.r * p.r) = (1 - p.h) * (1 - p.h) := by rw [h2]; grind
  have b : k * k * (p.r * p.r) = (1 - p.h) * (1 - p.h) := by rw [h2]; grind
  have pos : 0 < (1 - p.h) * (1 - p.h) := mul_pos' _ _ (by grind) (by grind)
  have hr0 : 0 < p.r * p.r := mul_pos' _ _ (by grind) (by grind)
  have : k * (k - 1) * (p.r * p.r) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · rcases Rat.mul_eq_zero.mp e with e | e
    · subst e; grind
    · have : k = 1 := by grind
      subst this
      have := (lt_iff_sq (1 - p.h) p.r (by grind) hv.1).mp hs
      grind
  · grind

/-- **The two contacts straddle the radial setpoint.** `r(P₁ + P₂) = 2(1 − h)R`,
`R = ((1 − h)/r)(x, z)`. -/
theorem contacts_straddle (p : Pt Rat Θ) (x z u v u' v' : Rat) (hv : Reads p x z) (hr0 : 0 < p.r)
    (he : u ≠ 0 ∨ v ≠ 0) (he' : u' ≠ 0 ∨ v' ≠ 0)
    (hr : (remainderAt p x z).val u v = 0) (hr' : (remainderAt p x z).val u' v' = 0)
    (hne : contactPt p x z u v ≠ contactPt p x z u' v') :
    p.r * ((contactPt p x z u v).1 + (contactPt p x z u' v').1) =
        2 * (1 - p.h) * ((1 - p.h) / p.r * x) ∧
      p.r * ((contactPt p x z u v).2 + (contactPt p x z u' v').2) =
        2 * (1 - p.h) * ((1 - p.h) / p.r * z) := by
  obtain ⟨c1, d1⟩ := contact_on_level p x z u v he hr
  obtain ⟨c2, d2⟩ := contact_on_level p x z u' v' he' hr'
  generalize contactPt p x z u v = P at *
  generalize contactPt p x z u' v' = P' at *
  obtain ⟨P1, P2⟩ := P
  obtain ⟨Q1, Q2⟩ := P'
  simp only at *
  have hne' : P1 ≠ Q1 ∨ P2 ≠ Q2 := by
    refine Classical.byContradiction fun h => hne ?_
    have a : P1 = Q1 := Classical.byContradiction fun h' => h (Or.inl h')
    have b : P2 = Q2 := Classical.byContradiction fun h' => h (Or.inr h')
    rw [a, b]
  obtain ⟨s1, s2⟩ := contacts_sum x z (1 - p.h) P1 P2 Q1 Q2 c1 c2 d1 d2 hne'
  rw [← hv.2] at s1 s2
  have hne0 : p.r ≠ 0 := by grind
  have k : p.r * ((1 - p.h) / p.r) = 1 - p.h := mdc _ _ hne0
  constructor
  · apply mlc _ _ _ hne0
    have : p.r * (2 * (1 - p.h) * ((1 - p.h) / p.r * x)) =
        2 * (1 - p.h) * x * (p.r * ((1 - p.h) / p.r)) := by grind
    rw [this, k]; grind
  · apply mlc _ _ _ hne0
    have : p.r * (2 * (1 - p.h) * ((1 - p.h) / p.r * z)) =
        2 * (1 - p.h) * z * (p.r * ((1 - p.h) / p.r)) := by grind
    rw [this, k]; grind

/-- **On `Γ₀` the four points are one.** Every contact of a boundary point is the point itself,
which is also its radial and its vertical setpoint. -/
theorem boundary_all_one (p : Pt Rat Θ) (x z u v : Rat) (hv : Reads p x z) (hb : p.r = 1 - p.h)
    (he : u ≠ 0 ∨ v ≠ 0) (hr : (remainderAt p x z).val u v = 0) :
    contactPt p x z u v = (x, z) ∧ radialSetpoint p = p ∧ verticalSetpoint p = p := by
  obtain ⟨c, d⟩ := contact_on_level p x z u v he hr
  have h2 := hv.2
  refine ⟨?_, ?_, ?_⟩
  · generalize contactPt p x z u v = P at *
    obtain ⟨P1, P2⟩ := P
    simp only at c d
    have s : (P1 - x) * (P1 - x) + (P2 - z) * (P2 - z) = 0 := by rw [← hb] at c d; grind
    have a := sq_nn (P1 - x); have b := sq_nn (P2 - z)
    have e1 := sq_zero (P1 - x) (by grind)
    have e2 := sq_zero (P2 - z) (by grind)
    simp only [Prod.mk.injEq]; exact ⟨by grind, by grind⟩
  · simp only [radialSetpoint]; rw [← hb]
  · simp only [verticalSetpoint]; rw [show 1 - p.r = p.h by grind]

/-- **The first attempt fails.** The cell `(x, z) = (1, 0)`, `h = 1/5`: radial setpoint
`(4/5, 0)` at height `1/5`, vertical setpoint at height `0`, contacts `(16/25, ±12/25)` at height
`1/5`, from the roots `(1, −2)` and `(2, −1)`. -/
theorem cell_contacts_witness :
    let p : Pt Rat Unit := ⟨1, (), 1 / 5⟩
    Reads p 1 0 ∧ IsCell p ∧ radialSetpoint p = ⟨4 / 5, (), 1 / 5⟩ ∧
      verticalSetpoint p = ⟨1, (), 0⟩ ∧
      (remainderAt p 1 0).val 1 (-2) = 0 ∧ (remainderAt p 1 0).val 2 (-1) = 0 ∧
      contactPt p 1 0 1 (-2) = (16 / 25, 12 / 25) ∧ contactPt p 1 0 2 (-1) = (16 / 25, -12 / 25) := by
  intro p
  refine ⟨⟨by grind, by grind⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p, IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
      verticalSetpoint]
    grind
  · simp only [p, radialSetpoint, Pt.mk.injEq]; grind
  · simp only [p, verticalSetpoint, Pt.mk.injEq]; grind
  · simp only [p, remainderAt, remainder, val]; grind
  · simp only [p, remainderAt, remainder, val]; grind
  · simp only [p, contactPt, contact, remainderAt, remainder, Prod.mk.injEq]; grind
  · simp only [p, contactPt, contact, remainderAt, remainder, Prod.mk.injEq]; grind

/-! ## Two derivations, one boundary -/

/-- Rescaling about `A` by `c` multiplies the remainder by `c` and its determinant by `c²`. -/
theorem det_contract (c : Rat) (p : Pt Rat Θ) (x z : Rat) :
    remainderAt (contract c p) (c * x) (c * z) =
        ⟨c * (remainderAt p x z).t, c * (remainderAt p x z).x, c * (remainderAt p x z).z⟩ ∧
      (remainderAt (contract c p) (c * x) (c * z)).det = c * c * (remainderAt p x z).det := by
  simp only [remainderAt, remainder, contract, det, Form.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind⟩, by grind⟩

theorem reads_contract (c : Rat) (hc : 0 ≤ c) (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    Reads (contract c p) (c * x) (c * z) := by
  refine ⟨Rat.mul_nonneg hc hv.1, ?_⟩
  show c * p.r * (c * p.r) = _
  have := hv.2; grind

/-- **The zero set is the ray `φ(d) = d`.** At depth `d = 1 − h ≥ 0`, `det D(p) = 0` exactly when
`r = φ(d)`, and `φ` is invariant under every rescaling toward `A`. -/
theorem boundary_is_ray (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) (h1 : p.h ≤ 1) :
    ((remainderAt p x z).det = 0 ↔ p.r = (fun d : Rat => d) (1 - p.h)) ∧
      ScaleGauge.ContractionInvariant (fun d : Rat => d) := by
  refine ⟨?_, fun c d _ _ _ _ => rfl⟩
  have hd := det_at p x z hv
  rw [eq_iff_sq _ _ hv.1 (by grind)]
  grind

end ObeliskV6.Bridges.FormBoundary
