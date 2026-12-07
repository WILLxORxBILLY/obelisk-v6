import Obelisk.Contraction

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/BlochHalfBall.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds the qubit reading of a cell (Bloch radius, ±D) and squared distance. -/

/-!
# The Bloch half-ball: the `(r, D)` algebra of the qubit reading of a cell

A reading, not a primitive and not a choice. Under the Archimedes chart a cell is read as a qubit
state: Bloch length `r`, axial component `±D` with `D = 1 - h`. Whether the program adopts this
reading, or the rival reading in which the interior points are the states, is open
(`decisions.md`, items 6 and 19). Nothing here derives the reading from the primitives.

Source. This ports the `(r, D)` part of obelisk-v3 `lean/Lenses/QubitChart.lean` at
`60077f138e0fb75b26fc4d6f2fd8c9fb764306e5` onto v5's definitions:
`transverseSq_eq_departure_mul` is v3's `represents_transverseSq_departure`,
`setpoints_carry_diagonal_states` is `dephase_represents_radialSetpoint` with
`diagonal_represents_verticalSetpoint`, and `contract_scales_bloch` is `scale_represents_contract`.
v3 used the northern branch `z = D` only; here both signs are allowed, which is the fold.

What the representation leaves out (as in v3):

* `BlochFor p nx ny nz` is a relation, not a map. It fixes `nz = ±D` and `nx² + ny² + nz² = r²`
  and never mentions `θ`: every vector on the circle at that height is related to `p`. It does
  not tell `r` from `-r`, and it also relates sites above `A` (`h > 1`). So the chart as a map,
  its inverse, and its being a bijection up to sets of zero volume are NOT stated here.
* `nx² + ny²` is read as `4|ρ₀₁|²` and scaling by `c` as depolarizing. These are readings of
  Bloch vectors; no matrix or complex number appears.
* The ring is arbitrary and the only instance used is `Rat`. Over `Rat` not every cell has a
  related vector: the cell `(r, h) = (1, 1/2)` needs `nx² + ny² = 3/4`, which no two rationals give.

Several statements are short consequences of existing v5 theorems, restated in the reading's
terms: `transverseSq_eq_departure_mul` is half of `Geometry.sqDistApex_setpoint_diff` and is
`ArchimedesChart.chart_distance`; `cell_iff_in_ball_off_equator` restates
`VolumeLaws.cell_iff_archimedes_disk` and `ArchimedesChart.chart_in_half_ball`;
`contract_scales_bloch` combines `Contraction.contract_D` and
`Contraction.contract_scales_sq_dist_to_apex`.

The measure statement, that Hilbert–Schmidt-random qubit states land uniformly on the cells two to
one, is a hand proof in spherical coordinates with README §5's factorization
(`reviews/research-frontiers/bloch-half-ball.md`).
-/
namespace Obelisk.BlochHalfBall

open Obelisk
open Lean.Grind

section Reading

variable {α : Type} {Θ : Type} [CommRing α]

/-- `(nx, ny, nz)` is related to the site `p`: its axial component is `±(1 - h)` and its squared
length is `r²`. The relation ignores `θ` and the sign of `r`. -/
def BlochFor (p : Pt α Θ) (nx ny nz : α) : Prop :=
  (nz = 1 - p.h ∨ nz = -(1 - p.h)) ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 = p.r ^ 2

end Reading

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- The transverse square, read as `4|ρ₀₁|²`, is the departure `d` times `r + (1 - h)`. So it
vanishes exactly where departure does (`coherence_zero_iff_interface`). Departure itself is not a
coherence measure: it is not monotone under incoherent operations
(`reviews/2026-12-05/seats/seat-02-report.md` §4). -/
theorem transverseSq_eq_departure_mul (p : Pt α Θ) (nx ny nz : α) (hb : BlochFor p nx ny nz) :
    nx ^ 2 + ny ^ 2 = departure p * (p.r + (1 - p.h)) := by
  obtain ⟨hz | hz, hn⟩ := hb <;> subst hz <;> simp only [departure] <;> grind

/-- Both setpoints are related to diagonal vectors. The radial setpoint is related to `(0, 0, nz)`,
the full dephasing of the vector at `p`. The vertical setpoint is related to `(0, 0, r)`: that half
holds for every site, and it is the diagonal vector of the same length as the one at `p` because
`hb` makes `r` that length. -/
theorem setpoints_carry_diagonal_states (p : Pt α Θ) (nx ny nz : α) (hb : BlochFor p nx ny nz) :
    BlochFor (radialSetpoint p) 0 0 nz ∧ BlochFor (verticalSetpoint p) 0 0 p.r := by
  obtain ⟨hz | hz, -⟩ := hb <;> subst hz <;>
    simp only [BlochFor, radialSetpoint, verticalSetpoint] <;> grind

/-- Scaling the vector by `c` is consistent with the contraction `T_c`: if `n` is related to `p`
then `c·n` is related to `T_c p`. Because the relation sees only `|n|` and `|nz|`, the same holds
for depolarizing followed by any turn about the axis, and for some maps that are not channels.
With `0 < c ≤ 1`, where `T_c` keeps cells cells (`Contraction`), `n ↦ c·n` is the depolarizing
channel; in other readings of 45° the contraction is not depolarizing (seat 2 §4). -/
theorem contract_scales_bloch (c : α) (p : Pt α Θ) (nx ny nz : α) (hb : BlochFor p nx ny nz) :
    BlochFor (contract c p) (c * nx) (c * ny) (c * nz) := by
  obtain ⟨hz | hz, hn⟩ := hb <;> subst hz <;> simp only [BlochFor, contract] <;> grind

end Algebra

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- For nonnegative `a, b`: `a ≤ b` exactly when `a² ≤ b²`. -/
private theorem le_iff_sq_le (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a ^ 2 ≤ b ^ 2 := by
  constructor
  · intro hab
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hab ha
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hab hb
    grind
  · intro hsq
    apply Classical.byContradiction
    intro hlt
    have hba : b < a := by grind
    have hapos : 0 < a := by grind
    have h1 := scale_lt a b a hapos hba
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hba) hb
    grind

/-- On a cell, the transverse square vanishes exactly on the lateral interface: `Γ₀` is where the
related vectors are diagonal (coherence-free). -/
theorem coherence_zero_iff_interface (p : Pt α Θ) (hp : IsCell p) (nx ny nz : α)
    (hb : BlochFor p nx ny nz) : nx ^ 2 + ny ^ 2 = 0 ↔ OnLateralInterface p := by
  have hc := transverseSq_eq_departure_mul p nx ny nz hb
  have hd := departure_bounds p hp
  have hdom := (isCell_iff_inCellDomain p).mp hp
  simp only [InCellDomain] at hdom
  have hs : 0 < p.r + (1 - p.h) := by grind
  constructor
  · intro h0
    have hd0 : departure p = 0 := by
      apply Classical.byContradiction
      intro hne
      have := OrderedRing.mul_pos (show 0 < departure p by grind) hs
      grind
    simp only [OnLateralInterface, departure] at *
    grind
  · intro hi
    simp only [OnLateralInterface, departure] at hi hc
    rw [hc]
    grind

/-- Relation form of "the cells are the Bloch ball off its equator". For a site at or below the
height of `A` with `r ≥ 0`, and any vector related to it: the site is a cell exactly when the
vector lies in the closed unit ball and off the plane `nz = 0`. No map is constructed, and over
`Rat` a cell need not have a related vector (see the module header). -/
theorem cell_iff_in_ball_off_equator (p : Pt α Θ) (hr : 0 ≤ p.r) (hh : p.h ≤ 1) (nx ny nz : α)
    (hb : BlochFor p nx ny nz) : IsCell p ↔ (nz ≠ 0 ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 ≤ 1) := by
  rw [isCell_iff_inCellDomain]
  obtain ⟨hz, hn⟩ := hb
  have hzsq : nz ^ 2 = (1 - p.h) ^ 2 := by rcases hz with hz | hz <;> subst hz <;> grind
  have hu : 0 ≤ nx ^ 2 := OrderedRing.sq_nonneg
  have hw : 0 ≤ ny ^ 2 := OrderedRing.sq_nonneg
  have hD : 0 ≤ 1 - p.h := by grind
  have hsq : (1 - p.h) ^ 2 ≤ p.r ^ 2 := by
    rw [← hzsq, ← hn]
    grind
  have hDr : 1 - p.h ≤ p.r := (le_iff_sq_le (1 - p.h) p.r hD hr).mpr hsq
  have hr1 : p.r ≤ 1 ↔ p.r ^ 2 ≤ 1 := by
    have := le_iff_sq_le p.r 1 hr (by grind)
    grind
  simp only [InCellDomain]
  constructor
  · rintro ⟨-, hlt, -, hle⟩
    refine ⟨?_, by grind⟩
    intro hz0
    rcases hz with hz | hz <;> grind
  · rintro ⟨hz0, hle⟩
    refine ⟨by grind, ?_, hDr, by grind⟩
    rcases hz with hz | hz <;> grind

end Order

section Inhabitance

/-- Non-vacuity witness: the README reference cell `(r, h) = (3/4, 1/2)` is related to
`(1/2, 1/4, 1/2)`; its transverse square `5/16` equals `d · (r + (1 - h)) = 1/4 · 5/4`. -/
theorem blochFor_sampleCell :
    BlochFor sampleCell (1 / 2 : Rat) (1 / 4) (1 / 2) ∧ IsCell sampleCell := by
  refine ⟨?_, ?_⟩
  · simp only [BlochFor, sampleCell]; grind
  · simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
      verticalSetpoint, sampleCell]
    grind

end Inhabitance

end Obelisk.BlochHalfBall
