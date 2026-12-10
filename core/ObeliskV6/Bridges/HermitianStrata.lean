import ObeliskV6.Bridges.HermitianBoundary
import ObeliskV6.Bridges.LorentzCone

/-!
# Join: the locked invariants as signature conditions on the Hermitian remainder

Lean core only, over `ℚ` and `ℚ(i)`. `Bridges.HermitianBoundary` read the invariants with
`(x, y, z)` and stated, for the Hermitian remainder `D = ρ − hω`, the cone (`inCone_iff`, positive
semidefinite) and the cells (`isCell_iff`, the Bloch ball); its `interior_iff`, `boundary_iff`,
`exterior_iff` relate the sign of the number `(1 − h)² − r²` to `r` against `1 − h`. Here the
other three invariants are stated about the Hermitian form itself, as in the real slice
(`Bridges.FormBoundary`), through `Forms.Hermitian.psd_iff`, `LorentzCone.timelike_iff_posDef` and
`LorentzCone.spacelike_iff`. The chart is the stated choice of `HermitianBoundary` (`Reads3`).

* `interior_iff`: `InInterior p` ⟺ `0 ≤ h` and `D` is positive definite.
* `interface_iff`: `OnLateralInterface p` ⟺ `0 ≤ h ≤ 1`, `det D = 0` and `D ≠ 0` (rank one);
  `interface_square`: then `D` is `w w†` up to a positive factor (`Hermitian.rank_one_outer`)
  whenever `t + z ≠ 0` (else `D` is the projector onto the second axis, also rank one).
* `exterior_iff`: `IsExteriorSite p` ⟺ `0 ≤ h < 1` and `det D ≤ 0`;
  `strict_exterior_iff`: off the boundary (`r > 1 − h`) ⟺ `D` takes both signs (indefinite).
So, under the chart, every invariant of `Obelisk/Primitives.lean` is equivalent to a signature
condition on one Hermitian form, in 3 + 1 as in the real slice. `Bridges.SpinFactor` proves the same
six biconditionals for every `n` with the spin factor's own positivity (`0 < t ∧ 0 < N`); its
`herm_three` carries the norm and positive semidefiniteness to the Hermitian matrix but not
positive definiteness, which is what `interior_iff` here states for the matrix.
-/
namespace ObeliskV6.Bridges.HermitianStrata

open Obelisk
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Forms.Gauss
open ObeliskV6.Bridges.HermitianBoundary (Reads3)
open ObeliskV6.Bridges.FormBoundary (lt_iff_sq eq_iff_sq sq_zero)

variable {Θ : Type}

/-- The entries of `D = ρ − hω`: `t = (1 − h)/2` and `(x, y, z)/2`. -/
def dT (h : Rat) : Rat := (1 - h) / 2

/-- `det D`, as the rational number `t² − (x² + y² + z²)/4`. -/
def detD (x y z h : Rat) : Rat :=
  dT h * dT h - (x / 2) * (x / 2) - (y / 2) * (y / 2) - (z / 2) * (z / 2)

theorem detD_eq (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    4 * detD x y z p.h = (1 - p.h) * (1 - p.h) - p.r * p.r := by
  simp only [detD, dT]; have := hv.2; grind

theorem interior_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    InInterior p ↔ 0 ≤ p.h ∧ ObeliskV6.Bridges.LorentzCone.PosDef (dT p.h) (x / 2) (y / 2) (z / 2) := by
  rw [ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef]
  have hd := detD_eq p x y z hv
  simp only [InInterior, detD] at hd ⊢
  simp only [dT] at hd ⊢
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have := (lt_iff_sq p.r (1 - p.h) h2 (by grind)).mp h3
    refine ⟨h0, by grind, by grind⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by grind, hv.1, ?_⟩
    exact (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mpr (by grind)

/-- `D` is the zero form exactly at `A`. -/
def IsZeroD (x y z h : Rat) : Prop := dT h = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0

theorem interface_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    OnLateralInterface p ↔
      0 ≤ p.h ∧ p.h ≤ 1 ∧ detD x y z p.h = 0 ∧ ¬ IsZeroD x y z p.h := by
  have hd := detD_eq p x y z hv
  have hA := ObeliskV6.Bridges.HermitianBoundary.pointA_iff p x y z hv
  simp only [OnLateralInterface, IsZeroD, dT]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by grind, by rw [h2] at hd; grind, fun hz => ?_⟩
    have := hA.mpr ⟨by grind, hz.2⟩; grind
  · rintro ⟨h0, h1, h2, h3⟩
    have e : p.r = 1 - p.h := (eq_iff_sq _ _ hv.1 (by grind)).mpr (by grind)
    refine ⟨h0, ?_, e⟩
    refine Classical.byContradiction fun hn => h3 ?_
    have := hA.mp ⟨by grind, by grind⟩
    exact ⟨by grind, this.2⟩

/-- On the interface `D` is `w w†` up to the factor `1/(t + z)`. -/
theorem interface_square (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z)
    (hi : OnLateralInterface p) (hp : dT p.h + z / 2 ≠ 0) :
    herm (dT p.h) (x / 2) (y / 2) (z / 2) =
      smulM (rq (1 / (dT p.h + z / 2))) (outer (rq (dT p.h + z / 2)) ⟨x / 2, y / 2⟩) := by
  have h := ((interface_iff p x y z hv).mp hi).2.2.1
  simp only [detD] at h
  exact rank_one_outer _ _ _ _ h hp

theorem exterior_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) :
    IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ detD x y z p.h ≤ 0 := by
  have hd := detD_eq p x y z hv
  simp only [IsExteriorSite]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, Classical.byContradiction fun hn => ?_⟩
    have : p.r < 1 - p.h := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mpr (by grind)
    grind
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, Classical.byContradiction fun hn => ?_⟩
    have := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mp (by grind)
    grind

theorem strict_exterior_iff (p : Pt Rat Θ) (x y z : Rat) (hv : Reads3 p x y z) (h1 : p.h ≤ 1) :
    1 - p.h < p.r ↔
      ((∃ a b c d, 0 < hval (dT p.h) (x / 2) (y / 2) (z / 2) a b c d) ∧
        (∃ a b c d, hval (dT p.h) (x / 2) (y / 2) (z / 2) a b c d < 0)) := by
  rw [ObeliskV6.Bridges.LorentzCone.spacelike_iff]
  have hd := detD_eq p x y z hv
  simp only [detD] at hd
  rw [lt_iff_sq _ _ (by grind) hv.1]
  grind

end ObeliskV6.Bridges.HermitianStrata
