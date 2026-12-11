import ObeliskV6.Analysis.Substrate.OperationalAffineModel
import ObeliskV6.Analysis.Substrate.PrimitivesBridge
import ObeliskV6.Bridges.ChartForced

/-!
# Join: the forced meridian chart on the reconstructed affine operational law

Mathlib + `Obelisk`. Joins `Bridges.ChartForced` (the conditions that force the meridian chart
`(r, 1 - h) ↦ k(1 - h, r)` on `Obelisk.Pt`), `Analysis.Substrate.PrimitivesBridge`
(`meridianField`), and `Analysis.Substrate.OperationalAffineModel`
(`AffineReciprocalModel.exists_quadraticLaw_geometry`).

**The stated choice.** On the law `J : QuadraticLaw (ℝ × V)` reconstructed from an
`AffineReciprocalModel V` with neutral preparation `c ∈ D.state` (`J.e = prepare c`,
`J.trace = LinearMap.fst ℝ ℝ V`), choosing normalized trace-zero meridian directions
`μ : MeridianDirections J Θ` identifies `p : Obelisk.Pt ℝ Θ` with
`meridianField J μ p = (1 - p.h) • J.e + p.r • μ.dir p.θ`.

**Proved.**
* `ptChart_cast`: casting `ChartForced.ptChart k p` (`p : Obelisk.Pt ℚ Θ`) to `ℝ × ℝ` gives
  `realChart (k : ℝ)` on the cast point `castPt p`.
* `realChart_residual`: `(realChart k p).1 = k * J.trace (meridianField J μ p)` and
  `(realChart k p).1 ^ 2 - (realChart k p).2 ^ 2 = k ^ 2 * J.norm (meridianField J μ p)`.
* `operational_meridian_geometry`: for every finite-dimensional `D : AffineReciprocalModel V`, the
  reconstructed `(c, J)` and any `μ : MeridianDirections J Θ` read the `h = 0` affine slice
  `c + r • (μ.dir θ).2` directly (`∈ D.state ↔ r ^ 2 ≤ 1`, `∈ D.state.extremePoints ℝ ↔ r ^ 2 = 1`)
  and identify `Obelisk.InCone p` (`0 ≤ p.h`, `0 ≤ p.r`) with membership of `meridianField J μ p`
  in `D.preparationCone`, with `Obelisk.OnLateralInterface p` landing on the null boundary
  `J.norm = 0` of `D.preparationCone`.
-/

namespace Obelisk.Substrate

open Obelisk.Substrate.Operational
open ObeliskV6.Bridges.ChartForced

noncomputable section

/-- Real meridian chart `(r, θ, h) ↦ (k(1 - h), k r)`. -/
def realChart {Θ : Type} (k : ℝ) (p : Obelisk.Pt ℝ Θ) : ℝ × ℝ :=
  (k * (1 - p.h), k * p.r)

/-- Cast a rational invariant point `Obelisk.Pt ℚ Θ` to `Obelisk.Pt ℝ Θ`. -/
def castPt {Θ : Type} (p : Obelisk.Pt ℚ Θ) : Obelisk.Pt ℝ Θ :=
  ⟨(p.r : ℝ), p.θ, (p.h : ℝ)⟩

/-- Casting `ChartForced.ptChart` to `ℝ × ℝ` gives `realChart` on `castPt`. -/
theorem ptChart_cast {Θ : Type} (k : ℚ) (p : Obelisk.Pt ℚ Θ) :
    (((ptChart k p).1 : ℝ), ((ptChart k p).2 : ℝ)) = realChart (k : ℝ) (castPt p) := by
  simp only [ptChart, Chart, realChart, castPt]
  push_cast
  rfl

/-- `realChart` reads the trace and quadratic residual of `meridianField J μ p`. -/
theorem realChart_residual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : QuadraticLaw E) {Θ : Type} (μ : MeridianDirections J Θ)
    (k : ℝ) (p : Obelisk.Pt ℝ Θ) :
    (realChart k p).1 = k * J.trace (meridianField J μ p) ∧
      (realChart k p).1 ^ 2 - (realChart k p).2 ^ 2 =
        k ^ 2 * J.norm (meridianField J μ p) := by
  rw [trace_meridianField, Obelisk.ThreeOrders.x_eq, norm_meridianField]
  dsimp only [realChart]
  exact ⟨rfl, by ring⟩

/-- On the `h = 0` slice of a law with `J.e = prepare c` and `J.trace = fst`, `meridianField`
is `prepare (c + r • (μ.dir θ).2)`. -/
theorem prepare_meridianSlice {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : QuadraticLaw (ℝ × V)) (c : V) (he : J.e = prepare c)
    (htrace : J.trace = LinearMap.fst ℝ ℝ V)
    {Θ : Type} (μ : MeridianDirections J Θ) (r : ℝ) (θ : Θ) :
    prepare (c + r • (μ.dir θ).2) = meridianField J μ ⟨r, θ, 0⟩ := by
  have hfst : (μ.dir θ).1 = 0 := by
    have h0 := μ.trace_zero θ
    rwa [htrace, LinearMap.fst_apply] at h0
  rw [meridianField, he]
  ext
  · simp [prepare_apply, hfst]
  · simp [prepare_apply]

/-- **Operational affine reconstruction joined to `PrimitivesBridge` and `ChartForced`.**
From any finite-dimensional `D : AffineReciprocalModel V`, the reconstructed neutral state `c`
and law `J` identify the `h = 0` meridian slice with `r² ≤ 1` (states) and `r² = 1` (extreme
points), and match `Obelisk.InCone` and `Obelisk.OnLateralInterface` to `D.preparationCone` and
its `J.norm = 0` boundary. -/
theorem operational_meridian_geometry {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : AffineReciprocalModel V) :
    ∃ c : V, ∃ J : QuadraticLaw (ℝ × V),
      c ∈ D.state ∧ J.e = prepare c ∧ J.trace = LinearMap.fst ℝ ℝ V ∧ FormallyReal J ∧
      ∀ {Θ : Type} (μ : MeridianDirections J Θ),
        (∀ (r : ℝ) (θ : Θ),
          (c + r • (μ.dir θ).2 ∈ D.state ↔ r ^ 2 ≤ 1) ∧
          (c + r • (μ.dir θ).2 ∈ D.state.extremePoints ℝ ↔ r ^ 2 = 1)) ∧
        (∀ p : Obelisk.Pt ℝ Θ, 0 ≤ p.h → 0 ≤ p.r →
          (Obelisk.InCone p ↔ meridianField J μ p ∈ D.preparationCone)) ∧
        (∀ p : Obelisk.Pt ℝ Θ, Obelisk.OnLateralInterface p →
          meridianField J μ p ∈ D.preparationCone ∧
            (realChart 1 p).1 ^ 2 - (realChart 1 p).2 ^ 2 = 0) := by
  obtain ⟨c, J, hc, he, htrace, hfr, _, _, hstate, hpure, hcone, _⟩ :=
    D.exists_quadraticLaw_geometry
  refine ⟨c, J, hc, he, htrace, hfr, fun {Θ} μ => ⟨?_, ?_, ?_⟩⟩
  · intro r θ
    have hprep := prepare_meridianSlice J c he htrace μ r θ
    have hnorm : J.norm (meridianField J μ ⟨r, θ, 0⟩) = 1 - r ^ 2 := by
      simpa using norm_meridianField J μ ⟨r, θ, 0⟩
    constructor
    · rw [hstate, hprep, hnorm]
      constructor <;> intro h <;> linarith
    · rw [hpure, hprep, hnorm]
      constructor <;> intro h <;> linarith
  · intro p hh0 hr0
    rw [hcone]
    have hfst : (meridianField J μ p).1 = 1 - p.h := by
      have ht := trace_meridianField J μ p
      rwa [htrace, LinearMap.fst_apply, Obelisk.ThreeOrders.x_eq] at ht
    rw [hfst, norm_meridianField]
    simp only [Obelisk.InCone]
    constructor
    · rintro ⟨_, hh1, _, hr⟩
      exact ⟨by linarith, by nlinarith⟩
    · rintro ⟨hd0, hsq⟩
      refine ⟨hh0, by linarith, hr0, ?_⟩
      nlinarith
  · intro p hp
    obtain ⟨hh0, hh1, hr⟩ := hp
    have hmem : meridianField J μ p ∈ D.preparationCone := by
      rw [hcone]
      have hfst : (meridianField J μ p).1 = 1 - p.h := by
        have ht := trace_meridianField J μ p
        rwa [htrace, LinearMap.fst_apply, Obelisk.ThreeOrders.x_eq] at ht
      rw [hfst, norm_meridianField, hr]
      exact ⟨by linarith, by ring_nf; norm_num⟩
    refine ⟨hmem, ?_⟩
    rw [(realChart_residual J μ 1 p).2, (onLateralInterface_spectral J μ p ⟨hh0, hh1, hr⟩).2]
    ring

end
end Obelisk.Substrate
