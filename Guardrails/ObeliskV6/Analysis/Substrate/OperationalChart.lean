import ObeliskV6.Analysis.Substrate.OperationalChart

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalChart`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalChart — `ObeliskV6/Analysis/Substrate/OperationalChart.lean` -/

/--
info: def Obelisk.Substrate.realChart : {Θ : Type} → ℝ → Obelisk.Pt ℝ Θ → ℝ × ℝ :=
fun {Θ : Type} (k : ℝ) (p : Obelisk.Pt ℝ Θ) => (k * (1 - p.h), k * p.r)
-/
#guard_msgs in
#print Obelisk.Substrate.realChart

/--
info: def Obelisk.Substrate.castPt : {Θ : Type} → Obelisk.Pt ℚ Θ → Obelisk.Pt ℝ Θ :=
fun {Θ : Type} (p : Obelisk.Pt ℚ Θ) => { r := (↑p.r : ℝ), θ := p.θ, h := (↑p.h : ℝ) }
-/
#guard_msgs in
#print Obelisk.Substrate.castPt

/--
info: 'Obelisk.Substrate.ptChart_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ptChart_cast

/--
info: Obelisk.Substrate.ptChart_cast {Θ : Type} (k : ℚ) (p : Obelisk.Pt ℚ Θ) :
  ((↑(ObeliskV6.Bridges.ChartForced.ptChart k p).1 : ℝ), (↑(ObeliskV6.Bridges.ChartForced.ptChart k p).2 : ℝ)) =
    Obelisk.Substrate.realChart (↑k : ℝ) (Obelisk.Substrate.castPt p)
-/
#guard_msgs in
#check Obelisk.Substrate.ptChart_cast

/--
info: 'Obelisk.Substrate.realChart_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.realChart_residual

/--
info: Obelisk.Substrate.realChart_residual.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (k : ℝ)
  (p : Obelisk.Pt ℝ Θ) :
  (Obelisk.Substrate.realChart k p).1 = k * (J.trace : E → ℝ) (Obelisk.Substrate.meridianField J μ p) ∧
    (Obelisk.Substrate.realChart k p).1 ^ 2 - (Obelisk.Substrate.realChart k p).2 ^ 2 =
      k ^ 2 * J.norm (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.realChart_residual

/--
info: 'Obelisk.Substrate.prepare_meridianSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.prepare_meridianSlice

/--
info: Obelisk.Substrate.prepare_meridianSlice.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)) (c : V)
  (he : J.e = (Obelisk.Substrate.Operational.prepare : V → ℝ × V) c) (htrace : J.trace = LinearMap.fst ℝ ℝ V) {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections J Θ) (r : ℝ) (θ : Θ) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) (c + r • (μ.dir θ).2) =
    Obelisk.Substrate.meridianField J μ { r := r, θ := θ, h := 0 }
-/
#guard_msgs in
#check Obelisk.Substrate.prepare_meridianSlice

/--
info: 'Obelisk.Substrate.operational_meridian_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.operational_meridian_geometry

/--
info: Obelisk.Substrate.operational_meridian_geometry.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) :
  ∃ (c : V) (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    c ∈ D.state ∧
      J.e = (Obelisk.Substrate.Operational.prepare : V → ℝ × V) c ∧
        J.trace = LinearMap.fst ℝ ℝ V ∧
          Obelisk.Substrate.FormallyReal J ∧
            ∀ {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ),
              (∀ (r : ℝ) (θ : Θ),
                  (c + r • (μ.dir θ).2 ∈ D.state ↔ r ^ 2 ≤ 1) ∧
                    (c + r • (μ.dir θ).2 ∈ Set.extremePoints ℝ D.state ↔ r ^ 2 = 1)) ∧
                (∀ (p : Obelisk.Pt ℝ Θ),
                    0 ≤ p.h →
                      0 ≤ p.r → (Obelisk.InCone p ↔ Obelisk.Substrate.meridianField J μ p ∈ D.preparationCone)) ∧
                  ∀ (p : Obelisk.Pt ℝ Θ),
                    Obelisk.OnLateralInterface p →
                      Obelisk.Substrate.meridianField J μ p ∈ D.preparationCone ∧
                        (Obelisk.Substrate.realChart 1 p).1 ^ 2 - (Obelisk.Substrate.realChart 1 p).2 ^ 2 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.operational_meridian_geometry
