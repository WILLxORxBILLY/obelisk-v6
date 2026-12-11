import ObeliskV6.Analysis.NonlinearEquilibrium

/-! # Guard entries for `ObeliskV6.Analysis.NonlinearEquilibrium`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.NonlinearEquilibrium — `ObeliskV6/Analysis/NonlinearEquilibrium.lean` -/

/--
info: 'ObeliskV6.Analysis.NonlinearEquilibrium.area_second_variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.NonlinearEquilibrium.area_second_variation

/--
info: ObeliskV6.Analysis.NonlinearEquilibrium.area_second_variation {f f' : ℝ → ℝ} {f2 : ℝ} (hpos : ∀ (t : ℝ), 0 < f t)
  (hf : ∀ (t : ℝ), HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f2 0) (h0 : f' 0 = 0) :
  HasDerivAt (fun (t : ℝ) => -2 * f' t * (f t)⁻¹ ^ 3) (-2 * f2 / f 0 ^ 3) 0 ∧
    ∀ (t : ℝ), HasDerivAt (fun (s : ℝ) => (f s)⁻¹ ^ 2) (-2 * f' t * (f t)⁻¹ ^ 3) t
-/
#guard_msgs in
#check ObeliskV6.Analysis.NonlinearEquilibrium.area_second_variation

/--
info: 'ObeliskV6.Analysis.NonlinearEquilibrium.nonlinear_null_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.NonlinearEquilibrium.nonlinear_null_equation

/--
info: ObeliskV6.Analysis.NonlinearEquilibrium.nonlinear_null_equation {f0 f2 A0 A2 η ħ T : ℝ} (hf0 : 0 < f0) (hη : η ≠ 0)
  (hħ : ħ ≠ 0) (hA0 : A0 = f0⁻¹ ^ 2) (hA2 : A2 = -2 * f2 / f0 ^ 3)
  (clausius : ObeliskV6.Analysis.Information.EquilibriumCited.PointwiseClausius A0 A2 η ħ T) :
  f2 = Real.pi / (ħ * η) * T * f0
-/
#guard_msgs in
#check ObeliskV6.Analysis.NonlinearEquilibrium.nonlinear_null_equation

/--
info: 'ObeliskV6.Analysis.NonlinearEquilibrium.einstein_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.NonlinearEquilibrium.einstein_null

/--
info: ObeliskV6.Analysis.NonlinearEquilibrium.einstein_null {f0 f2 G ħ T : ℝ} (hG : G ≠ 0) (hħ : ħ ≠ 0)
  (h : f2 = Real.pi / (ħ * (1 / (4 * G * ħ))) * T * f0) : f2 = 4 * Real.pi * G * T * f0
-/
#guard_msgs in
#check ObeliskV6.Analysis.NonlinearEquilibrium.einstein_null

/--
info: 'ObeliskV6.Analysis.NonlinearEquilibrium.sgen_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.NonlinearEquilibrium.sgen_second_order

/--
info: ObeliskV6.Analysis.NonlinearEquilibrium.sgen_second_order.{u_1} {ι : Type u_1} [Fintype ι] {p σ : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hσ : ∀ (i : ι), 0 ≤ σ i) (htot : ∑ i : ι, σ i = ∑ i : ι, p i) (η N0 N1 : ℝ) :
  η * N1 + ObeliskV6.Analysis.Information.Shannon.ent σ - (η * N0 + ObeliskV6.Analysis.Information.Shannon.ent p) =
      η * (N1 - N0) +
          (ObeliskV6.Analysis.Information.FirstLaw.energy p σ - ObeliskV6.Analysis.Information.FirstLaw.energy p p) -
        ObeliskV6.Analysis.Information.Shannon.relEnt σ p ∧
    0 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt σ p
-/
#guard_msgs in
#check ObeliskV6.Analysis.NonlinearEquilibrium.sgen_second_order

/--
info: 'ObeliskV6.Analysis.NonlinearEquilibrium.sgen_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.NonlinearEquilibrium.sgen_max_iff

/--
info: ObeliskV6.Analysis.NonlinearEquilibrium.sgen_max_iff.{u_1} {ι : Type u_1} [Fintype ι] {p σ : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hσ : ∀ (i : ι), 0 ≤ σ i) (htot : ∑ i : ι, σ i = ∑ i : ι, p i) (η N0 N1 N2 : ℝ)
  (hbal :
    η * (N1 - N0 - N2) +
        (ObeliskV6.Analysis.Information.FirstLaw.energy p σ - ObeliskV6.Analysis.Information.FirstLaw.energy p p) =
      0) :
  (η * N1 + ObeliskV6.Analysis.Information.Shannon.ent σ - (η * N0 + ObeliskV6.Analysis.Information.Shannon.ent p) ≤ 0 ↔
      η * N2 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt σ p) ∧
    0 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt σ p
-/
#guard_msgs in
#check ObeliskV6.Analysis.NonlinearEquilibrium.sgen_max_iff
