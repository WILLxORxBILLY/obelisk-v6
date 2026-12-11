import ObeliskV6.Analysis.Information.EquilibriumCited

/-! # Guard entries for `ObeliskV6.Analysis.Information.EquilibriumCited`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.EquilibriumCited — `ObeliskV6/Analysis/Information/EquilibriumCited.lean` -/

/--
info: def ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi.{u_1} : {ι : Type u_1} →
  [Fintype ι] → (ι → ℝ) → (ι → ℝ) → Prop :=
fun {ι : Type u_1} [Fintype ι] (p H : ι → ℝ) =>
  ∃ (Z : ℝ), 0 < Z ∧ ∑ i : ι, p i = 1 ∧ ∀ (i : ι), p i = Real.exp (-(2 * Real.pi) * H i) / Z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi

/--
info: def ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement : (ℝ → ℝ) → Prop :=
fun (Sgen : ℝ → ℝ) => HasDerivAt Sgen 0 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement

/--
info: def ObeliskV6.Analysis.Information.EquilibriumCited.PointwiseClausius : ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
fun (A0 A2 η ħ T : ℝ) => -η * A2 = 2 * Real.pi / ħ * T * A0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EquilibriumCited.PointwiseClausius
