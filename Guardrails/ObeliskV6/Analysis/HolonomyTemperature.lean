import ObeliskV6.Analysis.HolonomyTemperature

/-! # Guard entries for `ObeliskV6.Analysis.HolonomyTemperature`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.HolonomyTemperature — `ObeliskV6/Analysis/HolonomyTemperature.lean` -/

/--
info: def ObeliskV6.Analysis.HolonomyTemperature.sqP : ℝ → ℝ :=
fun (x : ℝ) => x / (x + 1 / x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.HolonomyTemperature.sqP

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.square_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.square_state

/--
info: ObeliskV6.Analysis.HolonomyTemperature.square_state {x : ℝ} (hx : 0 < x) :
  ObeliskV6.Analysis.HolonomyTemperature.sqP x = x ^ 2 / (1 + x ^ 2) ∧
    1 - ObeliskV6.Analysis.HolonomyTemperature.sqP x = 1 / (1 + x ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.square_state

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.square_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.square_odds

/--
info: ObeliskV6.Analysis.HolonomyTemperature.square_odds {x : ℝ} (hx : 0 < x) :
  ObeliskV6.Analysis.HolonomyTemperature.sqP x / (1 - ObeliskV6.Analysis.HolonomyTemperature.sqP x) = x ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.square_odds

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.square_bloch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.square_bloch

/--
info: ObeliskV6.Analysis.HolonomyTemperature.square_bloch {x : ℝ} (hx : 0 < x) :
  2 * ObeliskV6.Analysis.HolonomyTemperature.sqP x - 1 = (x ^ 2 - 1) / (x ^ 2 + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.square_bloch

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.square_logOdds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.square_logOdds

/--
info: ObeliskV6.Analysis.HolonomyTemperature.square_logOdds {x : ℝ} (hx : 0 < x) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * ObeliskV6.Analysis.HolonomyTemperature.sqP x - 1) =
    2 * Real.log x
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.square_logOdds

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.bw_iff_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.bw_iff_cross_ratio

/--
info: ObeliskV6.Analysis.HolonomyTemperature.bw_iff_cross_ratio {x : ℝ} (hx : 1 ≤ x) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * ObeliskV6.Analysis.HolonomyTemperature.sqP x - 1) =
      2 * Real.pi ↔
    x = Real.exp Real.pi
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.bw_iff_cross_ratio

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square

/--
info: ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {x Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-(2 * Real.log x) * H i) / Z)
  (hq : ∑ i : ι, q i = 0) (hN : HasDerivAt N δN 0) :
  HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) 0 0 ↔
    η * δN = -(2 * Real.log x * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square

/--
info: 'ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square_bw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square_bw

/--
info: ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square_bw.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-(2 * Real.log (Real.exp Real.pi)) * H i) / Z)
  (hq : ∑ i : ι, q i = 0) (hN : HasDerivAt N δN 0)
  (h0 : HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) 0 0) :
  η * δN = -(2 * Real.pi * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.HolonomyTemperature.equilibrium_square_bw
