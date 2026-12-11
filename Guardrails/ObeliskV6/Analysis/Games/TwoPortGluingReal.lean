import ObeliskV6.Analysis.Games.TwoPortGluingReal

/-! # Guard entries for `ObeliskV6.Analysis.Games.TwoPortGluingReal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.TwoPortGluingReal — `ObeliskV6/Analysis/Games/TwoPortGluingReal.lean` -/

/--
info: def ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR : ℝ → ℝ :=
fun (c : ℝ) => (1 - c) / (1 + c)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR

/--
info: 'ObeliskV6.Analysis.Games.TwoPortGluingReal.sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.TwoPortGluingReal.sq_iff

/--
info: ObeliskV6.Analysis.Games.TwoPortGluingReal.sq_iff {c : ℝ} (h : -1 < c) : (1 + c) * (1 + c) = 2 ↔ c = √2 - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.TwoPortGluingReal.sq_iff

/--
info: 'ObeliskV6.Analysis.Games.TwoPortGluingReal.selfdual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.TwoPortGluingReal.selfdual_iff

/--
info: ObeliskV6.Analysis.Games.TwoPortGluingReal.selfdual_iff {c : ℝ} (h : -1 < c) :
  ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR c = c ↔ c = √2 - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.TwoPortGluingReal.selfdual_iff

/--
info: 'ObeliskV6.Analysis.Games.TwoPortGluingReal.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.TwoPortGluingReal.balanced_iff

/--
info: ObeliskV6.Analysis.Games.TwoPortGluingReal.balanced_iff {c : ℝ} (h : -1 < c) : 2 / (1 + c) = 1 + c ↔ c = √2 - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.TwoPortGluingReal.balanced_iff

/--
info: 'ObeliskV6.Analysis.Games.TwoPortGluingReal.half_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.TwoPortGluingReal.half_bit

/--
info: ObeliskV6.Analysis.Games.TwoPortGluingReal.half_bit :
  Real.logb 2 (1 + (√2 - 1)) = 1 / 2 ∧ Real.logb 2 (2 / (1 + (√2 - 1))) = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.TwoPortGluingReal.half_bit

/--
info: 'ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR_rat

/--
info: ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR_rat (c : ℚ) :
  ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR (↑c : ℝ) = (↑(ObeliskV6.Bridges.Games.TwoPortGluing.dual c) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.TwoPortGluingReal.dualR_rat
