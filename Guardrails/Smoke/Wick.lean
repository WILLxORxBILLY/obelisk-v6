import Smoke.Wick

/-! # Guard entries for `Smoke.Wick`. See `Guardrails.lean` for the rules. -/

/-- info: 'ObeliskV6.Smoke.exp_pos_smoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ObeliskV6.Smoke.exp_pos_smoke

/-- info: ObeliskV6.Smoke.exp_pos_smoke (x : ℝ) : 0 < Real.exp x -/
#guard_msgs in #check ObeliskV6.Smoke.exp_pos_smoke
