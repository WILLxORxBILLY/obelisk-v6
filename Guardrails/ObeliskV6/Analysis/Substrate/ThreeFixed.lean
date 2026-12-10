import ObeliskV6.Analysis.Substrate.ThreeFixed

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.ThreeFixed`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.ThreeFixed — `ObeliskV6/Analysis/Substrate/ThreeFixed.lean` -/

/--
info: 'ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes

/--
info: ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes (n : ℕ) (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) :
  ∃ (v : Fin n → ℝ), v ≠ 0 ∧ ∃ (l : ℝ), A.mulVec v = l • v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.ThreeFixed.odd_fixes

/--
info: 'ObeliskV6.Analysis.Substrate.ThreeFixed.three_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.ThreeFixed.three_fixes

/--
info: ObeliskV6.Analysis.Substrate.ThreeFixed.three_fixes (A : Matrix (Fin 3) (Fin 3) ℝ) :
  ∃ (v : Fin 3 → ℝ), v ≠ 0 ∧ ∃ (l : ℝ), A.mulVec v = l • v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.ThreeFixed.three_fixes
