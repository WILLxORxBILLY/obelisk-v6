import ObeliskV6.Analysis.Games.CouplingValue

/-! # Guard entries for `ObeliskV6.Analysis.Games.CouplingValue`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.CouplingValue — `ObeliskV6/Analysis/Games/CouplingValue.lean` -/

/--
info: def ObeliskV6.Analysis.Games.couplingLaw : ℝ → Fin 2 × Fin 2 → ℝ :=
fun (β : ℝ) (z : Fin 2 × Fin 2) => (1 + if z.1 = z.2 then β else -β) / 4
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.couplingLaw

/--
info: 'ObeliskV6.Analysis.Games.couplingLaw_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.couplingLaw_pos

/--
info: ObeliskV6.Analysis.Games.couplingLaw_pos (β : ℝ) (h1 : β < 1) (h2 : -1 < β) (z : Fin 2 × Fin 2) :
  0 < ObeliskV6.Analysis.Games.couplingLaw β z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.couplingLaw_pos

/--
info: 'ObeliskV6.Analysis.Games.couplingLaw_grand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.couplingLaw_grand

/--
info: ObeliskV6.Analysis.Games.couplingLaw_grand (β : ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand (ObeliskV6.Analysis.Games.couplingLaw β) = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.couplingLaw_grand

/--
info: 'ObeliskV6.Analysis.Games.coupling_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.coupling_value

/--
info: ObeliskV6.Analysis.Games.coupling_value (β : ℝ) (h1 : β < 1) (h2 : -1 < β) (o : Fin 2 → ℝ)
  (ho : ∀ (i : Fin 2), 0 < o i) :
  ObeliskV6.Analysis.Games.informedGrowth (ObeliskV6.Analysis.Games.couplingLaw β) o -
      ObeliskV6.Analysis.Games.growth
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.couplingLaw β)) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.couplingLaw β)) =
    ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.couplingLaw β)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.coupling_value

/--
info: 'ObeliskV6.Analysis.Games.coupling_value_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.coupling_value_pos_iff

/--
info: ObeliskV6.Analysis.Games.coupling_value_pos_iff (β : ℝ) (h1 : β < 1) (h2 : -1 < β) :
  0 < ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.couplingLaw β) ↔ β ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.coupling_value_pos_iff
