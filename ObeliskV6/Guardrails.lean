import ObeliskV6

/-!
# Guardrails

`lake build` fails if any headline below changes its axiom footprint or its statement.
`#guard_msgs` compares the exact message; a new axiom, a `sorry`, or an edited
statement changes the message and turns into a build error.

Add each headline result here when it lands. Smoke entries are placeholders.
-/

/-- info: 'ObeliskV6.Smoke.exp_pos_smoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ObeliskV6.Smoke.exp_pos_smoke

/-- info: ObeliskV6.Smoke.exp_pos_smoke (x : ℝ) : 0 < Real.exp x -/
#guard_msgs in #check ObeliskV6.Smoke.exp_pos_smoke

-- Bridges: lemmas stated about the primitives.

/-- info: 'Obelisk.Bridge.gridPt_isCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.gridPt_isCell_iff

/-- info: 'Obelisk.Bridge.gridPt_onInterface_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.gridPt_onInterface_iff

/-- info: 'Obelisk.Bridge.gridPt_interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.gridPt_interior_iff

/-- info: 'Obelisk.Bridge.swap_gridPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.swap_gridPt

/-- info: 'Obelisk.Bridge.split_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.split_swap

/-- info: 'Obelisk.Bridge.swap_exchanges_setpoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.swap_exchanges_setpoints_iff

/-- info: 'Obelisk.Bridge.swap_exchanges_domains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.swap_exchanges_domains_iff

/-- info: 'Obelisk.Bridge.exch_is_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.exch_is_swap

/-- info: 'Obelisk.Bridge.diagonal_is_the_fermion_subgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.diagonal_is_the_fermion_subgroup

/-- info: 'Obelisk.Bridge.swap_fixes_Ld_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Obelisk.Bridge.swap_fixes_Ld_iff
