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
