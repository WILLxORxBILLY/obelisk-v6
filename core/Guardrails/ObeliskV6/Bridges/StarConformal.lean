import ObeliskV6.Bridges.StarConformal

/-! # Guard entries for `ObeliskV6.Bridges.StarConformal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.StarConformal — `core/ObeliskV6/Bridges/StarConformal.lean` -/

/--
info: def ObeliskV6.Bridges.StarConformal.hodgeD : (Nat → Rat) → Rat → Nat → Nat → Rat :=
fun (a : Nat → Rat) (μ : Rat) (r c : Nat) =>
  if c < 3 ∧ r = c + 3 then μ * a 0 * a (c + 1)
  else if r < 3 ∧ c = r + 3 then μ * a ((r + 1) % 3 + 1) * a ((r + 2) % 3 + 1) else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.StarConformal.hodgeD

/--
info: 'ObeliskV6.Bridges.StarConformal.diag_star_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.StarConformal.diag_star_unique

/--
info: ObeliskV6.Bridges.StarConformal.diag_star_unique (a : Nat → Rat) (μ : Rat)
  (h :
    ∀ (r c : Nat),
      r < 6 →
        c < 6 →
          ObeliskV6.Bridges.StarConformal.hodgeD a μ r c = (↑(ObeliskV6.Bridges.DualityResponse.jMinus r c) : Rat)) :
  a 1 = a 2 ∧ a 2 = a 3 ∧ a 0 = -a 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.StarConformal.diag_star_unique

/--
info: 'ObeliskV6.Bridges.StarConformal.diag_star_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.StarConformal.diag_star_exists

/--
info: ObeliskV6.Bridges.StarConformal.diag_star_exists (c μ : Rat) (hc : μ * c * c = 1) (r c' : Nat) :
  r < 6 →
    c' < 6 →
      ObeliskV6.Bridges.StarConformal.hodgeD (fun (i : Nat) => if i = 0 then -c else c) μ r c' =
        (↑(ObeliskV6.Bridges.DualityResponse.jMinus r c') : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.StarConformal.diag_star_exists
