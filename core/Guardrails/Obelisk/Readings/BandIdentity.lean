import Obelisk.Readings.BandIdentity

/-! # Guard entries for `Obelisk.Readings.BandIdentity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/BandIdentity.lean` -/

/--
info: 'Obelisk.coherent_strip_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.coherent_strip_swap

/--
info: Obelisk.coherent_strip_swap {K : Type} [Lean.Grind.CommRing K] (l m r : K) : l + m + (m + r) = l + m + r + m
-/
#guard_msgs in
#check Obelisk.coherent_strip_swap

/--
info: 'Obelisk.strip_power_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strip_power_switch

/--
info: Obelisk.strip_power_switch {K : Type} [Lean.Grind.CommRing K] (l m r : K) :
  (l + m) ^ 2 + (m + r) ^ 2 - (l + m + r) ^ 2 - m ^ 2 = -2 * l * r
-/
#guard_msgs in
#check Obelisk.strip_power_switch

/--
info: 'Obelisk.switch_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.switch_middle

/--
info: Obelisk.switch_middle (q0 qL qM qR qLM qLR qMR qLMR : Rat) :
  qLM + qMR - qLMR - qM - (qL + qR - qLR - q0) = -(qLMR - qLM - qLR - qMR + qL + qM + qR - q0)
-/
#guard_msgs in
#check Obelisk.switch_middle

/--
info: 'Obelisk.remixed_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.remixed_bracket

/--
info: Obelisk.remixed_bracket {K : Type} [Lean.Grind.CommRing K] (x y u v a b c d g h : K) :
  g * (x * a + y * c) * (h * (u * b + v * d)) - g * (x * b + y * d) * (h * (u * a + v * c)) =
    g * h * (a * d - b * c) * (x * v - y * u)
-/
#guard_msgs in
#check Obelisk.remixed_bracket
