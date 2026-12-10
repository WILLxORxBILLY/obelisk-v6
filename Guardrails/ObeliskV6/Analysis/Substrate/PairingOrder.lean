import ObeliskV6.Analysis.Substrate.PairingOrder

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingOrder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingOrder — `ObeliskV6/Analysis/Substrate/PairingOrder.lean` -/

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne

/--
info: Obelisk.Substrate.cos_rational_angle_ne (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ) (hb : 0 < b) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) +
      Real.cos (2 * Real.pi / (↑n : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne
