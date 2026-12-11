import Init

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/BandIdentity.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a scalar amplitude channel and squared-power readout on three driven strips: generic strip identity, including the remixed bracket. -/

/-! Algebra of a common scalar return from three disjoint driven strips.
The interval returns and the squared-amplitude instrument are hypotheses
of the candidate. Normalization, dimension and PSD are treated in the note. -/
namespace Obelisk
open Lean.Grind

theorem coherent_strip_swap {K : Type} [CommRing K] (l m r : K) :
    (l + m) + (m + r) = (l + m + r) + m := by grind

/-- Twice the signed equal-mixture power difference in a real scalar channel. -/
theorem strip_power_switch {K : Type} [CommRing K] (l m r : K) :
    (l + m)^2 + (m + r)^2 - (l + m + r)^2 - m^2 = -2*l*r := by grind

/-- The change of switch contrast with the middle off is minus the third
inclusion-exclusion difference. q0 is the response to a blank. -/
theorem switch_middle (q0 qL qM qR qLM qLR qMR qLMR : Rat) :
    (qLM + qMR - qLMR - qM) - (qL + qR - qLR - q0) =
      -(qLMR - qLM - qLR - qMR + qL + qM + qR - q0) := by grind

/-- Each bracket in the blind comparison acquires a common mixing
determinant and the two individual receiver gains. -/
theorem remixed_bracket {K : Type} [CommRing K] (x y u v a b c d g h : K) :
    g*(x*a+y*c) * (h*(u*b+v*d)) - g*(x*b+y*d) * (h*(u*a+v*c)) =
      g*h*(a*d-b*c)*(x*v-y*u) := by grind

end Obelisk
