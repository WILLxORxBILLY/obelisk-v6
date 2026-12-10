import ObeliskV6.Analysis.Games.CubicEntropy

/-! # Guard entries for `ObeliskV6.Analysis.Games.CubicEntropy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.CubicEntropy — `ObeliskV6/Analysis/Games/CubicEntropy.lean` -/

/--
info: def ObeliskV6.Analysis.Games.twoLaw : ℝ → Fin 2 → ℝ :=
fun (r : ℝ) (i : Fin 2) => if i = 0 then r else 1 - r
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.twoLaw

/--
info: 'ObeliskV6.Analysis.Games.relEnt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.relEnt_two

/--
info: ObeliskV6.Analysis.Games.relEnt_two (r s : ℝ) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Games.twoLaw r)
      (ObeliskV6.Analysis.Games.twoLaw s) =
    r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.relEnt_two

/--
info: 'ObeliskV6.Analysis.Games.kl_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.kl_rate

/--
info: ObeliskV6.Analysis.Games.kl_rate (sstar β κ : ℝ) (hs0 : 0 < sstar) (hs1 : sstar < 1) (hrest : β + κ * sstar = 0)
  (s : ℝ → ℝ) (t : ℝ) (h0 : 0 < s t) (h1 : s t < 1) (hflow : HasDerivAt s (s t * (1 - s t) * (β + κ * s t)) t) :
  HasDerivAt
    (fun (u : ℝ) =>
      ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Games.twoLaw sstar)
        (ObeliskV6.Analysis.Games.twoLaw (s u)))
    (κ * (s t - sstar) ^ 2) t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.kl_rate
