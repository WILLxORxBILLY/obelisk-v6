import ObeliskV6.Analysis.Information.Shannon

/-!
# The relative entropy to a two-port game's interior rest point changes at `κ (s − s*)²`

Reading, on Mathlib: real numbers, logarithms and derivatives in time.

A two-port game with interior rest point `s*` has replicator `ṡ = s (1 − s)(β + κ s)` with
`β + κ s* = 0` (`Obelisk.Readings.Games.Cubic`, `κ = a − b − c + d`, the bracket of the cubic's third
root with the pole). Along it the relative entropy `Shannon.relEnt` of the rest mix `(s*, 1 − s*)` to
the population `(s, 1 − s)` changes at exactly `κ (s − s*)²` (`kl_rate`): it falls when `κ < 0`
(hawk–dove: the rest point is stable and this is its Lyapunov function), rises when `κ > 0`
(coordination), and is conserved only when `κ = 0`, where there is no interior rest point. On two
ports the conservation of `ObeliskV6.Analysis.Games.Replicator` never occurs; it needs three
strategies (`ObeliskV6.Analysis.Games.TriangleFlow`).
-/
namespace ObeliskV6.Analysis.Games
open Real ObeliskV6.Analysis.Information.Shannon

/-- The law `(r, 1 − r)` on two ports. -/
noncomputable def twoLaw (r : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then r else 1 - r

theorem relEnt_two (r s : ℝ) :
    relEnt (twoLaw r) (twoLaw s) = r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s)) := by
  simp [relEnt, twoLaw, Fin.sum_univ_two]

/-- **The rate of relative entropy to the rest point.** -/
theorem kl_rate (sstar β κ : ℝ) (hs0 : 0 < sstar) (hs1 : sstar < 1) (hrest : β + κ * sstar = 0)
    (s : ℝ → ℝ) (t : ℝ) (h0 : 0 < s t) (h1 : s t < 1)
    (hflow : HasDerivAt s (s t * (1 - s t) * (β + κ * s t)) t) :
    HasDerivAt (fun u => relEnt (twoLaw sstar) (twoLaw (s u))) (κ * (s t - sstar) ^ 2) t := by
  have e : (fun u => relEnt (twoLaw sstar) (twoLaw (s u))) =
      fun u => sstar * Real.log (sstar / s u) + (1 - sstar) * Real.log ((1 - sstar) / (1 - s u)) := by
    funext u; exact relEnt_two sstar (s u)
  rw [e]
  have hs' : s t ≠ 0 := h0.ne'
  have h1s : 1 - s t ≠ 0 := by linarith
  have d1 : HasDerivAt (fun u => sstar / s u)
      ((0 * s t - sstar * (s t * (1 - s t) * (β + κ * s t))) / s t ^ 2) t :=
    (hasDerivAt_const t sstar).div hflow hs'
  have d2 : HasDerivAt (fun u => 1 - s u) (0 - s t * (1 - s t) * (β + κ * s t)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hflow
  have d3 : HasDerivAt (fun u => (1 - sstar) / (1 - s u))
      ((0 * (1 - s t) - (1 - sstar) * (0 - s t * (1 - s t) * (β + κ * s t))) / (1 - s t) ^ 2) t :=
    (hasDerivAt_const t (1 - sstar)).div d2 h1s
  have n1 : sstar / s t ≠ 0 := div_ne_zero hs0.ne' hs'
  have n2 : (1 - sstar) / (1 - s t) ≠ 0 := div_ne_zero (by linarith) h1s
  have d := ((d1.log n1).const_mul sstar).add ((d3.log n2).const_mul (1 - sstar))
  convert d using 1
  have hb : β = -(κ * sstar) := by linarith
  subst hb
  field_simp
  ring

end ObeliskV6.Analysis.Games
