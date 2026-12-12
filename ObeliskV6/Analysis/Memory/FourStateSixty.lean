import ObeliskV6.Analysis.Memory.FourStateRecords
import ObeliskV6.Analysis.Memory.FourStateAngles
import ObeliskV6.Analysis.Memory.FourStateSupport

/-!
# Sharp four-state cutoff for a sixty-degree product

The visible system consists of two damped reflections and four preparations at half contrast.
The hidden system has a fixed bounded readout and stochastic tables. No assumption of
invertible hidden preparations, symmetry, or a specified extremal pattern enters the bound.
-/

namespace ObeliskV6.Analysis.Memory.FourStateSixty

open FourStatePolygon FourStateOperationalBound FourStateOperationalBridge
open FourStateAngles FourStateSquareSixty FourStateSupport

/-- Every bounded invariant four-column realization obeys the cutoff.
Only the case at or above the proposed boundary needs the supporting-angle argument. -/
theorem sixty_necessary (a : ℝ) (ha : 0 ≤ a)
    (h : BoundedRealizesN 4 (gates a) (diamond (1/2))) : 3*a^2 ≤ 2 := by
  rcases le_total (3*a^2) 2 with hle | hge
  · exact hle
  obtain ⟨r, θ, hr, hθ, hpos, ht, hn⟩ := polar_data a hge h
  exact of_polar_data a ha r θ hr hθ hpos ht hn

/-- Geometric form, with up to four arbitrary generators in the response square. -/
theorem polygon_iff (a : ℝ) (ha : 0 ≤ a) :
    BoundedPolygonN 4 (gates a) (diamond (1/2)) ↔ 3*a^2 ≤ 2 := by
  rw [← boundedRealizesN_iff_boundedPolygonN]
  exact ⟨sixty_necessary a ha, sixty_suffices a ha⟩

/-- Short-word criterion in normalized homogeneous coordinates. -/
theorem operational_iff (a : ℝ) (ha : 0 ≤ a) :
    (∃ M : Model, BoundedOperational4 (gates a) (diamondMat (1/2)) M) ↔ 3*a^2 ≤ 2 := by
  obtain ⟨h₁, h₂⟩ := diamond_operational_iff_polygon (gates a) (1/2) (by norm_num)
  exact h₁.trans (h₂.trans (polygon_iff a ha))

open FourStateRecords

private theorem normalize (a : ℝ) :
    ∀ g j, gates a g 0 j = if j = 0 then 1 else 0 := by
  intro g j
  fin_cases g <;> fin_cases j <;> rfl

/-- Seven short words, four preparations and two binary response settings. -/
theorem short_records_iff (a : ℝ) (ha : 0 ≤ a) :
    ShortRecords (gates a) (1/2) ↔ 3*a^2 ≤ 2 :=
  (shortRecords_iff _ _ (normalize a)).trans (operational_iff a ha)

/-- A single bounded device with at most four states works for every finite word
exactly up to the sharp damping boundary. -/
theorem all_records_iff (a : ℝ) (ha : 0 ≤ a) :
    AllRecords (gates a) (1/2) ↔ 3*a^2 ≤ 2 :=
  (allRecords_iff _ _ (normalize a) (by norm_num)).trans (operational_iff a ha)

/-- Already the 56 short-word probabilities require at least five hidden states
above the boundary. -/
theorem five_le_of_short_records (a : ℝ) (ha : 0 ≤ a) (h : 2 < 3*a^2)
    {n : ℕ} (D : Device n) (hD : D.Valid)
    (he : ∀ w ∈ shortWords, ∀ i s, D.prob w i s = targetProb (gates a) (1/2) w i s) :
    5 ≤ n := by
  by_contra! hn
  exact h.not_ge ((short_records_iff a ha).mp ⟨n, by omega, D, hD, he⟩)

end ObeliskV6.Analysis.Memory.FourStateSixty
