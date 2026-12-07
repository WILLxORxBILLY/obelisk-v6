import ObeliskV6.Analysis.V1.Interior

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Consequences.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Consequences of the rulings (E7a, E7c, E7d)

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* E7d: `dual_roundCone_slope`, `roundCone_one_selfDual` and
`selfDual_only_slope_one` (the self-duality of the 45° cone under the pairing). *Do not rest on it:*
E7a and E7c (`symmDiff_cone_eq_residual`, `residualVolume_eq_symmDiff`, `gap_change_le`,
`room_slice`, `room_slice_eq_hemisphere_slice`, `room_slice_volume`) and `cone_iff_roundCone_one`.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

**CONSEQUENCES.** This file holds theorems that follow from definitions already in this project.
It adds no definition and no axiom. It is not theory text and it selects nothing.

Will's ruling W-012 on C-008 (claims ruling, burst 3, item 3; Hermes desktop session
`20261015_033247_ed4ec5`, message 95, [the owner's words; kept in the source repository]) approved this wording:

> E7a, E7c and E7d follow from the rulings and go into the approved Lean project in a separate
> file marked consequences. E7b and E7e stay open until Lean proves them.

Source of the statements: `research-20261012/EXTENSIONS.md` section E7. Source of the proofs:
`research-20261012/lean-test/Obelisk/Research.lean` (E7a and E7c, ported; E7d is restated from
the copies already in `Obelisk/Interior.lean`).

* **E7a.** The gap is the symmetric-difference distance from the state space to the cone, and a
  change in the gap is at most the volume by which the state space moved.
* **E7c.** At every height in `[0, 1]` the room (Will's candidate cylinder minus the cone) has a
  slice with the area of the unit hemisphere's slice at that height. The room's volume, `2π/3`,
  is the existing `volume_room` (T10c). The cylinder stays a candidate, not a selected rule (G11).
* **E7d.** The dual of the slope-`k` round cone is the slope-`1/k` round cone, so only the slope-1
  (45°) cone is its own dual. This is the full cone under the ruled pairing (no longer theory
  since 2026-11-10, W-091); the bounded reference
  solid is its truncation (`dual_trunc`).

Not here:
* E7b (departure as a distance, up to √2) and E7e (departure as `−λ_min`) stay open until Lean
  proves them.
* The research copy's set `hemisphere` and its theorems `volume_hemisphere` and
  `volume_room_eq_hemisphere` are not carried. `hemisphere` is not a definition of the approved
  project. The hemisphere's slice is stated here with Mathlib's closed disc instead.
* E4 (`gap_lower_bound`, `H1_of_lipschitz`) is C-005 and is not ruled. H1 stays a hypothesis.
-/

namespace ObeliskV1.Consequences

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## E7a. The gap is a distance (PRIOR-WORK PW11) -/

/-- Since the cone lies inside every state space (A5), the symmetric difference of the state space
and the cone is exactly the residual space. -/
theorem symmDiff_cone_eq_residual (S : StateSpace) : symmDiff S.carrier cone = S.residual := by
  rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr S.cone_subset, Set.union_empty]
  rfl

/-- **E7a.** The gap equals the symmetric-difference distance from the state space to the cone. -/
theorem residualVolume_eq_symmDiff (S : StateSpace) :
    S.residualVolume = (volume (symmDiff S.carrier cone)).toReal := by
  rw [symmDiff_cone_eq_residual]; exact S.residualVolume_eq.1

/-- **E7a.** A change in the gap is at most the volume the state space gained plus the volume it
lost: `|gap σ₁ − gap σ₂| ≤ vol(S₁ Δ S₂)`. -/
theorem gap_change_le (S₁ S₂ : StateSpace) :
    |S₁.residualVolume - S₂.residualVolume| ≤ (volume (symmDiff S₁.carrier S₂.carrier)).toReal := by
  have f₁ := S₁.finite
  have f₂ := S₂.finite
  have hd : volume (symmDiff S₁.carrier S₂.carrier) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_union_ne_top f₁ f₂) (measure_mono ?_)
    rw [Set.symmDiff_def]
    exact Set.union_subset (Set.sdiff_subset.trans Set.subset_union_left)
      (Set.sdiff_subset.trans Set.subset_union_right)
  -- μ A ≤ μ B + μ (A Δ B), both ways
  have key : ∀ A B : Set Point, volume A ≤ volume B + volume (symmDiff A B) := by
    intro A B
    calc volume A ≤ volume (B ∪ (A \ B)) := measure_mono (fun x hx => by
            by_cases hb : x ∈ B
            · exact Or.inl hb
            · exact Or.inr ⟨hx, hb⟩)
      _ ≤ volume B + volume (A \ B) := measure_union_le _ _
      _ ≤ volume B + volume (symmDiff A B) := by
            gcongr; rw [Set.symmDiff_def]; exact Set.subset_union_left
  have k₁ := key S₁.carrier S₂.carrier
  have k₂ := key S₂.carrier S₁.carrier
  rw [symmDiff_comm] at k₂
  have r₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f₂, hd⟩) k₁
  have r₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f₁, hd⟩) k₂
  rw [ENNReal.toReal_add f₂ hd] at r₁
  rw [ENNReal.toReal_add f₁ hd] at r₂
  unfold StateSpace.residualVolume
  rw [abs_le]; constructor <;> linarith

/-! ## E7c. The room has a hemisphere's slices (PRIOR-WORK PW1) -/

/-- The room's slice at height `h ∈ [0, 1]` is the closed unit disc minus the cone's closed disc
of radius `1 − h`. -/
theorem room_slice (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    (fun x : Interior.Plane => ((x, h) : Point)) ⁻¹' (cylinder \ cone) =
      Metric.closedBall 0 1 \ Metric.closedBall 0 (1 - h) := by
  ext x
  simp [cylinder, cone, hh.1, hh.2]

/-- **E7c, areas.** The room's slice area `π − π(1 − h)²` equals the area `π · r²` of the unit
hemisphere's slice, whose radius at depth `1 − h` below A is `r = √(1 − (1 − h)²)`. -/
theorem room_slice_eq_hemisphere_slice (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    π * 1 ^ 2 - π * (1 - h) ^ 2 = π * (√(1 - (1 - h) ^ 2)) ^ 2 := by
  have hnn : 0 ≤ 1 - (1 - h) ^ 2 := by nlinarith [hh.1, hh.2]
  rw [sq_sqrt hnn]; ring

/-- **E7c, sets.** At every height in `[0, 1]` the room's slice has the area of the unit
hemisphere's slice: the closed disc of radius `√(1 − (1 − h)²)`. -/
theorem room_slice_volume (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    volume ((fun x : Interior.Plane => ((x, h) : Point)) ⁻¹' (cylinder \ cone)) =
      volume (Metric.closedBall (0 : Interior.Plane) (√(1 - (1 - h) ^ 2))) := by
  have h0 : 0 ≤ 1 - h := by linarith [hh.2]
  have hsub : Metric.closedBall (0 : Interior.Plane) (1 - h) ⊆ Metric.closedBall 0 1 :=
    Metric.closedBall_subset_closedBall (by linarith [hh.1])
  have hnn : 0 ≤ 1 - (1 - h) ^ 2 := by nlinarith [hh.1, hh.2]
  have e : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ 2 * ENNReal.ofReal π = ENNReal.ofReal (r ^ 2 * π) :=
    fun r hr => by rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  rw [room_slice h hh, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne, EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    e 1 zero_le_one, e (1 - h) h0, e _ (sqrt_nonneg _), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  rw [sq_sqrt hnn]; ring

/-! ## E7d. Only the 45° cone is its own dual (PRIOR-WORK PW2)

The proofs are the copies already in `Obelisk/Interior.lean` (ported there from the research file
as supporting lemmas). This section states them as consequences. -/

/-- **E7d.** The Obelisk cone, read from its apex A downward (`s = 1 − h`), is the slope-1 round
cone cut off at the base. -/
theorem cone_iff_roundCone_one (p : Point) :
    p ∈ cone ↔ (p.1, 1 - p.2) ∈ Interior.roundCone 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Interior.mem_cone_iff_roundCone p

/-- **E7d.** The dual of the slope-`k` round cone is the slope-`1/k` round cone. -/
theorem dual_roundCone_slope (k : ℝ) (hk : 0 < k) :
    Interior.dual (Interior.roundCone k) = Interior.roundCone (1 / k) :=
  Interior.dual_roundCone k hk

/-- **E7d.** The 45° cone is its own dual. -/
theorem roundCone_one_selfDual : Interior.dual (Interior.roundCone 1) = Interior.roundCone 1 :=
  Interior.dual_roundCone_one

/-- **E7d.** No other slope is self-dual. -/
theorem selfDual_only_slope_one (k : ℝ) (hk : 0 < k) :
    Interior.dual (Interior.roundCone k) = Interior.roundCone k ↔ k = 1 :=
  Interior.selfDual_iff k hk

end

end ObeliskV1.Consequences
