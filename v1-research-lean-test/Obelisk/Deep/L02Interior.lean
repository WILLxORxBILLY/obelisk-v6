import Obelisk.Research

/-!
# Deep pass, wave 1, lens L02 (measure): the cone lies metrically between an inner region and
# the state space

PROPOSED research only. NOT Obelisk theory. The inner region `I ⊆ cone` is ADDED (one new
primitive, defined geometrically); no ruling supplies it (CANON §3: Will's direction, not ruled).

* `between`: if `I ⊆ cone ⊆ S`, the volume distance from `I` to `S` is exactly the interior
  residual plus the exterior residual: the cone sits on a straight line between them in the
  symmetric-difference metric.
* `interior_le_cone`: the interior residual never exceeds the cone's total volume π/3, so a change
  in it divided by π/3 always lies in `[−1, 1]`: no chosen cutoff is needed on the inside.
-/

namespace Obelisk.Deep.L02

open MeasureTheory Real Obelisk

noncomputable section

/-- **Between.** With `I ⊆ cone ⊆ S`, `vol(I Δ S) = vol(S Δ cone) + vol(cone Δ I)`. -/
theorem between (I : Set Point) (S : StateSpace) (hIc : I ⊆ cone) :
    volume (symmDiff I S.carrier) =
      volume (symmDiff S.carrier cone) + volume (symmDiff cone I) := by
  have hIS : I ⊆ S.carrier := hIc.trans S.cone_subset
  rw [symmDiff_of_le hIS, symmDiff_comm S.carrier cone, symmDiff_of_le S.cone_subset,
    symmDiff_comm cone I, symmDiff_of_le hIc]
  have e : S.carrier \ I = (S.carrier \ cone) ∪ (cone \ I) := by
    ext p
    constructor
    · rintro ⟨hp, hpI⟩
      by_cases hc : p ∈ cone
      · exact Or.inr ⟨hc, hpI⟩
      · exact Or.inl ⟨hp, hc⟩
    · rintro (⟨hp, hc⟩ | ⟨hc, hpI⟩)
      · exact ⟨hp, fun hi => hc (hIc hi)⟩
      · exact ⟨S.cone_subset hc, hpI⟩
  rw [e]
  have hd : Disjoint (S.carrier \ cone) (cone \ I) :=
    Set.disjoint_left.mpr fun p hp hq => hp.2 hq.1
  exact measure_union' hd (S.measurable.diff cone_isClosed.measurableSet)

/-- **The inside is self-normalizing.** The interior residual is at most the cone's volume. -/
theorem interior_le_cone (I : Set Point) :
    (volume (cone \ I)).toReal ≤ π / 3 := by
  have h := measure_mono (μ := (volume : Measure Point)) (Set.sdiff_subset : cone \ I ⊆ cone)
  rw [volume_cone] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- Any change in interior residual, divided by the cone's volume, lies in `[−1, 1]`. -/
theorem interior_change_bounded (I₀ I₁ : Set Point) :
    -1 ≤ ((volume (cone \ I₀)).toReal - (volume (cone \ I₁)).toReal) / (π / 3) ∧
      ((volume (cone \ I₀)).toReal - (volume (cone \ I₁)).toReal) / (π / 3) ≤ 1 := by
  have a₀ := interior_le_cone I₀
  have a₁ := interior_le_cone I₁
  have b₀ : 0 ≤ (volume (cone \ I₀)).toReal := ENNReal.toReal_nonneg
  have b₁ : 0 ≤ (volume (cone \ I₁)).toReal := ENNReal.toReal_nonneg
  have hp : 0 < π / 3 := by positivity
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

#print axioms between
#print axioms interior_change_bounded

end

end Obelisk.Deep.L02
