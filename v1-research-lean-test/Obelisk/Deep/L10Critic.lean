import Obelisk.Research

/-!
# W1 / L10 critic: structural holes (PROPOSED research, not Obelisk theory)

Everything here is PROPOSED. Every definition not in the approved files is ADDED.
* `lean`: the residual's directional moment (L10-critic-a).
* `pappus_symm`: the gap as a height-weighted integral of the boundary departure (L10-critic-b),
  rotationally symmetric case.
* `hull_mono_of_dominated`: under the hull drawing rule, a state whose places are dominated
  ray-by-ray by the next state's places cannot have the larger gap (L10-critic-c).
-/

namespace Obelisk.Deep.Critic

open Obelisk MeasureTheory Real

noncomputable section

/-! ## L10-critic-b: boundary departure field, symmetric case -/

/-- The state space whose boundary has departure `δ z` at height `z` (same on every direction). -/
def bandSpace (δ : ℝ → ℝ) : Set Point := {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2 + δ p.2}

/-- **Pappus form (symmetric case).** The gap of `bandSpace δ` is
`∫₀¹ 2π · δ(z) · (1 − z + δ(z)/2) dz`: each height's boundary departure counts with weight equal
to the height remaining to A plus half the departure. -/
theorem pappus_symm (δ : ℝ → ℝ) (hδ : Continuous δ) (h0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ δ z) :
    (volume (bandSpace δ)).toReal - (volume cone).toReal =
      ∫ z in (0 : ℝ)..1, 2 * π * (δ z * (1 - z + δ z / 2)) := by
  have hr : Continuous (fun z : ℝ => 1 - z + δ z) := (continuous_const.sub continuous_id).add hδ
  have hnn : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - z + δ z := by
    intro z hz; have := h0 z hz; linarith [hz.2]
  have hv := volume_slices (fun z => 1 - z + δ z) hr hnn
  have hc := volume_slices (fun z => 1 - z) (continuous_const.sub continuous_id)
    (fun z hz => by linarith [hz.2])
  rw [show bandSpace δ = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 - z + δ z) p.2}
    from rfl, hv, show cone = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 - z) p.2}
    from rfl, hc]
  have i1 : IntervalIntegrable (fun z : ℝ => (1 - z + δ z) ^ 2 * π) volume 0 1 :=
    ((hr.pow 2).mul continuous_const).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun z : ℝ => (1 - z) ^ 2 * π) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).mul continuous_const).intervalIntegrable 0 1
  have p1 : 0 ≤ ∫ z in (0 : ℝ)..1, (1 - z + δ z) ^ 2 * π :=
    intervalIntegral.integral_nonneg zero_le_one (fun z _ => by positivity)
  have p2 : 0 ≤ ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π :=
    intervalIntegral.integral_nonneg zero_le_one (fun z _ => by positivity)
  rw [ENNReal.toReal_ofReal p1, ENNReal.toReal_ofReal p2, ← intervalIntegral.integral_sub i1 i2]
  congr 1; ext z; ring

/-- **Pointwise compatibility gain gives a non-negative L3 (symmetric case).** If the boundary
departure falls (weakly) at every height, the gap does not grow. -/
theorem band_mono (δ₀ δ₁ : ℝ → ℝ) (h : ∀ z, δ₁ z ≤ δ₀ z) :
    volume (bandSpace δ₁) ≤ volume (bandSpace δ₀) := by
  apply measure_mono
  rintro p ⟨a, b, c⟩
  exact ⟨a, b, le_trans c (by linarith [h p.2])⟩

/-! ## L10-critic-c: dominance and the hull rule -/

/-- `X` is dominated by `Y`: every place of `X` has a place of `Y` on the same horizontal ray
(same height, same direction) at least as far from the axis. ADDED. -/
def Dominated (X Y : Set Point) : Prop :=
  ∀ p ∈ X, ∃ q ∈ Y, q.2 = p.2 ∧ ∃ c : ℝ, 1 ≤ c ∧ q.1 = c • p.1

/-- **Hull rule respects dominance.** If every place at `t′` is dominated by a place at `t` on its
own ray, the hull-drawn state space at `t′` lies inside the one at `t`; so the gap did not shrink.
Contrapositive (the two routes): a shrink needs some place without an outer partner, i.e. content
re-expressed closer to the surface, or content no longer expressed. -/
theorem hull_mono_of_dominated (X Y : Set Point) (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (h : Dominated X Y) : convexHull ℝ (X ∪ cone) ⊆ convexHull ℝ (Y ∪ cone) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro p (hp | hp)
  · obtain ⟨q, hq, hh, c, hc, hqc⟩ := h p hp
    have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
    have hax : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ cone := by
      obtain ⟨a, b⟩ := hX p hp
      refine ⟨a, b, ?_⟩; simp; linarith
    have hq' : q ∈ convexHull ℝ (Y ∪ cone) := subset_convexHull ℝ _ (Or.inl hq)
    have ha' : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ convexHull ℝ (Y ∪ cone) :=
      subset_convexHull ℝ _ (Or.inr hax)
    have hmem := (convex_convexHull ℝ (Y ∪ cone)) hq' ha'
      (a := c⁻¹) (b := 1 - c⁻¹) (inv_nonneg.mpr hc0.le)
      (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hc) (by ring)
    convert hmem using 1
    obtain ⟨q1, q2⟩ := q
    obtain ⟨p1, p2⟩ := p
    simp only at hh hqc
    subst hh hqc
    ext1
    · simp [smul_smul, inv_mul_cancel₀ hc0.ne']
    · simp; ring
  · exact subset_convexHull ℝ _ (Or.inr hp)

/-- Hence the hull gap at `t` is at least the hull gap at `t′`. -/
theorem hull_gap_mono_of_dominated (X Y : Set Point) (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (h : Dominated X Y) :
    volume (convexHull ℝ (X ∪ cone)) ≤ volume (convexHull ℝ (Y ∪ cone)) :=
  measure_mono (hull_mono_of_dominated X Y hX h)

/-! ## L10-critic-a: the residual's lean -/

/-- Unit horizontal direction of a place (zero on the axis). -/
def unitDir (p : Point) : EuclideanSpace ℝ (Fin 2) := ‖p.1‖⁻¹ • p.1

/-- **The lean (ADDED):** the residual's directional moment, a vector in the plane of the
local/global and input/output axes. -/
def lean (S : Set Point) : EuclideanSpace ℝ (Fin 2) := ∫ p in S \ cone, unitDir p

/-- The half-turn about the axis: global ↔ local and input ↔ output together. -/
def halfTurn (p : Point) : Point := (-p.1, p.2)

theorem halfTurn_cone : halfTurn ⁻¹' cone = cone := by
  ext ⟨x, z⟩; simp [halfTurn, cone]

theorem unitDir_halfTurn (p : Point) : unitDir (halfTurn p) = - unitDir p := by
  simp [unitDir, halfTurn]

/-- The half-turn as a measurable equivalence. -/
def halfTurnEquiv : Point ≃ᵐ Point :=
  MeasurableEquiv.prodCongr (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toHomeomorph.toMeasurableEquiv
    (MeasurableEquiv.refl ℝ)

theorem halfTurn_mp : MeasurePreserving halfTurnEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving.prod
    (MeasurePreserving.id volume)

/-- **A residual symmetric under the half-turn has zero lean.** In particular the cone, the
cylinder and every state space symmetric about the axis have lean 0: the lean sees only
one-sided residual, which the gap (and so L3) cannot see. -/
theorem lean_eq_zero_of_halfTurn (S : Set Point) (hS : halfTurn ⁻¹' S = S) : lean S = 0 := by
  have hR : halfTurnEquiv ⁻¹' (S \ cone) = S \ cone := by
    change halfTurn ⁻¹' (S \ cone) = S \ cone
    rw [Set.preimage_sdiff, hS, halfTurn_cone]
  have key := halfTurn_mp.setIntegral_preimage_emb halfTurnEquiv.measurableEmbedding
    unitDir (S \ cone)
  rw [hR] at key
  have hpt : ∀ p : Point, unitDir (halfTurnEquiv p) = - unitDir p := by
    intro p
    rw [show halfTurnEquiv p = halfTurn p from rfl]
    exact unitDir_halfTurn p
  have this : ∫ p in S \ cone, unitDir (halfTurnEquiv p) = - lean S := by
    rw [lean, ← integral_neg]
    congr 1; funext p; exact hpt p
  have key2 : - lean S = lean S := by rw [← this]; exact key
  have h2 : lean S + lean S = 0 := by
    nth_rewrite 1 [← key2]; exact neg_add_cancel _
  have h3 : (2 : ℝ) • lean S = 0 := by rw [two_smul]; exact h2
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

#print axioms pappus_symm
#print axioms band_mono
#print axioms hull_mono_of_dominated
#print axioms lean_eq_zero_of_halfTurn

end

end Obelisk.Deep.Critic
