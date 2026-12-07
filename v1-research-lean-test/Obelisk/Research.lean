import Obelisk.Residual

/-!
# Research tests (EXTENSIONS E4, E7): NOT part of the approved formal theory

This file lives only in the research copy of the Lean project
(`~/exports/obelisk-research-20261011/lean-test/`). The approved project in the formalization
folder is not modified. Every statement here is PROPOSED (EXTENSIONS.md):

* E7a: the gap is the symmetric-difference distance from the state space to the cone, and a change
  in the gap is bounded by how much the state space itself moved. Uses only the approved rules.
* E7c: the room inside Will's candidate cylinder has the volume of the unit hemisphere, slice by
  slice (Archimedes / Cavalieri). Uses only the approved geometry.
* E7d: the 45° cone, flipped so that A is the tip, is its own dual; a round cone of slope `k` has
  dual of slope `1/k`, so only `k = 1` (45°) is self-dual.
* E4: a sufficient condition for H1. If the gap obeys a rate law that is Lipschitz in the gap, and
  a zero gap cannot turn negative, then a positive gap stays positive. The conditions are ADDED;
  they are not a selected law (S27) and do not enter the general theory (S31).
-/

namespace Obelisk.Research

open MeasureTheory Real Obelisk

noncomputable section

/-! ## E7a. The gap is a distance (PRIOR-WORK PW11) -/

/-- Since the cone lies inside every state space (A5), the symmetric difference of the state space
and the cone is exactly the residual space. -/
theorem symmDiff_cone_eq_residual (S : StateSpace) : symmDiff S.carrier cone = S.residual := by
  rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr S.cone_subset, Set.union_empty]
  rfl

/-- The gap equals the symmetric-difference distance from the state space to the cone. -/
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

/-! ## E7c. The room has the volume of a hemisphere (PRIOR-WORK PW1) -/

/-- The unit half-ball whose flat face is at the apex level: at depth `1 − h` below A its slice
has radius `√(1 − (1 − h)²)`. -/
def hemisphere : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ √(1 - (1 - p.2) ^ 2)}

/-- The half-ball is the unit ball centered at the apex, below the apex level. -/
theorem mem_hemisphere_iff (p : Point) :
    p ∈ hemisphere ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 ≤ 1 := by
  simp only [hemisphere, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, hx⟩
    refine ⟨h0, h1, ?_⟩
    have hnn : 0 ≤ 1 - (1 - p.2) ^ 2 := by nlinarith
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [sq_sqrt hnn] at this; linarith
  · rintro ⟨h0, h1, hx⟩
    refine ⟨h0, h1, ?_⟩
    apply le_sqrt_of_sq_le; linarith

/-- The room's slice at height `h` has the same area as the hemisphere's: `π − π(1 − h)² =
π · √(1 − (1 − h)²)²`. -/
theorem room_slice_eq_hemisphere_slice (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    π * 1 ^ 2 - π * (1 - h) ^ 2 = π * (√(1 - (1 - h) ^ 2)) ^ 2 := by
  have hnn : 0 ≤ 1 - (1 - h) ^ 2 := by nlinarith [hh.1, hh.2]
  rw [sq_sqrt hnn]; ring

/-- **E7c.** The hemisphere's volume is 2π/3 … -/
theorem volume_hemisphere : volume hemisphere = ENNReal.ofReal (2 * π / 3) := by
  have hc : Continuous (fun z : ℝ => √(1 - (1 - z) ^ 2)) := by fun_prop
  have := volume_slices (fun z => √(1 - (1 - z) ^ 2)) hc (fun z _ => sqrt_nonneg _)
  rw [show hemisphere = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
      ‖p.1‖ ≤ (fun z => √(1 - (1 - z) ^ 2)) p.2} from rfl, this]
  congr 1
  have heq : Set.EqOn (fun z : ℝ => √(1 - (1 - z) ^ 2) ^ 2 * π) (fun z => (1 - (1 - z) ^ 2) * π)
      (Set.uIcc 0 1) := by
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hnn : 0 ≤ 1 - (1 - z) ^ 2 := by nlinarith [hz.1, hz.2]
    simp only [sq_sqrt hnn]
  rw [intervalIntegral.integral_congr heq]
  simp only [intervalIntegral.integral_mul_const]
  have h1 : ∫ z in (0 : ℝ)..1, (1 - (1 - z) ^ 2) = 2 / 3 := by
    have e : (fun z : ℝ => 1 - (1 - z) ^ 2) = fun z => 2 * z - z ^ 2 := by funext z; ring
    rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    · norm_num
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_pow 2).intervalIntegrable _ _
  rw [h1]; ring

/-- **E7c.** … which is exactly the room between the cone and Will's cylinder. -/
theorem volume_room_eq_hemisphere : volume (cylinder \ cone) = volume hemisphere := by
  rw [volume_room, volume_hemisphere]

/-! ## E7d. Only the 45° cone is its own dual (PRIOR-WORK PW2) -/

/-- Directions in the horizontal plane times the vertical: the flipped space, with `s = 1 − h`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The round cone of slope `k` with its tip at the origin: `‖x‖ ≤ k · s`. Slope 1 is 45°. -/
def roundCone (k : ℝ) : Set (Plane × ℝ) := {q | ‖q.1‖ ≤ k * q.2}

/-- The Euclidean pairing on the flipped space (height and distance in one unit, as G10's 45°
sides already presume). -/
def pair (y q : Plane × ℝ) : ℝ := inner ℝ y.1 q.1 + y.2 * q.2

/-- The dual of a set: the directions making no obtuse angle with any of its points. -/
def dual (K : Set (Plane × ℝ)) : Set (Plane × ℝ) := {y | ∀ q ∈ K, 0 ≤ pair y q}

/-- The Obelisk cone, read from its apex A downward (`s = 1 − h`), is the slope-1 round cone cut
off at the base. -/
theorem mem_cone_iff_roundCone (p : Point) :
    p ∈ cone ↔ (p.1, 1 - p.2) ∈ roundCone 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [cone, roundCone, Set.mem_ofPred_eq, one_mul]
  tauto

/-- **E7d.** The dual of the slope-`k` round cone is the slope-`1/k` round cone. -/
theorem dual_roundCone (k : ℝ) (hk : 0 < k) : dual (roundCone k) = roundCone (1 / k) := by
  ext y
  simp only [dual, roundCone, Set.mem_ofPred_eq, pair]
  constructor
  · intro H
    have hy2 : 0 ≤ y.2 := by
      have := H (0, 1) (by simp; linarith)
      simpa using this
    by_cases hy : y.1 = 0
    · rw [hy, norm_zero]; positivity
    · have hn : 0 < ‖y.1‖ := norm_pos_iff.mpr hy
      have := H (-(k / ‖y.1‖) • y.1, 1) (by
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk,
          abs_of_pos hn, mul_one]
        rw [div_mul_cancel₀ _ hn.ne'])
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, mul_one] at this
      rw [one_div_mul_eq_div, le_div_iff₀ hk]
      have e : k / ‖y.1‖ * ‖y.1‖ ^ 2 = k * ‖y.1‖ := by field_simp
      nlinarith [e]
  · intro hy q hq
    have hq2 : 0 ≤ q.2 := by
      have := (norm_nonneg q.1).trans hq; nlinarith
    have hy2 : 0 ≤ y.2 := by
      have := (norm_nonneg y.1).trans hy
      rw [one_div_mul_eq_div] at this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hk))
    have cs : -(‖y.1‖ * ‖q.1‖) ≤ inner ℝ y.1 q.1 := by
      have := abs_real_inner_le_norm y.1 q.1
      linarith [neg_abs_le (inner ℝ y.1 q.1)]
    have hb : ‖y.1‖ * ‖q.1‖ ≤ (1 / k * y.2) * (k * q.2) :=
      mul_le_mul hy hq (norm_nonneg _) (by positivity)
    have e : 1 / k * y.2 * (k * q.2) = y.2 * q.2 := by field_simp
    linarith

/-- **E7d.** The 45° cone is its own dual. -/
theorem dual_roundCone_one : dual (roundCone 1) = roundCone 1 := by
  rw [dual_roundCone 1 one_pos, div_one]

/-- **E7d.** No other slope is self-dual. -/
theorem selfDual_iff (k : ℝ) (hk : 0 < k) : dual (roundCone k) = roundCone k ↔ k = 1 := by
  constructor
  · intro h
    rw [dual_roundCone k hk] at h
    -- a unit vector in the plane
    set e : Plane := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    -- (k • e, 1) lies in the slope-k cone, (e/k, 1) in the slope-1/k cone
    have m1 : (k • e, (1 : ℝ)) ∈ roundCone k := by
      simp [roundCone, norm_smul, he, abs_of_pos hk]
    have m2 : ((1 / k) • e, (1 : ℝ)) ∈ roundCone (1 / k) := by
      simp [roundCone, norm_smul, he, abs_of_pos hk]
    rw [← h] at m1
    rw [h] at m2
    simp only [roundCone, Set.mem_ofPred_eq, norm_smul, he, Real.norm_eq_abs, abs_of_pos hk,
      mul_one, abs_div, abs_one] at m1 m2
    have h1 : k ≤ 1 / k := m1
    have h2 : 1 / k ≤ k := m2
    have : k = 1 / k := le_antisymm h1 h2
    have hk2 : k * k = 1 := by field_simp at this; nlinarith
    nlinarith
  · rintro rfl; exact dual_roundCone_one

/-! ## E4. A sufficient condition for H1 (PRIOR-WORK PW25) -/

/-- **E4.** If the gap `g` obeys `g′ = f(t, g)` with `f` Lipschitz in the gap (constant `L`), a zero
gap cannot turn negative (`f t 0 ≥ 0`), and the gap is never negative (T9), then the gap keeps at
least a fixed fraction of itself: `g t ≥ g t₀ · e^(−L(t − t₀))`. All conditions are ADDED. -/
theorem gap_lower_bound (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (L : ℝ)
    (hg : ∀ t, HasDerivAt g (f t (g t)) t)
    (hlip : ∀ t a b, |f t a - f t b| ≤ L * |a - b|)
    (h0 : ∀ t, 0 ≤ f t 0) (hnn : ∀ t, 0 ≤ g t) (t₀ t : ℝ) (ht : t₀ ≤ t) :
    g t₀ * Real.exp (-(L * (t - t₀))) ≤ g t := by
  set H : ℝ → ℝ := fun s => g s * Real.exp (L * s)
  have hH : ∀ s, HasDerivAt H (f s (g s) * Real.exp (L * s) + g s * (Real.exp (L * s) * L)) s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (L * s)) (Real.exp (L * s) * L) s := by
      have := ((hasDerivAt_id s).const_mul L).exp
      simpa [mul_comm] using this
    exact (hg s).mul he
  have hmono : Monotone H := by
    apply monotone_of_deriv_nonneg (fun s => (hH s).differentiableAt)
    intro s
    rw [(hH s).deriv]
    have hf : -(L * g s) ≤ f s (g s) := by
      have := hlip s (g s) 0
      rw [sub_zero, abs_of_nonneg (hnn s)] at this
      have := neg_abs_le (f s (g s) - f s 0)
      linarith [h0 s]
    have hpos := Real.exp_pos (L * s)
    nlinarith [mul_le_mul_of_nonneg_right hf hpos.le]
  have := hmono ht
  simp only [H] at this
  have hpos := Real.exp_pos (L * t)
  rw [show -(L * (t - t₀)) = L * t₀ - L * t by ring, Real.exp_sub]
  rw [mul_div_assoc', div_le_iff₀ hpos]
  exact this

/-- **E4, corollary: H1 holds.** Under the same conditions, a positive gap is never zero. -/
theorem H1_of_lipschitz (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (L : ℝ)
    (hg : ∀ t, HasDerivAt g (f t (g t)) t)
    (hlip : ∀ t a b, |f t a - f t b| ≤ L * |a - b|)
    (h0 : ∀ t, 0 ≤ f t 0) (hnn : ∀ t, 0 ≤ g t) (t₀ : ℝ) (hpos : 0 < g t₀) :
    ∀ t, t₀ ≤ t → 0 < g t := fun t ht =>
  lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) (gap_lower_bound g f L hg hlip h0 hnn t₀ t ht)

end

end Obelisk.Research
