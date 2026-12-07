import Obelisk.Research

/-!
# Deep pass, wave 1, lens L02 (measure): retreat / advance split of the gap change

PROPOSED research only. NOT Obelisk theory. Nothing here is in the approved project.

For two state spaces `S₀` (the record at t′) and `S₁` (the record at t):
* `retreat S₀ S₁ := vol(S₀ \ S₁)`  : residual present at t′ and gone by t;
* `advance S₀ S₁ := vol(S₁ \ S₀)`  : residual absent at t′ and present at t;
* `motion  S₀ S₁ := vol(S₀ Δ S₁)`  : all the state space moved;
* `internal S₀ S₁ := motion − |raw change|` : the part of the motion the gap cannot see.

Every definition uses only the approved `StateSpace` (A5, A7, A8); no assumption is ADDED here.
-/

namespace Obelisk.Deep.L02

open MeasureTheory Real Obelisk

noncomputable section

/-- Residual present at the start of the window and gone at its end. -/
def retreat (S₀ S₁ : StateSpace) : ℝ := (volume (S₀.carrier \ S₁.carrier)).toReal

/-- Residual absent at the start of the window and present at its end. -/
def advance (S₀ S₁ : StateSpace) : ℝ := (volume (S₁.carrier \ S₀.carrier)).toReal

/-- Everything the state space moved over the window (the symmetric-difference distance). -/
def motion (S₀ S₁ : StateSpace) : ℝ := (volume (symmDiff S₀.carrier S₁.carrier)).toReal

/-- The raw change read by L3 (S45): gap at t′ minus gap at t. -/
def raw (S₀ S₁ : StateSpace) : ℝ := S₀.residualVolume - S₁.residualVolume

/-- The motion the gap does not register. -/
def internal (S₀ S₁ : StateSpace) : ℝ := motion S₀ S₁ - |raw S₀ S₁|

lemma vol_ne_top_of_sub (S : StateSpace) (T : Set Point) : volume (S.carrier \ T) ≠ ⊤ :=
  ne_top_of_le_ne_top S.finite (measure_mono Set.sdiff_subset)

/-- **Split.** The raw change is exactly retreat minus advance. -/
theorem raw_eq_retreat_sub_advance (S₀ S₁ : StateSpace) :
    raw S₀ S₁ = retreat S₀ S₁ - advance S₀ S₁ := by
  have h0 := measure_inter_add_sdiff (μ := (volume : Measure Point)) S₀.carrier S₁.measurable
  have h1 := measure_inter_add_sdiff (μ := (volume : Measure Point)) S₁.carrier S₀.measurable
  rw [Set.inter_comm] at h1
  have fi : volume (S₀.carrier ∩ S₁.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top S₀.finite (measure_mono Set.inter_subset_left)
  have f0 := vol_ne_top_of_sub S₀ S₁.carrier
  have f1 := vol_ne_top_of_sub S₁ S₀.carrier
  have r0 := congrArg ENNReal.toReal h0
  have r1 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add fi f0] at r0
  rw [ENNReal.toReal_add fi f1] at r1
  unfold raw retreat advance StateSpace.residualVolume
  linarith

/-- **Motion.** Everything moved is retreat plus advance. -/
theorem motion_eq_retreat_add_advance (S₀ S₁ : StateSpace) :
    motion S₀ S₁ = retreat S₀ S₁ + advance S₀ S₁ := by
  unfold motion retreat advance
  rw [measure_symmDiff_eq S₀.measurable.nullMeasurableSet S₁.measurable.nullMeasurableSet,
    ENNReal.toReal_add (vol_ne_top_of_sub S₀ _) (vol_ne_top_of_sub S₁ _)]

lemma retreat_nonneg (S₀ S₁ : StateSpace) : 0 ≤ retreat S₀ S₁ := ENNReal.toReal_nonneg
lemma advance_nonneg (S₀ S₁ : StateSpace) : 0 ≤ advance S₀ S₁ := ENNReal.toReal_nonneg

/-- **Internal motion** is twice the smaller of retreat and advance, hence never negative. -/
theorem internal_eq_two_min (S₀ S₁ : StateSpace) :
    internal S₀ S₁ = 2 * min (retreat S₀ S₁) (advance S₀ S₁) := by
  unfold internal
  rw [motion_eq_retreat_add_advance, raw_eq_retreat_sub_advance]
  rcases le_total (retreat S₀ S₁) (advance S₀ S₁) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

theorem internal_nonneg (S₀ S₁ : StateSpace) : 0 ≤ internal S₀ S₁ := by
  rw [internal_eq_two_min]
  have := le_min (retreat_nonneg S₀ S₁) (advance_nonneg S₀ S₁)
  linarith

/-- **Pure approach.** If the end state space sits inside the start one, nothing advanced:
the whole motion is gap removed, and internal motion is zero. -/
theorem nested_pure (S₀ S₁ : StateSpace) (h : S₁.carrier ⊆ S₀.carrier) :
    advance S₀ S₁ = 0 ∧ raw S₀ S₁ = motion S₀ S₁ ∧ internal S₀ S₁ = 0 := by
  have ha : advance S₀ S₁ = 0 := by
    unfold advance; rw [Set.sdiff_eq_empty.mpr h]; simp
  refine ⟨ha, ?_, ?_⟩
  · rw [raw_eq_retreat_sub_advance, motion_eq_retreat_add_advance, ha]; ring
  · rw [internal_eq_two_min, ha, min_eq_right (retreat_nonneg S₀ S₁)]; ring

/-- **Gap-blind motion.** If the gap is the same at both ends (raw change 0, so L3 = 0 and
V = 0 for any admissible normalization), the retreat equals the advance and all motion is
internal. -/
theorem zero_raw_all_internal (S₀ S₁ : StateSpace) (h : raw S₀ S₁ = 0) :
    retreat S₀ S₁ = advance S₀ S₁ ∧ internal S₀ S₁ = motion S₀ S₁ := by
  rw [raw_eq_retreat_sub_advance] at h
  refine ⟨by linarith, ?_⟩
  unfold internal; rw [show raw S₀ S₁ = 0 by rw [raw_eq_retreat_sub_advance]; linarith]; simp

/-- **Any volume-preserving reshaping is invisible to L3.** If the end state space is the
preimage of the start one under a volume-preserving map, the raw change is zero and all of the
motion is internal. Rotation about the axis is one such map (see `rotate`). -/
theorem preserving_raw_zero (S₀ S₁ : StateSpace) (T : Point → Point)
    (hT : MeasurePreserving T volume volume) (h : S₁.carrier = T ⁻¹' S₀.carrier) :
    raw S₀ S₁ = 0 ∧ internal S₀ S₁ = motion S₀ S₁ := by
  have hv : volume S₁.carrier = volume S₀.carrier := by
    rw [h]; exact hT.measure_preimage S₀.measurable.nullMeasurableSet
  have hr : raw S₀ S₁ = 0 := by
    unfold raw StateSpace.residualVolume; rw [hv]; ring
  exact ⟨hr, (zero_raw_all_internal S₀ S₁ hr).2⟩

/-- Rotation about the axis (the relabelling of 0°): a linear isometry of the horizontal plane,
height unchanged. -/
def rotate (R : Research.Plane ≃ₗᵢ[ℝ] Research.Plane) : Point → Point := Prod.map R id

theorem rotate_measurePreserving (R : Research.Plane ≃ₗᵢ[ℝ] Research.Plane) :
    MeasurePreserving (rotate R) volume volume := by
  unfold rotate
  rw [Measure.volume_eq_prod]
  exact (R.measurePreserving).prod (MeasurePreserving.id volume)

/-- **Circulation is invisible to L3.** Rotating a state space about the axis leaves the gap
unchanged, so every reading over that window has L3 = 0, while the motion (all internal)
is the volume the rotation displaced. -/
theorem rotation_invisible (S₀ S₁ : StateSpace) (R : Research.Plane ≃ₗᵢ[ℝ] Research.Plane)
    (h : S₁.carrier = rotate R ⁻¹' S₀.carrier) :
    raw S₀ S₁ = 0 ∧ internal S₀ S₁ = motion S₀ S₁ :=
  preserving_raw_zero S₀ S₁ _ (rotate_measurePreserving R) h

/-- **No shortcut.** Along any chain of state spaces, the total motion is at least the gap
removed: closing the gap costs at least the gap in motion, with every advance and every
internal motion on top. -/
theorem no_shortcut (S : ℕ → StateSpace) (n : ℕ) :
    (S 0).residualVolume - (S n).residualVolume ≤
      ∑ k ∈ Finset.range n, motion (S k) (S (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hk : raw (S n) (S (n + 1)) ≤ motion (S n) (S (n + 1)) := by
      rw [raw_eq_retreat_sub_advance, motion_eq_retreat_add_advance]
      linarith [advance_nonneg (S n) (S (n + 1))]
    unfold raw at hk
    linarith

#print axioms raw_eq_retreat_sub_advance
#print axioms motion_eq_retreat_add_advance
#print axioms internal_eq_two_min
#print axioms nested_pure
#print axioms rotation_invisible
#print axioms no_shortcut

end

end Obelisk.Deep.L02
