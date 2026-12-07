import Obelisk.Research

/-!
# Wave 4 attack on finalist C01 (F1): counterexamples. PROPOSED research, not Obelisk theory.

Three checks of the dossier's prose against what F1.lean proves:

* `H1_not_imp_exprReading`: a state space (Will's cylinder, a G11 candidate shape used here only as
  an admissible drawing) with every expression on the surface has a POSITIVE gap while the
  expressions-only interior residual is ZERO. So "H1 implies the drawing-rule-free interior
  reading under every drawing rule" (dossier C3) is false for the expressions-only reading; F1's
  `H1_interior_of_H1` is about the drawing-dependent `dualIn S`, a different object.
* `dualIn_cylinder_axis`, `cyl_irv_full`: the drawing-dependent interior residual of that same
  state space is the WHOLE cone (iota = 1), although no expression departs. The drawn interior
  depends on the drawing rule.
* `pminus_below_base`: one admissible expression (height 0, distance 4 from the axis) has an
  opposing part 3/2 below A, i.e. below the material end: outside the cone D1 and outside the slab
  A7. F1's `pminus_mem` / `oppositionPoint` prove membership only in the untruncated `roundCone 1`.
-/

namespace Obelisk.Deep.F1Attack

open MeasureTheory Real Obelisk Obelisk.Research

noncomputable section

/-! ## Copies of F1's definitions, verbatim (F1.lean has no built .olean; `lake build` is not run). -/

def e0 : Plane := EuclideanSpace.single 0 1
lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]
def fromA (p : Point) : Plane × ℝ := (p.1, 1 - p.2)
def dualIn (C : Set Point) : Set Point :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ∀ p ∈ C, 0 ≤ pair (fromA q) (fromA p)}
def exprInterior (P : Set Point) : Set Point :=
  {q | q ∈ cone ∧ ∀ p ∈ P, 0 ≤ pair (fromA q) (fromA p)}
def IRV (C : Set Point) : ℝ := (volume (cone \ dualIn C)).toReal
def iota (C : Set Point) : ℝ := IRV C / (π / 3)
def pminus (p : Plane × ℝ) : Plane × ℝ :=
  ((-(‖p.1‖ - p.2) / (2 * ‖p.1‖)) • p.1, (‖p.1‖ - p.2) / 2)
def q1 : Point := (e0, 0)

/-- Same content as F1's `model_surface`, re-proved directly. -/
theorem model_surface : exprInterior ({q1} : Set Point) = cone := by
  apply le_antisymm (fun q hq => hq.1)
  intro q hq
  refine ⟨hq, fun p hp => ?_⟩
  rw [Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨_, h1, hx⟩ := hq
  change 0 ≤ inner ℝ q.1 e0 + (1 - q.2) * (1 - 0)
  have := neg_abs_le (inner ℝ q.1 e0)
  have h2 := abs_real_inner_le_norm q.1 e0
  rw [norm_e0, mul_one] at h2
  linarith

/-- Will's cylinder as an admissible drawn state space (A5-A8 hold). Used only as a drawing. -/
def SCyl : StateSpace where
  carrier := cylinder
  measurable := cylinder_isClosed.measurableSet
  cone_subset := cone_subset_cylinder
  slab := fun _ hq => ⟨hq.1, hq.2.1⟩
  finite := by rw [volume_cylinder]; exact ENNReal.ofReal_ne_top

theorem cyl_gap : SCyl.residualVolume = 2 * π / 3 := by
  unfold StateSpace.residualVolume
  show (volume cylinder).toReal - π / 3 = 2 * π / 3
  rw [volume_cylinder, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem cyl_gap_pos : 0 < SCyl.residualVolume := by
  rw [cyl_gap]; positivity

/-- The surface expression `q1` lies in the cylinder. -/
lemma q1_mem_cyl : q1 ∈ cylinder := by
  refine ⟨le_refl _, zero_le_one, ?_⟩
  show ‖e0‖ ≤ 1
  rw [norm_e0]

/-- **H1 does not imply the expressions-only interior reading.** A state whose only expression sits
on the surface, drawn as the cylinder: positive gap, zero expressions-only interior residual. -/
theorem H1_not_imp_exprReading :
    ∃ (S : StateSpace) (P : Set Point), cone ∪ P ⊆ S.carrier ∧ 0 < S.residualVolume ∧
      volume (cone \ exprInterior P) = 0 := by
  refine ⟨SCyl, {q1}, ?_, cyl_gap_pos, ?_⟩
  · rintro x (hx | hx)
    · exact cone_subset_cylinder hx
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact q1_mem_cyl
  · rw [model_surface, Set.diff_self, measure_empty]

/-- The drawn (drawing-dependent) dual interior of the cylinder is only the central axis. -/
theorem dualIn_cylinder_axis : dualIn cylinder ⊆ {q : Point | q.1 = 0} := by
  intro q hq
  by_contra h0
  have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
  have hp : (((-(1 / ‖q.1‖)) • q.1, (1 : ℝ)) : Point) ∈ cylinder := by
    refine ⟨zero_le_one, le_refl _, ?_⟩
    show ‖(-(1 / ‖q.1‖)) • q.1‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hn), one_div,
      inv_mul_cancel₀ hn.ne']
  have h := hq.2.2 _ hp
  change 0 ≤ inner ℝ q.1 ((-(1 / ‖q.1‖)) • q.1) + (1 - q.2) * (1 - 1) at h
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have key : -(1 / ‖q.1‖) * ‖q.1‖ ^ 2 = -‖q.1‖ := by
    field_simp
  rw [key] at h
  linarith

lemma axis_null : volume {q : Point | q.1 = 0} = 0 := by
  have : {q : Point | q.1 = 0} = ({0} : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    ext q; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- **The drawn interior residual of the cylinder drawing is the whole cone** (iota = 1), although
no expression departs: the drawn interior depends on the drawing rule. -/
theorem cyl_irv_full : volume (cone \ dualIn SCyl.carrier) = volume cone := by
  apply le_antisymm (measure_mono Set.diff_subset)
  calc volume cone ≤ volume ((cone \ dualIn cylinder) ∪ {q : Point | q.1 = 0}) := by
        apply measure_mono
        intro q hq
        by_cases h : q ∈ dualIn cylinder
        · exact Or.inr (dualIn_cylinder_axis h)
        · exact Or.inl ⟨hq, h⟩
    _ ≤ volume (cone \ dualIn cylinder) + volume {q : Point | q.1 = 0} := measure_union_le _ _
    _ = volume (cone \ dualIn SCyl.carrier) := by rw [axis_null, add_zero]; rfl

theorem cyl_iota_one : iota SCyl.carrier = 1 := by
  unfold iota IRV
  rw [cyl_irv_full, volume_cone, ENNReal.toReal_ofReal (by positivity)]
  have : (0 : ℝ) < π / 3 := by positivity
  field_simp

/-- **The opposing part can fall below the base.** An expression at height 0, distance 4 from the
axis (departure 3), read from A, has an opposing part 3/2 below A: below the material end. -/
theorem pminus_below_base :
    (pminus (fromA (((4 : ℝ) • e0, (0 : ℝ)) : Point))).2 = 3 / 2 := by
  show (‖(4 : ℝ) • e0‖ - (1 - 0)) / 2 = 3 / 2
  rw [norm_smul, norm_e0]; norm_num

end

end Obelisk.Deep.F1Attack

#print axioms Obelisk.Deep.F1Attack.H1_not_imp_exprReading
#print axioms Obelisk.Deep.F1Attack.cyl_irv_full
#print axioms Obelisk.Deep.F1Attack.cyl_iota_one
#print axioms Obelisk.Deep.F1Attack.pminus_below_base
