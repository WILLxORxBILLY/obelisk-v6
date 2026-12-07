import ObeliskV6.Analysis.V1.RightAngleLaw
import ObeliskV6.Analysis.V1.WedgeLorentz
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CastGeometry.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The geometry of the cast straight down and straight across (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code, alpha-trion, session e13cf057), 2026-11-11, **tracker #160**.
Results: `records/runs/20261111-formal-edition/CastGeometry-RESULTS.md`.
In the build root since 2026-11-13 (imported by `Obelisk.lean` as a module the trunk uses, tracker
#211; outside it before): `lake build` builds it, as does `lake build ObeliskV1.CastGeometry`; axioms in `check/CastGeometryAxioms.lean`.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding. The
statements formalized are G1, G2, G3, G5, G8, G9 and G11 of another session's scratch candidate
(`records/runs/20261111-surface-rule-change/input/handover/swarm/assemble/THEORY-CANDIDATE.md`,
Part 2, sections 2.1 and 2.3 A). Proving them adopts none of them. Will's right-angle wording is
recorded as a statement, not a ruling (ledger `dec-20261110-no-cylinder-only-right-angle-law`);
whether a cast may land on nothing is open by his word, so every result here is an iff or an
implication about points that do or do not meet the cone, and nothing is excluded.

Nothing here uses a cylinder, the earlier angle test from the apex, drawn regions or moving
places. The encoding of the two arms, of [the owner's words; kept in the source repository] (the slanted surface) and of the
equal-arm fact is `Obelisk.RightAngleLaw`'s, reused and cited, not duplicated; its theorems that
mention `cylinder` (`law_iff`, `law_iff_cylinder`, ...) are not used.

## What is new here

* `strip p`: the surface between heights `1 − r` and `h` in the point's own direction around the
  axis (`SameRay` of horizontal positions), an encoding of D2's strip `S(x)`.
* `surfaceK k`: a counterfactual cone surface `‖x‖ = k (1 − h)` of slope `k` (half-angle `a` with
  `k = tan a`), used only for G3. It is not a proposal to change the cone (45 degrees is settled).
* `slice h`: the horizontal cross-section of the solid cone at height `h`; `lateralPerHeight`,
  `volumePerHeight` for G11.
-/

namespace ObeliskV1.CastGeometry

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.RightAngleLaw
open MeasureTheory Real

noncomputable section

/-! ## G1. Where each arm lands -/

/-- **G1, down arm.** For a point on or outside the cone, the arm straight down meets the cone's
surface iff the point is at most 1 from the axis. -/
theorem drop_meets_iff_of_onOrOutside {p : Point} (hp : OnOrOutside p) :
    DropMeets p ↔ ‖p.1‖ ≤ 1 := by
  rw [dropMeets_iff]; unfold OnOrOutside at hp
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

/-- **G1, across arm.** For a point on or outside the cone, the arm straight across meets the
cone's surface iff its height is in `[0, 1]`. -/
theorem across_meets_iff_of_onOrOutside {p : Point} (hp : OnOrOutside p) :
    AcrossMeets p ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [acrossMeets_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hp⟩⟩

/-- **G1, landing point down.** When the arm down meets the surface, it meets it in exactly one
point, `downPt p = (x, 1 − ‖x‖)`: at radius `r`, height `1 − r` (`downPt_eq`). -/
theorem drop_lands {p : Point} (h : DropMeets p) : downRay p ∩ coneSurface = {downPt p} := by
  ext q
  refine ⟨fun hq => downPt_unique hq, fun hq => ?_⟩
  rw [Set.mem_singleton_iff] at hq; subst hq
  obtain ⟨h1, h2⟩ := (dropMeets_iff p).1 h
  refine ⟨⟨rfl, h2⟩, ?_, ?_, ?_⟩ <;> simp only [downPt]
  · linarith
  · linarith [norm_nonneg p.1]
  · ring

/-- The point the arm across reaches lies on that arm and on the surface, using only that the arm
across meets the surface (`RightAngleLaw.acrossPt_mem` assumes both arms). -/
theorem acrossPt_mem' {p : Point} (h : AcrossMeets p) :
    acrossPt p ∈ acrossRay p ∩ coneSurface := by
  obtain ⟨h0, h1, h2⟩ := (acrossMeets_iff p).1 h
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
  · have hp1 : p.1 = 0 := norm_eq_zero.1 hr.symm
    have hz : p.2 = 1 := by rw [← hr] at h2; linarith
    refine ⟨⟨rfl, 0, le_rfl, zero_le_one, ?_⟩, h0, h1, ?_⟩
    · simp [acrossPt, hp1]
    · simp [acrossPt, hp1, hz]
  · refine ⟨⟨rfl, (1 - p.2) / ‖p.1‖, div_nonneg (by linarith) hr.le, (div_le_one hr).2 h2, rfl⟩,
      h0, h1, ?_⟩
    simp only [acrossPt]
    rw [norm_smul_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']

/-- **G1, landing point across.** When the arm across meets the surface, it meets it in exactly
one point, `acrossPt p`: at the same height `h`, at radius `1 − h`, on the point's own side. -/
theorem across_lands {p : Point} (h : AcrossMeets p) :
    acrossRay p ∩ coneSurface = {acrossPt p} := by
  ext q
  refine ⟨fun hq => acrossPt_unique hq, fun hq => ?_⟩
  rw [Set.mem_singleton_iff] at hq; subst hq
  exact acrossPt_mem' h

/-- The across landing point is at radius `1 − h` and height `h`. -/
theorem acrossPt_coords {p : Point} (h : AcrossMeets p) :
    ‖(acrossPt p).1‖ = 1 - p.2 ∧ (acrossPt p).2 = p.2 := by
  obtain ⟨-, -, -, hs⟩ := acrossPt_mem' h
  exact ⟨hs, rfl⟩

/-! ## G2. Equal arms, each the departure -/

/-- **G2, across.** The arm across, when it lands, has length `‖x‖ − (1 − h)`; only the arm
across is assumed to land (`RightAngleLaw.acrossArm` assumes both). The arm down has this length
unconditionally (`RightAngleLaw.downArm`). -/
theorem across_length {p : Point} (h : AcrossMeets p) :
    ‖p.1 - (acrossPt p).1‖ = ‖p.1‖ - (1 - p.2) := by
  obtain ⟨h0, h1, h2⟩ := (acrossMeets_iff p).1 h
  simp only [acrossPt]
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
  · have hp1 : p.1 = 0 := norm_eq_zero.1 hr.symm
    have hz : p.2 = 1 := by rw [← hr] at h2; linarith
    simp [hp1, hz]
  · have hc0 : 0 ≤ 1 - (1 - p.2) / ‖p.1‖ := sub_nonneg.2 ((div_le_one hr).2 h2)
    rw [show p.1 - ((1 - p.2) / ‖p.1‖) • p.1 = (1 - (1 - p.2) / ‖p.1‖) • p.1 by
      rw [sub_smul, one_smul], norm_smul_of_nonneg hc0, sub_mul, one_mul,
      div_mul_cancel₀ _ hr.ne']

/-- **G2, for places.** For a place both of whose arms land, each arm has length equal to the
existing `Place.departure` `d = r + h − 1`, and `d ≤ h`. Assembled from
`RightAngleLaw.downArm`, `across_length`, `RightAngleLaw.arm_eq_departure` and
`RightAngleLaw.departure_le_height_of_law`. -/
theorem place_arms {P : Place} (h : Law (toPoint P)) :
    (toPoint P).2 - (downPt (toPoint P)).2 = P.departure ∧
    ‖(toPoint P).1 - (acrossPt (toPoint P)).1‖ = P.departure ∧
    P.departure ≤ P.height := by
  refine ⟨?_, ?_, departure_le_height_of_law h⟩
  · rw [downArm, arm_eq_departure]
  · rw [across_length h.2, arm_eq_departure]

/-- `d ≤ h` already follows from the arm down landing alone (the proof of
`RightAngleLaw.law_bound` uses only that arm). -/
theorem departure_le_height_of_drop {p : Point} (h : DropMeets p) : ‖p.1‖ - (1 - p.2) ≤ p.2 := by
  obtain ⟨q, ⟨hq1, -⟩, h0, -, hs⟩ := h
  rw [hq1] at hs
  linarith

/-! ## G3. Equal only at 45 degrees (a counterfactual cone of another slope) -/

/-- ADDED candidate encoding, adopts nothing, used only as a counterfactual: the slanted surface
of a cone with apex at height 1 and slope `k` (radius `k (1 − h)` at height `h`; half-angle `a`
with `k = tan a`). The actual cone is `k = 1` (`surfaceK_one`). -/
def surfaceK (k : ℝ) : Set Point := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖q.1‖ = k * (1 - q.2)}

theorem surfaceK_one : surfaceK 1 = coneSurface := by
  ext q; simp only [surfaceK, coneSurface, one_mul, Set.mem_ofPred_eq]

/-- **G3.** For a cone of slope `k > 0`, at any point whose two arms both meet its surface, the
length of the arm down is `1/k` times the length of the arm across. -/
theorem down_eq_inv_mul_across {k : ℝ} (hk : 0 < k) {p q q' : Point}
    (hq : q ∈ downRay p ∩ surfaceK k) (hq' : q' ∈ acrossRay p ∩ surfaceK k) :
    p.2 - q.2 = k⁻¹ * ‖p.1 - q'.1‖ := by
  obtain ⟨⟨hq1, -⟩, -, -, hs⟩ := hq
  obtain ⟨⟨hq'2, s, hs0, hs1, hq'1⟩, -, -, hs'⟩ := hq'
  rw [hq1] at hs
  rw [hq'2, hq'1, norm_smul_of_nonneg hs0] at hs'
  rw [hq'1, show p.1 - s • p.1 = (1 - s) • p.1 by rw [sub_smul, one_smul],
    norm_smul_of_nonneg (by linarith), sub_mul, one_mul, hs', hs, ← mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hk.ne', one_mul]
  ring

/-- **G3, in the angle.** For a cone of half-angle `a` in `(0, π/2)` (slope `tan a`), the arm down
is `cot a` times the arm across, wherever both meet its surface. -/
theorem down_eq_cot_mul_across {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) {p q q' : Point}
    (hq : q ∈ downRay p ∩ surfaceK (Real.tan a)) (hq' : q' ∈ acrossRay p ∩ surfaceK (Real.tan a)) :
    p.2 - q.2 = Real.cot a * ‖p.1 - q'.1‖ := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have ht : 0 < Real.tan a := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  rw [down_eq_inv_mul_across ht hq hq', Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- **G3, only at 45 degrees.** Where both arms land and the arm across has positive length, the
two arms are equal iff the slope is 1. -/
theorem arms_equal_iff_slope_one {k : ℝ} (hk : 0 < k) {p q q' : Point}
    (hq : q ∈ downRay p ∩ surfaceK k) (hq' : q' ∈ acrossRay p ∩ surfaceK k)
    (hpos : 0 < ‖p.1 - q'.1‖) :
    p.2 - q.2 = ‖p.1 - q'.1‖ ↔ k = 1 := by
  rw [down_eq_inv_mul_across hk hq hq']
  constructor
  · intro h
    have h1 : k⁻¹ = 1 := by
      have := mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm)
      exact this
    simpa using h1
  · rintro rfl; simp

/-- **G3, only at 45 degrees, in the angle.** For a half-angle in `(0, π/2)`, the arms are equal
(at a point with positive arm across) iff the half-angle is `π/4`. -/
theorem arms_equal_iff_angle {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) {p q q' : Point}
    (hq : q ∈ downRay p ∩ surfaceK (Real.tan a)) (hq' : q' ∈ acrossRay p ∩ surfaceK (Real.tan a))
    (hpos : 0 < ‖p.1 - q'.1‖) :
    p.2 - q.2 = ‖p.1 - q'.1‖ ↔ a = π / 4 := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have ht : 0 < Real.tan a := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  rw [arms_equal_iff_slope_one ht hq hq' hpos, ← Real.tan_pi_div_four]
  constructor
  · intro h
    exact Real.injOn_tan ⟨by linarith, ha1⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h
  · rintro rfl; rfl

/-! ## G5. Which places light a surface point: a quarter-plane -/

/-- ADDED candidate encoding, adopts nothing (D2's strip `S(x)`): the points of the cone's surface
in the point's own direction around the axis (horizontal positions on one ray from the axis),
between heights `1 − ‖x‖` and `h`. -/
def strip (p : Point) : Set Point :=
  {q | q ∈ coneSurface ∧ SameRay ℝ q.1 p.1 ∧ 1 - ‖p.1‖ ≤ q.2 ∧ q.2 ≤ p.2}

/-- **G5.** A surface point `s` at radius `ρ = ‖s.1‖` (height `1 − ρ`) lies in the strip of `p`
iff `p` is in the same direction, at radius at least `ρ` and at height at least `1 − ρ`: a
quarter-plane with its corner at `s`, in `s`'s half-plane. -/
theorem mem_strip_iff {s p : Point} (hs : s ∈ coneSurface) :
    s ∈ strip p ↔ SameRay ℝ s.1 p.1 ∧ ‖s.1‖ ≤ ‖p.1‖ ∧ 1 - ‖s.1‖ ≤ p.2 := by
  have h2 : s.2 = 1 - ‖s.1‖ := by have := hs.2.2; linarith
  unfold strip
  simp only [Set.mem_ofPred_eq, h2]
  constructor
  · rintro ⟨-, hr, hlo, hhi⟩; exact ⟨hr, by linarith, hhi⟩
  · rintro ⟨hr, hle, hhi⟩; exact ⟨hs, hr, by linarith, hhi⟩

/-- **G5, with both arms landing.** Among points both of whose arms land, those lighting `s` are
exactly the rectangle `ρ ≤ r ≤ 1`, `1 − ρ ≤ h ≤ 1` in `s`'s half-plane. -/
theorem mem_strip_and_law_iff {s p : Point} (hs : s ∈ coneSurface) :
    s ∈ strip p ∧ Law p ↔
      SameRay ℝ s.1 p.1 ∧ ‖s.1‖ ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ 1 - ‖s.1‖ ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [mem_strip_iff hs]
  unfold Law
  rw [dropMeets_iff, acrossMeets_iff]
  have hs1 : ‖s.1‖ ≤ 1 := by have := hs.2.2; have := hs.1; linarith
  constructor
  · rintro ⟨⟨hr, hle, hhi⟩, ⟨h1, -⟩, -, hz, -⟩; exact ⟨hr, hle, h1, hhi, hz⟩
  · rintro ⟨hr, hle, h1, hhi, hz⟩
    exact ⟨⟨hr, hle, hhi⟩, ⟨h1, by linarith⟩, by linarith, hz, by linarith⟩

/-- **G5, the area.** That rectangle, in the (radius, height) half-plane, has area `ρ (1 − ρ)`. -/
theorem receiving_rectangle_area {ρ : ℝ} (h1 : ρ ≤ 1) :
    volume (Set.Icc ρ 1 ×ˢ Set.Icc (1 - ρ) 1 : Set (ℝ × ℝ)) = ENNReal.ofReal (ρ * (1 - ρ)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- **G5, the profile for places spread uniformly in space.** Weighting the rectangle by the
radius (the volume element per unit angle around the axis is `r dr dh`) gives `ρ (1 − ρ²)/2`. -/
theorem uniform_profile (ρ : ℝ) : (∫ r in ρ..1, r) * ρ = ρ * (1 - ρ ^ 2) / 2 := by
  rw [integral_id]; ring

/-- **G5, the profile is largest at `ρ = 1/√3`** (written `√3/3`), among `ρ ≥ 0`. -/
theorem uniform_profile_max {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * (1 - ρ ^ 2) / 2 ≤ (√3 / 3) * (1 - (√3 / 3) ^ 2) / 2 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √3 / 3 := by positivity
  have hc2 : (√3 / 3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
  set c := √3 / 3
  have key : c * (1 - c ^ 2) - ρ * (1 - ρ ^ 2) = (ρ - c) ^ 2 * (ρ + 2 * c) := by
    linear_combination (3 * (ρ - c)) * hc2
  have : 0 ≤ (ρ - c) ^ 2 * (ρ + 2 * c) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- **G5, in the height of the surface point.** With `t = 1 − ρ` (the height of `s`), the same
profile reads `(1 − (1 − t)²)(1 − t)/2`. -/
theorem uniform_profile_in_height (t : ℝ) :
    (1 - t) * (1 - (1 - t) ^ 2) / 2 = (1 - (1 - t) ^ 2) * (1 - t) / 2 := by ring

/-! ## G8. Strips in different directions meet at most at the apex -/

/-- **G8.** For two points at height at most 1 in different directions around the axis (horizontal
positions not on one ray; in particular both off the axis), a common point of their strips is the
apex A, and then both points are at height exactly 1. -/
theorem strips_meet_only_at_apex {p p' q : Point} (hp : p.2 ≤ 1) (hp' : p'.2 ≤ 1)
    (hdir : ¬ SameRay ℝ p.1 p'.1) (hq : q ∈ strip p) (hq' : q ∈ strip p') :
    q.1 = 0 ∧ q.2 = 1 ∧ p.2 = 1 ∧ p'.2 = 1 := by
  obtain ⟨⟨-, -, hs⟩, hr, -, hhi⟩ := hq
  obtain ⟨-, hr', -, hhi'⟩ := hq'
  have hq0 : q.1 = 0 := by
    by_contra hne
    exact hdir (hr.symm.trans hr' (fun h => absurd h hne))
  rw [hq0, norm_zero] at hs
  exact ⟨hq0, by linarith, by linarith, by linarith⟩

/-- **G8, strictly below A.** Points below height 1 in different directions have disjoint strips. -/
theorem strips_disjoint {p p' : Point} (hp : p.2 < 1) (hp' : p'.2 < 1)
    (hdir : ¬ SameRay ℝ p.1 p'.1) : Disjoint (strip p) (strip p') := by
  rw [Set.disjoint_left]
  intro q hq hq'
  have := (strips_meet_only_at_apex hp.le hp'.le hdir hq hq').2.2.1
  linarith

/-- **G8, in the approved domain.** Two cells (places outside the cone below height 1) in
different directions have disjoint strips. -/
theorem cell_strips_disjoint {P P' : Place} (hP : IsCell P) (hP' : IsCell P')
    (hdir : ¬ SameRay ℝ (toPoint P).1 (toPoint P').1) :
    Disjoint (strip (toPoint P)) (strip (toPoint P')) :=
  strips_disjoint hP.2 hP'.2 hdir

/-- **G8, the height bound is needed.** Two points above A, in opposite directions, share A. -/
theorem strips_share_apex_above :
    ∃ p p' : Point, 1 < p.2 ∧ 1 < p'.2 ∧ ¬ SameRay ℝ p.1 p'.1 ∧
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈ strip p ∩ strip p' := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by
    intro h
    have : ‖e‖ = 1 := by simp [e]
    rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨(e, 2), (-e, 2), by norm_num, by norm_num, fun h => he (eq_zero_of_sameRay_self_neg h),
    ⟨⟨by norm_num, le_rfl, by simp⟩, SameRay.zero_left _, by simp, by norm_num⟩,
    ⟨⟨by norm_num, le_rfl, by simp⟩, SameRay.zero_left _, by simp, by norm_num⟩⟩

/-! ## G9. The bridge identity -/

/-- **G9.** For all real `r, h`, with `d = r + h − 1`: `r² − (1 − h)² = d (d + 2 (1 − h))`. An
identity; it gives neither side a meaning. -/
theorem bridge (r h : ℝ) :
    r ^ 2 - (1 - h) ^ 2 = (r + h - 1) * ((r + h - 1) + 2 * (1 - h)) := by ring

/-- **G9, with the square root (corrected).** With `D = 1 − h`, `d = r − D` and
`σ = √(r² − D²)`: `σ² = d (d + 2D)` iff `|D| ≤ |r|`. -/
theorem bridge_sqrt_iff (r D : ℝ) :
    (√(r ^ 2 - D ^ 2)) ^ 2 = (r - D) * ((r - D) + 2 * D) ↔ |D| ≤ |r| := by
  rw [show (r - D) * ((r - D) + 2 * D) = r ^ 2 - D ^ 2 by ring, ← sq_le_sq, ← sub_nonneg]
  constructor
  · intro h
    by_contra hneg
    rw [Real.sqrt_eq_zero'.2 (not_le.1 hneg).le] at h
    nlinarith
  · intro h; exact Real.sq_sqrt h

/-- **G9 as stated, for a distance from the axis (`r ≥ 0`).** -/
theorem bridge_sqrt_iff_of_nonneg {r D : ℝ} (hr : 0 ≤ r) :
    (√(r ^ 2 - D ^ 2)) ^ 2 = (r - D) * ((r - D) + 2 * D) ↔ |D| ≤ r := by
  rw [bridge_sqrt_iff, abs_of_nonneg hr]

/-! ## G11. The slice ratio -/

/-- ADDED candidate encoding, adopts nothing: the horizontal cross-section of the solid cone at
height `h`. -/
def slice (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | (x, h) ∈ cone}

theorem slice_eq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    slice h = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - h) := by
  ext x
  simp only [slice, cone, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨h0, h1, h'⟩⟩

/-- The volume of the cone per unit height at height `h`: the area of its slice, `π (1 − h)²`
(from Mathlib's area of a disc). -/
theorem slice_volume {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume (slice h) = ENNReal.ofReal (π * (1 - h) ^ 2) := by
  rw [slice_eq h0 h1, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Along a generator of the surface, a rise `Δh` moves the radius by `−Δh`, so the length along
the surface is `√2 |Δh|`: the slant length per unit height is `√2`. -/
theorem generator_length (h₁ h₂ : ℝ) :
    √(((1 - h₁) - (1 - h₂)) ^ 2 + (h₁ - h₂) ^ 2) = √2 * |h₁ - h₂| := by
  rw [show ((1 - h₁) - (1 - h₂)) ^ 2 + (h₁ - h₂) ^ 2 = 2 * (h₁ - h₂) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

/-- Lateral area per unit height at height `h`: the slice's circumference `2π(1 − h)` times the
slant length per unit height `√2` (`generator_length`). The circumference is the classical
formula; it is not derived here from a surface measure. -/
def lateralPerHeight (h : ℝ) : ℝ := 2 * π * (1 - h) * √2

/-- Volume per unit height at height `h`, `π (1 − h)²` (`slice_volume`). -/
def volumePerHeight (h : ℝ) : ℝ := π * (1 - h) ^ 2

theorem volumePerHeight_eq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (volume (slice h)).toReal = volumePerHeight h := by
  rw [slice_volume h0 h1, ENNReal.toReal_ofReal (by positivity), volumePerHeight]

/-- **G11.** For `h < 1`: lateral area per unit height over volume per unit height is
`2√2/(1 − h)`. -/
theorem slice_ratio {h : ℝ} (h1 : h < 1) :
    lateralPerHeight h / volumePerHeight h = 2 * √2 / (1 - h) := by
  have hd : (1 - h) ≠ 0 := by linarith
  have hp : π ≠ 0 := Real.pi_ne_zero
  unfold lateralPerHeight volumePerHeight
  field_simp

end

end ObeliskV1.CastGeometry
