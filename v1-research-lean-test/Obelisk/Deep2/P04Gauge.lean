import Obelisk.Deep.Breakthrough

/-!
# P04-45-free-a: the slope gauge. PROPOSED research, NOT Obelisk theory.

Wave 1 of deep pass 2, lens "the 45 degrees without the pairing".
A horizontal stretch by `k > 0` (keep height and direction, multiply axis distance by `k`)
carries the 45° reference cone onto the round cone of slope `k`, multiplies departure by `k`,
multiplies every volume by `k²`, keeps ray dominance, and turns every admissible normalization
into an admissible normalization that gives the same L3. The ruled pairing is the one ruled item
that does not travel: it transports to a *weighted* pairing, and with the unweighted (ruled)
pairing the zero-coincidence fails on both sides of 45°.

ADDED objects (research only): `stretch`, `stretchL`, `coneK`, `depK`, `transportN`, `pairK`.
No existing file is edited.
-/

namespace Obelisk.Deep2.P04

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-- ADDED: the horizontal stretch by `k`: height kept, horizontal position multiplied by `k`. -/
def stretch (k : ℝ) (p : Point) : Point := (k • p.1, p.2)

/-- The same map, as a linear map (used for the volume law). -/
def stretchL (k : ℝ) : Point →ₗ[ℝ] Point :=
  LinearMap.prodMap (k • LinearMap.id) LinearMap.id

lemma stretchL_apply (k : ℝ) (p : Point) : stretchL k p = stretch k p := by
  simp [stretchL, stretch, LinearMap.prodMap_apply]

/-- ADDED: the round cone of slope `k` in A's slab (base radius `k`, unit height). -/
def coneK (k : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ k * (1 - p.2)}

theorem coneK_one : coneK 1 = cone := by
  ext p; simp [coneK, cone]

/-- ADDED: departure measured against the slope-`k` cone. -/
def depK (k : ℝ) (p : Point) : ℝ := ‖p.1‖ - k * (1 - p.2)

/-- `depK 1` is the ruled departure (axis distance minus `1 − height`). -/
theorem depK_one (p : Point) : depK 1 p = ‖p.1‖ - (1 - p.2) := by simp [depK]

/-- **Gauge 1.** The stretch carries the reference cone exactly onto the slope-`k` cone. -/
theorem stretch_mem_coneK {k : ℝ} (hk : 0 < k) (p : Point) :
    stretch k p ∈ coneK k ↔ p ∈ cone := by
  simp only [coneK, cone, stretch, Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, b, le_of_mul_le_mul_left c hk⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, mul_le_mul_of_nonneg_left c hk.le⟩

/-- **Gauge 2.** Departure is multiplied by `k` (so its zero and its order are kept). -/
theorem depK_stretch {k : ℝ} (hk : 0 < k) (p : Point) :
    depK k (stretch k p) = k * depK 1 p := by
  simp only [depK, stretch, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  ring

/-- **Gauge 3.** Ray dominance (same height, further out on the same horizontal ray) is kept. -/
theorem rayDom_stretch {k : ℝ} (hk : 0 < k) (p q : Point) :
    RayDom (stretch k p) (stretch k q) ↔ RayDom p q := by
  unfold RayDom stretch
  constructor
  · rintro ⟨hh, c, hc, hq⟩
    refine ⟨hh, c, hc, ?_⟩
    change k • q.1 = c • k • p.1 at hq
    have hq' : k • q.1 = k • (c • p.1) := by rw [hq]; exact smul_comm c k p.1
    exact smul_right_injective _ hk.ne' hq'
  · rintro ⟨hh, c, hc, hq⟩
    refine ⟨hh, c, hc, ?_⟩
    show k • q.1 = c • k • p.1
    rw [hq]; exact smul_comm k c p.1

theorem det_stretchL (k : ℝ) : LinearMap.det (stretchL k) = k ^ 2 := by
  rw [stretchL, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  simp

/-- **Gauge 4.** Every volume is multiplied by `k²`. -/
theorem volume_stretch_image (k : ℝ) (s : Set Point) :
    volume (stretch k '' s) = ENNReal.ofReal (k ^ 2) * volume s := by
  haveI : (volume : Measure Point).IsAddHaarMeasure := by
    show ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hf : (⇑(stretchL k)) = stretch k := funext (stretchL_apply k)
  rw [← hf, MeasureTheory.Measure.addHaar_image_linearMap, det_stretchL,
    abs_of_nonneg (sq_nonneg k)]

theorem stretch_injective {k : ℝ} (hk : 0 < k) : Function.Injective (stretch k) := by
  intro p q h
  simp only [stretch, Prod.mk.injEq] at h
  exact Prod.ext (smul_right_injective _ hk.ne' h.1) h.2

theorem image_stretch_cone {k : ℝ} (hk : 0 < k) : stretch k '' cone = coneK k := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (stretch_mem_coneK hk p).mpr hp
  · intro hq
    have hback : stretch k (stretch k⁻¹ q) = q := by
      simp [stretch, smul_smul, mul_inv_cancel₀ hk.ne']
    refine ⟨stretch k⁻¹ q, ?_, hback⟩
    rw [← stretch_mem_coneK hk, hback]; exact hq

/-- The slope-`k` cone has volume `k² π / 3`. -/
theorem volume_coneK {k : ℝ} (hk : 0 < k) : volume (coneK k) = ENNReal.ofReal (k ^ 2 * (π / 3)) := by
  rw [← image_stretch_cone hk, volume_stretch_image, volume_cone,
    ← ENNReal.ofReal_mul (sq_nonneg k)]

/-- **Gauge 5 (the gap).** For any carrier containing the cone, the stretched residual is the
residual of the stretched carrier against the slope-`k` cone, with `k²` times the volume. -/
theorem residual_stretch {k : ℝ} (hk : 0 < k) (S : Set Point) :
    volume (stretch k '' S \ coneK k) = ENNReal.ofReal (k ^ 2) * volume (S \ cone) := by
  rw [← image_stretch_cone hk, ← Set.image_sdiff (stretch_injective hk), volume_stretch_image]

/-- ADDED: the transported normalization (rescale the raw change by `1/k²`, then apply `n`). -/
def transportN (k : ℝ) (hk : 0 < k) (n : Normalization) : Normalization where
  toFun x := n.toFun (x * (k ^ 2)⁻¹)
  map_zero := by simp [n.map_zero]
  strictMono := fun a b hab => n.strictMono (mul_lt_mul_of_pos_right hab (by positivity))
  bounded := fun x => n.bounded _

/-- **Gauge 6 (L3).** The transported normalization reads the stretched raw change exactly as
`n` reads the original one, so every L3 (hence every V and every verdict) is the same. -/
theorem transportN_apply {k : ℝ} (hk : 0 < k) (n : Normalization) (x : ℝ) :
    (transportN k hk n).toFun (k ^ 2 * x) = n.toFun x := by
  have hk2 : k ^ 2 ≠ 0 := by positivity
  show n.toFun (k ^ 2 * x * (k ^ 2)⁻¹) = n.toFun x
  rw [mul_comm (k ^ 2) x, mul_assoc, mul_inv_cancel₀ hk2, mul_one]

/-- ADDED: the pairing that the stretch carries the ruled pairing to (horizontal weight `1/k²`). -/
def pairK (k : ℝ) (y q : Plane × ℝ) : ℝ := inner ℝ y.1 q.1 / k ^ 2 + y.2 * q.2

/-- **Breaking 1.** The ruled pairing does not travel as itself: it travels to the weighted one.
So the ruled pairing equals its own transport only at `k = 1` (see `pairK_one`). -/
theorem pairK_stretch {k : ℝ} (hk : 0 < k) (p q : Point) :
    pairK k (fromA (stretch k q)) (fromA (stretch k p)) = pair (fromA q) (fromA p) := by
  have hk2 : k ^ 2 ≠ 0 := by positivity
  simp only [pairK, fromA, stretch, pair, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem pairK_one (y q : Plane × ℝ) : pairK 1 y q = pair y q := by
  simp [pairK, pair]

/-- **Breaking 2 (k > 1).** With the ruled (unweighted) pairing, a wider cone has two places on
its own surface (departure 0) that oppose each other: zero departure no longer gives zero
interior residual. -/
theorem surface_opposed_of_gt {k : ℝ} (hk : 1 < k) :
    ∃ p q : Point, p ∈ coneK k ∧ q ∈ coneK k ∧ depK k p = 0 ∧ depK k q = 0 ∧
      pair (fromA q) (fromA p) < 0 := by
  have hk0 : 0 < k := by linarith
  refine ⟨(k • e0, 0), ((-k) • e0, 0), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_refl _, by norm_num, ?_⟩
    simp [norm_smul, norm_e0, abs_of_pos hk0]
  · refine ⟨le_refl _, by norm_num, ?_⟩
    simp [norm_smul, norm_e0, abs_of_pos hk0]
  · simp [depK, norm_smul, norm_e0, abs_of_pos hk0]
  · simp [depK, norm_smul, norm_e0, abs_of_pos hk0]
  · simp only [pair, fromA, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_e0]
    nlinarith

/-- **Breaking 3 (k < 1).** With the ruled pairing, a narrower cone leaves a dead zone: a place at
positive departure that opposes no place of the cone, so positive departure no longer forces a
positive interior residual. -/
theorem dead_zone_of_lt {k : ℝ} (_hk0 : 0 < k) (hk : k < 1) :
    ∃ p : Point, 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 < depK k p ∧
      ∀ q ∈ coneK k, 0 ≤ pair (fromA q) (fromA p) := by
  refine ⟨(e0, 0), le_refl _, by norm_num, ?_, ?_⟩
  · simp [depK, norm_e0]; linarith
  · rintro q ⟨h0, h1, h2⟩
    show 0 ≤ inner ℝ q.1 e0 + (1 - q.2) * (1 - 0)
    have hi : -‖q.1‖ ≤ inner ℝ q.1 e0 := by
      have := abs_real_inner_le_norm q.1 e0
      rw [norm_e0, mul_one] at this
      linarith [neg_abs_le (inner ℝ q.1 e0)]
    nlinarith

/-- At `k = 1` neither defect occurs (the ruled `irv_eq_zero_iff`); the self-duality form is
`restingInterior_iff`, re-exported here for the classification. -/
theorem zero_coincidence_iff (k : ℝ) (hk : 0 < k) :
    {q | q ∈ dual (trunc k) ∧ q.2 ≤ 1} = trunc k ↔ k = 1 :=
  restingInterior_iff k hk

end

end Obelisk.Deep2.P04

#print axioms Obelisk.Deep2.P04.residual_stretch
#print axioms Obelisk.Deep2.P04.depK_stretch
#print axioms Obelisk.Deep2.P04.rayDom_stretch
#print axioms Obelisk.Deep2.P04.transportN_apply
#print axioms Obelisk.Deep2.P04.pairK_stretch
#print axioms Obelisk.Deep2.P04.surface_opposed_of_gt
#print axioms Obelisk.Deep2.P04.dead_zone_of_lt
#print axioms Obelisk.Deep2.P04.volume_coneK
