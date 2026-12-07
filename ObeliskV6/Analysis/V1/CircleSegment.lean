import ObeliskV6.Analysis.V1.Interior

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CircleSegment.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The circle-segment formula: the interior share of one departing expression

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* `carvedClosed`, `carved_pair`, `volume_carved_eq_carvedClosed`,
`carvedClosed_eq_coneOver` and `interior_share_single` (the circle-segment formula read as the
interior share of one cell: the carved region is cut out by the pairing). *Do not rest on it:* the
segment, cap and cone-over geometry and its volumes (`segA`, `baseCap`, the rotations `rotFun`,
`rotLin`, `rotIsom`, `coneOver`, `volume_coneOver`, `volume_cap_e0`, `integral_sqrt_cap`,
`volume_baseCap` and the lemmas between them): the formula `(arccos a − a √(1 − a²)) / π` as a
function of `segA` is plain geometry.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

A single expression at height `h < 1` with departure `d > 0`. With
`a = (1 - h) / ((1 - h) + d)`, its interior share is

  `ι = (arccos a - a * √(1 - a²)) / π`.

The proof reduces the carved region `cone \ exprInterior {p}` to a cone over the circular
segment of the base disk cut by a chord at signed distance `-a` from the center, computes the
segment's area by a one-variable substitution, and lifts it back to the cone by Cavalieri.
No existing file is edited.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

open scoped Pointwise

noncomputable section

/-! ## 1. The reduced parameter and the base cap -/

/-- The reduced parameter `a = (1 - h) / ((1 - h) + d)`. -/
def segA (h d : ℝ) : ℝ := (1 - h) / ((1 - h) + d)

/-- The circular segment of the unit disk cut by the half-space `⟨y, u⟩ ≤ -a`. -/
def baseCap (a : ℝ) (u : Plane) : Set Plane := {y | ‖y‖ ≤ 1 ∧ inner ℝ y u ≤ -a}

lemma inner_e0 (y : Plane) : inner ℝ y e0 = y.ofLp 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

lemma norm_sq_ofLp (y : Plane) : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ## 2. A rotation of the plane carrying `e0` to a unit vector `u` -/

/-- Complex multiplication by `u`, a rotation of the plane. -/
def rotFun (u : Plane) (y : Plane) : Plane :=
  !₂[u.ofLp 0 * y.ofLp 0 - u.ofLp 1 * y.ofLp 1, u.ofLp 1 * y.ofLp 0 + u.ofLp 0 * y.ofLp 1]

/-- The conjugate (complex) of `u`. -/
def conjVec (u : Plane) : Plane := !₂[u.ofLp 0, -u.ofLp 1]

lemma rotFun_sq (u y : Plane) (hunit : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1) :
    ‖rotFun u y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [norm_sq_ofLp, norm_sq_ofLp]
  simp [rotFun]
  nlinarith [hunit]

lemma ofLp_sq_eq_one_of_norm (u : Plane) (hu : ‖u‖ = 1) :
    u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
  have hsq := congrArg (fun r : ℝ => r ^ 2) hu
  rw [norm_sq_ofLp] at hsq
  simpa using hsq

/-- The linear map `y ↦ (complex product of u and y)`. -/
def rotLin (u : Plane) : Plane →ₗ[ℝ] Plane where
  toFun := rotFun u
  map_add' := by
    intro x y
    ext i <;> fin_cases i <;> simp [rotFun, mul_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  map_smul' := by
    intro c x
    ext i <;> fin_cases i <;> (simp [rotFun]; ring)

lemma rotLin_e0 (u : Plane) : rotLin u e0 = u := by
  ext i <;> fin_cases i <;> simp [rotLin, rotFun, e0]

lemma rotLin_conj (u : Plane) (hunit : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1) (x : Plane) :
    rotLin u (rotLin (conjVec u) x) = x := by
  ext i
  fin_cases i
  · simp [rotLin, rotFun, conjVec]
    nlinarith [show (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * x.ofLp 0 = x.ofLp 0 from by rw [hunit, one_mul]]
  · simp [rotLin, rotFun, conjVec]
    nlinarith [show (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * x.ofLp 1 = x.ofLp 1 from by rw [hunit, one_mul]]

lemma conj_rotLin (u : Plane) (hunit : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1) (x : Plane) :
    rotLin (conjVec u) (rotLin u x) = x := by
  ext i
  fin_cases i
  · simp [rotLin, rotFun, conjVec]
    nlinarith [show (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * x.ofLp 0 = x.ofLp 0 from by rw [hunit, one_mul]]
  · simp [rotLin, rotFun, conjVec]
    nlinarith [show (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * x.ofLp 1 = x.ofLp 1 from by rw [hunit, one_mul]]

/-- Complex multiplication by a unit vector is an isometry of the plane. -/
noncomputable def rotIsom (u : Plane) (hu : ‖u‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  have hunit := ofLp_sq_eq_one_of_norm u hu
  let e : Plane ≃ₗ[ℝ] Plane :=
    LinearEquiv.ofLinearMap (rotLin u) (rotLin (conjVec u))
      (by
        apply LinearMap.ext
        intro x
        exact rotLin_conj u hunit x)
      (by
        apply LinearMap.ext
        intro x
        exact conj_rotLin u hunit x)
  exact
  { toLinearEquiv := e
    norm_map' := by
      intro x
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simpa [e, rotLin] using rotFun_sq u x hunit }

lemma rotIsom_e0 (u : Plane) (hu : ‖u‖ = 1) : rotIsom u hu e0 = u := by
  simp [rotIsom, rotLin_e0]

/-! ## 3. The area of the base cap -/

-- Measure-preserving identification of the plane with ℝ × ℝ.
lemma measurePreserving_plane_ofLp_finTwo :
    MeasurePreserving (fun y : Plane => (y.ofLp 0, y.ofLp 1)) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (fun y : Plane => y.ofLp) volume (volume : Measure (Fin 2 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume.prod volume) := by
    simpa [volume_pi] using
      (measurePreserving_piFinTwo (α := fun _ : Fin 2 => ℝ) (μ := fun _ => volume))
  exact h2.comp h1

lemma baseCap_preimage_e0 (a : ℝ) :
    (fun y : Plane => (y.ofLp 0, y.ofLp 1)) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.1 ≤ -a} =
      baseCap a e0 := by
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, baseCap]
  constructor
  · rintro ⟨hball, hx⟩
    constructor
    · have hsq : ‖y‖ ^ 2 ≤ 1 := by
        rw [norm_sq_ofLp]
        simpa using hball
      nlinarith [norm_nonneg y]
    · simpa [inner_e0] using hx
  · rintro ⟨hnorm, hinner⟩
    constructor
    · have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y, hnorm]
      rw [norm_sq_ofLp] at hsq
      simpa using hsq
    · simpa [inner_e0] using hinner

-- The volume of a region between two curves with closed endpoints (lintegral form).
theorem volume_region_between_cc_eq_lintegral (f g : ℝ → ℝ) (s : Set ℝ)
    (hf : Measurable f) (hg : Measurable g) (hs : MeasurableSet s) :
    (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ∫⁻ y in s, ENNReal.ofReal ((g - f) y) ∂volume := by
  classical
  rw [Measure.prod_apply]
  · have h : (fun x : ℝ => volume {a : ℝ | x ∈ s ∧ a ∈ Set.Icc (f x) (g x)}) =
        s.indicator (fun x : ℝ => ENNReal.ofReal (g x - f x)) := by
      funext x
      rw [Set.indicator_apply]
      split_ifs with hx
      · have hx' : {a : ℝ | x ∈ s ∧ a ∈ Set.Icc (f x) (g x)} = Set.Icc (f x) (g x) := by
          ext a; simp [hx, Set.Icc]
        rw [hx', Real.volume_Icc]
      · have hx' : {a : ℝ | x ∈ s ∧ a ∈ Set.Icc (f x) (g x)} = ∅ := by
          ext a; simp [hx]
        rw [hx', measure_empty]
    simp only [Set.preimage_ofPred_eq]
    rw [h, lintegral_indicator] <;> simp only [hs, Pi.sub_apply]
  · exact measurableSet_region_between_cc hf hg hs

theorem volume_region_between_cc_eq_integral (f g : ℝ → ℝ) (s : Set ℝ)
    (hf : Measurable f) (hg : Measurable g) (f_int : IntegrableOn f s volume)
    (g_int : IntegrableOn g s volume) (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ y in s, (g - f) y ∂volume) := by
  have h : g - f =ᵐ[volume.restrict s] fun x => Real.toNNReal (g x - f x) :=
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall (fun x hx =>
      (Real.coe_toNNReal _ (sub_nonneg.2 (hfg x hx))).symm)))
  rw [volume_region_between_cc_eq_lintegral f g s hf hg hs,
    integral_congr_ae h, lintegral_congr_ae, lintegral_coe_eq_integral _ ((integrable_congr h).mp (g_int.sub f_int))]
  rfl

/-- The substitution identity `∫_{-1}^{-a} √(1 - x²) = (arccos a - a√(1 - a²)) / 2`. -/
lemma integral_sqrt_cap (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2) =
      (Real.arccos a - a * Real.sqrt (1 - a ^ 2)) / 2 := by
  have hch := intervalIntegral.integral_comp_mul_deriv (f := cos) (f' := fun t => -sin t)
    (g := fun x => Real.sqrt (1 - x ^ 2)) (a := π) (b := π - Real.arccos a)
    (by intro t ht; exact hasDerivAt_cos t) (by fun_prop) (by fun_prop)
  have h0 : 0 < π - Real.arccos a := by
    linarith [(Real.arccos_lt_pi (x := a)).2 (by linarith [ha0])]
  have hlhs : ∫ t in π..(π - Real.arccos a), (fun x => Real.sqrt (1 - x ^ 2)) (cos t) * (-sin t) =
      ∫ t in (π - Real.arccos a)..π, sin t ^ 2 := by
    calc
      ∫ t in π..(π - Real.arccos a), Real.sqrt (1 - cos t ^ 2) * (-sin t)
          = ∫ t in π..(π - Real.arccos a), sin t * (-sin t) := by
              apply intervalIntegral.integral_congr
              intro t ht
              have hle : π - Real.arccos a ≤ π := by linarith [Real.arccos_nonneg a]
              have hmem : π - Real.arccos a ≤ t ∧ t ≤ π := by
                have hmm : t ∈ Set.Icc (min π (π - Real.arccos a)) (max π (π - Real.arccos a)) := by
                  simpa [Set.uIcc] using ht
                rw [min_eq_right hle, max_eq_left hle] at hmm
                exact hmm
              have ht' : 0 ≤ t ∧ t ≤ π := ⟨le_trans h0.le hmem.1, hmem.2⟩
              change Real.sqrt (1 - cos t ^ 2) * (-sin t) = sin t * (-sin t)
              rw [← Real.sin_eq_sqrt_one_sub_cos_sq ht'.1 ht'.2]
      _ = ∫ t in π..(π - Real.arccos a), -(sin t ^ 2) := by
              refine intervalIntegral.integral_congr (fun t _ => ?_)
              ring
      _ = -∫ t in π..(π - Real.arccos a), sin t ^ 2 := by simp [intervalIntegral.integral_neg]
      _ = ∫ t in (π - Real.arccos a)..π, sin t ^ 2 := by rw [intervalIntegral.integral_symm]; ring
  have hrhs : ∫ x in cos π..cos (π - Real.arccos a), Real.sqrt (1 - x ^ 2) =
      ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2) := by
    have hcπ : cos π = -1 := by norm_num [Real.cos_pi]
    have hcsub : cos (π - Real.arccos a) = -a := by
      rw [Real.cos_pi_sub, Real.cos_arccos (by linarith [ha0.le, ha1.le]) (by linarith [ha1.le])]
    rw [hcπ, hcsub]
  have hmain : ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2) =
      ∫ t in (π - Real.arccos a)..π, sin t ^ 2 := by
    calc ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2)
        = ∫ x in cos π..cos (π - Real.arccos a), Real.sqrt (1 - x ^ 2) := by rw [hrhs]
        _ = ∫ t in π..(π - Real.arccos a), (fun x => Real.sqrt (1 - x ^ 2)) (cos t) * (-sin t) := by
            simpa [Function.comp_apply] using hch.symm
        _ = ∫ t in (π - Real.arccos a)..π, sin t ^ 2 := hlhs
  rw [hmain, integral_sin_sq]
  have hsin : sin (π - Real.arccos a) = Real.sqrt (1 - a ^ 2) := by
    rw [Real.sin_pi_sub, Real.sin_arccos]
  have hcos : cos (π - Real.arccos a) = -a := by
    rw [Real.cos_pi_sub, Real.cos_arccos (by linarith [ha0.le, ha1.le]) (by linarith [ha1.le])]
  have hsinπ : sin π = 0 := by norm_num [Real.sin_pi]
  have hcosπ : cos π = -1 := by norm_num [Real.cos_pi]
  rw [hsin, hcos, hsinπ, hcosπ]
  ring_nf

lemma segment_area_nonneg (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 ≤ Real.arccos a - a * Real.sqrt (1 - a ^ 2) := by
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_nonneg (by linarith [ha1]) (fun x hx => Real.sqrt_nonneg _)
  rw [integral_sqrt_cap a ha0 ha1] at hnonneg
  linarith

lemma volume_cap_e0 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    volume (baseCap a e0) = ENNReal.ofReal (Real.arccos a - a * Real.sqrt (1 - a ^ 2)) := by
  have htr : volume (baseCap a e0) =
      (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.1 ≤ -a} := by
    have hmp := measurePreserving_plane_ofLp_finTwo
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.1 ≤ -a} := by
      exact ((isClosed_le (show Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) from
        ((continuous_fst : Continuous (fun p : ℝ × ℝ => p.1)).pow 2).add
          ((continuous_snd : Continuous (fun p : ℝ × ℝ => p.2)).pow 2))
        (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℝ)))).inter
        (isClosed_le (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
          (continuous_const : Continuous (fun _ : ℝ × ℝ => (-a : ℝ))))).measurableSet
    have hpre := hmp.measure_preimage (hmeas.nullMeasurableSet)
    rw [baseCap_preimage_e0] at hpre
    exact hpre
  rw [htr]
  let f : ℝ → ℝ := fun x => -Real.sqrt (1 - x ^ 2)
  let g : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2)
  have hset : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.1 ≤ -a} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) (-a) ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} := by
    ext p
    constructor
    · rintro ⟨hball, hx⟩
      constructor
      · constructor
        · have hsq : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
          have habs : |p.1| ≤ 1 := (sq_le_one_iff_abs_le_one p.1).mp hsq
          exact (abs_le.mp habs).1
        · exact hx
      · constructor
        · have h1sub : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [sq_nonneg p.1]
          have hs2 : p.2 ^ 2 ≤ 1 - p.1 ^ 2 := by nlinarith
          have habs : |p.2| ≤ Real.sqrt (1 - p.1 ^ 2) := by
            rw [Real.le_sqrt (abs_nonneg p.2) h1sub]
            simpa [sq_abs] using hs2
          linarith [(abs_le.mp habs).1]
        · have h1sub : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [sq_nonneg p.1]
          have hs2 : p.2 ^ 2 ≤ 1 - p.1 ^ 2 := by nlinarith
          have habs : |p.2| ≤ Real.sqrt (1 - p.1 ^ 2) := by
            rw [Real.le_sqrt (abs_nonneg p.2) h1sub]
            simpa [sq_abs] using hs2
          exact (abs_le.mp habs).2
    · rintro ⟨hx, hy⟩
      constructor
      · have hx' : -1 ≤ p.1 ∧ p.1 ≤ -a := hx
        have hy' : -Real.sqrt (1 - p.1 ^ 2) ≤ p.2 ∧ p.2 ≤ Real.sqrt (1 - p.1 ^ 2) := hy
        have h1sub : 0 ≤ 1 - p.1 ^ 2 := by
          have hpa : |p.1| ≤ 1 := by
            exact abs_le.mpr ⟨hx'.1, le_trans hx'.2 (by linarith [ha0])⟩
          have hpsq : p.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one p.1).mpr hpa
          nlinarith
        have habs2 : |p.2| ≤ Real.sqrt (1 - p.1 ^ 2) := abs_le.mpr hy'
        have hp2sq : p.2 ^ 2 ≤ 1 - p.1 ^ 2 := by
          rw [← Real.sq_sqrt h1sub]
          exact (sq_le_sq.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using habs2))
        nlinarith
      · exact hx.2
  rw [hset]
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) (-a)) volume :=
    (hf_cont.continuousOn.mono (Set.subset_univ _)).integrableOn_Icc
  have hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) (-a)) volume :=
    (hg_cont.continuousOn.mono (Set.subset_univ _)).integrableOn_Icc
  have hvol := volume_region_between_cc_eq_integral f g (Set.Icc (-1 : ℝ) (-a))
    (by fun_prop) (by fun_prop) hf_int hg_int measurableSet_Icc
    (by intro x hx; exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hint : ∫ x in (-1 : ℝ)..(-a), (g - f) x = Real.arccos a - a * Real.sqrt (1 - a ^ 2) := by
    have htwice : ∫ x in (-1 : ℝ)..(-a), (g - f) x =
        2 * ∫ x in (-1 : ℝ)..(-a), Real.sqrt (1 - x ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp [f, g, two_mul]
    rw [htwice, integral_sqrt_cap a ha0 ha1]
    ring
  have hsetint : (∫ y in Set.Icc (-1 : ℝ) (-a), (g - f) y ∂volume) = ∫ x in (-1 : ℝ)..(-a), (g - f) x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [ha1])]
  rw [hvol]
  congr 1
  rw [hsetint, hint]

/-! ## 4. The cone over a base set -/

/-- The cone over `S` with apex at `A = (0, 1)`. -/
def coneOver (S : Set Plane) : Set Point :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ∃ y ∈ S, q.1 = (1 - q.2) • y}

lemma isCompact_baseCap (a : ℝ) (u : Plane) : IsCompact (baseCap a u) := by
  unfold baseCap
  have hclosed : IsClosed {y : Plane | ‖y‖ ≤ 1 ∧ inner ℝ y u ≤ -a} :=
    (isClosed_le (continuous_norm.comp continuous_id) continuous_const).inter
      (isClosed_le (show Continuous (fun y : Plane => inner ℝ y u) from
        (continuous_id.inner (continuous_const : Continuous (fun _ : Plane => u)))) continuous_const)
  have hsub : {y : Plane | ‖y‖ ≤ 1 ∧ inner ℝ y u ≤ -a} ⊆ Metric.closedBall (0 : Plane) 1 := by
    intro y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
  exact (isCompact_closedBall (x := (0 : Plane)) (r := (1 : ℝ))).of_isClosed_subset hclosed hsub

lemma measurableSet_coneOver_of_isCompact {S : Set Plane} (hS : IsCompact S) :
    MeasurableSet (coneOver S) := by
  have hset : coneOver S = (fun z : ℝ × Plane => (z.1 • z.2, 1 - z.1)) '' (Set.Icc (0 : ℝ) 1 ×ˢ S) := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨h0, h1, y, hy, hqy⟩
      refine ⟨(1 - q.2, y), ⟨⟨?_, ?_⟩, hy⟩, ?_⟩
      · linarith
      · linarith
      · ext
        · simpa [hqy]
        · ring
    · intro hq
      rcases hq with ⟨z, hz, hqz⟩
      rcases hz with ⟨⟨ht0, ht1⟩, hy⟩
      rw [← hqz]
      refine ⟨by linarith, by linarith, z.2, hy, ?_⟩
      simp
  rw [hset]
  exact ((isCompact_Icc.prod hS).image (by fun_prop : Continuous (fun z : ℝ × Plane => (z.1 • z.2, 1 - z.1)))).isClosed.measurableSet

theorem volume_coneOver (S : Set Plane) (hS : IsCompact S) :
    volume (coneOver S) = ENNReal.ofReal ((volume S).toReal / 3) := by
  have hSfin : volume S ≠ ⊤ := ne_of_lt hS.measure_lt_top
  have hmeas : MeasurableSet (coneOver S) := measurableSet_coneOver_of_isCompact hS
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ z : ℝ, (fun x : Plane => (x, z)) ⁻¹' coneOver S =
      if z ∈ Set.Icc (0 : ℝ) 1 then (1 - z) • S else ∅ := by
    intro z
    ext x
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp [coneOver, hz, hz.1, hz.2, Set.mem_smul_set, eq_comm]
    · simp only [Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with hz | hz <;> simp [coneOver, not_le.mpr hz]
  simp_rw [hslice]
  have hsliceVol : (fun z : ℝ => volume (if z ∈ Set.Icc (0 : ℝ) 1 then (1 - z) • S else ∅)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => ENNReal.ofReal ((1 - z) ^ 2 * (volume S).toReal)) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [hz, ite_true, Set.indicator_of_mem]
      have h1z : 0 ≤ 1 - z := by linarith [hz.2]
      have hfin : Module.finrank ℝ Plane = 2 := by
        rw [finrank_euclideanSpace]
        norm_num
      rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume h1z S, hfin]
      conv_lhs => rw [(ENNReal.ofReal_toReal hSfin).symm]
      rw [ENNReal.ofReal_mul (sq_nonneg (1 - z))]
    · simp [hz]
  rw [hsliceVol, lintegral_indicator measurableSet_Icc]
  have hinteg : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * (volume S).toReal = (volume S).toReal / 3 := by
    rw [intervalIntegral.integral_mul_const]
    have h1 : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 = 1 / 3 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
      simp only [sub_zero, sub_self] at hsub
      rw [hsub, integral_pow]
      norm_num
    rw [h1]
    ring_nf
  rw [← hinteg]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (by fun_prop : Continuous (fun z => (1 - z) ^ 2 * (volume S).toReal)).integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun z => by positivity)

/-! ## 5. Null boundary and the carved region -/

lemma volume_graph_zero {f : Plane → ℝ} (hf : Measurable f) :
    volume {q : Point | q.2 = f q.1} = 0 := by
  have hmeas : MeasurableSet {q : Point | q.2 = f q.1} := by
    have h0 : MeasurableSet {q : Point | q.2 - f q.1 = 0} :=
      (measurable_snd.sub (hf.comp measurable_fst)) (measurableSet_singleton (0 : ℝ))
    simpa only [sub_eq_zero] using h0
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hpre : (fun x : Plane => volume (Prod.mk x ⁻¹' {q : Point | q.2 = f q.1})) = fun _ => (0 : ENNReal) := by
    funext x
    have hset : Prod.mk x ⁻¹' {q : Point | q.2 = f q.1} = {z : ℝ | z = f x} := by
      ext z
      simp
    rw [hset]
    simp
  rw [hpre, lintegral_zero]

/-- The closed carved region: the cone points that `q0` does not strictly oppose. -/
def carvedClosed (q0 : Point) : Set Point := {q | q ∈ cone ∧ pair (fromA q) (fromA q0) ≤ 0}

lemma axisDist_eq (p : Place) : p.axisDist = (1 - p.height) + p.departure := by
  unfold Place.departure coneRadius
  ring

lemma carved_pair (q : Point) (p : Place) :
    pair (fromA q) (fromA (toPoint p)) =
      inner ℝ q.1 (p.axisDist • dirVec p.direction) + (1 - q.2) * (1 - p.height) := by
  simp [pair, fromA, toPoint]

lemma volume_carved_eq_carvedClosed (p : Place) (hh : p.height < 1) :
    volume (cone \ exprInterior {toPoint p}) = volume (carvedClosed (toPoint p)) := by
  let q0 : Point := toPoint p
  have hsub : cone \ exprInterior {q0} ⊆ carvedClosed q0 := by
    intro q hq
    rw [mem_carved_single] at hq
    exact ⟨hq.1, le_of_lt hq.2⟩
  have hdiff : carvedClosed q0 \ (cone \ exprInterior {q0}) ⊆ {q : Point | pair (fromA q) (fromA q0) = 0} := by
    intro q hq
    have hc : q ∈ cone := hq.1.1
    have hle : pair (fromA q) (fromA q0) ≤ 0 := hq.1.2
    have hnot : q ∉ cone \ exprInterior {q0} := hq.2
    have hnotlt : ¬ pair (fromA q) (fromA q0) < 0 := by
      intro hlt
      exact hnot (mem_carved_single.mpr ⟨hc, hlt⟩)
    have hge : 0 ≤ pair (fromA q) (fromA q0) := le_of_not_gt hnotlt
    exact le_antisymm hle hge
  have hnull : volume {q : Point | pair (fromA q) (fromA q0) = 0} = 0 := by
    have h1h : 1 - p.height ≠ 0 := by linarith
    let f : Plane → ℝ := fun x => 1 + inner ℝ x (p.axisDist • dirVec p.direction) / (1 - p.height)
    have hset : {q : Point | pair (fromA q) (fromA q0) = 0} = {q : Point | q.2 = f q.1} := by
      ext q
      dsimp [f]
      rw [show pair (fromA q) (fromA q0) = inner ℝ q.1 (p.axisDist • dirVec p.direction) + (1 - q.2) * (1 - p.height) by
        simpa [q0] using (carved_pair q p)]
      constructor
      · intro h
        field_simp [h1h]
        nlinarith [h]
      · intro h
        field_simp [h1h] at h
        nlinarith [h]
    rw [hset]
    exact volume_graph_zero (by fun_prop : Measurable f)
  have hdiffnull : volume (carvedClosed q0 \ (cone \ exprInterior {q0})) = 0 :=
    measure_mono_null hdiff hnull
  have hmeas_ce : MeasurableSet (cone \ exprInterior {q0}) :=
    cone_isClosed.measurableSet.diff
      (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)
  have hmeas_cc : MeasurableSet (carvedClosed q0) := by
    unfold carvedClosed
    exact (cone_isClosed.inter (isClosed_le (show Continuous (fun q : Point => pair (fromA q) (fromA q0)) from
      (continuous_fst.inner continuous_const).add ((continuous_const.sub continuous_snd).mul continuous_const))
      continuous_const)).measurableSet
  have hmeas_diff : MeasurableSet (carvedClosed q0 \ (cone \ exprInterior {q0})) :=
    hmeas_cc.diff hmeas_ce
  have hdisj : Disjoint (cone \ exprInterior {q0}) (carvedClosed q0 \ (cone \ exprInterior {q0})) := by
    exact Set.disjoint_sdiff_right
  have hres : volume (carvedClosed q0) = volume (cone \ exprInterior {q0}) := by
    calc volume (carvedClosed q0)
        = volume ((cone \ exprInterior {q0}) ∪ (carvedClosed q0 \ (cone \ exprInterior {q0}))) := by
            rw [Set.union_sdiff_self, Set.union_eq_right.mpr hsub]
        _ = volume (cone \ exprInterior {q0}) + volume (carvedClosed q0 \ (cone \ exprInterior {q0})) := by
            rw [measure_union hdisj hmeas_diff]
        _ = volume (cone \ exprInterior {q0}) := by rw [hdiffnull, add_zero]
  exact hres.symm

lemma carvedClosed_eq_coneOver (p : Place) (hh : p.height < 1) (hd : 0 < p.departure) :
    carvedClosed (toPoint p) = coneOver (baseCap (segA p.height p.departure) (dirVec p.direction)) := by
  have hRpos : 0 < p.axisDist := by
    rw [axisDist_eq p]
    linarith [hh, hd]
  have ha_def : segA p.height p.departure = (1 - p.height) / p.axisDist := by
    unfold segA
    rw [axisDist_eq p]
  have hu : ‖dirVec p.direction‖ = 1 := norm_dirVec p.direction
  have ha_le_one : segA p.height p.departure ≤ 1 := by
    unfold segA
    rw [div_le_one (by linarith [hh, hd])]
    linarith
  ext q
  constructor
  · intro hq
    rcases hq with ⟨hc, hpair⟩
    have hz : 0 ≤ q.2 ∧ q.2 ≤ 1 := ⟨hc.1, hc.2.1⟩
    refine ⟨hz.1, hz.2, ?_⟩
    by_cases hz1 : q.2 = 1
    · have hq1 : q.1 = 0 := by
        have hnorm : ‖q.1‖ ≤ 0 := by simpa [hz1] using hc.2.2
        exact norm_le_zero_iff.mp hnorm
      refine ⟨-dirVec p.direction, ?_, ?_⟩
      · rw [baseCap]
        constructor
        · simpa [hu]
        · have huu : inner ℝ (dirVec p.direction) (dirVec p.direction) = 1 := by
            rw [real_inner_self_eq_norm_sq, hu]; ring
          rw [inner_neg_left, huu]
          linarith
      · rw [hz1, hq1]; simp
    · have hzlt : q.2 < 1 := lt_of_le_of_ne hz.2 hz1
      let y : Plane := (1 - q.2)⁻¹ • q.1
      refine ⟨y, ?_, ?_⟩
      · rw [baseCap]
        constructor
        · have h1z : 0 < 1 - q.2 := by linarith
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1z)]
          have hmul := mul_le_mul_of_nonneg_left hc.2.2 (inv_nonneg.mpr h1z.le)
          rwa [inv_mul_cancel₀ (ne_of_gt h1z)] at hmul
        · have hpair0 : inner ℝ q.1 (p.axisDist • dirVec p.direction) + (1 - q.2) * (1 - p.height) ≤ 0 := by
            rwa [← carved_pair q p]
          have hinnerR : p.axisDist * inner ℝ q.1 (dirVec p.direction) ≤ -(1 - q.2) * (1 - p.height) := by
            rw [real_inner_smul_right] at hpair0
            nlinarith
          have hinner : inner ℝ q.1 (dirVec p.direction) ≤ -(1 - q.2) * (1 - p.height) / p.axisDist := by
            exact (le_div_iff₀ hRpos).mpr (by simpa [mul_comm] using hinnerR)
          have h1z : 0 < 1 - q.2 := by linarith
          have hyinner : inner ℝ y (dirVec p.direction) = (1 - q.2)⁻¹ * inner ℝ q.1 (dirVec p.direction) := by
            simp [y, real_inner_smul_left]
          rw [hyinner]
          calc (1 - q.2)⁻¹ * inner ℝ q.1 (dirVec p.direction)
              ≤ (1 - q.2)⁻¹ * (-(1 - q.2) * (1 - p.height) / p.axisDist) := by
                  exact mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr h1z.le)
            _ = -(1 - p.height) / p.axisDist := by
                  field_simp [ne_of_gt h1z, ne_of_gt hRpos]
            _ = -segA p.height p.departure := by
                  rw [ha_def]
                  ring_nf
      · have h1z : 1 - q.2 ≠ 0 := by linarith
        simp [y, smul_smul, mul_inv_cancel₀ h1z]
  · intro hq
    rcases hq with ⟨hz0, hz1, y, hy, hq1⟩
    refine ⟨?_, ?_⟩
    · constructor
      · exact hz0
      · constructor
        · exact hz1
        · rcases hy with ⟨hnorm, _⟩
          rw [hq1, norm_smul, Real.norm_eq_abs]
          have h1z : 0 ≤ 1 - q.2 := by linarith
          rw [abs_of_nonneg h1z]
          nlinarith [hnorm]
    · have hpair_goal : inner ℝ q.1 (p.axisDist • dirVec p.direction) + (1 - q.2) * (1 - p.height) ≤ 0 := by
        have h1z : 0 ≤ 1 - q.2 := by linarith
        have hinner : inner ℝ y (dirVec p.direction) ≤ -segA p.height p.departure := hy.2
        have hinner' : inner ℝ y (dirVec p.direction) ≤ -((1 - p.height) / p.axisDist) := by
          simpa [ha_def] using hinner
        have hkey : p.axisDist * inner ℝ y (dirVec p.direction) + (1 - p.height) ≤ 0 := by
          have hmul : p.axisDist * inner ℝ y (dirVec p.direction) ≤ p.axisDist * (-((1 - p.height) / p.axisDist)) :=
            mul_le_mul_of_nonneg_left hinner' hRpos.le
          have hneg : p.axisDist * (-((1 - p.height) / p.axisDist)) = -(1 - p.height) := by
            field_simp [ne_of_gt hRpos]
          rw [hneg] at hmul
          nlinarith
        rw [hq1, real_inner_smul_right, real_inner_smul_left]
        rw [← mul_assoc, mul_comm p.axisDist (1 - q.2), mul_assoc, ← mul_add]
        exact mul_nonpos_of_nonneg_of_nonpos h1z hkey
      rwa [carved_pair q p]

/-! ## 6. The main formula -/

lemma segA_pos (h d : ℝ) (hh : h < 1) (hd : 0 < d) : 0 < segA h d := by
  unfold segA
  have h1 : 0 < 1 - h := by linarith
  have h2 : 0 < (1 - h) + d := by linarith
  positivity

lemma segA_lt_one (h d : ℝ) (hh : h ≤ 1) (hd : 0 < d) : segA h d < 1 := by
  unfold segA
  have hden : 0 < (1 - h) + d := by linarith
  rw [div_lt_one hden]
  linarith

lemma volume_baseCap (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) {u : Plane} (hu : ‖u‖ = 1) :
    volume (baseCap a u) = ENNReal.ofReal (Real.arccos a - a * Real.sqrt (1 - a ^ 2)) := by
  let T := rotIsom u hu
  have himg : T '' (baseCap a e0) = baseCap a u := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [baseCap] at hx ⊢
      constructor
      · simpa [rotIsom] using hx.1
      · have hinner : inner ℝ (T x) (T e0) = inner ℝ x e0 := by
          exact T.toLinearIsometry.inner_map_map x e0
        have hTu : T e0 = u := rotIsom_e0 u hu
        rw [hTu] at hinner
        rw [hinner]
        exact hx.2
    · intro hy
      rw [baseCap] at hy ⊢
      refine ⟨T.symm y, ?_, ?_⟩
      · constructor
        · simpa [rotIsom] using hy.1
        · have hinner : inner ℝ (T (T.symm y)) (T e0) = inner ℝ (T.symm y) e0 := by
            exact T.toLinearIsometry.inner_map_map (T.symm y) e0
          have hTu : T e0 = u := rotIsom_e0 u hu
          rw [hTu, T.apply_symm_apply] at hinner
          rw [← hinner]
          exact hy.2
      · simp
  have hpreimage : T ⁻¹' (baseCap a u) = baseCap a e0 := by
    rw [← himg]
    exact Set.preimage_image_eq _ T.injective
  have hpre := T.measurePreserving.measure_preimage
    ((isCompact_baseCap a u).isClosed.measurableSet.nullMeasurableSet)
  rw [hpreimage] at hpre
  exact hpre.symm.trans (volume_cap_e0 a ha0 ha1)

theorem interior_share_single (p : Place) (_hp : p.Outside) (hh : p.height < 1) (hd : 0 < p.departure) :
    iotaE {toPoint p} = (Real.arccos (segA p.height p.departure) -
      segA p.height p.departure * Real.sqrt (1 - segA p.height p.departure ^ 2)) / π := by
  let a := segA p.height p.departure
  have ha0 : 0 < a := segA_pos p.height p.departure hh hd
  have ha1 : a < 1 := segA_lt_one p.height p.departure p.height_mem.2 hd
  have hcarved : volume (cone \ exprInterior {toPoint p}) = volume (coneOver (baseCap a (dirVec p.direction))) := by
    rw [volume_carved_eq_carvedClosed p hh, carvedClosed_eq_coneOver p hh hd]
  have hvol := volume_coneOver (baseCap a (dirVec p.direction)) (isCompact_baseCap a (dirVec p.direction))
  have hcap := volume_baseCap a ha0 ha1 (norm_dirVec p.direction)
  unfold iotaE irv
  rw [hcarved, hvol, hcap]
  have harea : (ENNReal.ofReal (Real.arccos a - a * Real.sqrt (1 - a ^ 2))).toReal =
      Real.arccos a - a * Real.sqrt (1 - a ^ 2) := by
    exact ENNReal.toReal_ofReal (segment_area_nonneg a ha0 ha1)
  rw [harea]
  have hto2 : (ENNReal.ofReal ((Real.arccos a - a * Real.sqrt (1 - a ^ 2)) / 3)).toReal =
      (Real.arccos a - a * Real.sqrt (1 - a ^ 2)) / 3 := by
    exact ENNReal.toReal_ofReal (div_nonneg (segment_area_nonneg a ha0 ha1) (by norm_num))
  rw [hto2]
  field_simp
  ring

end

end ObeliskV1.Interior
