import Obelisk.Research

/-!
# F7 (deep pass, wave 3, finalist C02): one closure, two boundaries

PROPOSED research only. NOT Obelisk theory. Every definition below is ADDED: no ruling supplies a
closure rule, the reach relation, the inner region, or the span. The approved objects used
(`Point`, `cone`, `apexPt`, `cone_isClosed`, `apex_mem_cone`, `volume_cone`) are imported unchanged.

Contents
* §1 `ClosureRule`: one closure rule `D` gives an outer boundary `D (E ∪ cone) ∩ {h ≥ 0}` and an
  inner region `D E ∩ cone`. Both residuals are empty iff the expressions generate exactly the cone
  (`both_empty_iff`).
* §2 The reach instance. `down` is a closure rule; the reference cone is `down {A}` above the
  material end; A is the cone's SOLE generator (`apex_sole_generator`).
* §3 Volumes. A reach of height `h` has volume `π h³ / 3` wherever it hangs (`volume_reachSet`);
  conservation `in + out = π h³ / 3` (`reach_conservation`); the cap of the cone above `1 − δ` has
  volume `π δ³ / 3` (`volume_cap`).
* §4 Exact interior law under the reach: the interior residual is null iff A is a limit of the
  expression places (`inner_null_iff`); a quantitative floor `π m³ / 3` (`inner_ge_cap`); the
  ceiling point is attained at an explicit surface point (`refPart`), which is C01's reference part.
* §5 The span instance: the cone is not the convex span of finitely many places
  (`convexHull_ne_cone`), so the two-sided span gap of every finite state is positive
  (`span_twoSided_pos`, closing the `sorry` of L06Interior.lean, with NO hypothesis on placement),
  and also with A5 kept (`span_A5kept_pos`).
* §6 Models: one surface expression (exterior residual 0, interior residual `7π/24`), and an
  infinite surface state accumulating at A (interior residual 0).
-/

namespace Obelisk.Deep.F7

open MeasureTheory Real Obelisk Set
open scoped Pointwise

noncomputable section

/-- Lebesgue volume on places is an additive Haar measure (product of two Haar measures). -/
instance isAddHaar_point : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ## §1. One closure rule, two boundaries (ADDED) -/

/-- ADDED. A closure rule on sets of places: extensive, monotone, idempotent. -/
structure ClosureRule where
  D : Set Point → Set Point
  extensive : ∀ E, E ⊆ D E
  mono : ∀ {E F : Set Point}, E ⊆ F → D E ⊆ D F
  idem : ∀ E, D (D E) = D E

/-- Places at or above the material end. -/
def upper : Set Point := {q | 0 ≤ q.2}

namespace ClosureRule

variable (C : ClosureRule)

/-- ADDED. Outer boundary: the closure of the expressions together with the cone. -/
def outer (E : Set Point) : Set Point := C.D (E ∪ cone) ∩ upper

/-- ADDED. Inner region: the closure of the expressions alone, cut to the cone. -/
def inner (E : Set Point) : Set Point := C.D E ∩ cone

theorem cone_subset_outer (E : Set Point) : cone ⊆ C.outer E :=
  fun q hq => ⟨C.extensive _ (Or.inr hq), hq.1⟩

theorem inner_subset_cone (E : Set Point) : C.inner E ⊆ cone := inter_subset_right

/-- The cone sits between the two boundaries (A5 is kept for the outer one). -/
theorem inner_subset_outer (E : Set Point) : C.inner E ⊆ C.outer E :=
  (C.inner_subset_cone E).trans (C.cone_subset_outer E)

/-- If the expressions alone generate the cone, the outer boundary is what they generate. -/
theorem outer_eq_of_cone_subset (E : Set Point) (h : cone ⊆ C.D E) :
    C.outer E = C.D E ∩ upper := by
  unfold outer
  congr 1
  apply Subset.antisymm
  · calc C.D (E ∪ cone) ⊆ C.D (C.D E) := C.mono (union_subset (C.extensive E) h)
      _ = C.D E := C.idem E
  · exact C.mono subset_union_left

/-- **Both residuals are empty iff the expressions generate exactly the cone.** -/
theorem both_empty_iff (E : Set Point) :
    (cone \ C.inner E = ∅ ∧ C.outer E \ cone = ∅) ↔ C.D E ∩ upper = cone := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc : cone ⊆ C.D E := by
      intro q hq
      by_contra hn
      have hmem : q ∈ cone \ C.inner E := ⟨hq, fun h => hn h.1⟩
      rw [h1] at hmem; exact hmem
    rw [← C.outer_eq_of_cone_subset E hc]
    apply Subset.antisymm
    · intro q hq
      by_contra hn
      have hmem : q ∈ C.outer E \ cone := ⟨hq, hn⟩
      rw [h2] at hmem; exact hmem
    · exact C.cone_subset_outer E
  · intro h
    have hc : cone ⊆ C.D E := by rw [← h]; exact inter_subset_left
    refine ⟨?_, ?_⟩
    · apply eq_empty_of_forall_notMem
      rintro q ⟨hq, hn⟩
      exact hn ⟨hc hq, hq⟩
    · rw [C.outer_eq_of_cone_subset E hc, h]; exact Set.sdiff_self

end ClosureRule

/-! ## §2. The reach instance (ADDED relation) -/

/-- ADDED. `Reach q p`: `q` lies in the 45° downward copy of the cone hung from `p`. -/
def Reach (q p : Point) : Prop := ‖q.1 - p.1‖ ≤ p.2 - q.2

theorem reach_refl (p : Point) : Reach p p := by simp [Reach]

theorem reach_trans {r q p : Point} (h₁ : Reach r q) (h₂ : Reach q p) : Reach r p := by
  unfold Reach at *
  calc ‖r.1 - p.1‖ ≤ ‖r.1 - q.1‖ + ‖q.1 - p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (q.2 - r.2) + (p.2 - q.2) := add_le_add h₁ h₂
    _ = p.2 - r.2 := by ring

theorem reach_antisymm {q p : Point} (h₁ : Reach q p) (h₂ : Reach p q) : q = p := by
  unfold Reach at *
  have a := norm_nonneg (q.1 - p.1)
  have b := norm_nonneg (p.1 - q.1)
  have hh : q.2 = p.2 := by linarith
  have hx : ‖q.1 - p.1‖ = 0 := le_antisymm (by linarith) a
  rw [norm_eq_zero, sub_eq_zero] at hx
  exact Prod.ext hx hh

/-- ADDED. The reach closure: every place within reach of some place of `E`. -/
def down (E : Set Point) : Set Point := {q | ∃ p ∈ E, Reach q p}

theorem subset_down (E : Set Point) : E ⊆ down E := fun p hp => ⟨p, hp, reach_refl p⟩

theorem down_mono {E F : Set Point} (h : E ⊆ F) : down E ⊆ down F :=
  fun _ ⟨p, hp, hq⟩ => ⟨p, h hp, hq⟩

theorem down_idem (E : Set Point) : down (down E) = down E := by
  apply Subset.antisymm
  · rintro q ⟨p, ⟨p', hp', hpp'⟩, hqp⟩; exact ⟨p', hp', reach_trans hqp hpp'⟩
  · exact subset_down _

/-- The reach closure is a closure rule. -/
def reachClosure : ClosureRule where
  D := down
  extensive := subset_down
  mono := down_mono
  idem := down_idem

theorem mem_cone_iff_reach (p : Point) : p ∈ cone ↔ 0 ≤ p.2 ∧ Reach p apexPt := by
  have e : ‖p.1 - apexPt.1‖ = ‖p.1‖ := by simp [apexPt]
  change (0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2) ↔ (0 ≤ p.2 ∧ ‖p.1 - apexPt.1‖ ≤ apexPt.2 - p.2)
  rw [e, show apexPt.2 = (1 : ℝ) from rfl]
  constructor
  · rintro ⟨h0, -, h⟩; exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, by linarith [norm_nonneg p.1], h⟩

/-- The reference cone is A's reach above the material end. -/
theorem cone_eq_down_apex : cone = down {apexPt} ∩ upper := by
  ext q
  rw [mem_cone_iff_reach]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨⟨apexPt, rfl, h⟩, h0⟩
  · rintro ⟨⟨p, hp, h⟩, h0⟩
    rw [mem_singleton_iff] at hp; subst hp; exact ⟨h0, h⟩

/-- The reach rule's outer boundary is A's reach plus each expression's reach (L07-order-a). -/
theorem reach_outer_eq (E : Set Point) :
    reachClosure.outer E = down (insert apexPt E) ∩ upper := by
  ext q
  simp only [ClosureRule.outer, reachClosure, mem_inter_iff]
  constructor
  · rintro ⟨⟨p, hp, h⟩, h0⟩
    refine ⟨?_, h0⟩
    rcases hp with hp | hp
    · exact ⟨p, mem_insert_of_mem _ hp, h⟩
    · exact ⟨apexPt, mem_insert _ _, reach_trans h ((mem_cone_iff_reach p).1 hp).2⟩
  · rintro ⟨⟨p, hp, h⟩, h0⟩
    refine ⟨?_, h0⟩
    rcases hp with rfl | hp
    · exact ⟨q, Or.inr ((mem_cone_iff_reach q).2 ⟨h0, h⟩), reach_refl q⟩
    · exact ⟨p, Or.inl hp, h⟩

/-- **A is the cone's sole generator.** For places no higher than A's level, the reach of a set
covers the cone iff the set contains A itself. -/
theorem apex_sole_generator (E : Set Point) (hE : ∀ p ∈ E, p.2 ≤ 1) :
    cone ⊆ down E ↔ apexPt ∈ E := by
  constructor
  · intro h
    obtain ⟨p, hp, hr⟩ := h apex_mem_cone
    have hp1 := hE p hp
    have hr' : Reach p apexPt := by
      unfold Reach at hr ⊢
      have e1 : ‖apexPt.1 - p.1‖ = ‖p.1‖ := by simp [apexPt]
      have e2 : ‖p.1 - apexPt.1‖ = ‖p.1‖ := by simp [apexPt]
      rw [e1, show apexPt.2 = (1 : ℝ) from rfl] at hr
      rw [e2, show apexPt.2 = (1 : ℝ) from rfl]
      linarith
    rw [reach_antisymm hr hr'] at *
    exact hp
  · intro hA q hq
    exact ⟨apexPt, hA, ((mem_cone_iff_reach q).1 hq).2⟩

/-- Under the reach, with A13 (no expression at A), the two residuals are never both empty. -/
theorem reach_never_both_empty (E : Set Point) (hE : ∀ p ∈ E, p.2 ≤ 1) (hA : apexPt ∉ E) :
    ¬ (cone \ reachClosure.inner E = ∅ ∧ reachClosure.outer E \ cone = ∅) := by
  rw [ClosureRule.both_empty_iff]
  intro h
  have : cone ⊆ down E := by
    rw [← h]; exact inter_subset_left
  exact hA ((apex_sole_generator E hE).1 this)

/-! ## §3. Volumes: the reach budget and the cap -/

theorem finrank_point : Module.finrank ℝ Point = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- ADDED helper: the cone scaled by `t` and moved so its base centre sits at `v`. -/
def hung (v : Point) (t : ℝ) : Set Point := (fun q => -v + q) ⁻¹' (t • cone)

theorem mem_hung (v : Point) {t : ℝ} (ht : 0 < t) (q : Point) :
    q ∈ hung v t ↔ v.2 ≤ q.2 ∧ q.2 ≤ v.2 + t ∧ ‖q.1 - v.1‖ ≤ v.2 + t - q.2 := by
  simp only [hung, mem_preimage]
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  change (0 ≤ (t⁻¹ • (-v + q)).2 ∧ (t⁻¹ • (-v + q)).2 ≤ 1 ∧
      ‖(t⁻¹ • (-v + q)).1‖ ≤ 1 - (t⁻¹ • (-v + q)).2) ↔ _
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hti]
  rw [show -v.1 + q.1 = q.1 - v.1 by abel]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_nonneg_iff_of_pos_left hti).1 h1; linarith
    · rw [inv_mul_le_iff₀ ht] at h2; linarith
    · have h3' : t⁻¹ * (‖q.1 - v.1‖ + (-v.2 + q.2)) ≤ 1 := by rw [mul_add]; linarith
      rw [inv_mul_le_iff₀ ht] at h3'; linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mul_nonneg hti.le (by linarith), ?_, ?_⟩
    · rw [inv_mul_le_iff₀ ht]; linarith
    · have : t⁻¹ * (‖q.1 - v.1‖ + (-v.2 + q.2)) ≤ 1 := by rw [inv_mul_le_iff₀ ht]; linarith
      rw [mul_add] at this; linarith

theorem volume_hung (v : Point) {t : ℝ} (ht : 0 < t) :
    volume (hung v t) = ENNReal.ofReal (π * t ^ 3 / 3) := by
  rw [hung, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume ht.le, finrank_point,
    volume_cone, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- ADDED. The reach of a place, above the material end. -/
def reachSet (p : Point) : Set Point := {q | 0 ≤ q.2 ∧ Reach q p}

theorem reachSet_eq_hung (p : Point) (hp : 0 < p.2) : reachSet p = hung (p.1, 0) p.2 := by
  ext q
  rw [mem_hung _ hp]
  simp only [reachSet, Reach, mem_setOf_eq, zero_add]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, by linarith [norm_nonneg (q.1 - p.1)], h⟩
  · rintro ⟨h0, -, h⟩; exact ⟨h0, h⟩

/-- **Reach budget.** A place at height `h > 0` reaches volume `π h³ / 3`, whatever its
departure. -/
theorem volume_reachSet (p : Point) (hp : 0 < p.2) :
    volume (reachSet p) = ENNReal.ofReal (π * p.2 ^ 3 / 3) := by
  rw [reachSet_eq_hung p hp, volume_hung _ hp]

theorem measurableSet_cone : MeasurableSet cone := cone_isClosed.measurableSet

/-- **Conservation.** Departure only splits the fixed budget between the part inside the cone and
the part outside it (the expression's own residual). -/
theorem reach_conservation (p : Point) (hp : 0 < p.2) :
    volume (reachSet p ∩ cone) + volume (reachSet p \ cone) = ENNReal.ofReal (π * p.2 ^ 3 / 3) := by
  rw [measure_inter_add_sdiff _ measurableSet_cone, volume_reachSet p hp]

/-- ADDED. The cap of the cone at or above height `c`. -/
def cap (c : ℝ) : Set Point := {q | q ∈ cone ∧ c ≤ q.2}

theorem cap_eq_hung {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : cap c = hung (0, c) (1 - c) := by
  ext q
  rw [mem_hung _ (by linarith)]
  simp only [cap, cone, mem_setOf_eq, sub_zero]
  constructor
  · rintro ⟨⟨_, h1, h2⟩, hc⟩; exact ⟨hc, by linarith, by linarith⟩
  · rintro ⟨hc, h1, h2⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, hc⟩

theorem volume_cap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume (cap (1 - δ)) = ENNReal.ofReal (π * δ ^ 3 / 3) := by
  rw [cap_eq_hung (by linarith) (by linarith), volume_hung _ (by linarith)]
  congr 2; ring

theorem volume_level (c : ℝ) : volume {q : Point | q.2 = c} = 0 := by
  have : {q : Point | q.2 = c} = (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ({c} : Set ℝ) := by
    ext q; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-! ## §4. The exact interior law under the reach -/

/-- Half-departure ceiling: a cone point within reach of `p` is no higher than
`(1 + h − r)/2 = h − d/2`. -/
theorem reach_ceiling {q p : Point} (hq : q ∈ cone) (h : Reach q p) :
    q.2 ≤ (1 + p.2 - ‖p.1‖) / 2 := by
  obtain ⟨-, -, hq1⟩ := hq
  unfold Reach at h
  have := norm_sub_norm_le p.1 q.1
  rw [norm_sub_rev] at h
  linarith

theorem convex_cone : Convex ℝ cone := by
  intro a ha b hb s t hs ht hst
  obtain ⟨ha0, ha1, ha⟩ := ha
  obtain ⟨hb0, hb1, hb⟩ := hb
  change 0 ≤ (s • a + t • b).2 ∧ (s • a + t • b).2 ≤ 1 ∧
    ‖(s • a + t • b).1‖ ≤ 1 - (s • a + t • b).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by positivity, by nlinarith, ?_⟩
  calc ‖s • a.1 + t • b.1‖ ≤ ‖s • a.1‖ + ‖t • b.1‖ := norm_add_le _ _
    _ = s * ‖a.1‖ + t * ‖b.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ ≤ s * (1 - a.2) + t * (1 - b.2) := by gcongr
    _ = 1 - (s * a.2 + t * b.2) := by linear_combination hst

/-- Interior points of the cone lie strictly inside the 45° surface. -/
theorem strict_of_mem_interior {q : Point} (hq : q ∈ interior cone) : ‖q.1‖ < 1 - q.2 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  obtain ⟨ε, hε, hball⟩ := hq
  have hmem : ((q.1, q.2 + ε / 2) : Point) ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    rw [show q.2 + ε / 2 - q.2 = ε / 2 by ring, abs_of_pos (by linarith)]
    exact max_lt hε (by linarith)
  obtain ⟨-, -, h⟩ := hball hmem
  simp only at h
  linarith

/-- If A is not a limit of the places, a neighbourhood of A inside the cone is unreached: the
interior residual has positive volume. -/
theorem inner_pos_of_apex_not_mem_closure (E : Set Point) (hE : ∀ p ∈ E, p.2 ≤ 1)
    (hA : apexPt ∉ closure E) : 0 < volume (cone \ down E) := by
  rw [Metric.mem_closure_iff] at hA
  push_neg at hA
  obtain ⟨δ₀, hδ₀, hfar⟩ := hA
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  -- every place's reach into the cone stops at height 1 - δ/2
  have hceil : ∀ p ∈ E, (1 + p.2 - ‖p.1‖) / 2 ≤ 1 - δ / 2 := by
    intro p hp
    have hd := hfar p hp
    rw [Prod.dist_eq, dist_comm, dist_comm apexPt.2] at hd
    have e1 : dist p.1 apexPt.1 = ‖p.1‖ := by simp [apexPt, dist_zero_right]
    have e2 : dist p.2 apexPt.2 = 1 - p.2 := by
      rw [show apexPt.2 = (1 : ℝ) from rfl, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith [hE p hp])]
    rw [e1, e2] at hd
    have hp1 := hE p hp
    have : δ ≤ max ‖p.1‖ (1 - p.2) := (min_le_left _ _).trans hd
    rcases le_max_iff.1 this with h | h <;> nlinarith [norm_nonneg p.1]
  have hsub : Metric.ball (((0 : EuclideanSpace ℝ (Fin 2)), 1 - δ / 4) : Point) (δ / 8) ⊆
      cone \ down E := by
    intro q hq
    rw [Metric.mem_ball, Prod.dist_eq] at hq
    dsimp only at hq
    have hx : ‖q.1‖ < δ / 8 := by
      have := (le_max_left _ _).trans_lt hq
      rwa [dist_zero_right] at this
    have hz : |q.2 - (1 - δ / 4)| < δ / 8 := by
      have := (le_max_right _ _).trans_lt hq
      rwa [Real.dist_eq] at this
    rw [abs_lt] at hz
    refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
    rintro ⟨p, hp, hr⟩
    have hqc : q ∈ cone := ⟨by linarith, by linarith, by linarith⟩
    have := reach_ceiling hqc hr
    have := hceil p hp
    linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by positivity)) (measure_mono hsub)

/-- If A is a limit of the places, every interior point of the cone is reached: the interior
residual is null. -/
theorem inner_null_of_apex_mem_closure (E : Set Point) (hA : apexPt ∈ closure E) :
    volume (cone \ down E) = 0 := by
  apply measure_mono_null _ (convex_cone.addHaar_frontier volume)
  rintro q ⟨hq, hn⟩
  rw [frontier, cone_isClosed.closure_eq]
  refine ⟨hq, fun hint => hn ?_⟩
  have hs := strict_of_mem_interior hint
  have hg : 0 < 1 - q.2 - ‖q.1‖ := by linarith
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 hA ((1 - q.2 - ‖q.1‖) / 2) (by linarith)
  refine ⟨p, hp, ?_⟩
  rw [Prod.dist_eq] at hd
  have h1 : ‖p.1‖ < (1 - q.2 - ‖q.1‖) / 2 := by
    have := (le_max_left _ _).trans_lt hd
    simpa [apexPt, dist_zero_left] using this
  have h2 : |1 - p.2| < (1 - q.2 - ‖q.1‖) / 2 := by
    have := (le_max_right _ _).trans_lt hd
    simpa [apexPt, Real.dist_eq] using this
  rw [abs_lt] at h2
  unfold Reach
  calc ‖q.1 - p.1‖ ≤ ‖q.1‖ + ‖p.1‖ := norm_sub_le _ _
    _ ≤ p.2 - q.2 := by linarith

/-- **Exact interior law under the reach.** For places no higher than A's level, the interior
residual is null iff A is a limit of the places. -/
theorem inner_null_iff (E : Set Point) (hE : ∀ p ∈ E, p.2 ≤ 1) :
    volume (cone \ down E) = 0 ↔ apexPt ∈ closure E := by
  constructor
  · intro h
    by_contra hA
    exact (inner_pos_of_apex_not_mem_closure E hE hA).ne' h
  · exact inner_null_of_apex_mem_closure E

/-- The interior residual is the cone minus the inner region. -/
theorem cone_diff_inner (E : Set Point) : cone \ reachClosure.inner E = cone \ down E := by
  ext q
  simp only [ClosureRule.inner, reachClosure, mem_diff, mem_inter_iff]
  tauto

/-- **Interior counterpart of H1 (finite states).** A finite set of places, none at A (A13),
leaves an interior residual of positive volume. -/
theorem inner_pos_of_finite (E : Set Point) (hfin : E.Finite) (hE : ∀ p ∈ E, p.2 ≤ 1)
    (hA : apexPt ∉ E) : 0 < volume (cone \ reachClosure.inner E) := by
  rw [cone_diff_inner]
  exact inner_pos_of_apex_not_mem_closure E hE (by rwa [hfin.isClosed.closure_eq])

/-- **Quantitative floor.** If every place has `(axisDist + depth below A)/2 ≥ δ`, the interior
residual is at least the cap of depth `δ`: volume `π δ³ / 3` (so `ι ≥ δ³`). -/
theorem inner_ge_cap (E : Set Point) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∀ p ∈ E, δ ≤ (‖p.1‖ + (1 - p.2)) / 2) :
    ENNReal.ofReal (π * δ ^ 3 / 3) ≤ volume (cone \ down E) := by
  rw [← volume_cap hδ0 hδ1]
  have hsub : cap (1 - δ) ⊆ (cone \ down E) ∪ {q : Point | q.2 = 1 - δ} := by
    rintro q ⟨hq, hc⟩
    rcases eq_or_lt_of_le hc with h | h
    · exact Or.inr h.symm
    · refine Or.inl ⟨hq, ?_⟩
      rintro ⟨p, hp, hr⟩
      have h1 := reach_ceiling hq hr
      have h2 := hE p hp
      linarith
  calc volume (cap (1 - δ)) ≤ volume ((cone \ down E) ∪ {q : Point | q.2 = 1 - δ}) :=
        measure_mono hsub
    _ ≤ volume (cone \ down E) + volume {q : Point | q.2 = 1 - δ} := measure_union_le _ _
    _ = volume (cone \ down E) := by rw [volume_level, add_zero]

/-- ADDED name: the reference part of a place off the axis (the same formula as C01's `p⁺`):
the surface point in the place's direction at depth `(r + s)/2` below A. -/
def refPart (p : Point) : Point :=
  (((‖p.1‖ + (1 - p.2)) / (2 * ‖p.1‖)) • p.1, (1 + p.2 - ‖p.1‖) / 2)

/-- The reference part lies on the cone's surface (inside the cone) when departure ≤ 2 × height. -/
theorem refPart_mem_cone (p : Point) (hr : 0 < ‖p.1‖) (h1 : p.2 ≤ 1)
    (hd : ‖p.1‖ ≤ 1 + p.2) : refPart p ∈ cone := by
  have hn : ‖(refPart p).1‖ = (‖p.1‖ + (1 - p.2)) / 2 := by
    simp only [refPart]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [refPart]; linarith
  · simp only [refPart]; linarith
  · rw [hn]; simp only [refPart]; linarith

/-- An outside place reaches its reference part. -/
theorem refPart_reach (p : Point) (hr : 0 < ‖p.1‖) (hout : 1 - p.2 ≤ ‖p.1‖) :
    Reach (refPart p) p := by
  unfold Reach refPart
  simp only
  have e : ((‖p.1‖ + (1 - p.2)) / (2 * ‖p.1‖)) • p.1 - p.1 =
      ((‖p.1‖ + (1 - p.2)) / (2 * ‖p.1‖) - 1) • p.1 := by rw [sub_smul, one_smul]
  have hc : (‖p.1‖ + (1 - p.2)) / (2 * ‖p.1‖) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by positivity)]; linarith
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos hc]
  have : -((‖p.1‖ + (1 - p.2)) / (2 * ‖p.1‖) - 1) * ‖p.1‖ = (‖p.1‖ - (1 - p.2)) / 2 := by
    field_simp; ring
  rw [this]; linarith

/-- **The ceiling is attained at the reference part.** For an outside place off the axis whose
departure is at most twice its height, the highest cone point within its reach is its reference
part, at height `h − d/2`. -/
theorem ceiling_attained (p : Point) (hr : 0 < ‖p.1‖) (h1 : p.2 ≤ 1)
    (hout : 1 - p.2 ≤ ‖p.1‖) (hd : ‖p.1‖ ≤ 1 + p.2) :
    refPart p ∈ cone ∧ Reach (refPart p) p ∧
      ∀ q ∈ cone, Reach q p → q.2 ≤ (refPart p).2 :=
  ⟨refPart_mem_cone p hr h1 hd, refPart_reach p hr hout, fun _ hq h => reach_ceiling hq h⟩

/-! ## §5. The span instance: the cone is not a polytope -/

/-- The convex span is a closure rule. -/
def spanClosure : ClosureRule where
  D := convexHull ℝ
  extensive := fun E => subset_convexHull ℝ E
  mono := fun h => convexHull_mono h
  idem := fun E => convexHull_eq_self.2 (convex_convexHull ℝ E)

/-- Every point of the base rim is an extreme point of the cone. -/
theorem rim_extreme (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ((u, (0 : ℝ)) : Point) ∈ cone.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨⟨le_refl _, zero_le_one, by simp [hu]⟩, ?_⟩
  intro a ha b hb hab
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  have e1 : s • a.1 + t • b.1 = u := by
    have := congrArg Prod.fst he; simpa using this
  have e2 : s * a.2 + t * b.2 = 0 := by
    have := congrArg Prod.snd he; simpa using this
  obtain ⟨ha0, -, ha1⟩ := ha
  obtain ⟨hb0, -, hb1⟩ := hb
  have ha2 : a.2 = 0 := by nlinarith
  have hb2 : b.2 = 0 := by nlinarith
  rw [ha2, sub_zero] at ha1
  rw [hb2, sub_zero] at hb1
  have hab1 : a.1 = b.1 := by
    by_contra hne
    have := norm_combo_lt_of_ne ha1 hb1 hne hs ht hst
    rw [e1, hu] at this
    exact lt_irrefl _ this
  have hau : a.1 = u := by rw [← e1, ← hab1, ← add_smul, hst, one_smul]
  exact ⟨Prod.ext hau ha2, Prod.ext (hab1 ▸ hau) hb2⟩

/-- ADDED name: the base rim of the cone. -/
def rim : Set Point := {q | ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ q = (u, 0)}

theorem rim_infinite : rim.Infinite := by
  let f : ℝ → Point := fun t => (!₂[t, √(1 - t ^ 2)], 0)
  have hinj : InjOn f (Icc 0 1) := by
    intro s _ t _ h
    have := congrArg (fun q : Point => q.1 0) h
    simpa [f] using this
  have himg : f '' Icc 0 1 ⊆ rim := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨!₂[t, √(1 - t ^ 2)], ?_, rfl⟩
    rw [EuclideanSpace.norm_eq]
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp [Fin.sum_univ_two, Real.sq_sqrt h1]
  exact ((Icc_infinite (zero_lt_one' ℝ)).image hinj).mono himg

/-- **The cone is not the convex span of any finite set of places.** -/
theorem convexHull_ne_cone (E : Set Point) (hE : E.Finite) : convexHull ℝ E ≠ cone := by
  intro h
  have hsub : rim ⊆ E := by
    rintro q ⟨u, hu, rfl⟩
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    rw [h]; exact rim_extreme u hu
  exact rim_infinite (hE.subset hsub)

theorem interior_cone_nonempty : (interior cone).Nonempty := by
  refine ⟨((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)), ?_⟩
  apply interior_maximal _ Metric.isOpen_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq] at hq
  dsimp only at hq
  have hx : ‖q.1‖ < 1 / 4 := by
    have := (le_max_left _ _).trans_lt hq; rwa [dist_zero_right] at this
  have hz : |q.2 - 1 / 2| < 1 / 4 := by
    have := (le_max_right _ _).trans_lt hq; rwa [Real.dist_eq] at this
  rw [abs_lt] at hz
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A closed set missing only a null part of the cone contains the whole cone. -/
theorem cone_subset_of_null {K : Set Point} (hK : IsClosed K) (h : volume (cone \ K) = 0) :
    cone ⊆ K := by
  intro q hq
  by_contra hqK
  have hq' : q ∈ closure (interior cone) := by
    rw [convex_cone.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) interior_cone_nonempty,
      cone_isClosed.closure_eq]
    exact hq
  have hne : (Kᶜ ∩ interior cone).Nonempty :=
    (mem_closure_iff.1 hq') _ hK.isOpen_compl hqK
  have hpos := (hK.isOpen_compl.inter isOpen_interior).measure_pos volume hne
  exact hpos.ne' (measure_mono_null
    (show Kᶜ ∩ interior cone ⊆ cone \ K from fun x hx => ⟨interior_subset hx.2, hx.1⟩) h)

/-- **Two-sided span theorem (closes the `sorry` of L06Interior.lean).** For EVERY finite set of
places, the convex span differs from the cone by positive volume. No placement hypothesis is
needed: the reason is that the cone is not a polytope. -/
theorem span_twoSided_pos (E : Set Point) (hE : E.Finite) :
    0 < volume (symmDiff (convexHull ℝ E) cone) := by
  rw [pos_iff_ne_zero]
  intro h0
  set K := convexHull ℝ E with hKdef
  have hKc : IsClosed K := hE.isClosed_convexHull (𝕜 := ℝ)
  have hd1 : volume (cone \ K) = 0 :=
    measure_mono_null (by rw [Set.symmDiff_def]; exact subset_union_right) h0
  have hd2 : volume (K \ cone) = 0 :=
    measure_mono_null (by rw [Set.symmDiff_def]; exact subset_union_left) h0
  have h1 : cone ⊆ K := cone_subset_of_null hKc hd1
  have h2 : K ⊆ cone := by
    intro q hq
    by_contra hqc
    have hint : (interior K).Nonempty := interior_cone_nonempty.mono (interior_mono h1)
    have hq' : q ∈ closure (interior K) := by
      rw [(convex_convexHull ℝ E).closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) hint]
      exact subset_closure hq
    have hne : (coneᶜ ∩ interior K).Nonempty :=
      (mem_closure_iff.1 hq') _ cone_isClosed.isOpen_compl hqc
    have hpos := (cone_isClosed.isOpen_compl.inter isOpen_interior).measure_pos volume hne
    exact hpos.ne' (measure_mono_null
      (show coneᶜ ∩ interior K ⊆ K \ cone from fun x hx => ⟨interior_subset hx.2, hx.1⟩) hd2)
  exact convexHull_ne_cone E hE (Subset.antisymm h2 h1)

/-- **Two-sided span theorem with A5 kept.** Outer boundary `conv (E ∪ cone)` (E3's hull rule),
inner region `conv E ∩ cone`: the exterior and interior residuals are never both null. -/
theorem span_A5kept_pos (E : Set Point) (hE : E.Finite) :
    0 < volume (convexHull ℝ (E ∪ cone) \ cone) + volume (cone \ convexHull ℝ E) := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨hext, hint⟩ := add_eq_zero.1 h0
  have h1 : cone ⊆ convexHull ℝ E := cone_subset_of_null (hE.isClosed_convexHull (𝕜 := ℝ)) hint
  have heq : convexHull ℝ (E ∪ cone) = convexHull ℝ E := by
    apply Subset.antisymm
    · exact convexHull_min (union_subset (subset_convexHull ℝ E) h1) (convex_convexHull ℝ E)
    · exact convexHull_mono subset_union_left
  rw [heq] at hext
  have := span_twoSided_pos E hE
  rw [Set.symmDiff_def] at this
  exact this.ne' (measure_union_null hext hint)

/-! ## §6. Models (non-vacuity) -/

/-- One expression on the surface at height 1/2, horizontal distance 1/2. -/
def p₀ : Point := (EuclideanSpace.single 0 (1 / 2 : ℝ), 1 / 2)

theorem p₀_norm : ‖p₀.1‖ = 1 / 2 := by
  simp [p₀, EuclideanSpace.norm_single]

theorem p₀_mem_cone : p₀ ∈ cone := by
  refine ⟨by norm_num [p₀], by norm_num [p₀], ?_⟩
  rw [p₀_norm]; norm_num [p₀]

/-- Its reach lies inside the cone. -/
theorem reachSet_p₀_subset : reachSet p₀ ⊆ cone := by
  rintro q ⟨h0, h⟩
  exact (mem_cone_iff_reach q).2 ⟨h0, reach_trans h ((mem_cone_iff_reach p₀).1 p₀_mem_cone).2⟩

/-- Model: the exterior residual is empty (outer boundary = cone) ... -/
theorem model_outer : reachClosure.outer {p₀} = cone := by
  rw [reach_outer_eq]
  apply Subset.antisymm
  · rintro q ⟨⟨p, hp, h⟩, h0⟩
    rcases hp with rfl | hp
    · exact (mem_cone_iff_reach q).2 ⟨h0, h⟩
    · rw [mem_singleton_iff] at hp; subst hp; exact reachSet_p₀_subset ⟨h0, h⟩
  · intro q hq
    exact ⟨⟨apexPt, mem_insert _ _, ((mem_cone_iff_reach q).1 hq).2⟩, hq.1⟩

/-- ... while the interior residual is `π/3 − π/24 = 7π/24` (ι = 1 − h³ = 7/8). -/
theorem model_inner : volume (cone \ reachClosure.inner {p₀}) = ENNReal.ofReal (7 * π / 24) := by
  have hset : cone \ reachClosure.inner {p₀} = cone \ reachSet p₀ := by
    rw [cone_diff_inner]
    ext q
    simp only [mem_diff, down, reachSet, mem_singleton_iff, exists_eq_left, mem_setOf_eq]
    constructor
    · rintro ⟨hq, hn⟩; exact ⟨hq, fun h => hn h.2⟩
    · rintro ⟨hq, hn⟩; exact ⟨hq, fun h => hn ⟨hq.1, h⟩⟩
  have hp : (0 : ℝ) < p₀.2 := by norm_num [p₀]
  have hmeas : MeasurableSet (reachSet p₀) := by
    rw [reachSet_eq_hung p₀ hp, hung]
    exact (measurable_const_add _) ((MeasurableSet.const_smul_of_ne_zero
      measurableSet_cone hp.ne'))
  rw [hset, measure_diff reachSet_p₀_subset hmeas.nullMeasurableSet
    (by rw [volume_reachSet p₀ hp]; exact ENNReal.ofReal_ne_top),
    volume_cone, volume_reachSet p₀ hp, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  norm_num [p₀]; ring

/-- An infinite state on the surface accumulating at A: the interior residual is null. -/
def pts : Set Point :=
  {q | ∃ n : ℕ, q = (EuclideanSpace.single 0 (1 / ((n : ℝ) + 2)), 1 - 1 / ((n : ℝ) + 2))}

theorem pts_on_surface : ∀ q ∈ pts, q ∈ cone ∧ q ≠ apexPt := by
  rintro q ⟨n, rfl⟩
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hn1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨⟨by simp only; linarith, by simp only; linarith, ?_⟩, ?_⟩
  · have e : ‖(EuclideanSpace.single (0 : Fin 2) (1 / ((n : ℝ) + 2)))‖ = 1 / ((n : ℝ) + 2) := by
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hn]
    simp only; rw [e]; linarith
  · intro h
    have := congrArg Prod.snd h
    simp [apexPt] at this
    linarith [this ▸ hn]

theorem apex_mem_closure_pts : apexPt ∈ closure pts := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  rw [Prod.dist_eq]
  simp only [apexPt, dist_zero_left, EuclideanSpace.norm_single, Real.norm_eq_abs,
    abs_of_pos hpos, Real.dist_eq, sub_sub_cancel]
  exact max_lt (by linarith) (by linarith)

theorem model_infinite_inner_null : volume (cone \ reachClosure.inner pts) = 0 := by
  rw [cone_diff_inner]
  exact inner_null_of_apex_mem_closure pts apex_mem_closure_pts

#print axioms ClosureRule.both_empty_iff
#print axioms reach_outer_eq
#print axioms apex_sole_generator
#print axioms reach_never_both_empty
#print axioms volume_reachSet
#print axioms reach_conservation
#print axioms volume_cap
#print axioms inner_null_iff
#print axioms inner_pos_of_finite
#print axioms inner_ge_cap
#print axioms ceiling_attained
#print axioms convexHull_ne_cone
#print axioms span_twoSided_pos
#print axioms span_A5kept_pos
#print axioms model_outer
#print axioms model_inner
#print axioms pts_on_surface
#print axioms apex_mem_closure_pts
#print axioms model_infinite_inner_null
#print axioms reachSet_eq_hung
#print axioms cone_eq_down_apex

end

end Obelisk.Deep.F7
