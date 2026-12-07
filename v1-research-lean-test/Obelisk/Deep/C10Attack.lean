import Obelisk.Research

/-!
# Wave 4 attack on finalist C10 (F3.lean). PROPOSED/attack only, NOT Obelisk theory

Deep files are not built as modules, so the few F3 definitions needed are restated here verbatim
(same names, same bodies). Nothing is declared as an axiom.

* A1. H1-full is false on every run that has a last moment (any finite record of moments).
* A2. The union form imposes nothing: ANY pair of state-space sequences is a one-agent `UnionRun`.
  So F3's "locality" is not encoded, and every F3 theorem holds for every drawing rule, the hull
  rule included, with "the agent" = the whole state space.
* A3. P3 for E3's hull rule follows from F3's shadow lemma in a few lines (the dossier says the
  hull rule is "not covered").
* A4. H1-full does not mean the gap converges: a settling one-agent run (moving reference) whose
  gap is never zero, comes below every bound in every tail, and returns to π at every odd moment.
-/

namespace Obelisk.Deep.C10Attack

open MeasureTheory Real Obelisk Filter Topology

noncomputable section

/-! ## Restated from F3.lean (verbatim) -/

structure UnionRun (ι M : Type*) where
  agents : Finset ι
  region : ι → M → Set Point
  refRegion : ι → M → Set Point
  S : M → StateSpace
  Sref : M → StateSpace
  hS : ∀ s, (S s).carrier = cone ∪ ⋃ i ∈ agents, region i s
  hSref : ∀ s, (Sref s).carrier = cone ∪ ⋃ i ∈ agents, refRegion i s

namespace UnionRun
variable {ι M : Type*} (R : UnionRun ι M)
def gap (s : M) : ℝ := (R.S s).residualVolume
def disp (i : ι) (s : M) : ℝ := (volume (symmDiff (R.region i s) (R.refRegion i s))).toReal
def Settles [Preorder M] : Prop := ∀ i ∈ R.agents, Tendsto (R.disp i) atTop (𝓝 0)
end UnionRun

def H1Full {M : Type*} [Preorder M] (gap : M → ℝ) : Prop :=
  (∀ s, 0 < gap s) ∧ ∀ ε, 0 < ε → ∀ T, ∃ s, T ≤ s ∧ gap s < ε

def shadow (p : Point) : Set Point := convexHull ℝ (cone ∪ {p})

theorem convex_cone : Convex ℝ cone := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (1 - p.2) + b * (1 - q.2) := by gcongr
      _ = 1 - (a * p.2 + b * q.2) := by linear_combination hab

theorem center_mem_interior : ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) ∈ interior cone := by
  rw [mem_interior]
  refine ⟨Metric.ball _ (1 / 4), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq] at hq
  have h1 : dist q.1 0 < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hq
  have h2 : dist q.2 (1 / 4) < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hq
  rw [dist_zero_right] at h1
  rw [Real.dist_eq, abs_lt] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem vol_shadow_diff_pos {p : Point} (hp : p ∉ cone) : 0 < volume (shadow p \ cone) := by
  set c : Point := ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) with hc_def
  have hconv : Convex ℝ (shadow p) := convex_convexHull ℝ _
  have hcone_sub : cone ⊆ shadow p := Set.subset_union_left.trans (subset_convexHull ℝ _)
  have hpmem : p ∈ shadow p := subset_convexHull ℝ _ (Or.inr rfl)
  have hci : c ∈ interior (shadow p) := interior_mono hcone_sub center_mem_interior
  have hseg := hconv.openSegment_interior_closure_subset_interior hci (subset_closure hpmem)
  have hopen : IsOpen coneᶜ := cone_isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  set t : ℝ := min (1 / 2) (ε / (2 * (dist c p + 1))) with ht
  have hdp : 0 ≤ dist c p := dist_nonneg
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set z : Point := t • c + (1 - t) • p with hz_def
  have hz_seg : z ∈ openSegment ℝ c p := ⟨t, 1 - t, ht0, by linarith, by ring, rfl⟩
  have hz_near : dist z p < ε := by
    have e : z - p = t • (c - p) := by
      rw [hz_def, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t * dist c p ≤ ε / (2 * (dist c p + 1)) * dist c p := by
          gcongr; exact min_le_right _ _
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hz_out : z ∈ coneᶜ := hball (Metric.mem_ball.mpr hz_near)
  have hU : IsOpen (interior (shadow p) ∩ coneᶜ) := isOpen_interior.inter hopen
  have hpos : 0 < volume (interior (shadow p) ∩ coneᶜ) :=
    hU.measure_pos volume ⟨z, hseg hz_seg, hz_out⟩
  exact lt_of_lt_of_le hpos (measure_mono (fun x hx => ⟨interior_subset hx.1, hx.2⟩))

def scaledCone (k : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ k * (1 - p.2)}

theorem scaledCone_one : scaledCone 1 = cone := by
  ext p; simp [scaledCone, cone]

theorem scaledCone_mono {c k : ℝ} (hck : c ≤ k) : scaledCone c ⊆ scaledCone k := by
  rintro p ⟨h0, h1, hx⟩
  exact ⟨h0, h1, le_trans hx (mul_le_mul_of_nonneg_right hck (by linarith))⟩

theorem scaledCone_isClosed (k : ℝ) : IsClosed (scaledCone k) := by
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_norm.comp continuous_fst)
    (continuous_const.mul (continuous_const.sub continuous_snd))

theorem volume_scaledCone (k : ℝ) (hk : 0 ≤ k) :
    volume (scaledCone k) = ENNReal.ofReal (k ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => k * (1 - z)) (continuous_const.mul
    (continuous_const.sub continuous_id)) (fun z hz => mul_nonneg hk (by linarith [hz.2]))
  rw [show scaledCone k = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
      ‖p.1‖ ≤ (fun z => k * (1 - z)) p.2} from rfl, this]
  congr 1
  have e : (fun z : ℝ => (k * (1 - z)) ^ 2 * π) = fun z => k ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [e, intervalIntegral.integral_const_mul]
  have h0 : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  rw [h0]

def scaledSpace (k : ℝ) (hk : 1 ≤ k) : StateSpace where
  carrier := scaledCone k
  measurable := (scaledCone_isClosed k).measurableSet
  cone_subset := by rw [← scaledCone_one]; exact scaledCone_mono hk
  slab := fun _ hp => ⟨hp.1, hp.2.1⟩
  finite := by rw [volume_scaledCone k (by linarith)]; exact ENNReal.ofReal_ne_top

theorem scaledSpace_res (k : ℝ) (hk : 1 ≤ k) :
    (scaledSpace k hk).residualVolume = (k ^ 2 - 1) * (π / 3) := by
  unfold StateSpace.residualVolume
  show (volume (scaledCone k)).toReal - π / 3 = _
  rw [volume_scaledCone k (by linarith), ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ## A1. H1-full is impossible on a run with a last moment -/

/-- On any order of moments with a greatest moment (every finite run, every finite record),
no positive gap is H1-full. H1-full is a statement about runs with no last moment only. -/
theorem not_H1Full_of_top {M : Type*} [LinearOrder M] [OrderTop M] (gap : M → ℝ) :
    ¬ H1Full gap := by
  rintro ⟨hpos, happ⟩
  obtain ⟨s, hs, hlt⟩ := happ (gap ⊤) (hpos ⊤) ⊤
  have : s = ⊤ := top_le_iff.mp hs
  rw [this] at hlt
  exact lt_irrefl _ hlt

/-! ## A2. The union form is no restriction -/

/-- Any two sequences of state spaces (actual and reference), drawn by ANY rule (hull rule,
alpha shapes, anything meeting A5/A7/A8), form a one-agent `UnionRun` whose agent region is the
whole state space. Every F3 theorem therefore applies to every drawing rule. -/
def oneAgent {M : Type*} (S Sref : M → StateSpace) : UnionRun Unit M where
  agents := {()}
  region := fun _ s => (S s).carrier
  refRegion := fun _ s => (Sref s).carrier
  S := S
  Sref := Sref
  hS := fun s => by
    have h : ⋃ i ∈ ({()} : Finset Unit), (S s).carrier = (S s).carrier := by
      simp [Set.iUnion_const]
    rw [h]; exact (Set.union_eq_right.mpr (S s).cone_subset).symm
  hSref := fun s => by
    have h : ⋃ i ∈ ({()} : Finset Unit), (Sref s).carrier = (Sref s).carrier := by
      simp [Set.iUnion_const]
    rw [h]; exact (Set.union_eq_right.mpr (Sref s).cone_subset).symm

/-- In the one-agent reading, F3's displacement is just the whole-state-space symmetric
difference, so F3's Bound 1 is exactly `Obelisk.Research.gap_change_le`. -/
theorem oneAgent_disp {M : Type*} (S Sref : M → StateSpace) (s : M) :
    (oneAgent S Sref).disp () s = (volume (symmDiff (S s).carrier (Sref s).carrier)).toReal := rfl

/-! ## A3. P3 for the hull rule (E3) is a corollary of the shadow lemma -/

/-- E3's hull rule: zero residual volume exactly when every expression point lies on the cone. -/
theorem hull_P3 (P : Set Point) :
    volume (convexHull ℝ (cone ∪ P) \ cone) = 0 ↔ ∀ p ∈ P, p ∈ cone := by
  constructor
  · intro h p hp
    by_contra hpc
    have hsub : shadow p \ cone ⊆ convexHull ℝ (cone ∪ P) \ cone := fun x hx =>
      ⟨convexHull_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hp)) hx.1,
        hx.2⟩
    have := lt_of_lt_of_le (vol_shadow_diff_pos hpc) (measure_mono hsub)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    have : convexHull ℝ (cone ∪ P) = cone := by
      rw [Set.union_eq_left.mpr h, convex_cone.convexHull_eq]
    rw [this, Set.sdiff_self, measure_empty]

/-! ## A4. H1-full admits a gap that keeps returning to π -/

/-- Widening factor: shrinking toward the cone at even moments, fixed at 2 at odd moments. -/
def kOsc (s : ℕ) : ℝ := if Even s then 1 + 1 / ((s : ℝ) + 1) else 2

theorem kOsc_ge (s : ℕ) : 1 ≤ kOsc s := by
  unfold kOsc; split_ifs
  · have : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    linarith
  · norm_num

/-- A settling run (displacement identically 0; the reference moves with the agent, E8) built by
`oneAgent` from widened cones. -/
def oscRun : UnionRun Unit ℕ :=
  oneAgent (fun s => scaledSpace (kOsc s) (kOsc_ge s)) (fun s => scaledSpace (kOsc s) (kOsc_ge s))

theorem oscRun_settles : oscRun.Settles := by
  intro i _
  refine tendsto_const_nhds.congr (fun s => ?_)
  show (0 : ℝ) = (volume (symmDiff (scaledCone (kOsc s)) (scaledCone (kOsc s)))).toReal
  rw [symmDiff_self]; simp

theorem oscRun_gap (s : ℕ) : oscRun.gap s = (kOsc s ^ 2 - 1) * (π / 3) :=
  scaledSpace_res (kOsc s) (kOsc_ge s)

theorem oscRun_gap_odd {s : ℕ} (hs : ¬ Even s) : oscRun.gap s = π := by
  rw [oscRun_gap]; unfold kOsc; rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]; ring

theorem oscRun_H1Full : H1Full oscRun.gap := by
  have hpi := pi_pos
  refine ⟨fun s => ?_, fun ε hε T => ?_⟩
  · rw [oscRun_gap]; unfold kOsc
    split_ifs
    · have : 0 < 1 / ((s : ℝ) + 1) := by positivity
      have : 1 < (1 + 1 / ((s : ℝ) + 1)) ^ 2 := by nlinarith
      nlinarith
    · nlinarith
  · -- along even moments 2n the gap tends to 0
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id]; omega) tendsto_id
    have h0 : Tendsto (fun n : ℕ => 1 / (((2 * n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp h2
    have h1 : Tendsto (fun n : ℕ => ((1 + 1 / (((2 * n : ℕ) : ℝ) + 1)) ^ 2 - 1) * (π / 3))
        atTop (𝓝 (((1 + 0) ^ 2 - 1) * (π / 3))) :=
      (((tendsto_const_nhds.add h0).pow 2).sub tendsto_const_nhds).mul tendsto_const_nhds
    simp only [add_zero, one_pow, sub_self, zero_mul] at h1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp h1) ε hε)
    refine ⟨2 * max N T, by omega, ?_⟩
    have hv := hN (max N T) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hv
    have heq : oscRun.gap (2 * max N T) =
        ((1 + 1 / (((2 * max N T : ℕ) : ℝ) + 1)) ^ 2 - 1) * (π / 3) := by
      rw [oscRun_gap]; unfold kOsc; rw [if_pos (even_two_mul _)]
    rw [heq]; exact lt_of_le_of_lt (le_abs_self _) hv

/-- ...yet the gap does not tend to 0: H1-full is a "comes close infinitely often" reading, not
"converges to the surface". -/
theorem oscRun_not_tendsto : ¬ Tendsto oscRun.gap atTop (𝓝 0) := by
  intro h
  have hp3 := pi_gt_three
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp h) 1 one_pos)
  have hv := hN (2 * N + 1) (by omega)
  rw [oscRun_gap_odd (by simp [Nat.even_add_one]), Real.dist_eq, sub_zero,
    abs_of_pos (by linarith)] at hv
  linarith

#print axioms not_H1Full_of_top
#print axioms oneAgent_disp
#print axioms hull_P3
#print axioms oscRun_settles
#print axioms oscRun_H1Full
#print axioms oscRun_not_tendsto

end

end Obelisk.Deep.C10Attack
