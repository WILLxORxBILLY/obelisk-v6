import Obelisk.Research

/-!
# Wave 3, finalist C10: the reference gap, and H1 read in full. PROPOSED, NOT Obelisk theory

Every definition here is ADDED (no ruling supplies it). Nothing is declared as an axiom: every
condition is a hypothesis of the theorem that uses it. Dossier:
`~/exports/obelisk-research-20261011/deep-pass/W3/C10.md`.

* Part 1. A run under a union-form drawing rule (ADDED): the state space is the cone together
  with one region per agent, and the reference state space is the cone together with the agents'
  reference regions (fixed or moving). Exact bounds: the gap sits within the summed agent
  displacements of the reference gap; each agent's own residual is a lower bound for the gap and
  sits within its displacement of its reference value; the gap is at most the summed residuals.
* Part 2. Late windows: settling agents make late raw change track the reference gap's change,
  and (with `n` continuous at 0, ADDED) make late L3 read the references, also through the State
  Law's own `WindowData`.
* Part 3. H1 in full (ADDED reading of H1's words): with settling agents, H1-full holds exactly
  when the summed reference residuals come below every bound in every tail and the gap is never
  zero; with fixed references, exactly when every agent's reference residual is zero and the gap
  is never zero. The floor / asymptotic / arrival trichotomy.
* Part 4. The shadow rule (E3) satisfies P3: an agent's shadow region has zero residual volume
  exactly when every one of its expression points lies on the cone. So, for shadow-rule
  references, H1-full holds exactly when every reference expression has departure 0 and the gap is
  never zero.
* Part 5. Side finding: A11 admits a normalization discontinuous at 0, under which every positive
  change, however small, reads L3 > 1/2.
* Part 6. Models: one run for each case of the trichotomy (non-vacuity).
-/

namespace Obelisk.Deep.F3

open MeasureTheory Real Obelisk Filter Topology

noncomputable section

/-! ## 0. Set and volume facts -/

/-- A union's symmetric difference lies inside the union of the symmetric differences. -/
theorem symmDiff_union_subset {ι : Type*} (s : Finset ι) (A B : ι → Set Point) :
    symmDiff (cone ∪ ⋃ i ∈ s, A i) (cone ∪ ⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, symmDiff (A i) (B i) := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  simp only [Set.mem_iUnion, Set.mem_union] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1 with hc | ⟨i, hi, hA⟩
    · exact absurd (Or.inl hc) h2
    · exact ⟨i, hi, Set.mem_symmDiff.mpr (Or.inl ⟨hA, fun hB => h2 (Or.inr ⟨i, hi, hB⟩)⟩)⟩
  · rcases h1 with hc | ⟨i, hi, hB⟩
    · exact absurd (Or.inl hc) h2
    · exact ⟨i, hi, Set.mem_symmDiff.mpr (Or.inr ⟨hB, fun hA => h2 (Or.inr ⟨i, hi, hA⟩)⟩)⟩

/-- Removing the cone from both sides never enlarges a symmetric difference. -/
theorem sdiff_cone_symmDiff_subset (A B : Set Point) :
    symmDiff (A \ cone) (B \ cone) ⊆ symmDiff A B := by
  intro x hx
  rw [Set.mem_symmDiff] at hx ⊢
  rcases hx with ⟨⟨ha, hc⟩, hb⟩ | ⟨⟨hb, hc⟩, ha⟩
  · exact Or.inl ⟨ha, fun hb' => hb ⟨hb', hc⟩⟩
  · exact Or.inr ⟨hb, fun ha' => ha ⟨ha', hc⟩⟩

/-- Two finite volumes differ by at most the volume of the symmetric difference. -/
theorem abs_toReal_sub_le (X Y : Set Point) (hX : volume X ≠ ⊤) (hY : volume Y ≠ ⊤) :
    |(volume X).toReal - (volume Y).toReal| ≤ (volume (symmDiff X Y)).toReal := by
  have hd : volume (symmDiff X Y) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_union_ne_top hX hY) (measure_mono ?_)
    rw [Set.symmDiff_def]
    exact Set.union_subset (Set.sdiff_subset.trans Set.subset_union_left)
      (Set.sdiff_subset.trans Set.subset_union_right)
  have key : ∀ A B : Set Point, volume A ≤ volume B + volume (symmDiff A B) := by
    intro A B
    calc volume A ≤ volume (B ∪ (A \ B)) := measure_mono (fun x hx => by
            by_cases hb : x ∈ B
            · exact Or.inl hb
            · exact Or.inr ⟨hx, hb⟩)
      _ ≤ volume B + volume (A \ B) := measure_union_le _ _
      _ ≤ volume B + volume (symmDiff A B) := by
            gcongr; rw [Set.symmDiff_def]; exact Set.subset_union_left
  have k₁ := key X Y
  have k₂ := key Y X
  rw [symmDiff_comm] at k₂
  have r₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY, hd⟩) k₁
  have r₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hd⟩) k₂
  rw [ENNReal.toReal_add hY hd] at r₁
  rw [ENNReal.toReal_add hX hd] at r₂
  rw [abs_le]; constructor <;> linarith

/-! ## 1. A run under a union-form drawing rule (ADDED) -/

/-- ADDED: a run under a union-form drawing rule. `region i s` is agent `i`'s region at moment
`s` (built from its own expressions only; that locality is the point of the rule, though the
structure does not need it), `refRegion i s` its reference region (moving references allowed,
E8; fixed references are the constant case). The state space at `s` is the cone together with
the agents' regions (full agency, ADDED: the agents cover every expressed content); the
reference state space is the cone together with the reference regions. -/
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

/-- The gap at moment `s`. -/
def gap (s : M) : ℝ := (R.S s).residualVolume

/-- The reference gap: the gap with every agent at its reference. -/
def Gref (s : M) : ℝ := (R.Sref s).residualVolume

/-- ADDED (E2 candidate 3): agent `i`'s volume displacement from its reference region. -/
def disp (i : ι) (s : M) : ℝ := (volume (symmDiff (R.region i s) (R.refRegion i s))).toReal

/-- Agent `i`'s own residual: its region's volume outside the cone. -/
def res (i : ι) (s : M) : ℝ := (volume (R.region i s \ cone)).toReal

/-- Agent `i`'s reference residual. -/
def resRef (i : ι) (s : M) : ℝ := (volume (R.refRegion i s \ cone)).toReal

/-- ADDED reading of S48's attraction: every agent's displacement goes to zero. -/
def Settles [Preorder M] : Prop := ∀ i ∈ R.agents, Tendsto (R.disp i) atTop (𝓝 0)

theorem region_subset {i : ι} (hi : i ∈ R.agents) (s : M) : R.region i s ⊆ (R.S s).carrier := by
  intro x hx; rw [R.hS s]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)

theorem refRegion_subset {i : ι} (hi : i ∈ R.agents) (s : M) :
    R.refRegion i s ⊆ (R.Sref s).carrier := by
  intro x hx; rw [R.hSref s]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)

theorem vol_region_ne_top {i : ι} (hi : i ∈ R.agents) (s : M) : volume (R.region i s) ≠ ⊤ :=
  ne_top_of_le_ne_top (R.S s).finite (measure_mono (R.region_subset hi s))

theorem vol_refRegion_ne_top {i : ι} (hi : i ∈ R.agents) (s : M) :
    volume (R.refRegion i s) ≠ ⊤ :=
  ne_top_of_le_ne_top (R.Sref s).finite (measure_mono (R.refRegion_subset hi s))

theorem vol_symmDiff_ne_top {i : ι} (hi : i ∈ R.agents) (s : M) :
    volume (symmDiff (R.region i s) (R.refRegion i s)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_union_ne_top (R.vol_region_ne_top hi s)
    (R.vol_refRegion_ne_top hi s)) (measure_mono ?_)
  rw [Set.symmDiff_def]
  exact Set.union_subset (Set.sdiff_subset.trans Set.subset_union_left)
    (Set.sdiff_subset.trans Set.subset_union_right)

theorem disp_nonneg (i : ι) (s : M) : 0 ≤ R.disp i s := ENNReal.toReal_nonneg
theorem res_nonneg (i : ι) (s : M) : 0 ≤ R.res i s := ENNReal.toReal_nonneg
theorem resRef_nonneg (i : ι) (s : M) : 0 ≤ R.resRef i s := ENNReal.toReal_nonneg
theorem gap_nonneg (s : M) : 0 ≤ R.gap s := (R.S s).residualVolume_eq.2

/-- **Bound 1.** The gap sits within the summed agent displacements of the reference gap. -/
theorem gap_sub_Gref_le (s : M) : |R.gap s - R.Gref s| ≤ ∑ i ∈ R.agents, R.disp i s := by
  refine (Obelisk.Research.gap_change_le (R.S s) (R.Sref s)).trans ?_
  have hfin : ∀ i ∈ R.agents, volume (symmDiff (R.region i s) (R.refRegion i s)) ≠ ⊤ :=
    fun i hi => R.vol_symmDiff_ne_top hi s
  have hsub : volume (symmDiff (R.S s).carrier (R.Sref s).carrier) ≤
      ∑ i ∈ R.agents, volume (symmDiff (R.region i s) (R.refRegion i s)) := by
    rw [R.hS s, R.hSref s]
    exact (measure_mono (symmDiff_union_subset _ _ _)).trans (measure_biUnion_finset_le _ _)
  calc (volume (symmDiff (R.S s).carrier (R.Sref s).carrier)).toReal
      ≤ (∑ i ∈ R.agents, volume (symmDiff (R.region i s) (R.refRegion i s))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hsub
    _ = ∑ i ∈ R.agents, R.disp i s := ENNReal.toReal_sum hfin

/-- **Bound 2.** Each agent's own residual is a lower bound for the gap. -/
theorem res_le_gap {i : ι} (hi : i ∈ R.agents) (s : M) : R.res i s ≤ R.gap s := by
  unfold res gap
  rw [(R.S s).residualVolume_eq.1]
  have hfin : volume (R.S s).residual ≠ ⊤ :=
    ne_top_of_le_ne_top (R.S s).finite (measure_mono Set.sdiff_subset)
  exact ENNReal.toReal_mono hfin (measure_mono (Set.sdiff_subset_sdiff_left (R.region_subset hi s)))

/-- **Bound 3.** The gap is at most the summed agent residuals. -/
theorem gap_le_sum_res (s : M) : R.gap s ≤ ∑ i ∈ R.agents, R.res i s := by
  unfold gap res
  rw [(R.S s).residualVolume_eq.1]
  have hfin : ∀ i ∈ R.agents, volume (R.region i s \ cone) ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top (R.vol_region_ne_top hi s) (measure_mono Set.sdiff_subset)
  have hsub : (R.S s).residual ⊆ ⋃ i ∈ R.agents, (R.region i s \ cone) := by
    intro x hx
    have hx1 : x ∈ (R.S s).carrier := hx.1
    rw [R.hS s] at hx1
    rcases hx1 with hc | hu
    · exact absurd hc hx.2
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hu
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi, hx.2⟩
  calc (volume (R.S s).residual).toReal
      ≤ (∑ i ∈ R.agents, volume (R.region i s \ cone)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
          ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
    _ = ∑ i ∈ R.agents, (volume (R.region i s \ cone)).toReal := ENNReal.toReal_sum hfin

/-- **Bound 4.** Each agent's residual sits within its displacement of its reference value. -/
theorem res_dev_le {i : ι} (hi : i ∈ R.agents) (s : M) :
    |R.res i s - R.resRef i s| ≤ R.disp i s := by
  have h1 : volume (R.region i s \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top (R.vol_region_ne_top hi s) (measure_mono Set.sdiff_subset)
  have h2 : volume (R.refRegion i s \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top (R.vol_refRegion_ne_top hi s) (measure_mono Set.sdiff_subset)
  refine (abs_toReal_sub_le _ _ h1 h2).trans ?_
  exact ENNReal.toReal_mono (R.vol_symmDiff_ne_top hi s)
    (measure_mono (sdiff_cone_symmDiff_subset _ _))

theorem resRef_le_gap_add {i : ι} (hi : i ∈ R.agents) (s : M) :
    R.resRef i s ≤ R.gap s + R.disp i s := by
  have h := R.res_dev_le hi s
  have h2 := R.res_le_gap hi s
  have := neg_abs_le (R.res i s - R.resRef i s)
  linarith

theorem gap_le_sum_resRef_add_sum_disp (s : M) :
    R.gap s ≤ ∑ i ∈ R.agents, R.resRef i s + ∑ i ∈ R.agents, R.disp i s := by
  rw [← Finset.sum_add_distrib]
  refine (R.gap_le_sum_res s).trans (Finset.sum_le_sum fun i hi => ?_)
  have h := R.res_dev_le hi s
  have := le_abs_self (R.res i s - R.resRef i s)
  linarith

/-! ## 2. Late windows -/

section Late

variable [LinearOrder M]

theorem sum_disp_tendsto (h : R.Settles) :
    Tendsto (fun s => ∑ i ∈ R.agents, R.disp i s) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum R.agents h

/-- Settling agents make the gap settle on the reference gap. -/
theorem gap_sub_Gref_tendsto (h : R.Settles) :
    Tendsto (fun s => R.gap s - R.Gref s) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun s => ?_) (R.sum_disp_tendsto h)
  rw [Real.norm_eq_abs]; exact R.gap_sub_Gref_le s

variable [Nonempty M]

/-- **Late raw change reads the references.** Every late window's raw change is within any
chosen bound of the reference gap's own change. -/
theorem late_raw_tracks (h : R.Settles) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t →
      |(R.gap t' - R.gap t) - (R.Gref t' - R.Gref t)| < ε := by
  have h2 := (Metric.tendsto_nhds.mp (R.gap_sub_Gref_tendsto h)) (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp h2
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have a := hT t' h1
  have b := hT t (h1.trans h12)
  rw [Real.dist_eq, sub_zero] at a b
  calc |(R.gap t' - R.gap t) - (R.Gref t' - R.Gref t)|
      = |(R.gap t' - R.Gref t') - (R.gap t - R.Gref t)| := by ring_nf
    _ ≤ |R.gap t' - R.Gref t'| + |R.gap t - R.Gref t| := abs_sub _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- With fixed references (constant reference gap), late windows read almost no raw change. -/
theorem late_raw_small (h : R.Settles) (hc : ∀ s u, R.Gref s = R.Gref u) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t → |R.gap t' - R.gap t| < ε := by
  obtain ⟨T, hT⟩ := R.late_raw_tracks h ε hε
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have := hT t' t h1 h12
  rwa [hc t' t, sub_self, sub_zero] at this

/-- **Late L3 is near 0** under fixed references, for any normalization continuous at 0 (ADDED). -/
theorem late_L3_small (h : R.Settles) (hc : ∀ s u, R.Gref s = R.Gref u) (n : Normalization)
    (hn : ContinuousAt n.toFun 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t → |n.toFun (R.gap t' - R.gap t)| < ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.mp hn ε hε
  obtain ⟨T, hT⟩ := R.late_raw_small h hc η hη
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have := hηε (by rw [Real.dist_eq, sub_zero]; exact hT t' t h1 h12)
  rwa [Real.dist_eq, n.map_zero, sub_zero] at this

/-- **Late L3 reads the references** (moving references), for a uniformly continuous `n`
(ADDED). -/
theorem late_L3_tracks (h : R.Settles) (n : Normalization) (hn : UniformContinuous n.toFun)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t →
      |n.toFun (R.gap t' - R.gap t) - n.toFun (R.Gref t' - R.Gref t)| < ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.mp hn ε hε
  obtain ⟨T, hT⟩ := R.late_raw_tracks h η hη
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have := hηε (by rw [Real.dist_eq]; exact hT t' t h1 h12)
  rwa [Real.dist_eq] at this

/-- The same through the State Law's own window data: a window whose two records show the run's
gaps (accurate records, T11) reads an L3 near 0 once it starts late enough. -/
theorem late_window_L3_small {Ax : Type*} (h : R.Settles) (hc : ∀ s u, R.Gref s = R.Gref u)
    (n : Normalization) (hn : ContinuousAt n.toFun 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ D : WindowData M Ax, T ≤ D.W.start →
      D.gapStart = some (R.gap D.W.start) → D.gapStop = some (R.gap D.W.stop) →
      ∃ y, D.L3 n = some y ∧ |y| < ε := by
  obtain ⟨T, hT⟩ := R.late_L3_small h hc n hn ε hε
  refine ⟨T, fun D hD h0 h1 => ⟨n.toFun (R.gap D.W.start - R.gap D.W.stop), ?_, ?_⟩⟩
  · unfold WindowData.L3 WindowData.rawChange; rw [h0, h1]; rfl
  · exact hT _ _ hD D.W.lt.le

end Late

/-! ## 3. H1 read in full -/

end UnionRun

/-- ADDED reading of H1's full wording ("the surface is an asymptotic limit"): the gap is never
zero, and in every tail of the run it comes below every positive bound. -/
def H1Full {M : Type*} [Preorder M] (gap : M → ℝ) : Prop :=
  (∀ s, 0 < gap s) ∧ ∀ ε, 0 < ε → ∀ T, ∃ s, T ≤ s ∧ gap s < ε

/-- The current encoding of H1 (a copy of Core.lean's `H1_SurfaceAsymptoticLimit`, which
`Obelisk.Research` does not import): the gap is never zero. -/
def H1Enc {M : Type*} (gap : M → ℝ) : Prop := ∀ s, 0 < gap s

/-- H1-full implies the current encoding of H1. -/
theorem H1Full.toH1 {M : Type*} [Preorder M] {gap : M → ℝ} (h : H1Full gap) :
    H1Enc gap := h.1

/-- A positive gap tending to zero is H1-full. -/
theorem H1Full_of_tendsto {M : Type*} [LinearOrder M] [Nonempty M] {gap : M → ℝ}
    (hpos : ∀ s, 0 < gap s) (h : Tendsto gap atTop (𝓝 0)) : H1Full gap := by
  refine ⟨hpos, fun ε hε T => ?_⟩
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp h) ε hε)
  refine ⟨max T T₁, le_max_left _ _, ?_⟩
  have := hT₁ (max T T₁) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at this
  exact lt_of_le_of_lt (le_abs_self _) this

namespace UnionRun

variable {ι M : Type*} (R : UnionRun ι M) [LinearOrder M] [Nonempty M]

/-- **H1-full pulls every settling agent's reference onto the surface, in every tail** (moving
references): its reference residual comes below every bound in every tail. -/
theorem refs_approach_of_H1Full (h : R.Settles) (hH : H1Full R.gap) {i : ι}
    (hi : i ∈ R.agents) (ε : ℝ) (hε : 0 < ε) (T : M) :
    ∃ s, T ≤ s ∧ R.resRef i s < ε := by
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp (h i hi)) (ε / 2)
    (by positivity))
  obtain ⟨s, hs, hgs⟩ := hH.2 (ε / 2) (by positivity) (max T T₁)
  refine ⟨s, (le_max_left _ _).trans hs, ?_⟩
  have hd := hT₁ s ((le_max_right _ _).trans hs)
  rw [Real.dist_eq, sub_zero] at hd
  have := R.resRef_le_gap_add hi s
  have := le_abs_self (R.disp i s)
  linarith

/-- **H1-full, exactly** (moving references, settling agents): the gap is H1-full if and only if
it is never zero and the summed reference residuals come below every bound in every tail. -/
theorem H1Full_iff (h : R.Settles) :
    H1Full R.gap ↔ (∀ s, 0 < R.gap s) ∧
      ∀ ε, 0 < ε → ∀ T, ∃ s, T ≤ s ∧ ∑ i ∈ R.agents, R.resRef i s < ε := by
  have hsum := R.sum_disp_tendsto h
  constructor
  · intro hH
    refine ⟨hH.1, fun ε hε T => ?_⟩
    set N : ℝ := (R.agents.card : ℝ) + 1 with hN
    have hNpos : 0 < N := by positivity
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hsum) (ε / 2)
      (by positivity))
    obtain ⟨s, hs, hgs⟩ := hH.2 (ε / (2 * N)) (by positivity) (max T T₁)
    refine ⟨s, (le_max_left _ _).trans hs, ?_⟩
    have hd := hT₁ s ((le_max_right _ _).trans hs)
    rw [Real.dist_eq, sub_zero] at hd
    have hd' := lt_of_le_of_lt (le_abs_self _) hd
    have hle : ∑ i ∈ R.agents, R.resRef i s ≤
        ∑ i ∈ R.agents, (R.gap s + R.disp i s) :=
      Finset.sum_le_sum fun i hi => R.resRef_le_gap_add hi s
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : (R.agents.card : ℝ) * R.gap s ≤ ε / 2 := by
      have hg := R.gap_nonneg s
      have h1 : (R.agents.card : ℝ) * R.gap s ≤ N * R.gap s :=
        mul_le_mul_of_nonneg_right (by linarith) hg
      have h2 : N * R.gap s ≤ N * (ε / (2 * N)) := mul_le_mul_of_nonneg_left hgs.le hNpos.le
      have h3 : N * (ε / (2 * N)) = ε / 2 := by field_simp
      linarith
    linarith
  · rintro ⟨hpos, happ⟩
    refine ⟨hpos, fun ε hε T => ?_⟩
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hsum) (ε / 2)
      (by positivity))
    obtain ⟨s, hs, hrs⟩ := happ (ε / 2) (by positivity) (max T T₁)
    refine ⟨s, (le_max_left _ _).trans hs, ?_⟩
    have hd := hT₁ s ((le_max_right _ _).trans hs)
    rw [Real.dist_eq, sub_zero] at hd
    have := R.gap_le_sum_resRef_add_sum_disp s
    have := le_abs_self (∑ i ∈ R.agents, R.disp i s)
    linarith

/-- ADDED: fixed references, read through their residuals `c i`. -/
def FixedRefRes (c : ι → ℝ) : Prop := ∀ i ∈ R.agents, ∀ s, R.resRef i s = c i

/-- **H1-full, fixed references**: with settling agents, the gap is H1-full exactly when it is
never zero and every agent's reference residual is zero. -/
theorem H1Full_iff_anchored (h : R.Settles) {c : ι → ℝ} (hc : R.FixedRefRes c) :
    H1Full R.gap ↔ (∀ s, 0 < R.gap s) ∧ ∀ i ∈ R.agents, c i = 0 := by
  constructor
  · intro hH
    refine ⟨hH.1, fun i hi => ?_⟩
    obtain ⟨s₀⟩ := (inferInstance : Nonempty M)
    have hc0 : 0 ≤ c i := by rw [← hc i hi s₀]; exact R.resRef_nonneg i s₀
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) hc0
    obtain ⟨s, -, hs⟩ := R.refs_approach_of_H1Full h hH hi ε hε s₀
    rw [hc i hi s] at hs; linarith
  · rintro ⟨hpos, hz⟩
    refine (R.H1Full_iff h).mpr ⟨hpos, fun ε hε T => ⟨T, le_rfl, ?_⟩⟩
    rw [Finset.sum_congr rfl (fun i hi => (hc i hi T).trans (hz i hi)), Finset.sum_const_zero]
    exact hε

/-- **Floor.** A settling agent whose fixed reference has positive residual puts a positive floor
under the gap in the tail; H1-full then fails. -/
theorem floor (h : R.Settles) {c : ι → ℝ} (hc : R.FixedRefRes c) {i : ι} (hi : i ∈ R.agents)
    (hci : 0 < c i) : ∃ T, ∀ s, T ≤ s → c i / 2 ≤ R.gap s := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp (h i hi)) (c i / 2)
    (by positivity))
  refine ⟨T, fun s hs => ?_⟩
  have hd := hT s hs
  rw [Real.dist_eq, sub_zero] at hd
  have h1 := R.res_dev_le hi s
  have h2 := R.res_le_gap hi s
  have h3 := hc i hi s
  have := neg_abs_le (R.res i s - R.resRef i s)
  have := le_abs_self (R.disp i s)
  linarith

omit [Nonempty M] in
/-- All references anchored (zero reference residual): the gap tends to zero. -/
theorem gap_tendsto_zero_of_anchored (h : R.Settles)
    (hz : ∀ i ∈ R.agents, ∀ s, R.resRef i s = 0) : Tendsto R.gap atTop (𝓝 0) := by
  refine squeeze_zero R.gap_nonneg (fun s => ?_) (R.sum_disp_tendsto h)
  have := R.gap_le_sum_resRef_add_sum_disp s
  rwa [Finset.sum_congr rfl (fun i hi => hz i hi s), Finset.sum_const_zero, zero_add] at this

/-- **Trichotomy** (fixed references, settling agents): floor, asymptotic (H1 in full) or
arrival (the gap tends to zero and is zero at some moment). -/
theorem trichotomy (h : R.Settles) {c : ι → ℝ} (hc : R.FixedRefRes c) :
    (∃ i ∈ R.agents, 0 < c i ∧ ∃ T, ∀ s, T ≤ s → c i / 2 ≤ R.gap s) ∨
    ((∀ i ∈ R.agents, c i = 0) ∧ H1Full R.gap) ∨
    ((∀ i ∈ R.agents, c i = 0) ∧ Tendsto R.gap atTop (𝓝 0) ∧ ∃ s, R.gap s = 0) := by
  by_cases hf : ∃ i ∈ R.agents, 0 < c i
  · obtain ⟨i, hi, hci⟩ := hf
    exact Or.inl ⟨i, hi, hci, R.floor h hc hi hci⟩
  · have hz : ∀ i ∈ R.agents, c i = 0 := by
      intro i hi
      obtain ⟨s₀⟩ := (inferInstance : Nonempty M)
      have h0 : 0 ≤ c i := by rw [← hc i hi s₀]; exact R.resRef_nonneg i s₀
      exact le_antisymm (not_lt.mp fun hlt => hf ⟨i, hi, hlt⟩) h0
    by_cases hp : ∀ s, 0 < R.gap s
    · exact Or.inr (Or.inl ⟨hz, (R.H1Full_iff_anchored h hc).mpr ⟨hp, hz⟩⟩)
    · right; right
      refine ⟨hz, R.gap_tendsto_zero_of_anchored h
        (fun i hi s => (hc i hi s).trans (hz i hi)), ?_⟩
      obtain ⟨s, hs⟩ := not_forall.mp hp
      exact ⟨s, le_antisymm (not_lt.mp hs) (R.gap_nonneg s)⟩

/-- In the floor case H1-full fails. -/
theorem not_H1Full_of_floor (h : R.Settles) {c : ι → ℝ} (hc : R.FixedRefRes c) {i : ι}
    (hi : i ∈ R.agents) (hci : 0 < c i) : ¬ H1Full R.gap := by
  intro hH
  have := ((R.H1Full_iff_anchored h hc).mp hH).2 i hi
  linarith

end UnionRun

/-! ## 4. The shadow rule (E3) satisfies P3 -/

/-- ADDED (E3): the shadow of one expression point: the convex hull of the cone and the point. -/
def shadow (p : Point) : Set Point := convexHull ℝ (cone ∪ {p})

/-- ADDED (E3): an agent's shadow region: the union of its expressions' shadows. -/
def shadowRegion (P : Finset Point) : Set Point := ⋃ p ∈ P, shadow p

/-- Departure of a point, read in the plane × height coordinates (`axisDist = ‖p.1‖`, D2). -/
def pdep (p : Point) : ℝ := ‖p.1‖ - (1 - p.2)

/-- The cone is convex. -/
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

/-- A point on (or in) the cone casts no shadow beyond the cone. -/
theorem shadow_eq_cone_of_mem {p : Point} (hp : p ∈ cone) : shadow p = cone := by
  unfold shadow
  rw [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hp), convex_cone.convexHull_eq]

/-- The point at height 1/4 on the axis is interior to the cone. -/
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

/-- **P3, hard half, for the shadow rule.** A point off the cone casts a shadow with positive
volume outside the cone. -/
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

/-- **P3 for the shadow rule.** An agent's shadow region has zero volume outside the cone exactly
when every one of its expression points lies on the cone. -/
theorem shadow_P3 (P : Finset Point) :
    volume (shadowRegion P \ cone) = 0 ↔ ∀ p ∈ P, p ∈ cone := by
  constructor
  · intro h p hp
    by_contra hpc
    have hsub : shadow p \ cone ⊆ shadowRegion P \ cone :=
      fun x hx => ⟨Set.mem_iUnion₂.mpr ⟨p, hp, hx.1⟩, hx.2⟩
    have := lt_of_lt_of_le (vol_shadow_diff_pos hpc) (measure_mono hsub)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    have : shadowRegion P \ cone = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      rwa [shadow_eq_cone_of_mem (h p hp)] at hxp
    rw [this, measure_empty]

/-- **P3 in departure form.** For expression points in the slab, on or beyond the surface (A7,
A13), the shadow region has zero residual volume exactly when every departure is 0: the agent is
surface-anchored. -/
theorem shadow_P3_departure (P : Finset Point) (hslab : ∀ p ∈ P, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hout : ∀ p ∈ P, 0 ≤ pdep p) :
    volume (shadowRegion P \ cone) = 0 ↔ ∀ p ∈ P, pdep p = 0 := by
  rw [shadow_P3]
  refine forall₂_congr fun p hp => ?_
  have h1 := hslab p hp
  have h2 := hout p hp
  unfold pdep at h2 ⊢
  constructor
  · rintro ⟨-, -, hx⟩; linarith
  · intro h0; exact ⟨h1.1, h1.2, by linarith⟩

namespace UnionRun

variable {ι M : Type*} (R : UnionRun ι M) [LinearOrder M] [Nonempty M]

/-- **The key theorem in the theory's own terms.** Settling agents with fixed shadow-rule
references (reference expression points `P i`, in the slab, on or beyond the surface): the gap is
H1-full exactly when it is never zero and every reference expression of every agent has departure
0 (every agent is surface-anchored). -/
theorem H1Full_iff_surfaceAnchored (h : R.Settles) (P : ι → Finset Point)
    (href : ∀ i ∈ R.agents, ∀ s, R.refRegion i s = shadowRegion (P i))
    (hslab : ∀ i ∈ R.agents, ∀ p ∈ P i, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hout : ∀ i ∈ R.agents, ∀ p ∈ P i, 0 ≤ pdep p) :
    H1Full R.gap ↔ (∀ s, 0 < R.gap s) ∧ ∀ i ∈ R.agents, ∀ p ∈ P i, pdep p = 0 := by
  set c : ι → ℝ := fun i => (volume (shadowRegion (P i) \ cone)).toReal
  have hc : R.FixedRefRes c := fun i hi s => by
    show (volume (R.refRegion i s \ cone)).toReal = _
    rw [href i hi s]
  rw [R.H1Full_iff_anchored h hc]
  refine and_congr Iff.rfl (forall₂_congr fun i hi => ?_)
  obtain ⟨s₀⟩ := (inferInstance : Nonempty M)
  have hfin : volume (shadowRegion (P i) \ cone) ≠ ⊤ := by
    rw [← href i hi s₀]
    exact ne_top_of_le_ne_top (R.vol_refRegion_ne_top hi s₀) (measure_mono Set.sdiff_subset)
  rw [← shadow_P3_departure (P i) (hslab i hi) (hout i hi)]
  show (volume (shadowRegion (P i) \ cone)).toReal = 0 ↔ _
  rw [ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h' => h'.resolve_right hfin, Or.inl⟩

end UnionRun

/-! ## 5. Side finding: A11 admits a normalization discontinuous at 0 -/

/-- The sign part. -/
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_mono : Monotone sgn := by
  intro a b hab
  unfold sgn
  split_ifs <;> linarith

theorem sgn_bounds (x : ℝ) : -1 ≤ sgn x ∧ sgn x ≤ 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- `x / (1 + |x|)` is strictly increasing. -/
theorem sat_strictMono : StrictMono (fun x : ℝ => x / (1 + |x|)) := by
  intro a b hab
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · linarith
  · rw [abs_of_neg ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_neg ha, abs_of_neg hb]; nlinarith

theorem sat_bounds (x : ℝ) : -1 < x / (1 + |x|) ∧ x / (1 + |x|) < 1 := by
  have hpos : 0 < 1 + |x| := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; have := neg_abs_le x; linarith
  · rw [div_lt_iff₀ hpos]; have := le_abs_self x; linarith

/-- **A discontinuous admissible normalization.** `n(x) = (x/(1+|x|) + sign x)/2` meets A11:
`n 0 = 0`, strictly increasing, values in `[−1, 1]`. -/
def jumpNorm : Normalization where
  toFun x := (x / (1 + |x|) + sgn x) / 2
  map_zero := by simp [sgn]
  strictMono := by
    intro a b hab
    have h1 := sat_strictMono hab
    have h2 := sgn_mono hab.le
    simp only at h1 ⊢
    linarith
  bounded := by
    intro x
    have h1 := sat_bounds x
    have h2 := sgn_bounds x
    constructor <;> linarith

/-- Under `jumpNorm`, every positive change, however small, reads more than 1/2. -/
theorem jumpNorm_gt_half {x : ℝ} (hx : 0 < x) : 1 / 2 < jumpNorm.toFun x := by
  show 1 / 2 < (x / (1 + |x|) + sgn x) / 2
  have : sgn x = 1 := by simp [sgn, hx]
  rw [this]
  have : 0 < x / (1 + |x|) := by positivity
  linarith

/-- `jumpNorm` is not continuous at 0: "small change, small reading" needs continuity at 0. -/
theorem jumpNorm_not_continuousAt : ¬ ContinuousAt jumpNorm.toFun 0 := by
  intro hc
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  have hx : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have h1 := hδε hx
  have h2 := jumpNorm_gt_half (x := δ / 2) (by positivity)
  rw [Real.dist_eq, jumpNorm.map_zero, sub_zero, abs_of_pos (by linarith)] at h1
  linarith

/-- So the conclusion of `late_L3_small` fails for `jumpNorm` on any run whose gap still shrinks
at all on late windows: each such window reads L3 > 1/2, however small the change. -/
theorem jumpNorm_late_reading {M : Type*} (gap : M → ℝ) (t' t : M) (h : gap t < gap t') :
    1 / 2 < jumpNorm.toFun (gap t' - gap t) :=
  jumpNorm_gt_half (by linarith)

/-! ## 6. Models: each case of the trichotomy occurs (non-vacuity) -/

/-- A cone widened by the factor `k` at every height (`k = 1` is the cone). -/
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

/-- The widened cone as a state space (A5, A7, A8 hold). -/
def scaledSpace (k : ℝ) (hk : 1 ≤ k) : StateSpace where
  carrier := scaledCone k
  measurable := (scaledCone_isClosed k).measurableSet
  cone_subset := by rw [← scaledCone_one]; exact scaledCone_mono hk
  slab := fun _ hp => ⟨hp.1, hp.2.1⟩
  finite := by rw [volume_scaledCone k (by linarith)]; exact ENNReal.ofReal_ne_top

theorem vol_scaled_diff {c k : ℝ} (hc : 0 ≤ c) (hck : c ≤ k) :
    (volume (scaledCone k \ scaledCone c)).toReal = (k ^ 2 - c ^ 2) * (π / 3) := by
  have hk : 0 ≤ k := hc.trans hck
  rw [measure_sdiff (scaledCone_mono hck) (scaledCone_isClosed c).measurableSet.nullMeasurableSet
    (by rw [volume_scaledCone c hc]; exact ENNReal.ofReal_ne_top)]
  have hsq : c ^ 2 ≤ k ^ 2 := by nlinarith
  have hpi := pi_pos
  rw [volume_scaledCone k hk, volume_scaledCone c hc, ← ENNReal.ofReal_sub _ (by positivity),
    ENNReal.toReal_ofReal (by nlinarith)]
  ring

/-- ADDED model: one agent whose region at moment `s` is the cone widened by `k s`, with a fixed
reference region, the cone widened by `c`. Moments are the natural numbers. -/
def scaledRun (k : ℕ → ℝ) (hk : ∀ s, 1 ≤ k s) (c : ℝ) (hc : 1 ≤ c) : UnionRun Unit ℕ where
  agents := {()}
  region := fun _ s => scaledCone (k s)
  refRegion := fun _ _ => scaledCone c
  S := fun s => scaledSpace (k s) (hk s)
  Sref := fun _ => scaledSpace c hc
  hS := fun s => by
    show scaledCone (k s) = cone ∪ ⋃ i ∈ ({()} : Finset Unit), scaledCone (k s)
    have h : ⋃ i ∈ ({()} : Finset Unit), scaledCone (k s) = scaledCone (k s) := by
      simp [Set.iUnion_const]
    rw [h]; exact (Set.union_eq_right.mpr (scaledSpace (k s) (hk s)).cone_subset).symm
  hSref := fun _ => by
    show scaledCone c = cone ∪ ⋃ i ∈ ({()} : Finset Unit), scaledCone c
    have h : ⋃ i ∈ ({()} : Finset Unit), scaledCone c = scaledCone c := by
      simp [Set.iUnion_const]
    rw [h]; exact (Set.union_eq_right.mpr (scaledSpace c hc).cone_subset).symm

theorem scaledRun_gap (k : ℕ → ℝ) (hk : ∀ s, 1 ≤ k s) (c : ℝ) (hc : 1 ≤ c) (s : ℕ) :
    (scaledRun k hk c hc).gap s = (k s ^ 2 - 1) * (π / 3) := by
  show (scaledSpace (k s) (hk s)).residualVolume = _
  unfold StateSpace.residualVolume
  show (volume (scaledCone (k s))).toReal - π / 3 = _
  have := hk s
  rw [volume_scaledCone (k s) (by linarith), ENNReal.toReal_ofReal (by positivity)]
  ring

theorem scaledRun_resRef (k : ℕ → ℝ) (hk : ∀ s, 1 ≤ k s) (c : ℝ) (hc : 1 ≤ c) (s : ℕ) :
    (scaledRun k hk c hc).resRef () s = (c ^ 2 - 1) * (π / 3) := by
  show (volume (scaledCone c \ cone)).toReal = _
  rw [← scaledCone_one, vol_scaled_diff zero_le_one hc]; ring

theorem scaledRun_disp (k : ℕ → ℝ) (hk : ∀ s, 1 ≤ k s) (c : ℝ) (hc : 1 ≤ c) (s : ℕ)
    (hck : c ≤ k s) : (scaledRun k hk c hc).disp () s = (k s ^ 2 - c ^ 2) * (π / 3) := by
  show (volume (symmDiff (scaledCone (k s)) (scaledCone c))).toReal = _
  rw [symmDiff_of_ge (scaledCone_mono hck), vol_scaled_diff (by linarith) hck]

theorem scaledRun_fixed (k : ℕ → ℝ) (hk : ∀ s, 1 ≤ k s) (c : ℝ) (hc : 1 ≤ c) :
    (scaledRun k hk c hc).FixedRefRes (fun _ => (c ^ 2 - 1) * (π / 3)) :=
  fun _ _ s => scaledRun_resRef k hk c hc s

/-- Asymptotic model: the agent's region shrinks onto the cone, `k s = 1 + 1/(s+1)`. -/
def asymRun : UnionRun Unit ℕ :=
  scaledRun (fun s => 1 + 1 / ((s : ℝ) + 1)) (fun s => by
    have : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    linarith) 1 le_rfl

theorem asymRun_settles : asymRun.Settles := by
  intro i hi
  have h0 : Tendsto (fun s : ℕ => 1 / ((s : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun s : ℕ => ((1 + 1 / ((s : ℝ) + 1)) ^ 2 - 1 ^ 2) * (π / 3)) atTop
      (𝓝 (((1 + 0) ^ 2 - 1 ^ 2) * (π / 3))) :=
    (((tendsto_const_nhds.add h0).pow 2).sub tendsto_const_nhds).mul tendsto_const_nhds
  simp only [add_zero, one_pow, sub_self, zero_mul] at h1
  refine h1.congr (fun s => ?_)
  obtain rfl : i = () := rfl
  have : (1 : ℝ) ≤ 1 + 1 / ((s : ℝ) + 1) := by
    have : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    linarith
  rw [asymRun, scaledRun_disp _ _ 1 le_rfl s this, one_pow]

/-- **Asymptotic case occurs.** In the asymptotic model the reference is anchored (residual 0),
the gap is never zero, and the gap is H1-full. -/
theorem asymRun_H1Full : H1Full asymRun.gap := by
  have hc := scaledRun_fixed (fun s => 1 + 1 / ((s : ℝ) + 1)) (fun s => by
    have : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    linarith) 1 le_rfl
  refine (asymRun.H1Full_iff_anchored asymRun_settles hc).mpr ⟨fun s => ?_, fun i _ => by simp⟩
  rw [asymRun, scaledRun_gap]
  have : 0 < 1 / ((s : ℝ) + 1) := by positivity
  have hpi := pi_pos
  have : 1 < (1 + 1 / ((s : ℝ) + 1)) ^ 2 := by nlinarith
  positivity

/-- A reference expression on the surface: a point of the base circle (departure 0). -/
def basePt : Point := ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))

theorem basePt_mem_cone : basePt ∈ cone := by
  refine ⟨le_rfl, zero_le_one, ?_⟩; simp [basePt]

theorem pdep_basePt : pdep basePt = 0 := by simp [pdep, basePt]

/-- The asymptotic model's reference region is a shadow-rule region: the shadow of one
expression on the surface. -/
theorem asymRun_shadowRef :
    ∀ i ∈ asymRun.agents, ∀ s, asymRun.refRegion i s = shadowRegion {basePt} := by
  intro i _ s
  show scaledCone 1 = ⋃ p ∈ ({basePt} : Finset Point), shadow p
  rw [scaledCone_one]
  simp [shadow_eq_cone_of_mem basePt_mem_cone]

/-- **The key theorem is not vacuous.** The asymptotic model meets every hypothesis of
`H1Full_iff_surfaceAnchored` (shadow-rule reference with its one expression on the surface), and
its conclusion holds. -/
theorem asymRun_H1Full_via_shadow : H1Full asymRun.gap := by
  refine (asymRun.H1Full_iff_surfaceAnchored asymRun_settles (fun _ => {basePt})
    asymRun_shadowRef (fun _ _ p hp => ?_) (fun _ _ p hp => ?_)).mpr ⟨asymRun_H1Full.1, ?_⟩
  · rw [Finset.mem_singleton] at hp; subst hp; exact ⟨le_rfl, zero_le_one⟩
  · rw [Finset.mem_singleton] at hp; subst hp; rw [pdep_basePt]
  · intro _ _ p hp; rw [Finset.mem_singleton] at hp; subst hp; exact pdep_basePt

/-- Floor model: the agent sits at a reference widened by 2 (off the surface). -/
def floorRun : UnionRun Unit ℕ := scaledRun (fun _ => 2) (fun _ => by norm_num) 2 (by norm_num)

theorem floorRun_settles : floorRun.Settles := by
  intro i _
  refine tendsto_const_nhds.congr (fun s => ?_)
  show (0 : ℝ) = (volume (symmDiff (scaledCone 2) (scaledCone 2))).toReal
  rw [symmDiff_self]; simp

/-- **Floor case occurs, and the current H1 encoding cannot see it.** In the floor model the gap
is never zero (H1 as currently encoded holds) and yet H1-full fails: the gap stays at π. -/
theorem floorRun_H1_not_H1Full :
    H1Enc floorRun.gap ∧ ¬ H1Full floorRun.gap := by
  have hpi := pi_pos
  refine ⟨fun s => ?_, ?_⟩
  · rw [floorRun, scaledRun_gap]; norm_num; positivity
  · exact floorRun.not_H1Full_of_floor floorRun_settles
      (scaledRun_fixed _ _ 2 (by norm_num)) (Finset.mem_singleton_self ()) (by norm_num; positivity)

/-- Arrival model: the agent starts widened by 2 and is on the cone from moment 1 on. -/
def arrRun : UnionRun Unit ℕ :=
  scaledRun (fun s => if s = 0 then 2 else 1) (fun s => by split_ifs <;> norm_num) 1 le_rfl

theorem arrRun_settles : arrRun.Settles := by
  intro i _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  have hs0 : s ≠ 0 := by omega
  have hk : (1 : ℝ) ≤ (if s = 0 then (2 : ℝ) else 1) := by simp [hs0]
  rw [arrRun, scaledRun_disp _ _ 1 le_rfl s hk]
  simp [hs0]

/-- **Arrival case occurs.** The reference is anchored, the gap reaches zero at moment 1, so H1
(even as currently encoded) fails. -/
theorem arrRun_arrival : arrRun.gap 1 = 0 ∧ ¬ H1Enc arrRun.gap := by
  have h : arrRun.gap 1 = 0 := by rw [arrRun, scaledRun_gap]; simp
  exact ⟨h, fun hH => by have := hH 1; rw [h] at this; exact lt_irrefl _ this⟩

/-- The shadow rule's P3 is not vacuous: a point beyond the surface (departure 1 at the base)
casts a shadow with positive residual volume. -/
theorem shadow_example : 0 < volume (shadow ((EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 2)),
    (0 : ℝ)) \ cone) := by
  apply vol_shadow_diff_pos
  rintro ⟨-, -, hx⟩
  simp at hx

#print axioms UnionRun.gap_sub_Gref_le
#print axioms UnionRun.res_le_gap
#print axioms UnionRun.gap_le_sum_res
#print axioms UnionRun.res_dev_le
#print axioms UnionRun.gap_sub_Gref_tendsto
#print axioms UnionRun.late_raw_tracks
#print axioms UnionRun.late_L3_small
#print axioms UnionRun.late_L3_tracks
#print axioms UnionRun.late_window_L3_small
#print axioms UnionRun.refs_approach_of_H1Full
#print axioms UnionRun.H1Full_iff
#print axioms UnionRun.H1Full_iff_anchored
#print axioms UnionRun.floor
#print axioms UnionRun.trichotomy
#print axioms UnionRun.H1Full_iff_surfaceAnchored
#print axioms vol_shadow_diff_pos
#print axioms shadow_P3
#print axioms shadow_P3_departure
#print axioms jumpNorm_gt_half
#print axioms jumpNorm_not_continuousAt
#print axioms asymRun_H1Full
#print axioms floorRun_H1_not_H1Full
#print axioms arrRun_arrival
#print axioms shadow_example
#print axioms asymRun_H1Full_via_shadow

end

end Obelisk.Deep.F3
