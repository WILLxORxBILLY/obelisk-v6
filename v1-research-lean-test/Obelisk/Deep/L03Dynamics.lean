import Obelisk.Research

/-!
# Wave 1, lens L03 (dynamics and attractors): PROPOSED research tests, NOT Obelisk theory

Every definition here is ADDED (no ruling supplies it). Nothing is asserted as an axiom; every
condition is a hypothesis of the theorem that uses it. See
`~/exports/obelisk-research-20261011/deep-pass/W1/L03-dynamics.md`.

* L03-a: the agent displacement bound. If the state space is the cone together with one region
  per agent (a "union-form" drawing rule, ADDED), the gap moves by at most the sum of the agents'
  own volume displacements. Then: late windows read near-zero raw change once every agent has
  settled, and in general raw change tracks the change of the reference gap.
* L03-c: no admissible normalization is return-neutral for every real change (a cutoff is forced).
* L03-d: a positive mix of directions that all lie in one open half-plane never turns past it
  (no circulation without contents spanning more than a half-turn).
-/

namespace Obelisk.Deep.L03

open MeasureTheory Real Obelisk Filter Topology

noncomputable section

/-! ## L03-a. What an agent contributes to the gap -/

/-- The symmetric difference of two "cone plus agent regions" sets lies inside the union of the
agents' own symmetric differences. -/
theorem symmDiff_union_subset {ι : Type*} (s : Finset ι) (A B : ι → Set Point) :
    symmDiff (cone ∪ ⋃ i ∈ s, A i) (cone ∪ ⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, symmDiff (A i) (B i) := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  simp only [Set.mem_iUnion, Set.mem_union] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · push Not at h2
    rcases h1 with hc | ⟨i, hi, hA⟩
    · exact absurd hc h2.1
    · exact ⟨i, hi, Set.mem_symmDiff.mpr (Or.inl ⟨hA, h2.2 i hi⟩)⟩
  · push Not at h2
    rcases h1 with hc | ⟨i, hi, hB⟩
    · exact absurd hc h2.1
    · exact ⟨i, hi, Set.mem_symmDiff.mpr (Or.inr ⟨hB, h2.2 i hi⟩)⟩

/-- **L03-a, agent displacement bound.** Under a union-form drawing rule (ADDED), the gap of one
state differs from the gap of another by at most the sum, over agents, of each agent's own
volume displacement. -/
theorem gap_dev_le_sum_agents {ι : Type*} (s : Finset ι) (A B : ι → Set Point)
    (S₁ S₂ : StateSpace) (h₁ : S₁.carrier = cone ∪ ⋃ i ∈ s, A i)
    (h₂ : S₂.carrier = cone ∪ ⋃ i ∈ s, B i)
    (hfin : ∀ i ∈ s, volume (symmDiff (A i) (B i)) ≠ ⊤) :
    |S₁.residualVolume - S₂.residualVolume| ≤
      ∑ i ∈ s, (volume (symmDiff (A i) (B i))).toReal := by
  refine (Obelisk.Research.gap_change_le S₁ S₂).trans ?_
  have hsub : volume (symmDiff S₁.carrier S₂.carrier) ≤ ∑ i ∈ s, volume (symmDiff (A i) (B i)) := by
    rw [h₁, h₂]
    exact (measure_mono (symmDiff_union_subset s A B)).trans (measure_biUnion_finset_le _ _)
  have hsum : ∑ i ∈ s, volume (symmDiff (A i) (B i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  calc (volume (symmDiff S₁.carrier S₂.carrier)).toReal
      ≤ (∑ i ∈ s, volume (symmDiff (A i) (B i))).toReal := ENNReal.toReal_mono hsum hsub
    _ = ∑ i ∈ s, (volume (symmDiff (A i) (B i))).toReal := ENNReal.toReal_sum hfin

/-- **L03-a, settling.** If the gap history converges (e.g. because every agent's displacement from
its fixed reference goes to zero, by `gap_dev_le_sum_agents`), then every window that starts late
enough reads a raw change smaller than any chosen bound. -/
theorem late_windows_small {M : Type*} [LinearOrder M] [Nonempty M] (gap : M → ℝ) (G : ℝ)
    (h : Tendsto gap atTop (𝓝 G)) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t → |gap t' - gap t| < ε := by
  have h2 := (Metric.tendsto_nhds.mp h) (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp h2
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have a := hT t' h1
  have b := hT t (h1.trans h12)
  rw [Real.dist_eq] at a b
  calc |gap t' - gap t| = |(gap t' - G) - (gap t - G)| := by ring_nf
    _ ≤ |gap t' - G| + |gap t - G| := abs_sub _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **L03-a, reference tracking.** If the gap stays ever closer to a (possibly moving) reference gap
`Gref`, then late windows read the reference's own change, up to any chosen bound. -/
theorem late_windows_track {M : Type*} [LinearOrder M] [Nonempty M] (gap Gref : M → ℝ)
    (h : Tendsto (fun s => gap s - Gref s) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ t' t, T ≤ t' → t' ≤ t →
      |(gap t' - gap t) - (Gref t' - Gref t)| < ε := by
  obtain ⟨T, hT⟩ := late_windows_small (fun s => gap s - Gref s) 0 h ε hε
  refine ⟨T, fun t' t h1 h12 => ?_⟩
  have := hT t' t h1 h12
  calc |(gap t' - gap t) - (Gref t' - Gref t)| = |(gap t' - Gref t') - (gap t - Gref t)| := by
        ring_nf
    _ < ε := this

/-! ## L03-c. Return neutrality forces a cutoff -/

/-- ADDED property, not theory: chained windows whose raw changes sum to zero (the gap came back
to where it started) read L3 values that also sum to zero. -/
def ReturnNeutral (n : Normalization) : Prop :=
  ∀ l : List ℝ, l.sum = 0 → (l.map n.toFun).sum = 0

/-- Return neutrality on a bounded range of changes `[−R, R]`. -/
def ReturnNeutralOn (R : ℝ) (n : Normalization) : Prop :=
  ∀ l : List ℝ, (∀ x ∈ l, |x| ≤ R) → l.sum = 0 → (l.map n.toFun).sum = 0

/-- Return neutrality makes the normalization additive. -/
theorem additive_of_returnNeutral (n : Normalization) (h : ReturnNeutral n) (a b : ℝ) :
    n.toFun (a + b) = n.toFun a + n.toFun b := by
  have h2 := h [a + b, -(a + b)] (by simp)
  have h3 := h [a, b, -(a + b)] (by simp only [List.sum_cons, List.sum_nil]; ring)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2 h3
  linarith

/-- **L03-c.** No normalization meeting A11 is return-neutral for every real change. Additivity
plus the bound `|n| ≤ 1` contradicts strict increase. So return-neutral readings need a cutoff:
a bound on the changes they cover (as Will's cylinder supplies, G11/S45). -/
theorem not_returnNeutral (n : Normalization) : ¬ ReturnNeutral n := by
  intro h
  have hadd := additive_of_returnNeutral n h
  have hmul : ∀ k : ℕ, n.toFun (k : ℝ) = k * n.toFun 1 := by
    intro k
    induction k with
    | zero => simp [n.map_zero]
    | succ k ih =>
      push_cast
      rw [hadd, ih]; ring
  have h1 : 0 < n.toFun 1 := (n.pos_iff 1).mpr one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / n.toFun 1)
  have hbig : 1 < (k : ℝ) * n.toFun 1 := by
    rw [div_lt_iff₀ h1] at hk; linarith
  have := (n.bounded k).2
  rw [hmul k] at this
  linarith

/-- The linear normalizations `x ↦ x / K` are return-neutral on `[−R, R]` whenever `R ≤ K`
(the range where they meet the bound). -/
theorem linear_returnNeutralOn (K : ℝ) (n : Normalization)
    (hn : ∀ x, |x| ≤ K → n.toFun x = x / K) (R : ℝ) (hR : R ≤ K) :
    ReturnNeutralOn R n := by
  intro l hl hs
  have : l.map n.toFun = l.map (fun x => x / K) :=
    List.map_congr_left (fun x hx => hn x ((hl x hx).trans hR))
  have hsum : ∀ l' : List ℝ, (l'.map (fun x => x / K)).sum = l'.sum / K := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [this, hsum l, hs, zero_div]

/-! ## L03-d. No circulation within a half-turn -/

/-- **L03-d.** If every content's direction lies strictly on one side of a line through the axis
(an open half-plane, normal `a`), then any positive mix of those directions also lies strictly on
that side, at every moment: the mix can never turn past the line, so it cannot circulate. -/
theorem mix_stays_in_halfplane {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2))
    (hu : ∀ i ∈ s, 0 < inner ℝ a (u i)) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    0 < inner ℝ a (∑ i ∈ s, w i • u i) := by
  rw [inner_sum]
  apply Finset.sum_pos _ hs
  intro i hi
  rw [inner_smul_right]
  exact mul_pos (hw i hi) (hu i hi)

#print axioms gap_dev_le_sum_agents
#print axioms late_windows_small
#print axioms late_windows_track
#print axioms not_returnNeutral
#print axioms linear_returnNeutralOn
#print axioms mix_stays_in_halfplane

/-! ## L03-b. An off-surface reference sets a floor under the gap -/

/-- ADDED reading of H1's full wording ("the surface is an asymptotic limit"): the gap is never
zero, and it comes below every positive bound in every tail of the run. -/
def H1Full {M : Type*} [LinearOrder M] (gap : M → ℝ) : Prop :=
  (∀ s, 0 < gap s) ∧ ∀ ε, 0 < ε → ∀ T, ∃ s, T ≤ s ∧ gap s < ε

/-- **L03-b, floor.** Let `res` be one agent's own residual (a lower bound for the gap under a
union-form drawing rule), staying within `δ` of its value `c` at the agent's reference, with
`δ → 0` (the agent settles). If the gap comes below every positive bound in every tail, then the
agent's reference residual `c` is at most 0: the reference lies on the surface. -/
theorem refResidual_le_zero_of_approach {M : Type*} [LinearOrder M] [Nonempty M]
    (gap res δ : M → ℝ) (c : ℝ) (hge : ∀ s, res s ≤ gap s) (hdev : ∀ s, |res s - c| ≤ δ s)
    (hδ : Tendsto δ atTop (𝓝 0)) (happ : ∀ ε, 0 < ε → ∀ T, ∃ s, T ≤ s ∧ gap s < ε) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h2 := (Metric.tendsto_nhds.mp hδ) (c / 2) (by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨s, hs, hgs⟩ := happ (c / 2) (by positivity) T
  have hd := hT s hs
  rw [Real.dist_eq, sub_zero] at hd
  have h1 := hdev s
  have h3 := hge s
  have : c - δ s ≤ res s := by
    have := neg_abs_le (res s - c); linarith
  have hδs : δ s < c / 2 := lt_of_le_of_lt (le_abs_self _) hd
  linarith

/-- **L03-b, corollary.** Under `H1Full`, every settling agent's reference residual is zero. -/
theorem refResidual_eq_zero_of_H1Full {M : Type*} [LinearOrder M] [Nonempty M]
    (gap res δ : M → ℝ) (c : ℝ) (hc : 0 ≤ c) (hge : ∀ s, res s ≤ gap s)
    (hdev : ∀ s, |res s - c| ≤ δ s) (hδ : Tendsto δ atTop (𝓝 0)) (h : H1Full gap) : c = 0 :=
  le_antisymm (refResidual_le_zero_of_approach gap res δ c hge hdev hδ h.2) hc

#print axioms refResidual_le_zero_of_approach
#print axioms refResidual_eq_zero_of_H1Full

end

end Obelisk.Deep.L03
