import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, finalist D02 (file G6): the opposition depth field. PROPOSED, NOT Obelisk theory.

Dossier: `deep-pass-2/W3/D02.md`. Every name defined here is ADDED: `carvedBy` (carving), `lev`
(leverage), `carvers`, `depth`, the load integral, and the model places `pA`, `pB`, `pC`.
Nothing selects a driving law, drawing rule, normalization, measurement method or work law
(S27, §12, S45, S30). Nothing computes or sets A (S41): A enters only as the origin of `fromA`.
The interior share and the depth field are never readings and never compatibility (CANON 3b).

ADDED, as they appear below:
* contents are indexed by a type `Ct`, a state is a finite set `s : Finset Ct`, and `pl c` is the
  outermost place of content `c` (A10 across moments and the ruled outermost lemma make this the
  only place that matters; content identity across records is the pass-1 flag);
* weights `w : Ct → ℝ≥0∞` are declared by an application and are not L2 (S19, S44, S48);
* finitely many contents per state.
-/

namespace Obelisk.Deep2.G6

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough
open scoped ENNReal Classical

noncomputable section

/-! ## 1. Carving and leverage (screening, locality, order law) -/

/-- ADDED name. The carving of a place: the part of the cone it opposes. -/
def carvedBy (p : Point) : Set Point := cone \ exprInterior {p}

lemma exprInterior_isClosed' (X : Set Point) : IsClosed (exprInterior X) := by
  rw [exprInterior_eq_dualIn]; exact dualIn_isClosed _

lemma carvedBy_measurable (p : Point) : MeasurableSet (carvedBy p) :=
  cone_isClosed.measurableSet.diff (exprInterior_isClosed' {p}).measurableSet

lemma carved_measurable (X : Set Point) : MeasurableSet (cone \ exprInterior X) :=
  cone_isClosed.measurableSet.diff (exprInterior_isClosed' X).measurableSet

lemma mem_carvedBy {p q : Point} :
    q ∈ carvedBy p ↔ q ∈ cone ∧ pair (fromA q) (fromA p) < 0 := mem_carved_single

/-- The ruled residual region is the union of the carvings (pass-1 `carved_eq_iUnion`). -/
theorem carved_iff_carver (X : Set Point) (q : Point) :
    q ∈ cone \ exprInterior X ↔ ∃ p ∈ X, q ∈ carvedBy p := by
  rw [carved_eq_iUnion]
  simp only [Set.mem_iUnion, exists_prop, carvedBy]

/-- ADDED name. Leverage of `p` against the rest `R`: the interior residual `p` alone holds,
i.e. what `p`'s ceasing would release. -/
def lev (p : Point) (R : Set Point) : ℝ≥0∞ := volume (exprInterior R \ exprInterior {p})

lemma exprInterior_insert (d : Point) (R : Set Point) :
    exprInterior (insert d R) = exprInterior R ∩ exprInterior {d} := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨⟨hq, fun x hx => hall x (Set.mem_insert_of_mem _ hx)⟩, ⟨hq, fun x hx => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hx; subst hx; exact hall _ (Set.mem_insert _ _)
  · rintro ⟨⟨hq, hR⟩, ⟨_, hd⟩⟩
    refine ⟨hq, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact hd _ (Set.mem_singleton _)
    · exact hR x hx

/-- **Screening** (re-proved from P07): adding `p` to the rest `R` adds exactly `p`'s leverage. -/
theorem carved_insert (p : Point) (R : Set Point) :
    volume (cone \ exprInterior (insert p R)) = volume (cone \ exprInterior R) + lev p R := by
  have hset : cone \ exprInterior (insert p R) =
      (cone \ exprInterior R) ∪ (exprInterior R \ exprInterior {p}) := by
    rw [exprInterior_insert]
    ext q
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨hq, hn⟩
      by_cases hR : q ∈ exprInterior R
      · exact Or.inr ⟨hR, fun hp => hn ⟨hR, hp⟩⟩
      · exact Or.inl ⟨hq, hR⟩
    · rintro (⟨hq, hR⟩ | ⟨hR, hp⟩)
      · exact ⟨hq, fun h => hR h.1⟩
      · exact ⟨hR.1, fun h => hp h.2⟩
  rw [hset, lev]
  apply measure_union
  · rw [Set.disjoint_left]; rintro q ⟨_, hR⟩ ⟨hR', _⟩; exact hR hR'
  · exact (exprInterior_isClosed' R).measurableSet.diff (exprInterior_isClosed' {p}).measurableSet

/-- **Split law (order effect).** `c`'s leverage against `R` is its leverage against `R ∪ {d}`
plus the coupled overlap of `c` and `d` inside the rest's interior. -/
theorem lev_split (c d : Point) (R : Set Point) :
    lev c R = lev c (insert d R) + volume (carvedBy c ∩ carvedBy d ∩ exprInterior R) := by
  have hm : MeasurableSet (exprInterior {d}) := (exprInterior_isClosed' _).measurableSet
  rw [lev, ← measure_inter_add_sdiff (exprInterior R \ exprInterior {c}) hm]
  congr 1
  · rw [lev, exprInterior_insert]
    congr 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  · congr 1
    ext q
    simp only [carvedBy, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨hR, hc⟩, hd⟩
      exact ⟨⟨⟨hR.1, hc⟩, ⟨hR.1, hd⟩⟩, hR⟩
    · rintro ⟨⟨⟨_, hc⟩, ⟨_, hd⟩⟩, hR⟩
      exact ⟨⟨hR, hc⟩, hd⟩

/-- **Locality, one step.** If `c` and `d` do not couple inside the rest's interior, `d`'s
presence leaves `c`'s leverage unchanged. -/
theorem lev_insert_of_uncoupled (c d : Point) (R : Set Point)
    (h : volume (carvedBy c ∩ carvedBy d ∩ exprInterior R) = 0) :
    lev c (insert d R) = lev c R := by
  rw [lev_split c d R, h, add_zero]

/-- **Locality** (W1 target). A move of `d` from `d` to `d'` changes `c`'s leverage only if `c`
couples with `d`'s old or new place inside the rest's interior. -/
theorem lev_unchanged_of_uncoupled (c d d' : Point) (R : Set Point)
    (h : volume (carvedBy c ∩ carvedBy d ∩ exprInterior R) = 0)
    (h' : volume (carvedBy c ∩ carvedBy d' ∩ exprInterior R) = 0) :
    lev c (insert d R) = lev c (insert d' R) := by
  rw [lev_insert_of_uncoupled c d R h, lev_insert_of_uncoupled c d' R h']

/-- **Order law, total.** Two contents ceasing in either order release the same total. -/
theorem order_total (c d : Point) (R : Set Point) :
    lev c (insert d R) + lev d R = lev d (insert c R) + lev c R := by
  have h1 := lev_split c d R
  have h2 := lev_split d c R
  have hO : carvedBy d ∩ carvedBy c ∩ exprInterior R =
      carvedBy c ∩ carvedBy d ∩ exprInterior R := by
    rw [Set.inter_comm (carvedBy d)]
  rw [hO] at h2
  rw [h1, h2]
  ring

/-- **Sign law** (P07 `lev_mono`): a larger interior left by the rest never lowers leverage. -/
theorem lev_mono (p : Point) {R₀ R₁ : Set Point} (h : exprInterior R₀ ⊆ exprInterior R₁) :
    lev p R₀ ≤ lev p R₁ :=
  measure_mono (Set.sdiff_subset_sdiff_left h)

/-- **Cooperation** (W1 target `release_supermodular`): after more of the rest has ceased,
`c` frees at least as much. -/
theorem release_supermodular (c : Point) (R : Set Point) {S T : Set Point} (hST : S ⊆ T) :
    lev c (R \ S) ≤ lev c (R \ T) :=
  lev_mono c (exprInterior_anti (Set.sdiff_subset_sdiff_right hST))

/-- **Crowding**: a place carves less new residual where more is already carved. -/
theorem crowding (p : Point) {X Y : Set Point} (hXY : X ⊆ Y) : lev p Y ≤ lev p X :=
  lev_mono p (exprInterior_anti hXY)

/-- Further out on a ray carves more (ruled ray dominance, carving form). -/
theorem carvedBy_rayDom {p p' : Point} (hp : p.2 ≤ 1) (h : RayDom p p') :
    carvedBy p ⊆ carvedBy p' :=
  Set.sdiff_subset_sdiff_right (exprInterior_rayDom hp h)

/-! ## 2. The depth field over contents -/

variable {Ct : Type*}

/-- ADDED name. The contents of `s` whose outermost place (given by `pl`) opposes `q`. -/
def carvers (s : Finset Ct) (pl : Ct → Point) (q : Point) : Finset Ct :=
  s.filter (fun c => q ∈ carvedBy (pl c))

/-- ADDED name. The opposition depth (weighted): the weight of the contents that oppose `q`. -/
def depth (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) (q : Point) : ℝ≥0∞ :=
  ∑ c ∈ s, (carvedBy (pl c)).indicator (fun _ => w c) q

theorem depth_eq (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) (q : Point) :
    depth w s pl q = ∑ c ∈ carvers s pl q, w c := by
  rw [carvers, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Set.indicator_apply]

/-- The places of a state. -/
def places (s : Finset Ct) (pl : Ct → Point) : Set Point := pl '' (s : Set Ct)

theorem carved_iff_carvers (s : Finset Ct) (pl : Ct → Point) (q : Point) :
    q ∈ cone \ exprInterior (places s pl) ↔ (carvers s pl q).Nonempty := by
  rw [carved_iff_carver]
  constructor
  · rintro ⟨p, ⟨c, hc, rfl⟩, hq⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hq⟩⟩
  · rintro ⟨c, hc⟩
    rw [carvers, Finset.mem_filter] at hc
    exact ⟨pl c, ⟨c, hc.1, rfl⟩, hc.2⟩

/-- **Support law.** With positive weights, positive depth is exactly the ruled carved region. -/
theorem depth_pos_iff (w : Ct → ℝ≥0∞) (hw : ∀ c, w c ≠ 0) (s : Finset Ct) (pl : Ct → Point)
    (q : Point) : 0 < depth w s pl q ↔ q ∈ cone \ exprInterior (places s pl) := by
  rw [carved_iff_carvers, depth_eq, pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact h (by rw [hne]; simp)
  · rintro ⟨c, hc⟩ h
    exact hw c (h c hc)

lemma depth_measurable (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) :
    Measurable (depth w s pl) := by
  unfold depth
  exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (carvedBy_measurable (pl c))

/-- **Load linearity.** The integral of the depth is the weighted sum of one-content carvings:
no union, so no interaction between contents enters. -/
theorem load_eq_sum (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) :
    ∫⁻ q, depth w s pl q = ∑ c ∈ s, w c * volume (carvedBy (pl c)) := by
  unfold depth
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun c _ => lintegral_indicator_const (carvedBy_measurable (pl c)) _
  · intro c _
    exact measurable_const.indicator (carvedBy_measurable (pl c))

/-- **Load range (upper end).** Twice the load never exceeds the total weight times the cone:
the load share is at most ½ (from the ruled one-expression bound). -/
theorem load_le_half (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point)
    (hs : ∀ c ∈ s, pl c ∈ slab) :
    2 * ∫⁻ q, depth w s pl q ≤ (∑ c ∈ s, w c) * volume cone := by
  rw [load_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc => ?_
  calc 2 * (w c * volume (carvedBy (pl c))) = w c * (2 * volume (carvedBy (pl c))) := by ring
    _ ≤ w c * volume cone := by
        gcongr
        exact carved_single_le_half (pl c) (hs c hc)

/-- **Comparison.** The load never exceeds the total weight times the ruled carved volume
(load share ≤ ι). -/
theorem load_le_W_irv (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) :
    ∫⁻ q, depth w s pl q ≤ (∑ c ∈ s, w c) * volume (cone \ exprInterior (places s pl)) := by
  have hpt : ∀ q, depth w s pl q ≤
      (cone \ exprInterior (places s pl)).indicator (fun _ => ∑ c ∈ s, w c) q := by
    intro q
    rw [Set.indicator_apply]
    split_ifs with hq
    · rw [depth_eq]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    · rw [depth_eq, (carved_iff_carvers s pl q).not, Finset.not_nonempty_iff_eq_empty] at *
      rw [hq]; simp
  calc ∫⁻ q, depth w s pl q
      ≤ ∫⁻ q, (cone \ exprInterior (places s pl)).indicator (fun _ => ∑ c ∈ s, w c) q :=
        lintegral_mono hpt
    _ = _ := lintegral_indicator_const (carved_measurable _) _

/-- **Markov (load spectrum).** The volume where the depth reaches `t` is at most load / `t`. -/
theorem markov_depth (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) (t : ℝ≥0∞) :
    t * volume {q | t ≤ depth w s pl q} ≤ ∫⁻ q, depth w s pl q :=
  mul_meas_ge_le_lintegral (depth_measurable w s pl) t

/-- **Spectral two routes.** If no content appeared and none moved out (every later content was
already there, at the same place or further in on its ray), the depth falls or stays at every
place, so every level of the spectrum and the load fall or stay. -/
theorem depth_shrink (w : Ct → ℝ≥0∞) (s₀ s₁ : Finset Ct) (pl₀ pl₁ : Ct → Point)
    (hs : s₁ ⊆ s₀) (hin : ∀ c ∈ s₁, (pl₁ c).2 ≤ 1 ∧ RayDom (pl₁ c) (pl₀ c)) (q : Point) :
    depth w s₁ pl₁ q ≤ depth w s₀ pl₀ q := by
  unfold depth
  calc ∑ c ∈ s₁, (carvedBy (pl₁ c)).indicator (fun _ => w c) q
      ≤ ∑ c ∈ s₁, (carvedBy (pl₀ c)).indicator (fun _ => w c) q := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hsub := carvedBy_rayDom (hin c hc).1 (hin c hc).2
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hsub h1) h2
        · exact zero_le
        · exact le_rfl
    _ ≤ ∑ c ∈ s₀, (carvedBy (pl₀ c)).indicator (fun _ => w c) q :=
        Finset.sum_le_sum_of_subset hs

/-! ## 3. Release: who can release a place, and how many single events it takes -/

/-- **Release bound.** If every content outside `J` keeps its place from `s₀` to `s₁`, a place
carved at the start and uncarved at the end has all its carvers in `J`. -/
theorem released_carvers_subset (s₀ s₁ J : Finset Ct) (pl₀ pl₁ : Ct → Point)
    (hkeep : ∀ c ∈ s₀, c ∉ J → c ∈ s₁ ∧ pl₁ c = pl₀ c) {q : Point}
    (hrel : q ∈ exprInterior (places s₁ pl₁)) : carvers s₀ pl₀ q ⊆ J := by
  intro c hc
  rw [carvers, Finset.mem_filter] at hc
  by_contra hJ
  obtain ⟨hc1, hpl⟩ := hkeep c hc.1 hJ
  have h := hrel.2 (pl₁ c) ⟨c, hc1, rfl⟩
  rw [hpl] at h
  exact absurd h (not_le.mpr (mem_carvedBy.mp hc.2).2)

/-- **Light sets release only shallow places.** Under the same hypothesis, the released place's
depth is at most the weight of `J`. -/
theorem light_release (w : Ct → ℝ≥0∞) (s₀ s₁ J : Finset Ct) (pl₀ pl₁ : Ct → Point)
    (hkeep : ∀ c ∈ s₀, c ∉ J → c ∈ s₁ ∧ pl₁ c = pl₀ c) {q : Point}
    (hrel : q ∈ exprInterior (places s₁ pl₁)) : depth w s₀ pl₀ q ≤ ∑ c ∈ J, w c := by
  rw [depth_eq]
  exact Finset.sum_le_sum_of_subset (released_carvers_subset s₀ s₁ J pl₀ pl₁ hkeep hrel)

/-- **Every shallow place is light-releasable.** Ceasing exactly the carvers of a cone place
releases it; their weight is its depth. -/
theorem release_by_carvers (s : Finset Ct) (pl : Ct → Point) {q : Point} (hq : q ∈ cone) :
    q ∈ exprInterior (places (s \ carvers s pl q) pl) := by
  refine ⟨hq, ?_⟩
  rintro p ⟨c, hc, rfl⟩
  rw [Finset.mem_coe, Finset.mem_sdiff] at hc
  exact not_lt.mp fun hneg => hc.2 (Finset.mem_filter.mpr ⟨hc.1, mem_carvedBy.mpr ⟨hq, hneg⟩⟩)

/-- **The uncertifiable region equals the light-releasable region.** For a carved place `q` and
a threshold `t`: `depth < t` iff some set of contents of weight `< t`, ceasing, releases `q`. -/
theorem shallow_iff_light (w : Ct → ℝ≥0∞) (s : Finset Ct) (pl : Ct → Point) {q : Point}
    (hq : q ∈ cone) (t : ℝ≥0∞) :
    depth w s pl q < t ↔
      ∃ J ⊆ s, ∑ c ∈ J, w c < t ∧ q ∈ exprInterior (places (s \ J) pl) := by
  constructor
  · intro h
    refine ⟨carvers s pl q, Finset.filter_subset _ _, ?_, release_by_carvers s pl hq⟩
    rwa [← depth_eq]
  · rintro ⟨J, -, hJ, hrel⟩
    refine lt_of_le_of_lt (light_release w s (s \ J) J pl pl ?_ hrel) hJ
    intro c hc hcJ
    exact ⟨Finset.mem_sdiff.mpr ⟨hc, hcJ⟩, rfl⟩

/-- One content's event (ceasing, moving, or appearing elsewhere is excluded: every other content
keeps its place) lowers the number of carvers of any place by at most one. -/
theorem carvers_one_event (s₀ s₁ : Finset Ct) (pl₀ pl₁ : Ct → Point) (a : Ct)
    (hkeep : ∀ c ∈ s₀, c ≠ a → c ∈ s₁ ∧ pl₁ c = pl₀ c) (q : Point) :
    (carvers s₀ pl₀ q).card ≤ (carvers s₁ pl₁ q).card + 1 := by
  have hsub : carvers s₀ pl₀ q ⊆ insert a (carvers s₁ pl₁ q) := by
    intro c hc
    rw [Finset.mem_insert]
    by_cases hca : c = a
    · exact Or.inl hca
    · right
      rw [carvers, Finset.mem_filter] at hc ⊢
      obtain ⟨h1, h2⟩ := hkeep c hc.1 hca
      exact ⟨h1, by rw [h2]; exact hc.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- **Release distance.** In a history where each window changes at most one content's place
(all others keep theirs), a place opposed by `k` contents at the start is still opposed after
fewer than `k` windows: the count of carvers falls by at most one per window. -/
theorem release_distance (s : ℕ → Finset Ct) (pl : ℕ → Ct → Point) (a : ℕ → Ct)
    (hstep : ∀ i, ∀ c ∈ s i, c ≠ a i → c ∈ s (i + 1) ∧ pl (i + 1) c = pl i c)
    (q : Point) (n : ℕ) :
    (carvers (s 0) (pl 0) q).card ≤ (carvers (s n) (pl n) q).card + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := carvers_one_event (s n) (s (n + 1)) (pl n) (pl (n + 1)) (a n) (hstep n) q
    omega

theorem carvers_empty_of_mem (s : Finset Ct) (pl : Ct → Point) {q : Point}
    (hq : q ∈ exprInterior (places s pl)) : carvers s pl q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [carvers, Finset.mem_filter] at hc
  exact absurd (hq.2 (pl c) ⟨c, hc.1, rfl⟩) (not_le.mpr (mem_carvedBy.mp hc.2).2)

/-- **Held residual needs preparatory events.** If a place is released by window `n` of such a
history, `n` is at least its starting number of carvers. -/
theorem release_needs_depth (s : ℕ → Finset Ct) (pl : ℕ → Ct → Point) (a : ℕ → Ct)
    (hstep : ∀ i, ∀ c ∈ s i, c ≠ a i → c ∈ s (i + 1) ∧ pl (i + 1) c = pl i c)
    {q : Point} {n : ℕ} (hrel : q ∈ exprInterior (places (s n) (pl n))) :
    (carvers (s 0) (pl 0) q).card ≤ n := by
  have h := release_distance s pl a hstep q n
  rw [carvers_empty_of_mem (s n) (pl n) hrel] at h
  simpa using h

/-- **Sample sandwich (deterministic core of the ε-net law).** If a sub-state `S ⊆ s` contains a
carver of every cone place of depth at least `t`, then the places of depth ≥ `t` are carved by the
sample, and the sample's carved region lies in the state's. -/
theorem net_sandwich (w : Ct → ℝ≥0∞) (s S : Finset Ct) (pl : Ct → Point) (hS : S ⊆ s)
    (t : ℝ≥0∞) (hnet : ∀ q ∈ cone, t ≤ depth w s pl q → ∃ c ∈ S, q ∈ carvedBy (pl c)) :
    cone ∩ {q | t ≤ depth w s pl q} ⊆ cone \ exprInterior (places S pl) ∧
      cone \ exprInterior (places S pl) ⊆ cone \ exprInterior (places s pl) := by
  constructor
  · rintro q ⟨hq, ht⟩
    obtain ⟨c, hc, hqc⟩ := hnet q hq ht
    exact (carved_iff_carver _ q).mpr ⟨pl c, ⟨c, hc, rfl⟩, hqc⟩
  · exact Set.sdiff_subset_sdiff_right
      (exprInterior_anti (Set.image_mono (by exact_mod_cast hS)))

/-! ## 4. Small models (non-vacuity, and the sampling gap of exactly 1) -/

/-- A second unit vector, a quarter-turn from `e0` (labelling only). -/
def e1 : Plane := EuclideanSpace.single 1 1

/-- A content at A's level, direction `e0`. -/
def pA : Point := (e0, 1)
/-- A content at A's level, the opposite direction. -/
def pB : Point := (-e0, 1)
/-- A content at A's level, a quarter-turn away. -/
def pC : Point := (e1, 1)

lemma inner_e0_e0 : inner ℝ e0 e0 = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_e0]; norm_num

lemma inner_e1_e0 : inner ℝ e1 e0 = (0 : ℝ) := by
  simp [e1, e0, EuclideanSpace.inner_single_left]

lemma inner_e0_e1 : inner ℝ e0 e1 = (0 : ℝ) := by
  rw [real_inner_comm]; exact inner_e1_e0

lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

lemma inner_e1_e1 : inner ℝ e1 e1 = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_e1]; norm_num

/-- Two opposite contents at A's level leave only a plane of the cone unopposed. -/
lemma interior_AB_subset :
    exprInterior ({pA, pB} : Set Point) ⊆ {q : Point | inner ℝ q.1 e0 = 0} := by
  rintro q ⟨_, hall⟩
  have h1 := hall pA (by simp)
  have h2 := hall pB (by simp)
  simp only [pair, fromA, pA, pB, sub_self, mul_zero, add_zero, inner_neg_right] at h1 h2
  exact le_antisymm (by linarith) h1

lemma plane_null : volume {q : Point | inner ℝ q.1 e0 = 0} = 0 := by
  let V : Submodule ℝ Plane := (ℝ ∙ e0)ᗮ
  have hV : V ≠ ⊤ := by
    intro h
    have : e0 ∈ V := by rw [h]; exact Submodule.mem_top
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp this
    rw [inner_e0_e0] at h0
    exact one_ne_zero h0
  have hsub : {q : Point | inner ℝ q.1 e0 = 0} ⊆ (V : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    intro q hq
    refine ⟨?_, Set.mem_univ _⟩
    show q.1 ∈ V
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hq
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_submodule volume V hV, zero_mul]

/-- **No sampling law for ι, worst case 1 (model).** The state `{pA, pB, q1}` carves the whole
cone (up to volume zero); its proper sample `{q1}` (on the surface) carves nothing. -/
theorem sample_gap_one :
    volume (cone \ exprInterior ({q1} : Set Point)) = 0 ∧
      volume (cone \ exprInterior ({pA, pB, q1} : Set Point)) = volume cone := by
  constructor
  · rw [q1_surface, Set.sdiff_self, measure_empty]
  · apply measure_sdiff_null
    refine measure_mono_null ?_ plane_null
    refine (exprInterior_anti ?_).trans interior_AB_subset
    intro x hx
    rcases hx with rfl | rfl
    · simp
    · simp

/-- Opposite contents at A's level are uncoupled: their carvings are disjoint. -/
theorem AB_disjoint : carvedBy pA ∩ carvedBy pB = ∅ := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have a := (mem_carvedBy.mp h1).2
  have b := (mem_carvedBy.mp h2).2
  simp only [pair, fromA, pA, pB, sub_self, mul_zero, add_zero, inner_neg_right] at a b
  linarith

/-- Hence the order of their ceasing does not matter for either share (locality, model). -/
theorem AB_order_free : lev pA (insert pB ∅) = lev pA ∅ := by
  apply lev_insert_of_uncoupled
  rw [AB_disjoint, Set.empty_inter, measure_empty]

/-- The open set used to show a positive coupled overlap. -/
def U : Set Point :=
  {q | 0 < q.2 ∧ q.2 < 1 ∧ ‖q.1‖ < 1 - q.2 ∧ inner ℝ q.1 e0 < 0 ∧ inner ℝ q.1 e1 < 0}

lemma U_open : IsOpen U := by
  have c1 : Continuous fun q : Point => q.2 := continuous_snd
  have c2 : Continuous fun q : Point => ‖q.1‖ := continuous_norm.comp continuous_fst
  have c3 : Continuous fun q : Point => inner ℝ q.1 e0 :=
    (continuous_fst).inner continuous_const
  have c4 : Continuous fun q : Point => inner ℝ q.1 e1 :=
    (continuous_fst).inner continuous_const
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt c2 (continuous_const.sub c1)).inter
      ((isOpen_lt c3 continuous_const).inter (isOpen_lt c4 continuous_const))))

lemma U_sub : U ⊆ carvedBy pA ∩ carvedBy pC := by
  rintro q ⟨h0, h1, hx, ha, hc⟩
  have hcone : q ∈ cone := ⟨h0.le, h1.le, hx.le⟩
  refine ⟨mem_carvedBy.mpr ⟨hcone, ?_⟩, mem_carvedBy.mpr ⟨hcone, ?_⟩⟩
  · simp only [pair, fromA, pA, sub_self, mul_zero, add_zero]; exact ha
  · simp only [pair, fromA, pC, sub_self, mul_zero, add_zero]; exact hc

lemma U_nonempty : U.Nonempty := by
  refine ⟨((-(1/8 : ℝ)) • e0 + (-(1/8 : ℝ)) • e1, 1/2), ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · show ‖(-(1/8 : ℝ)) • e0 + (-(1/8 : ℝ)) • e1‖ < 1 - 1/2
    calc ‖(-(1/8 : ℝ)) • e0 + (-(1/8 : ℝ)) • e1‖
        ≤ ‖(-(1/8 : ℝ)) • e0‖ + ‖(-(1/8 : ℝ)) • e1‖ := norm_add_le _ _
      _ = 1/4 := by rw [norm_smul, norm_smul, norm_e0, norm_e1]; norm_num
      _ < 1 - 1/2 := by norm_num
  · show inner ℝ ((-(1/8 : ℝ)) • e0 + (-(1/8 : ℝ)) • e1) e0 < 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e0_e0, inner_e1_e0]
    norm_num
  · show inner ℝ ((-(1/8 : ℝ)) • e0 + (-(1/8 : ℝ)) • e1) e1 < 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e0_e1, inner_e1_e1]
    norm_num

/-- **Coupled model (non-vacuous).** Two contents at A's level a quarter-turn apart carve an
overlap of positive volume: held residual exists and the order effect is strictly positive. -/
theorem AC_overlap_pos : 0 < volume (carvedBy pA ∩ carvedBy pC) :=
  lt_of_lt_of_le (U_open.measure_pos volume U_nonempty) (measure_mono U_sub)

theorem AC_order_effect : lev pA (insert pC ∅) < lev pA ∅ := by
  have h := lev_split pA pC ∅
  have hI : exprInterior (∅ : Set Point) = cone := exprInterior_eq_cone_of_subset (Set.empty_subset _)
  have hO : carvedBy pA ∩ carvedBy pC ∩ exprInterior (∅ : Set Point) = carvedBy pA ∩ carvedBy pC := by
    rw [hI]
    exact Set.inter_eq_left.mpr (fun q hq => hq.1.1)
  rw [hO] at h
  rw [h]
  have hfin : lev pA (insert pC ∅) ≠ ⊤ := by
    have hle : lev pA (insert pC ∅) ≤ volume cone := by
      unfold lev
      exact measure_mono (fun q hq => hq.1.1)
    exact ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top) hle
  exact ENNReal.lt_add_right hfin AC_overlap_pos.ne'

/-! ## 5. No three contents are shattered by the places of the cone (dual VC dimension 2) -/

lemma pair_add_right' (y u v : Plane × ℝ) : pair y (u + v) = pair y u + pair y v := by
  simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

lemma pair_zero_right (y : Plane × ℝ) : pair y 0 = 0 := by simp [pair]

/-- The height-depth direction `(0, 1)` read from A. -/
def eS : Plane × ℝ := (0, 1)

lemma pair_eS (y : Plane × ℝ) : pair y eS = y.2 := by simp [pair, eS]

lemma finrank_point : Module.finrank ℝ (Plane × ℝ) = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_self]; simp

/-- Four vectors in a three-dimensional space are linearly dependent. -/
lemma dependence (v : Fin 3 → Plane × ℝ) :
    ∃ g : Fin 4 → ℝ,
      (∀ y, g 0 * pair y (v 0) + g 1 * pair y (v 1) + g 2 * pair y (v 2) + g 3 * y.2 = 0) ∧
      g 0 * (v 0).2 + g 1 * (v 1).2 + g 2 * (v 2).2 + g 3 = 0 ∧
      ¬ (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0) := by
  let u : Fin 4 → Plane × ℝ := ![v 0, v 1, v 2, eS]
  have hnot : ¬ LinearIndependent ℝ u := by
    intro h
    have := h.fintype_card_le_finrank
    rw [finrank_point] at this
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  rw [Fin.sum_univ_four] at hg
  refine ⟨g, fun y => ?_, ?_, ?_⟩
  · have h := congrArg (pair y) hg
    simp only [u, pair_add_right', pair_smul_right, pair_zero_right] at h
    change g 0 * pair y (v 0) + g 1 * pair y (v 1) + g 2 * pair y (v 2) + g 3 * pair y eS = 0 at h
    rw [pair_eS] at h
    linarith
  · have h := congrArg Prod.snd hg
    simp [u, eS] at h
    linarith
  · rintro ⟨a, b, c, d⟩
    apply hi
    fin_cases i <;> assumption

/-- **No three contents are shattered.** For any three places at or below A's level, some
nonempty pattern "opposed by exactly these of the three" occurs at no place of the cone (indeed at
no direction with nonnegative height-depth from A). Hence the opposition ranges have VC
dimension at most 2 (sharp: see `quadrant_shatters`). -/
theorem three_not_shattered (v : Fin 3 → Plane × ℝ) (hv : ∀ i, 0 ≤ (v i).2) :
    ∃ T : Fin 3 → Prop, (∃ i, T i) ∧
      ∀ y : Plane × ℝ, 0 ≤ y.2 → ¬ ∀ i, (pair y (v i) < 0 ↔ T i) := by
  obtain ⟨g, hy, hs, hnt⟩ := dependence v
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have key : ∃ l : Fin 3 → ℝ, ∃ c : ℝ, 0 ≤ c ∧ (∃ i, 0 < l i) ∧
      ∀ y : Plane × ℝ, l 0 * pair y (v 0) + l 1 * pair y (v 1) + l 2 * pair y (v 2) = c * y.2 := by
    rcases le_or_gt (g 3) 0 with h3 | h3
    · by_cases hp : 0 < g 0 ∨ 0 < g 1 ∨ 0 < g 2
      · refine ⟨![g 0, g 1, g 2], -g 3, by linarith, ?_, fun y => ?_⟩
        · rcases hp with hp | hp | hp
          · exact ⟨0, by simpa using hp⟩
          · exact ⟨1, by simpa using hp⟩
          · exact ⟨2, by simpa using hp⟩
        · have := hy y; simp; linarith
      · push_neg at hp
        obtain ⟨a0, a1, a2⟩ := hp
        have m0 : g 0 * (v 0).2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a0 h0
        have m1 : g 1 * (v 1).2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a1 h1
        have m2 : g 2 * (v 2).2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a2 h2
        have g3z : g 3 = 0 := by linarith
        have hneg : g 0 < 0 ∨ g 1 < 0 ∨ g 2 < 0 := by
          by_contra hc
          push_neg at hc
          exact hnt ⟨le_antisymm a0 hc.1, le_antisymm a1 hc.2.1, le_antisymm a2 hc.2.2, g3z⟩
        refine ⟨![-g 0, -g 1, -g 2], 0, le_rfl, ?_, fun y => ?_⟩
        · rcases hneg with hp | hp | hp
          · exact ⟨0, by simpa using hp⟩
          · exact ⟨1, by simpa using hp⟩
          · exact ⟨2, by simpa using hp⟩
        · have := hy y; rw [g3z] at this; simp; linarith
    · by_cases hp : g 0 < 0 ∨ g 1 < 0 ∨ g 2 < 0
      · refine ⟨![-g 0, -g 1, -g 2], g 3, h3.le, ?_, fun y => ?_⟩
        · rcases hp with hp | hp | hp
          · exact ⟨0, by simpa using hp⟩
          · exact ⟨1, by simpa using hp⟩
          · exact ⟨2, by simpa using hp⟩
        · have := hy y; simp; linarith
      · push_neg at hp
        obtain ⟨a0, a1, a2⟩ := hp
        have m0 : 0 ≤ g 0 * (v 0).2 := mul_nonneg a0 h0
        have m1 : 0 ≤ g 1 * (v 1).2 := mul_nonneg a1 h1
        have m2 : 0 ≤ g 2 * (v 2).2 := mul_nonneg a2 h2
        exact absurd hs (by linarith)
  obtain ⟨l, c, hc, ⟨j, hj⟩, hl⟩ := key
  refine ⟨fun i => 0 < l i, ⟨j, hj⟩, fun y hy2 hpat => ?_⟩
  have t : ∀ i, 0 ≤ -(l i * pair y (v i)) := by
    intro i
    by_cases hli : 0 < l i
    · exact neg_nonneg.mpr (mul_neg_of_pos_of_neg hli ((hpat i).mpr hli)).le
    · have hl0 : l i ≤ 0 := not_lt.mp hli
      have hG : 0 ≤ pair y (v i) := not_lt.mp (fun h => hli ((hpat i).mp h))
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hl0 hG)
  have tj : 0 < -(l j * pair y (v j)) := neg_pos.mpr (mul_neg_of_pos_of_neg hj ((hpat j).mpr hj))
  have hsum := Finset.single_le_sum (f := fun i => -(l i * pair y (v i)))
    (fun i _ => t i) (Finset.mem_univ j)
  rw [Fin.sum_univ_three] at hsum
  have e := hl y
  have hcy : 0 ≤ c * y.2 := mul_nonneg hc hy2
  linarith

/-- In place form: for any three places at or below A's level, some nonempty pattern of
opposition by exactly those of them is shown by no place of the cone. -/
theorem three_places_not_shattered (p : Fin 3 → Point) (hp : ∀ i, (p i).2 ≤ 1) :
    ∃ T : Fin 3 → Prop, (∃ i, T i) ∧
      ∀ q ∈ cone, ¬ ∀ i, (q ∈ carvedBy (p i) ↔ T i) := by
  obtain ⟨T, hT, h⟩ := three_not_shattered (fun i => fromA (p i))
    (fun i => by show 0 ≤ 1 - (p i).2; linarith [hp i])
  refine ⟨T, hT, fun q hq hpat => h (fromA q) (by show 0 ≤ 1 - q.2; linarith [hq.2.1]) ?_⟩
  intro i
  rw [← hpat i, mem_carvedBy]
  exact ⟨fun h' => ⟨hq, h'⟩, fun h' => h'.2⟩

/-- Sign choice for the quadrant model. -/
def sgn8 (a : Bool) : ℝ := if a then -(1/8) else 1/8

lemma abs_sgn8 (a : Bool) : |sgn8 a| = 1/8 := by
  cases a <;> norm_num [sgn8, abs_of_pos]

lemma sgn8_neg_iff (a : Bool) : sgn8 a < 0 ↔ a = true := by
  cases a <;> norm_num [sgn8]

/-- A place of the cone in the quadrant chosen by `a` and `b`. -/
def quadPt (a b : Bool) : Point := (sgn8 a • e0 + sgn8 b • e1, 1/2)

lemma quadPt_cone (a b : Bool) : quadPt a b ∈ cone := by
  refine ⟨by norm_num [quadPt], by norm_num [quadPt], ?_⟩
  show ‖sgn8 a • e0 + sgn8 b • e1‖ ≤ 1 - 1/2
  calc ‖sgn8 a • e0 + sgn8 b • e1‖ ≤ ‖sgn8 a • e0‖ + ‖sgn8 b • e1‖ := norm_add_le _ _
    _ = 1/4 := by
        rw [norm_smul, norm_smul, norm_e0, norm_e1, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_sgn8, abs_sgn8]; norm_num
    _ ≤ 1 - 1/2 := by norm_num

lemma pair_quad_A (a b : Bool) : pair (fromA (quadPt a b)) (fromA pA) = sgn8 a := by
  simp only [pair, fromA, quadPt, pA, sub_self, mul_zero, add_zero, inner_add_left,
    real_inner_smul_left, inner_e0_e0, inner_e1_e0]
  ring

lemma pair_quad_C (a b : Bool) : pair (fromA (quadPt a b)) (fromA pC) = sgn8 b := by
  simp only [pair, fromA, quadPt, pC, sub_self, mul_zero, add_zero, inner_add_left,
    real_inner_smul_left, inner_e0_e1, inner_e1_e1]
  ring

/-- **Sharpness: two contents are shattered.** The four quadrants of the cone below A realize
all four patterns for `pA` and `pC` (two contents at A's level a quarter-turn apart). -/
theorem quadrant_shatters (a b : Bool) :
    quadPt a b ∈ cone ∧ (quadPt a b ∈ carvedBy pA ↔ a = true) ∧
      (quadPt a b ∈ carvedBy pC ↔ b = true) := by
  refine ⟨quadPt_cone a b, ?_, ?_⟩
  · rw [mem_carvedBy, pair_quad_A, sgn8_neg_iff]
    exact ⟨fun h => h.2, fun h => ⟨quadPt_cone a b, h⟩⟩
  · rw [mem_carvedBy, pair_quad_C, sgn8_neg_iff]
    exact ⟨fun h => h.2, fun h => ⟨quadPt_cone a b, h⟩⟩

#print axioms carved_insert
#print axioms lev_split
#print axioms lev_unchanged_of_uncoupled
#print axioms order_total
#print axioms release_supermodular
#print axioms crowding
#print axioms depth_pos_iff
#print axioms load_eq_sum
#print axioms load_le_half
#print axioms load_le_W_irv
#print axioms markov_depth
#print axioms depth_shrink
#print axioms released_carvers_subset
#print axioms light_release
#print axioms shallow_iff_light
#print axioms release_distance
#print axioms release_needs_depth
#print axioms net_sandwich
#print axioms sample_gap_one
#print axioms AB_order_free
#print axioms AC_overlap_pos
#print axioms AC_order_effect
#print axioms three_not_shattered
#print axioms three_places_not_shattered
#print axioms quadrant_shatters

end

end Obelisk.Deep2.G6
