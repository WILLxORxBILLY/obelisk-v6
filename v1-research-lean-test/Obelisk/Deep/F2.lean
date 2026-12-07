import Obelisk.Research

/-!
# Deep pass, wave 3, finalist C06: the erasure law and the two families of drawing rules

PROPOSED research only. NOTHING here is Obelisk theory. Every definition not in the approved
files is ADDED; the approved definitions (`cone`, `cylinder`, `apexPt`, `Point`, `Place`,
`Placement`, `Normalization`, `WindowData`, `volume_slices`, `volume_cylinder`) are imported
unchanged.

* Part A. Closure-type drawing rules (ADDED class): `drawn Dr X := Dr (X ∪ cone)`. Erasure law,
  erased-volume bound, two-sided certificate on the State Law's window data, sedimentary histories.
* Part B. Three instances: the hull rule, the shadow rule (E3, built here as a closure operator)
  and the reach rule (L07, built here as a closure operator).
* Part C. Dominance along rays and the class `DomResp` (ADDED). Hull and shadow are in it; the reach
  rule is not (`reach_not_domResp`).
* Part D. A10 on the `Placement` level: no migration; under any `DomResp` rule every erased start
  place belongs to a content that ceased or whose end expressions all lie nearer the surface
  (`erased_place_route`), hence the two routes to a positive reading (`two_routes_window`).
* Part E. A concrete model (non-vacuity) and the fork: one window with no cessation and no inward
  move reads L3 > 0 under the reach rule and L3 ≤ 0 under the hull and shadow rules, for every
  admissible normalization (`fork`, `reach_outward_positive`).
-/

namespace Obelisk.Deep.F2

open MeasureTheory Obelisk

noncomputable section

/-! ## Part A. Closure-type drawing rules (ADDED class) -/

/-- ADDED: the state space drawn by a closure-type rule around the cone and the places `X`. -/
def drawn (Dr : ClosureOperator (Set Point)) (X : Set Point) : Set Point := Dr (X ∪ cone)

/-- The gap (residual volume, D3) of the drawn state space, as a real number. -/
def gapOf (Dr : ClosureOperator (Set Point)) (X : Set Point) : ℝ :=
  (volume (drawn Dr X)).toReal - Real.pi / 3

/-- `Encloses Dr Y X`: every place of `X` lies in the state space drawn around `Y`. -/
def Encloses (Dr : ClosureOperator (Set Point)) (Y X : Set Point) : Prop := X ⊆ drawn Dr Y

theorem drawn_mono (Dr : ClosureOperator (Set Point)) {X Y : Set Point} (h : X ⊆ Y) :
    drawn Dr X ⊆ drawn Dr Y :=
  Dr.monotone (Set.union_subset_union_left cone h)

theorem subset_drawn (Dr : ClosureOperator (Set Point)) (X : Set Point) : X ⊆ drawn Dr X :=
  fun _ hp => Dr.le_closure _ (Set.mem_union_left cone hp)

theorem drawn_subset_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) : drawn Dr X ⊆ drawn Dr Y := by
  unfold drawn
  have h1 : X ∪ cone ⊆ Dr (Y ∪ cone) :=
    Set.union_subset h (fun p hp => Dr.le_closure (Y ∪ cone) (Set.mem_union_right Y hp))
  exact (Dr.le_closure_iff).1 h1

/-- No erasure, no shrink. -/
theorem gap_le_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) (hY : volume (drawn Dr Y) ≠ ⊤) : gapOf Dr X ≤ gapOf Dr Y := by
  unfold gapOf
  have := ENNReal.toReal_mono hY (measure_mono (drawn_subset_of_encloses Dr h))
  linarith

/-- **Erasure law.** A shrink exhibits a start place outside the end state space. -/
theorem shrink_needs_erasure (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (hY : volume (drawn Dr Y) ≠ ⊤) (hshrink : gapOf Dr Y < gapOf Dr X) :
    ∃ p ∈ X, p ∉ drawn Dr Y := by
  by_contra hno
  push_neg at hno
  exact absurd (gap_le_of_encloses Dr (fun p hp => hno p hp) hY) (not_le.mpr hshrink)

/-- **Erased-volume bound.** The shrink is at most the volume of the start state space that the end
state space no longer covers. -/
theorem shrink_le_erased (Dr : ClosureOperator (Set Point)) (X Y : Set Point)
    (hX : volume (drawn Dr X) ≠ ⊤) (hY : volume (drawn Dr Y) ≠ ⊤) :
    gapOf Dr X - gapOf Dr Y ≤ (volume (drawn Dr X \ drawn Dr Y)).toReal := by
  have hd : volume (drawn Dr X \ drawn Dr Y) ≠ ⊤ :=
    ne_top_of_le_ne_top hX (measure_mono Set.sdiff_subset)
  have key : volume (drawn Dr X) ≤ volume (drawn Dr Y) + volume (drawn Dr X \ drawn Dr Y) := by
    calc volume (drawn Dr X) ≤ volume (drawn Dr Y ∪ (drawn Dr X \ drawn Dr Y)) :=
          measure_mono (fun x hx => by
            by_cases hb : x ∈ drawn Dr Y
            · exact Or.inl hb
            · exact Or.inr ⟨hx, hb⟩)
      _ ≤ _ := measure_union_le _ _
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY, hd⟩) key
  rw [ENNReal.toReal_add hY hd] at r
  unfold gapOf
  linarith

/-- A strict shrink from a region of positive volume that the end state space misses. -/
theorem gap_lt_of_extra (Dr : ClosureOperator (Set Point)) {X Y B : Set Point}
    (hYX : drawn Dr Y ⊆ drawn Dr X) (hB : B ⊆ drawn Dr X) (hdisj : Disjoint (drawn Dr Y) B)
    (hBm : MeasurableSet B) (hBpos : 0 < volume B) (hX : volume (drawn Dr X) ≠ ⊤) :
    gapOf Dr Y < gapOf Dr X := by
  have hle : volume (drawn Dr Y) + volume B ≤ volume (drawn Dr X) := by
    rw [← measure_union hdisj hBm]
    exact measure_mono (Set.union_subset hYX hB)
  have hYfin : volume (drawn Dr Y) ≠ ⊤ := ne_top_of_le_ne_top hX (measure_mono hYX)
  have hlt : volume (drawn Dr Y) < volume (drawn Dr X) :=
    lt_of_lt_of_le (ENNReal.lt_add_right hYfin hBpos.ne') hle
  have := ENNReal.toReal_strict_mono hX hlt
  unfold gapOf; linarith

/-! ### The certificate on the State Law's window data (every admissible normalization) -/

theorem L3_of_gaps {M Ax : Type*} [LinearOrder M] (W : WindowData M Ax) (n : Normalization)
    {g₀ g₁ y : ℝ} (h0 : W.gapStart = some g₀) (h1 : W.gapStop = some g₁)
    (hy : W.L3 n = some y) : y = n.toFun (g₀ - g₁) := by
  obtain ⟨r, hr, hry⟩ := (W.L3_eq_some_iff n y).1 hy
  simp only [WindowData.rawChange, h0, h1, Option.some.injEq] at hr
  rw [← hry, ← hr]

theorem n_nonneg (n : Normalization) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ n.toFun r := by
  rcases hr.lt_or_eq with h | h
  · exact ((n.pos_iff r).2 h).le
  · rw [← h, n.map_zero]

theorem n_nonpos (n : Normalization) {r : ℝ} (hr : r ≤ 0) : n.toFun r ≤ 0 := by
  rcases hr.lt_or_eq with h | h
  · exact ((n.neg_iff r).2 h).le
  · rw [h, n.map_zero]

/-- **Certificate, upper half.** If every end place lies in the start state space, L3 ≥ 0. -/
theorem certificate_L3_nonneg {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    {X Y : Set Point} (hX : volume (drawn Dr X) ≠ ⊤) (henc : Encloses Dr X Y)
    (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr X)) (h1 : W.gapStop = some (gapOf Dr Y))
    {y : ℝ} (hy : W.L3 n = some y) : 0 ≤ y := by
  rw [L3_of_gaps W n h0 h1 hy]
  exact n_nonneg n (by linarith [gap_le_of_encloses Dr henc hX])

/-- **Certificate, lower half.** If every start place lies in the end state space, L3 ≤ 0. -/
theorem certificate_L3_nonpos {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    {X Y : Set Point} (hY : volume (drawn Dr Y) ≠ ⊤) (henc : Encloses Dr Y X)
    (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr X)) (h1 : W.gapStop = some (gapOf Dr Y))
    {y : ℝ} (hy : W.L3 n = some y) : y ≤ 0 := by
  rw [L3_of_gaps W n h0 h1 hy]
  exact n_nonpos n (by linarith [gap_le_of_encloses Dr henc hY])

/-- **Both halves:** mutual enclosure gives L3 = 0 (the two state spaces coincide). -/
theorem certificate_L3_zero {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    {X Y : Set Point} (hX : volume (drawn Dr X) ≠ ⊤) (hY : volume (drawn Dr Y) ≠ ⊤)
    (h₁ : Encloses Dr X Y) (h₂ : Encloses Dr Y X)
    (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr X)) (h1 : W.gapStop = some (gapOf Dr Y))
    {y : ℝ} (hy : W.L3 n = some y) : y = 0 :=
  le_antisymm (certificate_L3_nonpos Dr hY h₂ W n h0 h1 hy)
    (certificate_L3_nonneg Dr hX h₁ W n h0 h1 hy)

/-! ### Sedimentary histories (ADDED name for a property of a history) -/

/-- ADDED: every state space of the history still covers every place of the one before. -/
def Sedimentary (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point) : Prop :=
  ∀ k, Encloses Dr (X (k + 1)) (X k)

theorem sedimentary_gap_monotone (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point)
    (hfin : ∀ k, volume (drawn Dr (X k)) ≠ ⊤) (hsed : Sedimentary Dr X) :
    Monotone (fun k => gapOf Dr (X k)) :=
  monotone_nat_of_le_succ (fun k => gap_le_of_encloses Dr (hsed k) (hfin (k + 1)))

/-- Every window of a sedimentary history reads L3 ≤ 0, under every admissible normalization. -/
theorem sedimentary_window_L3_nonpos {M Ax : Type*} [LinearOrder M]
    (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point)
    (hfin : ∀ k, volume (drawn Dr (X k)) ≠ ⊤) (hsed : Sedimentary Dr X)
    (n : Normalization) {i j : ℕ} (hij : i ≤ j) (W : WindowData M Ax)
    (h0 : W.gapStart = some (gapOf Dr (X i))) (h1 : W.gapStop = some (gapOf Dr (X j)))
    {y : ℝ} (hy : W.L3 n = some y) : y ≤ 0 := by
  rw [L3_of_gaps W n h0 h1 hy]
  have hm := sedimentary_gap_monotone Dr X hfin hsed hij
  exact n_nonpos n (by simp only at hm; linarith)

/-! ## Part B. Geometry used by the instances -/

theorem convex_cone : Convex ℝ cone := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * (1 - p.2) := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * (1 - q.2) := mul_le_mul_of_nonneg_left hqx hb
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · rw [e1, e2]; nlinarith

theorem convex_cylinder : Convex ℝ cylinder := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hqx hb
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · rw [e1]; nlinarith

/-- A point of the cone adds nothing to the cone's convex hull. -/
theorem hull_cone_self {p : Point} (hp : p ∈ cone) : convexHull ℝ ({p} ∪ cone) ⊆ cone :=
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hp) le_rfl) convex_cone

/-! ### The shadow rule (E3) as a closure operator -/

/-- ADDED (E3's shadow rule): the cone together with each place's shadow `conv(cone ∪ {p})`. -/
def shadowFun (X : Set Point) : Set Point := cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone)

/-- The shadow rule is a closure operator. -/
def shadow : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ shadowFun
    (fun X p hp => Or.inr (Set.mem_iUnion₂.2
      ⟨p, hp, subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton p))⟩))
    (by
      intro X Y hXY r hr
      rcases hr with hr | hr
      · exact Or.inl hr
      · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
        rcases hXY hp with hpc | hp'
        · exact Or.inl (hull_cone_self hpc hrp)
        · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 hp'
          refine Or.inr (Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩)
          have hsub : convexHull ℝ ({p} ∪ cone) ⊆ convexHull ℝ ({q} ∪ cone) :=
            convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hpq)
              (Set.subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
          exact hsub hrp)

/-- The closure gives exactly E3's shadow rule: the cone with the union of the shadows. -/
theorem drawn_shadow_eq (X : Set Point) :
    drawn shadow X = cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone) := by
  apply Set.Subset.antisymm
  · intro r hr
    change r ∈ shadowFun (X ∪ cone) at hr
    rcases hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
      rcases hp with hp | hp
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, hrp⟩)
      · exact Or.inl (hull_cone_self hp hrp)
  · intro r hr
    change r ∈ shadowFun (X ∪ cone)
    rcases hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
      exact Or.inr (Set.mem_iUnion₂.2 ⟨p, Or.inl hp, hrp⟩)

theorem hull_sub_cylinder {X : Set Point} (hX : X ⊆ cylinder) :
    drawn (convexHull ℝ) X ⊆ cylinder :=
  convexHull_min (Set.union_subset hX cone_subset_cylinder) convex_cylinder

theorem shadow_sub_cylinder {X : Set Point} (hX : X ⊆ cylinder) : drawn shadow X ⊆ cylinder := by
  rw [drawn_shadow_eq]
  rintro r (hr | hr)
  · exact cone_subset_cylinder hr
  · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
    exact convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 (hX hp))
      cone_subset_cylinder) convex_cylinder hrp

theorem finite_of_sub_cylinder {S : Set Point} (h : S ⊆ cylinder) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cylinder]; exact ENNReal.ofReal_ne_top) (measure_mono h)

/-! ### The reach rule (L07) as a closure operator -/

/-- ADDED (L07): `q` lies in the 45° downward cone with apex `p`. -/
def Reach (q p : Point) : Prop := ‖q.1 - p.1‖ ≤ p.2 - q.2

theorem reach_refl (p : Point) : Reach p p := by simp [Reach]

theorem reach_trans {r q p : Point} (h₁ : Reach r q) (h₂ : Reach q p) : Reach r p := by
  unfold Reach at *
  calc ‖r.1 - p.1‖ ≤ ‖r.1 - q.1‖ + ‖q.1 - p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (q.2 - r.2) + (p.2 - q.2) := add_le_add h₁ h₂
    _ = p.2 - r.2 := by ring

/-- ADDED: the places themselves and every place above the material end within reach of one. -/
def reachFun (X : Set Point) : Set Point := X ∪ {q | 0 ≤ q.2 ∧ ∃ p ∈ X, Reach q p}

/-- The reach rule is a closure operator. -/
def reachCl : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ reachFun (fun _ => Set.subset_union_left) (by
    intro X Y hXY r hr
    rcases hr with hr | ⟨h0, p, hp, hrp⟩
    · exact hXY hr
    · rcases hXY hp with hpY | ⟨_, p', hp', hpp'⟩
      · exact Or.inr ⟨h0, p, hpY, hrp⟩
      · exact Or.inr ⟨h0, p', hp', reach_trans hrp hpp'⟩)

/-- Above the material end, the reach closure is L07's reach rule: a place is covered iff it lies
within reach of A or of a place of `Y`. Each check is one inequality between two places. -/
theorem mem_drawn_reach_iff {Y : Set Point} {p : Point} (hp : 0 ≤ p.2) :
    p ∈ drawn reachCl Y ↔ ∃ s ∈ insert apexPt Y, Reach p s := by
  have cone_reach : ∀ q ∈ cone, Reach q apexPt := by
    rintro q ⟨-, -, hq⟩
    show ‖q.1 - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 - q.2
    rw [sub_zero]; exact hq
  constructor
  · intro h
    change p ∈ reachFun (Y ∪ cone) at h
    rcases h with (hY | hc) | ⟨-, s, hs | hs, hps⟩
    · exact ⟨p, Set.mem_insert_of_mem _ hY, reach_refl p⟩
    · exact ⟨apexPt, Set.mem_insert _ _, cone_reach p hc⟩
    · exact ⟨s, Set.mem_insert_of_mem _ hs, hps⟩
    · exact ⟨apexPt, Set.mem_insert _ _, reach_trans hps (cone_reach s hs)⟩
  · rintro ⟨s, hs | hs, hps⟩
    · subst hs
      change ‖p.1 - 0‖ ≤ 1 - p.2 at hps
      rw [sub_zero] at hps
      have := norm_nonneg p.1
      exact Or.inl (Or.inr ⟨hp, by linarith, hps⟩)
    · exact Or.inr ⟨hp, s, Or.inl hs, hps⟩

/-- **Pairwise certificate under the reach rule** (L07-order-c as an instance of Encloses): if every
end place lies within reach of A or of a start place, the end places are enclosed by the start
state space, so `certificate_L3_nonneg` gives L3 ≥ 0. -/
theorem reach_encloses_of_pairwise {X Y : Set Point} (hY : ∀ p ∈ Y, 0 ≤ p.2)
    (hdom : ∀ p ∈ Y, ∃ s ∈ insert apexPt X, Reach p s) : Encloses reachCl X Y :=
  fun p hp => (mem_drawn_reach_iff (hY p hp)).2 (hdom p hp)

theorem reach_drawn_sub (X : Set Point) (hX : ∀ s ∈ X, ‖s.1‖ ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1) :
    drawn reachCl X ⊆ {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun _ : ℝ => (2 : ℝ)) p.2} := by
  have hXc : ∀ s ∈ X ∪ cone, ‖s.1‖ ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1 := by
    rintro s (hs | ⟨h0, h1, hx⟩)
    · exact hX s hs
    · exact ⟨by linarith, h0, h1⟩
  intro p hp
  change p ∈ reachFun (X ∪ cone) at hp
  rcases hp with hp | ⟨hp0, s, hs, hps⟩
  · obtain ⟨a, b, c⟩ := hXc p hp
    exact ⟨b, c, by show ‖p.1‖ ≤ 2; linarith⟩
  · obtain ⟨a, b, c⟩ := hXc s hs
    unfold Reach at hps
    have h1 := norm_sub_norm_le p.1 s.1
    have h2 := norm_nonneg (p.1 - s.1)
    exact ⟨hp0, by linarith, by show ‖p.1‖ ≤ 2; linarith⟩

theorem reach_drawn_finite (X : Set Point) (hX : ∀ s ∈ X, ‖s.1‖ ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1) :
    volume (drawn reachCl X) ≠ ⊤ := by
  have hv := volume_slices (fun _ : ℝ => (2 : ℝ)) continuous_const (fun _ _ => by norm_num)
  exact ne_top_of_le_ne_top (by rw [hv]; exact ENNReal.ofReal_ne_top)
    (measure_mono (reach_drawn_sub X hX))

/-! ## Part C. Dominance along rays and the DomResp class (ADDED) -/

/-- ADDED: `q` lies on `p`'s horizontal ray (same height, same direction), at least as far out. -/
def RayDom (p q : Point) : Prop := q.2 = p.2 ∧ ∃ c : ℝ, 1 ≤ c ∧ q.1 = c • p.1

/-- ADDED: every place of `X` has a partner in `Y` further out on its own ray. -/
def Dominated (X Y : Set Point) : Prop := ∀ p ∈ X, ∃ q ∈ Y, RayDom p q

/-- ADDED class: a nearer place on the same ray (inside the slab) is covered by the state space
drawn around the farther one. -/
def DomResp (Dr : ClosureOperator (Set Point)) : Prop :=
  ∀ p q : Point, 0 ≤ p.2 → p.2 ≤ 1 → RayDom p q → p ∈ drawn Dr {q}

theorem encloses_of_dominated (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    {X Y : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) (h : Dominated X Y) :
    Encloses Dr Y X := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact drawn_mono Dr (Set.singleton_subset_iff.2 hq) (hD p q (hX p hp).1 (hX p hp).2 hpq)

/-- The nearer place is on the segment from the farther one to the axis point at its height. -/
theorem mem_hull_of_rayDom {p q : Point} (h0 : 0 ≤ p.2) (h1 : p.2 ≤ 1) (h : RayDom p q) :
    p ∈ convexHull ℝ ({q} ∪ cone) := by
  obtain ⟨hh, c, hc, hqc⟩ := h
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hax : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ cone := by
    refine ⟨h0, h1, ?_⟩; simp; linarith
  have hq' : q ∈ convexHull ℝ ({q} ∪ cone) :=
    subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton q))
  have ha' : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ convexHull ℝ ({q} ∪ cone) :=
    subset_convexHull ℝ _ (Or.inr hax)
  have hmem := (convex_convexHull ℝ ({q} ∪ cone)) hq' ha'
    (a := c⁻¹) (b := 1 - c⁻¹) (inv_nonneg.mpr hc0.le)
    (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hc) (by ring)
  convert hmem using 1
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  simp only at hh hqc
  subst hh hqc
  ext1
  · simp [smul_smul, inv_mul_cancel₀ hc0.ne']
  · simp; ring

/-- The hull rule respects dominance. -/
theorem hull_domResp : DomResp (convexHull ℝ) :=
  fun _ _ h0 h1 h => mem_hull_of_rayDom h0 h1 h

/-- The shadow rule respects dominance. -/
theorem shadow_domResp : DomResp shadow := by
  intro p q h0 h1 h
  change p ∈ shadowFun ({q} ∪ cone)
  exact Or.inr (Set.mem_iUnion₂.2
    ⟨q, Set.mem_union_left _ (Set.mem_singleton q), mem_hull_of_rayDom h0 h1 h⟩)

/-- Under the reach rule, a place strictly beyond the surface is covered by no other place at its
own height: every level is an antichain, and A's reach is the cone. -/
theorem reach_uncovers {p q : Point} (hh : q.2 = p.2) (hne : p ≠ q) (hout : 1 - p.2 < ‖p.1‖) :
    p ∉ drawn reachCl {q} := by
  intro hp
  change p ∈ reachFun ({q} ∪ cone) at hp
  rcases hp with (hq | hc) | ⟨_, s, hs, hps⟩
  · exact hne hq
  · exact absurd hc.2.2 (not_le.mpr hout)
  · rcases hs with hsq | hsc
    · have hs' : s = q := hsq
      subst hs'
      unfold Reach at hps
      rw [hh, sub_self] at hps
      have : p.1 - s.1 = 0 := norm_le_zero_iff.1 hps
      exact hne (Prod.ext (sub_eq_zero.1 this) hh.symm)
    · obtain ⟨-, -, hsx⟩ := hsc
      unfold Reach at hps
      have := norm_sub_norm_le p.1 s.1
      linarith

/-! ## Part D. A10 on the Placement level -/

/-- The unit horizontal vector of a direction. -/
def dirVec (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.Angle.cos θ, Real.Angle.sin θ]

theorem norm_dirVec (θ : Real.Angle) : ‖dirVec θ‖ = 1 := by
  have h : ‖dirVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [dirVec, Real.Angle.cos_sq_add_sin_sq]
  have h0 := norm_nonneg (dirVec θ)
  nlinarith

/-- A place (height, direction, distance from the axis) as a point of the ambient space. -/
def toPoint (p : Place) : Point := (p.axisDist • dirVec p.direction, p.height)

theorem toPoint_axisDist (p : Place) : ‖(toPoint p).1‖ = p.axisDist := by
  simp [toPoint, norm_smul, norm_dirVec, abs_of_nonneg p.dist_nonneg]

theorem axisDist_pos_of_outside (p : Place) (h : p.Outside) : 0 < p.axisDist := by
  rcases lt_or_eq_of_le p.dist_nonneg with h0 | h0
  · exact h0
  · exfalso
    have h1 : p.height = 1 := by
      have := h.1; unfold coneRadius at this; rw [← h0] at this; linarith [p.height_mem.2]
    exact h.2 ⟨h1, h0.symm⟩

theorem rayDom_toPoint {p q : Place} (hh : p.height = q.height) (hd : p.direction = q.direction)
    (hp : 0 < p.axisDist) (hle : p.axisDist ≤ q.axisDist) : RayDom (toPoint p) (toPoint q) := by
  refine ⟨hh.symm, q.axisDist / p.axisDist, (one_le_div hp).2 hle, ?_⟩
  simp only [toPoint, hd, smul_smul]
  rw [div_mul_cancel₀ _ hp.ne']

variable {Ct Ex : Type*}

/-- **No migration** (A10, as encoded: the ray is a function of content alone). Two expressions of
the same content, at whatever moments, share height and direction. -/
theorem no_migration (P : Placement Ct Ex) {e e' : Ex} (h : P.expresses e = P.expresses e') :
    (P.place e).height = (P.place e').height ∧ (P.place e).direction = (P.place e').direction := by
  obtain ⟨h1, d1⟩ := P.on_ray e
  obtain ⟨h2, d2⟩ := P.on_ray e'
  rw [h] at h1 d1
  exact ⟨h1.trans h2.symm, d1.trans d2.symm⟩

def pt (P : Placement Ct Ex) (e : Ex) : Point := toPoint (P.place e)

/-- The places of a set of expressions (a state). -/
def placesOf (P : Placement Ct Ex) (S : Set Ex) : Set Point := pt P '' S

theorem slab_placesOf (P : Placement Ct Ex) (S : Set Ex) :
    ∀ p ∈ placesOf P S, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rintro _ ⟨e, -, rfl⟩
  exact (P.place e).height_mem

/-- ADDED bookkeeping between the record at t′ (state `S₀`) and the record at t (state `S₁`). -/
def ExpressedIn (P : Placement Ct Ex) (S : Set Ex) (c : Ct) : Prop := ∃ e ∈ S, P.expresses e = c
def Ceased (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ExpressedIn P S₀ c ∧ ¬ ExpressedIn P S₁ c
def Appeared (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ¬ ExpressedIn P S₀ c ∧ ExpressedIn P S₁ c
def Persists (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ExpressedIn P S₀ c ∧ ExpressedIn P S₁ c
/-- ADDED: content `c` was re-expressed closer to the surface: some start expression of `c` lies
further out than every end expression of `c` (for finite states: the outermost departure fell). -/
def Inward (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ∃ e ∈ S₀, P.expresses e = c ∧
    ∀ e' ∈ S₁, P.expresses e' = c → (P.place e').departure < (P.place e).departure

/-- **What an erased trace is made of.** Under a dominance-respecting rule, a start place that the
end state space does not cover belongs to a content that ceased, or to a persisting content whose
end expressions all lie strictly nearer the surface than it. -/
theorem erased_place_route (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) (S₀ S₁ : Set Ex) {e : Ex} (he : e ∈ S₀)
    (hun : pt P e ∉ drawn Dr (placesOf P S₁)) :
    Ceased P S₀ S₁ (P.expresses e) ∨
      (Persists P S₀ S₁ (P.expresses e) ∧ ∀ e' ∈ S₁, P.expresses e' = P.expresses e →
        (P.place e').departure < (P.place e).departure) := by
  by_cases h1 : ExpressedIn P S₁ (P.expresses e)
  · right
    refine ⟨⟨⟨e, he, rfl⟩, h1⟩, ?_⟩
    intro e' he' hce'
    by_contra hle
    push_neg at hle
    apply hun
    obtain ⟨hh, hd⟩ := no_migration P hce'.symm
    have hdist : (P.place e).axisDist ≤ (P.place e').axisDist := by
      unfold Place.departure at hle; rw [hh] at hle; linarith
    have hray : RayDom (pt P e) (pt P e') :=
      rayDom_toPoint hh hd (axisDist_pos_of_outside _ (P.outside e)) hdist
    have hin := hD (pt P e) (pt P e') (P.place e).height_mem.1 (P.place e).height_mem.2 hray
    have hmem : pt P e' ∈ placesOf P S₁ := ⟨e', he', rfl⟩
    exact drawn_mono Dr (Set.singleton_subset_iff.2 hmem) hin
  · left; exact ⟨⟨e, he, rfl⟩, h1⟩

/-- **Two routes.** Under a dominance-respecting rule, a shrink of the gap needs a content that
ceased to be expressed, or a persisting content re-expressed closer to the surface; and the
erased place itself belongs to it. -/
theorem two_routes (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr) (P : Placement Ct Ex)
    (S₀ S₁ : Set Ex) (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤)
    (hshrink : gapOf Dr (placesOf P S₁) < gapOf Dr (placesOf P S₀)) :
    (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c) := by
  obtain ⟨_, ⟨e, he, rfl⟩, hun⟩ := shrink_needs_erasure Dr hfin hshrink
  rcases erased_place_route Dr hD P S₀ S₁ he hun with h | ⟨hp, hall⟩
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr ⟨_, hp, e, he, rfl, hall⟩

/-- Contrapositive: with no cessation and no inward move (only appearances, outward moves and
unchanged expressions), the gap does not shrink. -/
theorem gap_le_of_no_routes (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤)
    (hc : ∀ c, ¬ Ceased P S₀ S₁ c) (hi : ∀ c, ¬ Inward P S₀ S₁ c) :
    gapOf Dr (placesOf P S₀) ≤ gapOf Dr (placesOf P S₁) := by
  by_contra h
  rcases two_routes Dr hD P S₀ S₁ hfin (not_le.mp h) with ⟨c, hc'⟩ | ⟨c, -, hi'⟩
  · exact hc c hc'
  · exact hi c hi'

/-- **Two routes, on the State Law's window data, for every admissible normalization.** -/
theorem two_routes_window {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (hD : DomResp Dr) (P : Placement Ct Ex) (S₀ S₁ : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤) (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr (placesOf P S₀)))
    (h1 : W.gapStop = some (gapOf Dr (placesOf P S₁)))
    {y : ℝ} (hy : W.L3 n = some y) (hpos : 0 < y) :
    (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c) := by
  apply two_routes Dr hD P S₀ S₁ hfin
  rw [L3_of_gaps W n h0 h1 hy] at hpos
  have := (n.pos_iff _).1 hpos
  linarith

/-- ADDED: content `c` was re-expressed further from the surface: some end expression of `c` lies
further out than every start expression of `c` (the mirror of `Inward`). -/
def Outward (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop := Inward P S₁ S₀ c

/-- **The mirror law.** Under a dominance-respecting rule, growth of the gap needs a content that
appeared, or a persisting content re-expressed further out. With `two_routes`: L3 > 0 needs
cessation or inward re-expression; L3 < 0 needs appearance or outward re-expression. -/
theorem growth_routes (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr) (P : Placement Ct Ex)
    (S₀ S₁ : Set Ex) (hfin : volume (drawn Dr (placesOf P S₀)) ≠ ⊤)
    (hgrow : gapOf Dr (placesOf P S₀) < gapOf Dr (placesOf P S₁)) :
    (∃ c, Appeared P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Outward P S₀ S₁ c) := by
  rcases two_routes Dr hD P S₁ S₀ hfin hgrow with ⟨c, h1, h2⟩ | ⟨c, ⟨h1, h2⟩, hi⟩
  · exact Or.inl ⟨c, h2, h1⟩
  · exact Or.inr ⟨c, ⟨h2, h1⟩, hi⟩

/-- On window data: under a dominance-respecting rule, a window whose only changes are cessations
and inward re-expressions (no appearance, no outward move) reads L3 ≥ 0, for every normalization. -/
theorem no_growth_routes_window {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (hD : DomResp Dr) (P : Placement Ct Ex) (S₀ S₁ : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S₀)) ≠ ⊤) (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr (placesOf P S₀)))
    (h1 : W.gapStop = some (gapOf Dr (placesOf P S₁)))
    (ha : ∀ c, ¬ Appeared P S₀ S₁ c) (ho : ∀ c, ¬ Outward P S₀ S₁ c)
    {y : ℝ} (hy : W.L3 n = some y) : 0 ≤ y := by
  rw [L3_of_gaps W n h0 h1 hy]
  apply n_nonneg n
  by_contra hneg
  rcases growth_routes Dr hD P S₀ S₁ hfin (by linarith) with ⟨c, hc⟩ | ⟨c, -, hc⟩
  · exact ha c hc
  · exact ho c hc

/-- The reach rule is closure-type but not dominance-respecting. -/
theorem reach_not_domResp : ¬ DomResp reachCl := by
  intro hD
  have hu : ‖dirVec 0‖ = 1 := norm_dirVec 0
  have hray : RayDom (dirVec 0, (1 / 2 : ℝ)) ((2 : ℝ) • dirVec 0, 1 / 2) :=
    ⟨rfl, 2, by norm_num, rfl⟩
  have hmem := hD (dirVec 0, 1 / 2) ((2 : ℝ) • dirVec 0, 1 / 2) (by norm_num) (by norm_num) hray
  refine reach_uncovers (p := (dirVec 0, 1 / 2)) (q := ((2 : ℝ) • dirVec 0, 1 / 2)) rfl ?_ ?_ hmem
  · intro h
    have h1 := congrArg (fun x : Point => ‖x.1‖) h
    simp only [norm_smul, hu, Real.norm_eq_abs] at h1
    norm_num at h1
  · show 1 - 1 / 2 < ‖dirVec 0‖
    rw [hu]; norm_num

/-! ## Part E. A concrete model and the fork (non-vacuity) -/

namespace Model

inductive MEx | e1 | e1' | e2
inductive MCt | c1 | c2

/-- `e1`, `e1'`: content `c1` at height 2/5, direction 0, at distance 4/5 (record t′) and 1
(record t): an outward move. `e2`: content `c2` at height 1/2, distance 1, at both records. -/
def placeF : MEx → Place
  | .e1 => ⟨2 / 5, 0, 4 / 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  | .e1' => ⟨2 / 5, 0, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  | .e2 => ⟨1 / 2, 0, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

def expr : MEx → MCt
  | .e1 => .c1
  | .e1' => .c1
  | .e2 => .c2

def rayF : MCt → ℝ × Real.Angle
  | .c1 => (2 / 5, 0)
  | .c2 => (1 / 2, 0)

/-- A placement satisfying A10 and A13 (outside the cone, not at the apex). -/
def Pm : Placement MCt MEx where
  expresses := expr
  place := placeF
  ray := rayF
  outside := by
    intro e
    cases e <;> (unfold Place.Outside coneRadius; simp only [placeF]; norm_num)
  on_ray := by intro e; cases e <;> exact ⟨rfl, rfl⟩

def S₀ : Set MEx := {.e1, .e2}
def S₁ : Set MEx := {.e1', .e2}

def u0 : EuclideanSpace ℝ (Fin 2) := dirVec 0

def X₀ : Set Point := {((4 / 5 : ℝ) • u0, 2 / 5), ((1 : ℝ) • u0, 1 / 2)}
def X₁ : Set Point := {((1 : ℝ) • u0, 2 / 5), ((1 : ℝ) • u0, 1 / 2)}

theorem places0 : placesOf Pm S₀ = X₀ := by
  simp only [placesOf, S₀, Set.image_insert_eq, Set.image_singleton]; rfl

theorem places1 : placesOf Pm S₁ = X₁ := by
  simp only [placesOf, S₁, Set.image_insert_eq, Set.image_singleton]; rfl

theorem c1_moved_outward : (Pm.place .e1).departure < (Pm.place .e1').departure := by
  show (4 / 5 : ℝ) - (1 - 2 / 5) < 1 - (1 - 2 / 5); norm_num

theorem no_ceased : ∀ c, ¬ Ceased Pm S₀ S₁ c := by
  intro c ⟨_, h⟩
  apply h
  cases c
  · exact ⟨.e1', by simp [S₁], rfl⟩
  · exact ⟨.e2, by simp [S₁], rfl⟩

theorem no_inward : ∀ c, ¬ Inward Pm S₀ S₁ c := by
  rintro c ⟨e, he, hce, hall⟩
  rcases he with rfl | rfl
  · have h := hall .e1' (by simp [S₁]) (by rw [← hce]; rfl)
    have h' : (1 : ℝ) - (1 - 2 / 5) < 4 / 5 - (1 - 2 / 5) := h
    norm_num at h'
  · exact lt_irrefl _ (hall .e2 (by simp [S₁]) hce)

theorem hu0 : ‖u0‖ = 1 := norm_dirVec 0

theorem n45 : ‖(4 / 5 : ℝ) • u0‖ = 4 / 5 := by
  rw [norm_smul, hu0, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num

theorem n1 : ‖(1 : ℝ) • u0‖ = 1 := by rw [one_smul, hu0]

theorem d15 : ‖(4 / 5 : ℝ) • u0 - (1 : ℝ) • u0‖ = 1 / 5 := by
  rw [← sub_smul, norm_smul, hu0, Real.norm_eq_abs, abs_of_neg (by norm_num)]; norm_num

theorem hX₀ : ∀ s ∈ X₀, ‖s.1‖ ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1 := by
  rintro s (rfl | rfl)
  · refine ⟨?_, by norm_num, by norm_num⟩
    show ‖(4 / 5 : ℝ) • u0‖ ≤ 1; rw [n45]; norm_num
  · refine ⟨?_, by norm_num, by norm_num⟩
    show ‖(1 : ℝ) • u0‖ ≤ 1; rw [n1]

theorem X₀_slab : ∀ p ∈ X₀, 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p hp => (hX₀ p hp).2

theorem X₁_cyl : X₁ ⊆ cylinder := by
  rintro s (rfl | rfl)
  · refine ⟨by norm_num, by norm_num, ?_⟩
    show ‖(1 : ℝ) • u0‖ ≤ 1; rw [n1]
  · refine ⟨by norm_num, by norm_num, ?_⟩
    show ‖(1 : ℝ) • u0‖ ≤ 1; rw [n1]

/-- The test region: a small solid just below `c1`'s start place. -/
def Box : Set Point := Metric.closedBall ((4 / 5 : ℝ) • u0) (1 / 40) ×ˢ Set.Icc (7 / 20 : ℝ) (3 / 8)

theorem box_meas : MeasurableSet Box := measurableSet_closedBall.prod measurableSet_Icc

theorem box_pos : 0 < volume Box := by
  rw [Box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  apply ENNReal.mul_pos
  · exact (Metric.measure_closedBall_pos volume _ (by norm_num)).ne'
  · exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'

theorem enc10 : Encloses reachCl X₀ X₁ := by
  intro p hp
  change p ∈ reachFun (X₀ ∪ cone)
  rcases hp with rfl | rfl
  · refine Or.inr ⟨by norm_num, ((1 : ℝ) • u0, 1 / 2),
      Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), ?_⟩
    show ‖(1 : ℝ) • u0 - (1 : ℝ) • u0‖ ≤ 1 / 2 - 2 / 5
    rw [sub_self, norm_zero]; norm_num
  · exact Or.inl (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem box_sub : Box ⊆ drawn reachCl X₀ := by
  rintro r ⟨hr1, hr2a, hr2b⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hr1
  change r ∈ reachFun (X₀ ∪ cone)
  refine Or.inr ⟨by linarith, ((4 / 5 : ℝ) • u0, 2 / 5),
    Set.mem_union_left _ (Set.mem_insert _ _), ?_⟩
  show ‖r.1 - (4 / 5 : ℝ) • u0‖ ≤ 2 / 5 - r.2
  linarith

theorem box_disj : Disjoint (drawn reachCl X₁) Box := by
  rw [Set.disjoint_left]
  intro r hr hbox
  obtain ⟨hr1, hr2a, hr2b⟩ := hbox
  rw [Metric.mem_closedBall, dist_eq_norm] at hr1
  have hfar : 4 / 5 - 1 / 40 ≤ ‖r.1‖ := by
    have := norm_sub_norm_le ((4 / 5 : ℝ) • u0) r.1
    rw [norm_sub_rev, n45] at this; linarith
  have hfar' : 1 / 5 - 1 / 40 ≤ ‖r.1 - (1 : ℝ) • u0‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub ((4 / 5 : ℝ) • u0) r.1 ((1 : ℝ) • u0)
    rw [d15, norm_sub_rev ((4 / 5 : ℝ) • u0) r.1] at this; linarith
  change r ∈ reachFun (X₁ ∪ cone) at hr
  rcases hr with (hX | hc) | ⟨_, s, hs, hrs⟩
  · rcases hX with rfl | rfl
    · have : (2 / 5 : ℝ) ≤ 3 / 8 := hr2b
      norm_num at this
    · have : (1 / 2 : ℝ) ≤ 3 / 8 := hr2b
      norm_num at this
  · have := hc.2.2; linarith
  · rcases hs with (rfl | rfl) | hsc
    · have h : ‖r.1 - (1 : ℝ) • u0‖ ≤ 2 / 5 - r.2 := hrs
      linarith
    · have h : ‖r.1 - (1 : ℝ) • u0‖ ≤ 1 / 2 - r.2 := hrs
      linarith
    · obtain ⟨-, -, hsx⟩ := hsc
      unfold Reach at hrs
      have := norm_sub_norm_le r.1 s.1
      linarith

/-- Under the reach rule the gap strictly shrank. -/
theorem reach_strict : gapOf reachCl X₁ < gapOf reachCl X₀ :=
  gap_lt_of_extra reachCl (drawn_subset_of_encloses reachCl enc10) box_sub box_disj box_meas
    box_pos (reach_drawn_finite X₀ hX₀)

/-- The start places are dominated, ray by ray, by the end places. -/
theorem dom01 : Dominated X₀ X₁ := by
  rintro p (rfl | rfl)
  · refine ⟨((1 : ℝ) • u0, 2 / 5), Set.mem_insert _ _, rfl, 5 / 4, by norm_num, ?_⟩
    show (1 : ℝ) • u0 = (5 / 4 : ℝ) • ((4 / 5 : ℝ) • u0)
    rw [smul_smul]; norm_num
  · refine ⟨((1 : ℝ) • u0, 1 / 2), Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl, 1,
      le_rfl, ?_⟩
    show (1 : ℝ) • u0 = (1 : ℝ) • ((1 : ℝ) • u0)
    simp only [one_smul]

theorem hull_le : gapOf (convexHull ℝ) X₀ ≤ gapOf (convexHull ℝ) X₁ :=
  gap_le_of_encloses _ (encloses_of_dominated _ hull_domResp X₀_slab dom01)
    (finite_of_sub_cylinder (hull_sub_cylinder X₁_cyl))

theorem shadow_le : gapOf shadow X₀ ≤ gapOf shadow X₁ :=
  gap_le_of_encloses _ (encloses_of_dominated _ shadow_domResp X₀_slab dom01)
    (finite_of_sub_cylinder (shadow_sub_cylinder X₁_cyl))

/-- **The fork.** One window, the same two records: under the reach rule L3 > 0; under the hull and
shadow rules L3 ≤ 0. This holds for every admissible normalization. -/
theorem fork (n : Normalization) :
    0 < n.toFun (gapOf reachCl X₀ - gapOf reachCl X₁) ∧
    n.toFun (gapOf (convexHull ℝ) X₀ - gapOf (convexHull ℝ) X₁) ≤ 0 ∧
    n.toFun (gapOf shadow X₀ - gapOf shadow X₁) ≤ 0 :=
  ⟨(n.pos_iff _).2 (by linarith [reach_strict]), n_nonpos n (by linarith [hull_le]),
    n_nonpos n (by linarith [shadow_le])⟩

/-- **On the Placement level.** No content ceased and none moved inward (content `c1` moved
outward), yet under the reach rule the gap shrank. So `two_routes` fails for the reach rule: being
closure-type is not enough; dominance-respect is what the two-routes law needs. -/
theorem reach_outward_positive :
    (∀ c, ¬ Ceased Pm S₀ S₁ c) ∧ (∀ c, ¬ Inward Pm S₀ S₁ c) ∧
    (Pm.place .e1).departure < (Pm.place .e1').departure ∧
    gapOf reachCl (placesOf Pm S₁) < gapOf reachCl (placesOf Pm S₀) := by
  refine ⟨no_ceased, no_inward, c1_moved_outward, ?_⟩
  rw [places0, places1]; exact reach_strict

end Model

end

#print axioms shrink_needs_erasure
#print axioms shrink_le_erased
#print axioms certificate_L3_nonneg
#print axioms certificate_L3_nonpos
#print axioms certificate_L3_zero
#print axioms sedimentary_window_L3_nonpos
#print axioms drawn_shadow_eq
#print axioms mem_drawn_reach_iff
#print axioms reach_encloses_of_pairwise
#print axioms hull_domResp
#print axioms shadow_domResp
#print axioms reach_not_domResp
#print axioms toPoint_axisDist
#print axioms erased_place_route
#print axioms two_routes
#print axioms two_routes_window
#print axioms gap_le_of_no_routes
#print axioms growth_routes
#print axioms no_growth_routes_window
#print axioms Model.reach_strict
#print axioms Model.fork
#print axioms Model.reach_outward_positive

end Obelisk.Deep.F2
