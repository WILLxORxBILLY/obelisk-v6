import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 1, lens P02 (the admissible class of governing dynamics).
# PROPOSED research, NOT Obelisk theory.

Candidate P02-dynamics-class-a: **hidden turnover**. Every governing dynamics (S27, unselected)
moves the state through the dominance order; the ruled interior residual `irv` is monotone in that
order (the two-routes law). This file proves that `irv` is moreover a *submodular* function of the
expression places, and from that alone:

* `turnover X Y := 2·irv(X ∪ Y) − irv X − irv Y` is a pseudometric on states (symmetric, zero on
  the diagonal, nonnegative, triangle inequality);
* it bounds the net change: `|irv Y − irv X| ≤ turnover X Y`;
* **every** history between two records made of pure steps (each step is all-outward or
  all-inward in the dominance order: in particular any history of single-content events) has
  interior variation at least `turnover` of its two end records, its total rise at least
  `irv(X₀ ∪ X_k) − irv X₀`, and its total fall at least `irv(X₀ ∪ X_k) − irv X_k`;
* the bound is attained (the "join route": all outward/appearance first, then all
  inward/ceasing), so it is sharp;
* a model: content ceasing at one direction while content appears at the mirror direction (same
  height, same departure) gives zero net interior change but turnover `2·irv > 0`.

ADDED (all, with labels in the dossier P02-dynamics-class.md):
* ADDED name `carved X := cone \ exprInterior X` (the ruled carved region; `irv X` is its volume).
* ADDED name `turnover`; ADDED name `PureStep`; ADDED name `rayDown` (the ray-down-closure).
* ADDED condition on histories: pure steps (`PureStep`, or its dominance form via `OuterLE`).
No driving law, drawing rule, normalization, measurement or work law is selected. Nothing computes
or sets A. `turnover` is never a reading and never enters L3, V or the State Law.
-/

namespace Obelisk.Deep2.P02

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-! ## 1. The carved region and submodularity of the interior residual -/

/-- ADDED name: the part of the cone that some expression place of `X` opposes. -/
def carved (X : Set Point) : Set Point := cone \ exprInterior X

theorem irv_eq_carved (X : Set Point) : irv X = (volume (carved X)).toReal := rfl

lemma carved_ne_top (X : Set Point) : volume (carved X) ≠ ⊤ := carved_finite X

lemma exprInterior_isClosed (X : Set Point) : IsClosed (exprInterior X) := by
  rw [exprInterior_eq_dualIn]; exact dualIn_isClosed _

lemma carved_measurable (X : Set Point) : MeasurableSet (carved X) :=
  cone_isClosed.measurableSet.diff (exprInterior_isClosed X).measurableSet

/-- The interior of a union is the intersection of the interiors. -/
theorem exprInterior_union (X Y : Set Point) :
    exprInterior (X ∪ Y) = exprInterior X ∩ exprInterior Y := by
  ext q
  constructor
  · intro h
    exact ⟨exprInterior_anti Set.subset_union_left h, exprInterior_anti Set.subset_union_right h⟩
  · rintro ⟨⟨hq, hX⟩, ⟨_, hY⟩⟩
    exact ⟨hq, fun p hp => hp.elim (hX p) (hY p)⟩

/-- Carving of a union is the union of carvings (coverage form). -/
theorem carved_union (X Y : Set Point) : carved (X ∪ Y) = carved X ∪ carved Y := by
  unfold carved; rw [exprInterior_union, Set.sdiff_inter]

theorem carved_inter_subset (X Y : Set Point) : carved (X ∩ Y) ⊆ carved X ∩ carved Y :=
  Set.subset_inter (Set.sdiff_subset_sdiff_right (exprInterior_anti Set.inter_subset_left))
    (Set.sdiff_subset_sdiff_right (exprInterior_anti Set.inter_subset_right))

/-- More places, more carving (the two-routes law in set form). -/
theorem irv_mono {X Y : Set Point} (h : X ⊆ Y) : irv X ≤ irv Y :=
  irv_le_of_subset (exprInterior_anti h)

/-- **Submodularity of the interior residual.** -/
theorem irv_submodular (X Y : Set Point) : irv (X ∪ Y) + irv (X ∩ Y) ≤ irv X + irv Y := by
  have key : volume (carved (X ∪ Y)) + volume (carved (X ∩ Y)) ≤
      volume (carved X) + volume (carved Y) := by
    rw [carved_union]
    calc volume (carved X ∪ carved Y) + volume (carved (X ∩ Y))
        ≤ volume (carved X ∪ carved Y) + volume (carved X ∩ carved Y) :=
          add_le_add le_rfl (measure_mono (carved_inter_subset X Y))
      _ = volume (carved X) + volume (carved Y) :=
          measure_union_add_inter (carved X) (carved_measurable Y)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨carved_ne_top X, carved_ne_top Y⟩) key
  rw [ENNReal.toReal_add (carved_ne_top _) (carved_ne_top _),
    ENNReal.toReal_add (carved_ne_top _) (carved_ne_top _)] at h
  simpa only [irv_eq_carved] using h

/-! ## 2. Turnover: a pseudometric on states -/

/-- ADDED name. The turnover between two states' places. -/
def turnover (X Y : Set Point) : ℝ := 2 * irv (X ∪ Y) - irv X - irv Y

theorem turnover_symm (X Y : Set Point) : turnover X Y = turnover Y X := by
  unfold turnover; rw [Set.union_comm]; ring

theorem turnover_self (X : Set Point) : turnover X X = 0 := by
  unfold turnover; rw [Set.union_self]; ring

theorem turnover_nonneg (X Y : Set Point) : 0 ≤ turnover X Y := by
  have h1 := irv_mono (Set.subset_union_left : X ⊆ X ∪ Y)
  have h2 := irv_mono (Set.subset_union_right : Y ⊆ X ∪ Y)
  unfold turnover; linarith

/-- Turnover bounds the net change of the interior residual. -/
theorem abs_sub_le_turnover (X Y : Set Point) : |irv Y - irv X| ≤ turnover X Y := by
  have h1 := irv_mono (Set.subset_union_left : X ⊆ X ∪ Y)
  have h2 := irv_mono (Set.subset_union_right : Y ⊆ X ∪ Y)
  rw [abs_le]; unfold turnover; constructor <;> linarith

theorem turnover_of_subset {X Y : Set Point} (h : X ⊆ Y) : turnover X Y = irv Y - irv X := by
  unfold turnover; rw [Set.union_eq_right.2 h]; ring

/-- **Triangle inequality** (uses submodularity; fails for non-submodular residuals). -/
theorem turnover_triangle (X Y Z : Set Point) :
    turnover X Z ≤ turnover X Y + turnover Y Z := by
  have hsub := irv_submodular (X ∪ Y) (Y ∪ Z)
  have h1 : irv (X ∪ Z) ≤ irv ((X ∪ Y) ∪ (Y ∪ Z)) := by
    apply irv_mono
    rintro p (hp | hp)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  have h2 : irv Y ≤ irv ((X ∪ Y) ∩ (Y ∪ Z)) := irv_mono (fun p hp => ⟨Or.inr hp, Or.inl hp⟩)
  unfold turnover; linarith

/-! ## 3. Every pure-step history pays at least the turnover -/

/-- ADDED name: a pure step (one state's places inside the other's). -/
def PureStep (X Y : Set Point) : Prop := X ⊆ Y ∨ Y ⊆ X

theorem turnover_pure {X Y : Set Point} (h : PureStep X Y) : turnover X Y = |irv Y - irv X| := by
  rcases h with h | h
  · rw [turnover_of_subset h, abs_of_nonneg (by linarith [irv_mono h])]
  · rw [turnover_symm, turnover_of_subset h, abs_sub_comm,
      abs_of_nonneg (by linarith [irv_mono h])]

/-- Refinement: turnover of the end records is at most the sum over consecutive records. -/
theorem turnover_le_chain (X : ℕ → Set Point) (k : ℕ) :
    turnover (X 0) (X k) ≤ ∑ i ∈ Finset.range k, turnover (X i) (X (i + 1)) := by
  induction k with
  | zero => simp [turnover_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [turnover_triangle (X 0) (X k) (X (k + 1))]

/-- **Hidden turnover (set form).** Along any pure-step history, the interior residual's total
variation is at least the turnover of the two end states. -/
theorem variation_ge_turnover (X : ℕ → Set Point) (k : ℕ)
    (hpure : ∀ i < k, PureStep (X i) (X (i + 1))) :
    turnover (X 0) (X k) ≤ ∑ i ∈ Finset.range k, |irv (X (i + 1)) - irv (X i)| :=
  (turnover_le_chain X k).trans (le_of_eq (Finset.sum_congr rfl fun i hi =>
    turnover_pure (hpure i (Finset.mem_range.1 hi))))

lemma p02_max_zero_eq (a : ℝ) : max a 0 = (|a| + a) / 2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

lemma p02_max_neg_zero_eq (a : ℝ) : max (-a) 0 = (|a| - a) / 2 := by
  rw [p02_max_zero_eq, abs_neg]; ring

/-- **Irreducible rise.** Every pure-step history's total rise of the interior residual is at
least `irv(X₀ ∪ X_k) − irv X₀`. -/
theorem rise_ge (X : ℕ → Set Point) (k : ℕ) (hpure : ∀ i < k, PureStep (X i) (X (i + 1))) :
    irv (X 0 ∪ X k) - irv (X 0) ≤
      ∑ i ∈ Finset.range k, max (irv (X (i + 1)) - irv (X i)) 0 := by
  have hv := variation_ge_turnover X k hpure
  have ht : ∑ i ∈ Finset.range k, (irv (X (i + 1)) - irv (X i)) = irv (X k) - irv (X 0) :=
    Finset.sum_range_sub (fun i => irv (X i)) k
  have hpt : ∀ i ∈ Finset.range k, (|irv (X (i + 1)) - irv (X i)| + (irv (X (i + 1)) - irv (X i))) / 2
      ≤ max (irv (X (i + 1)) - irv (X i)) 0 := fun i _ => le_of_eq (p02_max_zero_eq _).symm
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_div, Finset.sum_add_distrib, ht] at hsum
  unfold turnover at hv
  linarith

/-- **Irreducible fall.** Every pure-step history's total fall is at least
`irv(X₀ ∪ X_k) − irv X_k`. -/
theorem fall_ge (X : ℕ → Set Point) (k : ℕ) (hpure : ∀ i < k, PureStep (X i) (X (i + 1))) :
    irv (X 0 ∪ X k) - irv (X k) ≤
      ∑ i ∈ Finset.range k, max (-(irv (X (i + 1)) - irv (X i))) 0 := by
  have hv := variation_ge_turnover X k hpure
  have ht : ∑ i ∈ Finset.range k, (irv (X (i + 1)) - irv (X i)) = irv (X k) - irv (X 0) :=
    Finset.sum_range_sub (fun i => irv (X i)) k
  have hpt : ∀ i ∈ Finset.range k, (|irv (X (i + 1)) - irv (X i)| - (irv (X (i + 1)) - irv (X i))) / 2
      ≤ max (-(irv (X (i + 1)) - irv (X i))) 0 := fun i _ => le_of_eq (p02_max_neg_zero_eq _).symm
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ht] at hsum
  unfold turnover at hv
  linarith

/-- **Sharpness: the join route** `X → X ∪ Y → Y` is a pure-step history whose variation equals
the turnover exactly. -/
theorem join_route_sharp (X Y : Set Point) :
    PureStep X (X ∪ Y) ∧ PureStep (X ∪ Y) Y ∧
      |irv (X ∪ Y) - irv X| + |irv Y - irv (X ∪ Y)| = turnover X Y := by
  have h1 := irv_mono (Set.subset_union_left : X ⊆ X ∪ Y)
  have h2 := irv_mono (Set.subset_union_right : Y ⊆ X ∪ Y)
  refine ⟨Or.inl Set.subset_union_left, Or.inr Set.subset_union_right, ?_⟩
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  unfold turnover; ring

/-! ## 4. The dominance form: steps along rays (A10), on the approved `Placement` -/

/-- ADDED name: the ray-down-closure (every slab place ray-dominated by a place of `X`). -/
def rayDown (X : Set Point) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q ∈ X, RayDom p q}

lemma rayDom_refl (p : Point) : RayDom p p := ⟨rfl, 1, le_rfl, (one_smul ℝ p.1).symm⟩

lemma rayDom_trans {p q r : Point} (h1 : RayDom p q) (h2 : RayDom q r) : RayDom p r := by
  obtain ⟨e1, c1, hc1, hq⟩ := h1
  obtain ⟨e2, c2, hc2, hr⟩ := h2
  refine ⟨e2.trans e1, c2 * c1, by nlinarith, ?_⟩
  rw [hr, hq, smul_smul]

lemma subset_rayDown {X : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) : X ⊆ rayDown X :=
  fun p hp => ⟨(hX p hp).1, (hX p hp).2, p, hp, rayDom_refl p⟩

theorem exprInterior_rayDown {X : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    exprInterior (rayDown X) = exprInterior X :=
  le_antisymm (exprInterior_anti (subset_rayDown hX))
    (exprInterior_dominated (fun _ hp => hp.2.1) (fun _ hp => hp.2.2))

theorem irv_rayDown {X : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    irv (rayDown X) = irv X := by
  unfold irv; rw [exprInterior_rayDown hX]

theorem rayDown_union (X Y : Set Point) : rayDown (X ∪ Y) = rayDown X ∪ rayDown Y := by
  ext p
  constructor
  · rintro ⟨h0, h1, q, hq | hq, hpq⟩
    · exact Or.inl ⟨h0, h1, q, hq, hpq⟩
    · exact Or.inr ⟨h0, h1, q, hq, hpq⟩
  · rintro (⟨h0, h1, q, hq, hpq⟩ | ⟨h0, h1, q, hq, hpq⟩)
    · exact ⟨h0, h1, q, Or.inl hq, hpq⟩
    · exact ⟨h0, h1, q, Or.inr hq, hpq⟩

theorem rayDown_mono_of_dominated {X Y : Set Point} (h : Dominated X Y) :
    rayDown X ⊆ rayDown Y := by
  rintro p ⟨h0, h1, q, hq, hpq⟩
  obtain ⟨r, hr, hqr⟩ := h q hq
  exact ⟨h0, h1, r, hr, rayDom_trans hpq hqr⟩

theorem turnover_rayDown {X Y : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hY : ∀ p ∈ Y, 0 ≤ p.2 ∧ p.2 ≤ 1) : turnover (rayDown X) (rayDown Y) = turnover X Y := by
  have hXY : ∀ p ∈ X ∪ Y, 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p hp => hp.elim (hX p) (hY p)
  unfold turnover
  rw [← rayDown_union, irv_rayDown hXY, irv_rayDown hX, irv_rayDown hY]

variable {Ct Ex : Type*}

/-- ADDED name: a pure step of a history of states, in the dominance order: either every start
expression is matched further out at the end (no shrink event), or the reverse (no growth
event). A single-content event (appear, cease, move out, move in) is such a step. -/
def PureDomStep (P : Placement Ct Ex) (S S' : Set Ex) : Prop := OuterLE P S S' ∨ OuterLE P S' S

/-- **P02-a, hidden turnover (theory form).** For any history of states between two records whose
steps are each pure in the dominance order, under *any* governing dynamics, the interior
residual's total variation is at least the turnover of the two end records. -/
theorem hidden_turnover (P : Placement Ct Ex) (S : ℕ → Set Ex) (k : ℕ)
    (hpure : ∀ i < k, PureDomStep P (S i) (S (i + 1))) :
    turnover (placesOf P (S 0)) (placesOf P (S k)) ≤
      ∑ i ∈ Finset.range k, |irv (placesOf P (S (i + 1))) - irv (placesOf P (S i))| := by
  let Y : ℕ → Set Point := fun i => rayDown (placesOf P (S i))
  have hslab : ∀ i, ∀ p ∈ placesOf P (S i), 0 ≤ p.2 ∧ p.2 ≤ 1 := fun i => slab_placesOf P (S i)
  have hY : ∀ i < k, PureStep (Y i) (Y (i + 1)) := by
    intro i hi
    rcases hpure i hi with h | h
    · exact Or.inl (rayDown_mono_of_dominated (dominated_of_outerLE P h))
    · exact Or.inr (rayDown_mono_of_dominated (dominated_of_outerLE P h))
  have hv := variation_ge_turnover Y k hY
  simp only [Y, irv_rayDown (hslab _)] at hv
  rwa [turnover_rayDown (hslab 0) (hslab k)] at hv

/-! ## 5. A model: zero net interior change with positive turnover (mirror relocation) -/

lemma carved_mirror (p : Point) : carved {mirror p} = mirror ⁻¹' carved {p} := by
  ext q
  unfold carved
  rw [Set.mem_preimage, mem_carved_single, mem_carved_single]
  have hc : mirror q ∈ cone ↔ q ∈ cone := by
    constructor
    · rintro ⟨a, b, c⟩
      change ‖-q.1‖ ≤ 1 - q.2 at c
      rw [norm_neg] at c
      exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩
      refine ⟨a, b, ?_⟩
      change ‖-q.1‖ ≤ 1 - q.2
      rw [norm_neg]; exact c
  have hp : pair (fromA q) (fromA (mirror p)) = pair (fromA (mirror q)) (fromA p) := by
    change inner ℝ q.1 (-p.1) + (1 - q.2) * (1 - p.2) = inner ℝ (-q.1) p.1 + (1 - q.2) * (1 - p.2)
    rw [inner_neg_right, inner_neg_left]
  rw [hp, hc]

theorem irv_mirror (p : Point) : irv {mirror p} = irv {p} := by
  rw [irv_eq_carved, irv_eq_carved, carved_mirror,
    mirror_measurePreserving.measure_preimage (carved_measurable {p}).nullMeasurableSet]

theorem carved_disjoint_mirror (p : Point) (hp : p ∈ slab) :
    Disjoint (carved {p}) (carved {mirror p}) := by
  rw [Set.disjoint_left]
  intro q h1 h2
  unfold carved at h1 h2
  rw [mem_carved_single] at h1 h2
  have a := h1.2
  have b := h2.2
  change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) < 0 at a
  change inner ℝ q.1 (-p.1) + (1 - q.2) * (1 - p.2) < 0 at b
  rw [inner_neg_right] at b
  have : 0 ≤ (1 - q.2) * (1 - p.2) := mul_nonneg (by linarith [h1.1.2.1]) (by linarith [hp.2])
  linarith

/-- **Model.** Content ceasing at place `p` while content appears at the mirror place (same height,
same departure, opposite direction): the interior residual is unchanged, yet the turnover is
twice the carving of `p`, which is positive whenever `p` is strictly beyond the surface. -/
theorem mirror_relocation (p : Point) (hp : p ∈ slab) (hout : p ∉ cone) :
    irv {mirror p} = irv {p} ∧ turnover {p} {mirror p} = 2 * irv {p} ∧ 0 < irv {p} := by
  have hm := irv_mirror p
  have hu : irv ({p} ∪ {mirror p}) = 2 * irv {p} := by
    rw [irv_eq_carved, carved_union, measure_union (carved_disjoint_mirror p hp)
      (carved_measurable _), ENNReal.toReal_add (carved_ne_top _) (carved_ne_top _),
      ← irv_eq_carved, ← irv_eq_carved, hm]
    ring
  have hpos : 0 < irv {p} := by
    have hslab : ∀ x ∈ ({p} : Set Point), 0 ≤ x.2 ∧ x.2 ≤ 1 := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hp
    have hne : volume (cone \ exprInterior {p}) ≠ 0 := by
      intro h0
      exact hout ((irvVol_zero_iff {p} hslab).1 h0 (Set.mem_singleton p))
    exact ENNReal.toReal_pos hne (carved_finite _)
  refine ⟨hm, ?_, hpos⟩
  unfold turnover
  rw [hu, hm]; ring

#print axioms irv_submodular
#print axioms turnover_triangle
#print axioms variation_ge_turnover
#print axioms rise_ge
#print axioms fall_ge
#print axioms join_route_sharp
#print axioms hidden_turnover
#print axioms mirror_relocation

/-! ## 6. P02-c: the protected wedge, the protected core, and the never-full theorem -/

/-- **P02-c, protected wedge (set form).** A place of the cone whose horizontal part makes at most
a right angle with the horizontal part of every expression place is never carved, whatever the
heights and departures. (With all content directions inside an arc of length Θ ≤ π, these are
the places whose direction lies in the arc of length π − Θ around the arc's middle.) -/
theorem wedge_subset_interior (X : Set Point) (hX : ∀ p ∈ X, p.2 ≤ 1) {q : Point}
    (hq : q ∈ cone) (hall : ∀ p ∈ X, 0 ≤ inner ℝ q.1 p.1) : q ∈ exprInterior X := by
  refine ⟨hq, fun p hp => ?_⟩
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have := mul_nonneg (sub_nonneg.2 hq.2.1) (sub_nonneg.2 (hX p hp))
  linarith [hall p hp]

/-- ADDED name: the inner cone of slope `ρ` about the axis, apex at A. -/
def innerCone (ρ : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ ρ * (1 - p.2)}

lemma innerCone_isClosed (ρ : ℝ) : IsClosed (innerCone ρ) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_const.sub continuous_snd))))

lemma innerCone_subset_cone {ρ : ℝ} (hρ1 : ρ ≤ 1) : innerCone ρ ⊆ cone := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨h0, h1, ?_⟩
  have : ρ * (1 - q.2) ≤ 1 * (1 - q.2) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
  show ‖q.1‖ ≤ 1 - q.2
  linarith

/-- **P02-c, protected core.** If every expression place satisfies `ρ · axisDist ≤ 1 − h` (its
ray from A is at least as steep as slope `ρ`), the inner cone of slope `ρ` is never carved. -/
theorem innerCone_subset_interior {ρ : ℝ} (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : innerCone ρ ⊆ exprInterior X := by
  intro q hqI
  have hq := innerCone_subset_cone hρ1 hqI
  obtain ⟨_, _, hqr⟩ := hqI
  refine ⟨hq, fun p hp => ?_⟩
  obtain ⟨_, hpr⟩ := hX p hp
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have hcs := abs_real_inner_le_norm q.1 p.1
  have hn := neg_abs_le (inner ℝ q.1 p.1)
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hkey : ‖q.1‖ * ‖p.1‖ ≤ (1 - q.2) * (1 - p.2) :=
    calc ‖q.1‖ * ‖p.1‖ ≤ ρ * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hqr (norm_nonneg _)
      _ = (1 - q.2) * (ρ * ‖p.1‖) := by ring
      _ ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hpr hq1
  linarith

theorem volume_innerCone {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    volume (innerCone ρ) = ENNReal.ofReal (ρ ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => ρ * (1 - z)) (continuous_const.mul (continuous_const.sub
    continuous_id)) (fun z hz => mul_nonneg hρ0 (by linarith [hz.2]))
  rw [show innerCone ρ = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => ρ * (1 - z)) p.2}
    from rfl, this]
  congr 1
  have hI : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  have hf : (fun z : ℝ => (ρ * (1 - z)) ^ 2 * π) = fun z => ρ ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [hf, intervalIntegral.integral_const_mul, hI]

/-- **P02-c, never full.** If every expression place's ray from A is at least as steep as slope
`ρ ∈ [0,1]`, the interior residual is at most `(1 − ρ²) · π/3`: the share `ι ≤ 1 − ρ²`. Below
A's own level with bounded reach, `ρ > 0`, so the interior is never fully carved. -/
theorem irv_le_never_full {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : irv X ≤ (1 - ρ ^ 2) * (π / 3) := by
  have hsub := innerCone_subset_cone hρ1
  have hmeas := (innerCone_isClosed ρ).measurableSet
  have hsplit : volume (cone \ innerCone ρ) + volume (innerCone ρ) = volume cone := by
    rw [← measure_union Set.disjoint_sdiff_left hmeas, Set.diff_union_of_subset hsub]
  have hfin1 : volume (cone \ innerCone ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.diff_subset)
  have hfin2 : volume (innerCone ρ) ≠ ⊤ := by rw [volume_innerCone hρ0]; exact ENNReal.ofReal_ne_top
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hfin1 hfin2, volume_innerCone hρ0, volume_cone,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  have hle : irv X ≤ (volume (cone \ innerCone ρ)).toReal :=
    ENNReal.toReal_mono hfin1 (measure_mono (Set.diff_subset_diff_right
      (innerCone_subset_interior hρ1 X hX)))
  nlinarith

#print axioms wedge_subset_interior
#print axioms irv_le_never_full

end

end Obelisk.Deep2.P02
