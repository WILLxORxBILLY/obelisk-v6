import Obelisk.Research

/-!
# Deep pass, wave 3, finalist C01 (F1): PROPOSED, not Obelisk theory

The interior fixed from A by the self-dual pairing: dual interior, exclusion, and opposition
coordinates. Every definition and theorem here is a research candidate
(deep-pass/W3/C01.md). None is Obelisk's theory and nothing here is a ruling. Every added object is
labelled ADDED in the dossier. The approved modules are imported unchanged.

Sections 0-2 restate, under one name space, the wave-1 objects (L01-duality-a/c, L06-interior-c)
so that this file stands alone. Sections 3-9 are new in wave 3:

* the expressions-only interior `exprInterior P`, equal to the dual of `cone ∪ P` (no drawing rule);
* the hull and shadow rules give exactly that interior (`dualIn_hullRule`, `dualIn_shadowRule`);
  every drawing rule gives at most it (`dualIn_le_exprInterior`);
* the carved region is a cone through A (`exprInterior_towardA_iff`) and depends on each expression
  only through its direction from A (`exprInterior_ray`);
* the interior residual has POSITIVE volume as soon as one expression sits strictly beyond the
  surface (`carved_pos`), under every drawing rule; it is zero exactly at rest
  (`irv_zero_iff`, `irvExpr_zero_iff`, `interior_residual_zero_iff`);
* total gap = exterior residual + interior residual, as volumes (`totalGap_eq`);
* the opposition point's horizontal part is minus half the departure-weighted sum of directions
  (`oppositionPoint_fst`), on the surface when all directions agree, on the axis iff they balance;
* interior coordinates: every off-axis interior place balances two opposite surface lines
  (`balance`, `balance_unique`);
* a model: one expression of departure 1, drawn so that the gap is 0, while the interior residual is
  positive (`S0_gap_zero`, `S0_irv_pos`, `model_interior_residual_pos`).
-/

namespace Obelisk.Deep.F1

open MeasureTheory Real Obelisk Obelisk.Research

noncomputable section

/-! ## 0. Shared facts -/

/-- A unit vector in the horizontal plane (the global pole's direction, as a label only). -/
def e0 : Plane := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

lemma nonneg_of_mem_roundCone {k : ℝ} (hk : 0 < k) {q : Plane × ℝ} (hq : q ∈ roundCone k) :
    0 ≤ q.2 := by
  change ‖q.1‖ ≤ k * q.2 at hq
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hk hneg
  linarith [norm_nonneg q.1]

lemma dual_anti {K L : Set (Plane × ℝ)} (h : K ⊆ L) : dual L ⊆ dual K :=
  fun _ hy q hq => hy q (h hq)

lemma pair_smul_right (y q : Plane × ℝ) (c : ℝ) : pair y (c • q) = c * pair y q := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring

lemma pair_smul_left (y q : Plane × ℝ) (c : ℝ) : pair (c • y) q = c * pair y q := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring

theorem pair_comm (y q : Plane × ℝ) : pair y q = pair q y := by
  unfold pair; rw [real_inner_comm]; ring

/-! ## 1. The pairing at A, opposition, and the two rest-point facts -/

/-- ADDED. A place read from A: horizontal position, and depth `1 − h` below A. -/
def fromA (p : Point) : Plane × ℝ := (p.1, 1 - p.2)

/-- ADDED (word choice). `p` and `q` oppose: seen from A, their directions are more than a right
angle apart. -/
def Opp (p q : Point) : Prop := pair (fromA q) (fromA p) < 0

theorem opp_symm (p q : Point) : Opp p q ↔ Opp q p := by
  unfold Opp; rw [pair_comm]

/-- The slab `0 ≤ h ≤ 1` (A7). -/
def slab : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- The cone cut off at the base, read downward from A (slope `k`; `k = 1` is Obelisk's). -/
def trunc (k : ℝ) : Set (Plane × ℝ) := {q | q ∈ roundCone k ∧ q.2 ≤ 1}

/-- Cutting the cone off at the base does not change its dual. -/
theorem dual_trunc (k : ℝ) (hk : 0 < k) : dual (trunc k) = roundCone (1 / k) := by
  apply le_antisymm
  · intro y hy
    rw [← dual_roundCone k hk]
    intro q hq
    have hq2 := nonneg_of_mem_roundCone hk hq
    have hcpos : 0 < 1 / (1 + q.2) := by positivity
    have hmem : (1 / (1 + q.2)) • q ∈ trunc k := by
      refine ⟨?_, ?_⟩
      · change ‖((1 / (1 + q.2)) • q).1‖ ≤ k * ((1 / (1 + q.2)) • q).2
        change ‖q.1‖ ≤ k * q.2 at hq
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
          abs_of_pos hcpos, smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left hq hcpos.le]
      · change ((1 / (1 + q.2)) • q).2 ≤ 1
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
    have h := hy _ hmem
    rw [pair_smul_right] at h
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hcpos hneg]
  · intro y hy
    rw [← dual_roundCone k hk] at hy
    exact dual_anti (fun q hq => hq.1) hy

/-- **Rest-point form 1.** At rest (the state space is the slope-`k` cone itself), the places of
A's slab that no point of the reference opposes are exactly the reference iff `k = 1` (45°). -/
theorem restingInterior_iff (k : ℝ) (hk : 0 < k) :
    {q | q ∈ dual (trunc k) ∧ q.2 ≤ 1} = trunc k ↔ k = 1 := by
  rw [dual_trunc k hk]
  constructor
  · intro h
    have m1 : (k • e0, (1 : ℝ)) ∈ trunc k :=
      ⟨by simp [roundCone, norm_smul, norm_e0, abs_of_pos hk], le_refl _⟩
    have m2 : ((1 / k) • e0, (1 : ℝ)) ∈ {q | q ∈ roundCone (1 / k) ∧ q.2 ≤ 1} :=
      ⟨by simp [roundCone, norm_smul, norm_e0, abs_of_pos hk], le_refl _⟩
    have m1' : (k • e0, (1 : ℝ)) ∈ {q | q ∈ roundCone (1 / k) ∧ q.2 ≤ 1} := by
      rw [h]; exact m1
    rw [h] at m2
    have a1 := m1'.1
    have a2 := m2.1
    change ‖k • e0‖ ≤ 1 / k * 1 at a1
    change ‖(1 / k) • e0‖ ≤ k * 1 at a2
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos hk, mul_one, mul_one] at a1
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hk), mul_one,
      mul_one] at a2
    have b1 : k * k ≤ 1 := (le_div_iff₀ hk).mp a1
    have b2 : 1 ≤ k * k := (div_le_iff₀ hk).mp a2
    have c1 : k ≤ 1 := by nlinarith
    have c2 : 1 ≤ k := by nlinarith
    linarith
  · rintro rfl
    rw [div_one]; rfl

/-- `p` opposes some point of `K`. -/
def Excludes (K : Set (Plane × ℝ)) (p : Plane × ℝ) : Prop := ∃ y ∈ K, pair y p < 0

theorem excludes_iff_not_mem_dual (K : Set (Plane × ℝ)) (p : Plane × ℝ) :
    Excludes K p ↔ p ∉ dual K := by
  unfold Excludes dual
  simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩

/-- **Rest-point form 2 (mirror).** "A place opposes some point of the reference exactly when it
lies off the reference" holds for every place iff the sides are at 45°. -/
theorem mirror_iff (k : ℝ) (hk : 0 < k) :
    (∀ p, p ∉ roundCone k ↔ Excludes (roundCone k) p) ↔ k = 1 := by
  rw [← selfDual_iff k hk]
  constructor
  · intro H; ext p
    have := H p
    rw [excludes_iff_not_mem_dual] at this
    exact (not_iff_not.mp this).symm
  · intro H p; rw [excludes_iff_not_mem_dual, H]

/-! ## 2. The dual interior of a region (wave-1 object, restated) -/

/-- ADDED. The dual interior of a region `C`: the places of the slab that no point of `C` opposes. -/
def dualIn (C : Set Point) : Set Point :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ∀ p ∈ C, 0 ≤ pair (fromA q) (fromA p)}

/-- If the region contains the cone (A5), its dual interior lies inside the cone. -/
theorem dualIn_subset_cone (C : Set Point) (h : cone ⊆ C) : dualIn C ⊆ cone := by
  intro q hq
  obtain ⟨hq0, hq1, hall⟩ := hq
  have hd : fromA q ∈ dual (trunc 1) := by
    intro t ht
    have hp : ((t.1, 1 - t.2) : Point) ∈ cone := by
      have t2 := nonneg_of_mem_roundCone one_pos ht.1
      rw [mem_cone_iff_roundCone]
      refine ⟨?_, by linarith [ht.2], by linarith⟩
      have : (1 : ℝ) - (1 - t.2) = t.2 := by ring
      simp only [this]; exact ht.1
    have := hall _ (h hp)
    have e : fromA ((t.1, 1 - t.2) : Point) = t := by
      simp only [fromA]; ext <;> simp
    rwa [e] at this
  rw [dual_trunc 1 one_pos, div_one] at hd
  rw [mem_cone_iff_roundCone]
  exact ⟨hd, hq0, hq1⟩

/-- The resting state is its own dual interior. -/
theorem dualIn_cone : dualIn cone = cone := by
  apply le_antisymm (dualIn_subset_cone cone le_rfl)
  intro q hq
  have hq' := (mem_cone_iff_roundCone q).mp hq
  refine ⟨hq'.2.1, hq'.2.2, ?_⟩
  intro p hp
  have hp' := (mem_cone_iff_roundCone p).mp hp
  have : (fromA q) ∈ dual (roundCone 1) := by rw [dual_roundCone_one]; exact hq'.1
  exact this _ hp'.1

/-- A larger region has a smaller dual interior. -/
theorem dualIn_anti {C C' : Set Point} (h : C ⊆ C') : dualIn C' ⊆ dualIn C :=
  fun _ hq => ⟨hq.1, hq.2.1, fun p hp => hq.2.2 p (h hp)⟩

/-- A region containing the cone equals its own dual interior iff it is the cone. -/
theorem dualIn_eq_self_iff (C : Set Point) (h : cone ⊆ C) : dualIn C = C ↔ C = cone := by
  constructor
  · intro he
    exact le_antisymm (he ▸ dualIn_subset_cone C h) h
  · rintro rfl; exact dualIn_cone

/-- Total gap region: the symmetric difference of the state space and its dual interior is the
exterior residual together with the interior residual. -/
theorem symmDiff_dualIn (C : Set Point) (h : cone ⊆ C) :
    symmDiff C (dualIn C) = (C \ cone) ∪ (cone \ dualIn C) := by
  ext x
  have h1 := dualIn_subset_cone C h
  simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_diff]
  constructor
  · rintro (⟨hC, hD⟩ | ⟨hD, hC⟩)
    · by_cases hc : x ∈ cone
      · exact Or.inr ⟨hc, hD⟩
      · exact Or.inl ⟨hC, hc⟩
    · exact absurd (h (h1 hD)) hC
  · rintro (⟨hC, hc⟩ | ⟨hc, hD⟩)
    · exact Or.inl ⟨hC, fun hD => hc (h1 hD)⟩
    · exact Or.inl ⟨h hc, hD⟩

/-! ## 3. The expressions-only interior: no drawing rule -/

/-- ADDED. The interior fixed by the expression places `P` alone: the places of the cone that no
expression opposes. -/
def exprInterior (P : Set Point) : Set Point :=
  {q | q ∈ cone ∧ ∀ p ∈ P, 0 ≤ pair (fromA q) (fromA p)}

/-- By self-duality, the expressions-only interior is the dual of the cone plus the expressions. -/
theorem exprInterior_eq_dualIn (P : Set Point) : exprInterior P = dualIn (cone ∪ P) := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    have hq' : q ∈ dualIn cone := by rw [dualIn_cone]; exact hq
    refine ⟨hq'.1, hq'.2.1, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact hq'.2.2 p hp
    · exact hall p hp
  · intro hq
    have hq' : q ∈ dualIn cone := dualIn_anti Set.subset_union_left hq
    rw [dualIn_cone] at hq'
    exact ⟨hq', fun p hp => hq.2.2 p (Or.inr hp)⟩

/-- More expressions, smaller interior. -/
theorem exprInterior_anti {P₁ P₂ : Set Point} (h : P₁ ⊆ P₂) :
    exprInterior P₂ ⊆ exprInterior P₁ :=
  fun _ hq => ⟨hq.1, fun p hp => hq.2 p (h hp)⟩

/-- The pairing with a fixed place is affine along segments. -/
lemma pair_fromA_comb (q x y : Point) (a b : ℝ) (hab : a + b = 1) :
    pair (fromA q) (fromA (a • x + b • y)) =
      a * pair (fromA q) (fromA x) + b * pair (fromA q) (fromA y) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [pair, fromA, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_right, real_inner_smul_right]
  ring

/-- The places not opposed by a fixed place form a convex set. -/
lemma halfspace_convex (q : Point) : Convex ℝ {p : Point | 0 ≤ pair (fromA q) (fromA p)} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ pair (fromA q) (fromA x) at hx
  change 0 ≤ pair (fromA q) (fromA y) at hy
  change 0 ≤ pair (fromA q) (fromA (a • x + b • y))
  rw [pair_fromA_comb q x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- A dual interior ignores convex hulls. -/
theorem dualIn_convexHull (X : Set Point) : dualIn (convexHull ℝ X) = dualIn X := by
  apply le_antisymm (dualIn_anti (subset_convexHull ℝ _))
  intro q hq
  refine ⟨hq.1, hq.2.1, fun p hp => ?_⟩
  have hsub : convexHull ℝ X ⊆ {p : Point | 0 ≤ pair (fromA q) (fromA p)} :=
    convexHull_min (fun p hp => hq.2.2 p hp) (halfspace_convex q)
  exact hsub hp

/-- **No drawing rule needed.** Every state space drawn between `cone ∪ P` and the hull of
`cone ∪ P` has the same dual interior: the expressions-only interior. -/
theorem dualIn_of_between (P S : Set Point) (h1 : cone ∪ P ⊆ S)
    (h2 : S ⊆ convexHull ℝ (cone ∪ P)) : dualIn S = exprInterior P := by
  apply le_antisymm
  · rw [exprInterior_eq_dualIn]; exact dualIn_anti h1
  · rw [exprInterior_eq_dualIn, ← dualIn_convexHull (cone ∪ P)]; exact dualIn_anti h2

/-- Under any drawing rule (any state space containing the cone and the expressions) the dual
interior is at most the expressions-only interior. -/
theorem dualIn_le_exprInterior (P S : Set Point) (h1 : cone ∪ P ⊆ S) :
    dualIn S ⊆ exprInterior P := by
  rw [exprInterior_eq_dualIn]; exact dualIn_anti h1

/-- The hull rule (E3, a candidate drawing rule, not theory). -/
def hullRule (P : Set Point) : Set Point := convexHull ℝ (cone ∪ P)

/-- The shadow rule (E3, a candidate drawing rule, not theory). -/
def shadowRule (P : Set Point) : Set Point := cone ∪ ⋃ p ∈ P, convexHull ℝ (cone ∪ {p})

theorem dualIn_hullRule (P : Set Point) : dualIn (hullRule P) = exprInterior P :=
  dualIn_of_between P _ (subset_convexHull ℝ _) le_rfl

theorem dualIn_shadowRule (P : Set Point) : dualIn (shadowRule P) = exprInterior P := by
  apply dualIn_of_between
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Set.mem_biUnion hx (subset_convexHull ℝ _ (Set.mem_union_right _ rfl)))
  · apply Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
    apply Set.iUnion₂_subset
    intro p hp
    exact convexHull_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hp))

/-! ## 4. When the interior is whole; the axis -/

/-- The base point at the opposite direction. -/
def oppBase (p : Point) : Point := ((-(1 / ‖p.1‖)) • p.1, 0)

lemma oppBase_mem (p : Point) (hp : p.1 ≠ 0) : oppBase p ∈ cone := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ 0; exact le_refl _
  · show (0 : ℝ) ≤ 1; exact zero_le_one
  · show ‖(-(1 / ‖p.1‖)) • p.1‖ ≤ 1 - 0
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hn), one_div,
      inv_mul_cancel₀ hn.ne']
    norm_num

lemma pair_oppBase (p : Point) (hp : p.1 ≠ 0) :
    pair (fromA (oppBase p)) (fromA p) = (1 - p.2) - ‖p.1‖ := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  have key : (1 / ‖p.1‖) * ‖p.1‖ ^ 2 = ‖p.1‖ := by
    rw [one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  show inner ℝ ((-(1 / ‖p.1‖)) • p.1) p.1 + (1 - 0) * (1 - p.2) = (1 - p.2) - ‖p.1‖
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, key]
  ring

/-- In the slab, "not in the cone" means "strictly beyond the surface". -/
lemma beyond_iff (p : Point) (hp : p ∈ slab) : p ∉ cone ↔ 1 - p.2 < ‖p.1‖ := by
  constructor
  · intro h
    by_contra h'
    exact h ⟨hp.1, hp.2, not_lt.mp h'⟩
  · intro h hc
    exact absurd hc.2.2 (not_le.mpr h)

/-- **One expression beyond the surface always carves the interior.** The base point opposite it is
in the cone but not in the dual interior. -/
theorem dualIn_detects (C : Set Point) (p : Point) (hpC : p ∈ C)
    (hout : 1 - p.2 < ‖p.1‖) (hp1 : p.2 ≤ 1) :
    oppBase p ∈ cone ∧ oppBase p ∉ dualIn C := by
  have hn : 0 < ‖p.1‖ := by linarith
  have hp : p.1 ≠ 0 := norm_pos_iff.mp hn
  refine ⟨oppBase_mem p hp, fun hq => ?_⟩
  have := hq.2.2 p hpC
  rw [pair_oppBase p hp] at this
  linarith

/-- **The interior is whole exactly when every expression sits on (or inside) the surface.** -/
theorem exprInterior_eq_cone_iff (P : Set Point) (hP : P ⊆ slab) :
    exprInterior P = cone ↔ P ⊆ cone := by
  constructor
  · intro h p hp
    by_contra hpc
    have hs := hP hp
    have hout : 1 - p.2 < ‖p.1‖ := (beyond_iff p hs).mp hpc
    obtain ⟨hm, hn⟩ := dualIn_detects (cone ∪ P) p (Or.inr hp) hout hs.2
    rw [← exprInterior_eq_dualIn, h] at hn
    exact hn hm
  · intro h
    apply le_antisymm (fun q hq => hq.1)
    intro q hq
    have hq' : q ∈ dualIn cone := by rw [dualIn_cone]; exact hq
    exact ⟨hq, fun p hp => hq'.2.2 p (h hp)⟩

/-- **The central axis is never carved.** -/
theorem axis_mem (P : Set Point) (hP : P ⊆ slab) (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    ((0 : Plane), h) ∈ exprInterior P := by
  refine ⟨⟨hh.1, hh.2, ?_⟩, fun p hp => ?_⟩
  · show ‖(0 : Plane)‖ ≤ 1 - h
    rw [norm_zero]; linarith [hh.2]
  · have hs := hP hp
    show 0 ≤ inner ℝ (0 : Plane) p.1 + (1 - h) * (1 - p.2)
    rw [inner_zero_left, zero_add]
    exact mul_nonneg (by linarith [hh.2]) (by linarith [hs.2])

/-! ## 5. Shape of the carved region -/

/-- Move a place toward A by the factor `t` (A fixed). -/
def towardA (t : ℝ) (q : Point) : Point := (t • q.1, 1 - t * (1 - q.2))

lemma fromA_towardA (t : ℝ) (q : Point) : fromA (towardA t q) = t • fromA q := by
  refine Prod.ext rfl ?_
  show 1 - (1 - t * (1 - q.2)) = t * (1 - q.2)
  ring

lemma towardA_mem_cone {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : Point} (hq : q ∈ cone) :
    towardA t q ∈ cone := by
  obtain ⟨h0, h1, hx⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ 1 - t * (1 - q.2)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1)]
  · show 1 - t * (1 - q.2) ≤ 1
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h1)]
  · show ‖t • q.1‖ ≤ 1 - (1 - t * (1 - q.2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hx ht.1]

/-- **The carved region is a cone with tip A.** For a place of the cone and any factor in `(0,1]`,
moving it toward A neither carves nor uncarves it. Hence the carved share of each horizontal slice
is the same at every height. -/
theorem exprInterior_towardA_iff (P : Set Point) {q : Point} (hq : q ∈ cone) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    towardA t q ∈ exprInterior P ↔ q ∈ exprInterior P := by
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨hq, fun p hp => ?_⟩
    have := hall p hp
    rw [fromA_towardA, pair_smul_left] at this
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ht.1 hneg
    linarith
  · rintro ⟨_, hall⟩
    refine ⟨towardA_mem_cone ⟨ht.1.le, ht.2⟩ hq, fun p hp => ?_⟩
    rw [fromA_towardA, pair_smul_left]
    exact mul_nonneg ht.1.le (hall p hp)

/-- **The carving depends on an expression only through its direction from A.** Two places on the
same ray from A carve the same region. So the carved share depends on the direction angle and on
the relative departure `(1 − h)/r`, not on the departure itself. -/
theorem exprInterior_ray (p p' : Point) {c : ℝ} (hc : 0 < c) (h : fromA p' = c • fromA p) :
    exprInterior {p'} = exprInterior {p} := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have := hall p' (Set.mem_singleton _)
    rw [h, pair_smul_right] at this
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hc hneg
    linarith
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [h, pair_smul_right]
    exact mul_nonneg hc.le (hall p (Set.mem_singleton _))

/-- The carved region of a state is the union of the regions carved by its expressions. -/
theorem carved_eq_iUnion (P : Set Point) :
    cone \ exprInterior P = ⋃ p ∈ P, cone \ exprInterior {p} := by
  ext q
  simp only [Set.mem_diff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hq, hnot⟩
    by_contra hcon
    push_neg at hcon
    apply hnot
    refine ⟨hq, fun p hp => ?_⟩
    exact (hcon p hp hq).2 p (Set.mem_singleton p)
  · rintro ⟨p, hp, hq, hnot⟩
    refine ⟨hq, fun hI => hnot ⟨hq, fun x hx => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hI.2 _ hp

/-- The largest single carving is a lower bound … -/
theorem irv_single_le (P : Set Point) {p : Point} (hp : p ∈ P) :
    volume (cone \ exprInterior {p}) ≤ volume (cone \ exprInterior P) :=
  measure_mono (Set.diff_subset_diff_right (exprInterior_anti (Set.singleton_subset_iff.mpr hp)))

/-- … and the sum of the single carvings an upper bound. -/
theorem irv_le_sum (P : Finset Point) :
    volume (cone \ exprInterior (P : Set Point)) ≤ ∑ p ∈ P, volume (cone \ exprInterior {p}) := by
  rw [carved_eq_iUnion]
  exact measure_biUnion_finset_le P _

/-! ## 6. The interior residual as a volume -/

lemma isClosed_halfspace (p : Point) : IsClosed {q : Point | 0 ≤ pair (fromA q) (fromA p)} := by
  apply isClosed_le continuous_const
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

theorem dualIn_isClosed (C : Set Point) : IsClosed (dualIn C) := by
  have : dualIn C = {q : Point | 0 ≤ q.2} ∩
      ({q : Point | q.2 ≤ 1} ∩ ⋂ p ∈ C, {q : Point | 0 ≤ pair (fromA q) (fromA p)}) := by
    ext q
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_iInter₂]
    exact Iff.rfl
  rw [this]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_biInter fun p _ => isClosed_halfspace p))

/-- ADDED. Interior residual volume, as a real number. -/
def IRV (C : Set Point) : ℝ := (volume (cone \ dualIn C)).toReal

/-- ADDED. Its share of the cone's total volume. -/
def iota (C : Set Point) : ℝ := IRV C / (π / 3)

theorem iota_mem (C : Set Point) : iota C ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hc
    (measure_mono (μ := volume) (Set.sdiff_subset : cone \ dualIn C ⊆ cone))
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)] at hle
  have hpi : 0 < π / 3 := by positivity
  exact ⟨div_nonneg ENNReal.toReal_nonneg hpi.le, (div_le_one hpi).mpr hle⟩

/-- **Total gap = exterior residual + interior residual**, as volumes: the state space's
symmetric-difference distance from its own dual interior. -/
theorem totalGap_eq (S : StateSpace) :
    (volume (symmDiff S.carrier (dualIn S.carrier))).toReal = S.residualVolume + IRV S.carrier := by
  rw [symmDiff_dualIn S.carrier S.cone_subset]
  have hdisj : Disjoint (S.carrier \ cone) (cone \ dualIn S.carrier) :=
    Set.disjoint_left.mpr fun x hx hy => hx.2 hy.1
  have hm : MeasurableSet (cone \ dualIn S.carrier) :=
    cone_isClosed.measurableSet.diff (dualIn_isClosed _).measurableSet
  rw [measure_union hdisj hm]
  have h1 : volume (S.carrier \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top S.finite (measure_mono Set.sdiff_subset)
  have h2 : volume (cone \ dualIn S.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  rw [ENNReal.toReal_add h1 h2, IRV]
  congr 1
  exact S.residualVolume_eq.1.symm

/-- An open piece of the carved region, next to the base point opposite `p`. -/
def carvedCore (p : Point) : Set Point :=
  {q | 0 < q.2} ∩ ({q | q.2 < 1} ∩ ({q | ‖q.1‖ < 1 - q.2} ∩ {q | pair (fromA q) (fromA p) < 0}))

lemma carvedCore_isOpen (p : Point) : IsOpen (carvedCore p) := by
  unfold carvedCore
  refine (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const.sub continuous_snd)).inter
        (isOpen_lt ?_ continuous_const)))
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

lemma carvedCore_nonempty (p : Point) (hp1 : p.2 ≤ 1) (hout : 1 - p.2 < ‖p.1‖) :
    (carvedCore p).Nonempty := by
  have hr0 : 0 < ‖p.1‖ := by linarith
  have hr2 : ‖p.1‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((‖p.1‖ + (1 - p.2)) / 4) / ‖p.1‖ ^ 2 := ⟨_, rfl⟩
  have hc2 : c * ‖p.1‖ ^ 2 = (‖p.1‖ + (1 - p.2)) / 4 := by rw [hc]; exact div_mul_cancel₀ _ hr2
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) (sq_nonneg _)
  refine ⟨((-c) • p.1, (1 / 2 : ℝ)), ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 2; norm_num
  · show (1 / 2 : ℝ) < 1; norm_num
  · show ‖(-c) • p.1‖ < 1 - 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc0]
    have h3 : c * ‖p.1‖ * ‖p.1‖ < 1 / 2 * ‖p.1‖ := by
      have e : c * ‖p.1‖ * ‖p.1‖ = c * ‖p.1‖ ^ 2 := by ring
      rw [e, hc2]; linarith
    have := lt_of_mul_lt_mul_right h3 hr0.le
    linarith
  · show inner ℝ ((-c) • p.1) p.1 + (1 - 1 / 2) * (1 - p.2) < 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [hc2]

lemma carvedCore_subset (C : Set Point) (p : Point) (hpC : p ∈ C) :
    carvedCore p ⊆ cone \ dualIn C := by
  rintro q ⟨h0, h1, h2, h3⟩
  refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, fun hq => ?_⟩
  exact (not_le.mpr (show pair (fromA q) (fromA p) < 0 from h3)) (hq.2.2 p hpC)

/-- **One expression strictly beyond the surface carves POSITIVE volume from the interior**, under
every drawing rule, even when it adds no exterior volume. -/
theorem carved_pos (C : Set Point) (p : Point) (hpC : p ∈ C) (hp1 : p.2 ≤ 1)
    (hout : 1 - p.2 < ‖p.1‖) : 0 < volume (cone \ dualIn C) :=
  lt_of_lt_of_le ((carvedCore_isOpen p).measure_pos volume (carvedCore_nonempty p hp1 hout))
    (measure_mono (carvedCore_subset C p hpC))

/-- **The interior residual is zero exactly at rest**, for every state space (every drawing rule). -/
theorem irv_zero_iff (S : StateSpace) :
    volume (cone \ dualIn S.carrier) = 0 ↔ S.carrier = cone := by
  constructor
  · intro h0
    by_contra hne
    have hex : ∃ p ∈ S.carrier, p ∉ cone := by
      by_contra hall
      push_neg at hall
      exact hne (Set.Subset.antisymm hall S.cone_subset)
    obtain ⟨p, hpS, hpc⟩ := hex
    have hs := S.slab p hpS
    have hout : 1 - p.2 < ‖p.1‖ := (beyond_iff p hs).mp hpc
    have := carved_pos S.carrier p hpS hs.2 hout
    rw [h0] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, dualIn_cone, Set.diff_self, measure_empty]

/-- **Expressions-only form:** the interior residual has zero volume exactly when every expression
sits in the cone (for expressions: on the surface). -/
theorem irvExpr_zero_iff (P : Set Point) (hP : P ⊆ slab) :
    volume (cone \ exprInterior P) = 0 ↔ P ⊆ cone := by
  constructor
  · intro h0 p hp
    by_contra hpc
    have hs := hP hp
    have hout := (beyond_iff p hs).mp hpc
    have := carved_pos (cone ∪ P) p (Or.inr hp) hs.2 hout
    rw [← exprInterior_eq_dualIn, h0] at this
    exact lt_irrefl _ this
  · intro h
    rw [(exprInterior_eq_cone_iff P hP).mpr h, Set.diff_self, measure_empty]

/-! ## 7. In the theory's own terms: expressions as `Place`s -/

/-- A point of the ambient space represents a place when it has the place's height and distance
from the axis (the direction is carried by the point's horizontal angle). -/
def Represents (q : Point) (p : Place) : Prop := q.2 = p.height ∧ ‖q.1‖ = p.axisDist

lemma represents_slab {q : Point} {p : Place} (h : Represents q p) : q ∈ slab :=
  ⟨by rw [h.1]; exact p.height_mem.1, by rw [h.1]; exact p.height_mem.2⟩

lemma mem_cone_iff_dep {q : Point} {p : Place} (h : Represents q p) :
    q ∈ cone ↔ p.departure ≤ 0 := by
  obtain ⟨h1, h2⟩ := h
  have hm := p.height_mem
  constructor
  · rintro ⟨_, _, hx⟩
    unfold Place.departure coneRadius
    rw [← h1, ← h2]; linarith
  · intro hd
    unfold Place.departure coneRadius at hd
    refine ⟨by rw [h1]; exact hm.1, by rw [h1]; exact hm.2, ?_⟩
    show ‖q.1‖ ≤ 1 - q.2
    rw [h1, h2]; linarith

/-- **The interior is whole exactly when every expression of the state has departure 0.** Here `E`
is the state's set of expressions (`config σ`). -/
theorem interior_full_iff {Ct Ex : Type*} (Pl : Placement Ct Ex) (E : Set Ex) (pt : Ex → Point)
    (hpt : ∀ e, Represents (pt e) (Pl.place e)) :
    exprInterior (pt '' E) = cone ↔ ∀ e ∈ E, (Pl.place e).departure = 0 := by
  have hslab : pt '' E ⊆ slab := by
    rintro _ ⟨e, -, rfl⟩; exact represents_slab (hpt e)
  rw [exprInterior_eq_cone_iff _ hslab, Set.image_subset_iff]
  constructor
  · intro h e he
    have := (mem_cone_iff_dep (hpt e)).mp (h he)
    exact le_antisymm this ((Pl.place e).departure_nonneg (Pl.outside e))
  · intro h e he
    exact (mem_cone_iff_dep (hpt e)).mpr (le_of_eq (h e he))

theorem interior_residual_zero_iff {Ct Ex : Type*} (Pl : Placement Ct Ex) (E : Set Ex)
    (pt : Ex → Point) (hpt : ∀ e, Represents (pt e) (Pl.place e)) :
    volume (cone \ exprInterior (pt '' E)) = 0 ↔ ∀ e ∈ E, (Pl.place e).departure = 0 := by
  have hslab : pt '' E ⊆ slab := by
    rintro _ ⟨e, -, rfl⟩; exact represents_slab (hpt e)
  exact (irvExpr_zero_iff _ hslab).trans
    ((exprInterior_eq_cone_iff _ hslab).symm.trans (interior_full_iff Pl E pt hpt))

/-- **H1's interior reading.** The interior residual is positive exactly when some expression of the
state departs from the surface. No drawing rule enters. -/
theorem interior_residual_pos_iff {Ct Ex : Type*} (Pl : Placement Ct Ex) (E : Set Ex)
    (pt : Ex → Point) (hpt : ∀ e, Represents (pt e) (Pl.place e)) :
    0 < volume (cone \ exprInterior (pt '' E)) ↔ ∃ e ∈ E, 0 < (Pl.place e).departure := by
  rw [pos_iff_ne_zero, Ne, interior_residual_zero_iff Pl E pt hpt]
  push_neg
  constructor
  · rintro ⟨e, he, hne⟩
    exact ⟨e, he, lt_of_le_of_ne ((Pl.place e).departure_nonneg (Pl.outside e)) (Ne.symm hne)⟩
  · rintro ⟨e, he, hpos⟩
    exact ⟨e, he, hpos.ne'⟩

/-! ## 8. Reference part, opposing part, opposition point, interior coordinates -/

/-- Signed departure in A's coordinates: distance from the axis minus depth below A. -/
def sdep (p : Plane × ℝ) : ℝ := ‖p.1‖ - p.2

/-- The unit direction of an off-axis place. -/
def dirOf (p : Plane × ℝ) : Plane := (1 / ‖p.1‖) • p.1

/-- ADDED name. The reference part (on the surface line at `p`'s own direction). -/
def pplus (p : Plane × ℝ) : Plane × ℝ :=
  (((‖p.1‖ + p.2) / (2 * ‖p.1‖)) • p.1, (‖p.1‖ + p.2) / 2)

/-- ADDED name. The opposing part (on the surface line at the opposite direction). -/
def pminus (p : Plane × ℝ) : Plane × ℝ :=
  ((-(‖p.1‖ - p.2) / (2 * ‖p.1‖)) • p.1, (‖p.1‖ - p.2) / 2)

/-- Every off-axis place is its reference part minus its opposing part, and the two are
perpendicular at A. -/
theorem split (p : Plane × ℝ) (hp : p.1 ≠ 0) :
    pplus p - pminus p = p ∧ pair (pplus p) (pminus p) = 0 := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  have h2 : (2 : ℝ) * ‖p.1‖ ≠ 0 := (mul_pos two_pos hn).ne'
  constructor
  · refine Prod.ext ?_ ?_
    · simp only [pplus, pminus, Prod.fst_sub, ← sub_smul]
      have : (‖p.1‖ + p.2) / (2 * ‖p.1‖) - -(‖p.1‖ - p.2) / (2 * ‖p.1‖) = 1 := by
        rw [div_sub_div_same, div_eq_one_iff_eq h2]; ring
      rw [this, one_smul]
    · simp only [pplus, pminus, Prod.snd_sub]; ring
  · simp only [pair, pplus, pminus, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- For a place on or beyond the surface, the opposing part lies in the cone, half the departure
below A. -/
theorem pminus_mem (p : Plane × ℝ) (hp : p.1 ≠ 0) (hout : p.2 ≤ ‖p.1‖) :
    pminus p ∈ roundCone 1 ∧ (pminus p).2 = sdep p / 2 := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  refine ⟨?_, rfl⟩
  change ‖((-(‖p.1‖ - p.2) / (2 * ‖p.1‖)) • p.1)‖ ≤ 1 * ((‖p.1‖ - p.2) / 2)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ ‖p.1‖ - p.2),
    abs_of_pos (mul_pos two_pos hn)]
  apply le_of_eq
  field_simp

/-- The opposing part points opposite the place, with length half the departure. -/
lemma pminus_fst (p : Plane × ℝ) : (pminus p).1 = (-(sdep p / 2)) • dirOf p := by
  simp only [pminus, dirOf, sdep, smul_smul]
  congr 1
  ring

lemma roundCone_add {q q' : Plane × ℝ} (hq : q ∈ roundCone 1) (hq' : q' ∈ roundCone 1) :
    q + q' ∈ roundCone 1 := by
  change ‖q.1‖ ≤ 1 * q.2 at hq
  change ‖q'.1‖ ≤ 1 * q'.2 at hq'
  change ‖(q + q').1‖ ≤ 1 * (q + q').2
  simp only [Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le q.1 q'.1]

lemma zero_mem_roundCone : (0 : Plane × ℝ) ∈ roundCone 1 := by
  change ‖(0 : Plane × ℝ).1‖ ≤ 1 * (0 : Plane × ℝ).2; simp

/-- ADDED aggregate. The opposition point (sum of opposing parts) lies in the cone, at depth half
the total departure. -/
theorem oppositionPoint {ι : Type*} (s : Finset ι) (p : ι → Plane × ℝ)
    (hp : ∀ i ∈ s, (p i).1 ≠ 0) (hout : ∀ i ∈ s, (p i).2 ≤ ‖(p i).1‖) :
    (∑ i ∈ s, pminus (p i)) ∈ roundCone 1 ∧
      (∑ i ∈ s, pminus (p i)).2 = (∑ i ∈ s, sdep (p i)) / 2 := by
  constructor
  · exact Finset.sum_induction _ (· ∈ roundCone 1) (fun _ _ ha hb => roundCone_add ha hb)
      zero_mem_roundCone (fun i hi => (pminus_mem (p i) (hp i hi) (hout i hi)).1)
  · rw [Prod.snd_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i hi => (pminus_mem (p i) (hp i hi) (hout i hi)).2)

/-- **Its direction.** The opposition point's horizontal part is minus half the departure-weighted
sum of the expressions' directions. -/
theorem oppositionPoint_fst {ι : Type*} (s : Finset ι) (p : ι → Plane × ℝ) :
    (∑ i ∈ s, pminus (p i)).1 = (-(1 / 2 : ℝ)) • ∑ i ∈ s, sdep (p i) • dirOf (p i) := by
  rw [Prod.fst_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pminus_fst, smul_smul]
  congr 1
  ring

/-- On the axis exactly when the departure-weighted directions balance. -/
theorem oppositionPoint_axis_iff {ι : Type*} (s : Finset ι) (p : ι → Plane × ℝ) :
    (∑ i ∈ s, pminus (p i)).1 = 0 ↔ ∑ i ∈ s, sdep (p i) • dirOf (p i) = 0 := by
  rw [oppositionPoint_fst, smul_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · exact h
  · intro h; exact Or.inr h

/-- On the surface when every departing expression has the same direction. -/
theorem oppositionPoint_surface {ι : Type*} (s : Finset ι) (p : ι → Plane × ℝ)
    (hp : ∀ i ∈ s, (p i).1 ≠ 0) (hout : ∀ i ∈ s, (p i).2 ≤ ‖(p i).1‖) (u : Plane)
    (hu : ∀ i ∈ s, dirOf (p i) = u) (hu1 : ‖u‖ = 1) :
    ‖(∑ i ∈ s, pminus (p i)).1‖ = (∑ i ∈ s, pminus (p i)).2 := by
  rw [oppositionPoint_fst, (oppositionPoint s p hp hout).2]
  have hsum : ∑ i ∈ s, sdep (p i) • dirOf (p i) = (∑ i ∈ s, sdep (p i)) • u := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [hu i hi]
  have hnn : 0 ≤ ∑ i ∈ s, sdep (p i) :=
    Finset.sum_nonneg fun i hi => by unfold sdep; linarith [hout i hi]
  rw [hsum, smul_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

/-- The surface line's generator at direction `u`, one unit below A. -/
def gen (u : Plane) : Plane × ℝ := (u, 1)

/-- **Interior coordinates.** Every off-axis place of the cone is a balance of the two opposite
surface lines through it: weight `(depth + r)/2` on its own direction and `(depth − r)/2` on the
opposite one. -/
theorem balance (q : Plane × ℝ) (hq : q ∈ roundCone 1) (h0 : q.1 ≠ 0) :
    q = ((q.2 + ‖q.1‖) / 2) • gen (dirOf q) + ((q.2 - ‖q.1‖) / 2) • gen (-dirOf q) ∧
      0 ≤ (q.2 - ‖q.1‖) / 2 ∧ 0 < (q.2 + ‖q.1‖) / 2 := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
  have hq' : ‖q.1‖ ≤ q.2 := by
    have := hq; change ‖q.1‖ ≤ 1 * q.2 at this; linarith
  refine ⟨Prod.ext ?_ ?_, by linarith, by linarith⟩
  · show q.1 = ((q.2 + ‖q.1‖) / 2) • ((1 / ‖q.1‖) • q.1) +
      ((q.2 - ‖q.1‖) / 2) • (-((1 / ‖q.1‖) • q.1))
    have hsc : (q.2 + ‖q.1‖) / 2 * (1 / ‖q.1‖) - (q.2 - ‖q.1‖) / 2 * (1 / ‖q.1‖) = 1 := by
      have e : (q.2 + ‖q.1‖) / 2 * (1 / ‖q.1‖) - (q.2 - ‖q.1‖) / 2 * (1 / ‖q.1‖) =
          ‖q.1‖ * (1 / ‖q.1‖) := by ring
      rw [e, mul_one_div_cancel hn.ne']
    rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, hsc, one_smul]
  · show q.2 = (q.2 + ‖q.1‖) / 2 * 1 + (q.2 - ‖q.1‖) / 2 * 1
    ring

/-- The balance is unique up to swapping the two lines: any balance of two opposite surface lines
has total weight equal to the depth and weight difference equal to the distance from the axis. -/
theorem balance_unique (q : Plane × ℝ) (v : Plane) (hv : ‖v‖ = 1) (a b : ℝ)
    (h : q = a • gen v + b • gen (-v)) : a + b = q.2 ∧ |a - b| = ‖q.1‖ := by
  subst h
  constructor
  · show a + b = a * 1 + b * 1; ring
  · show |a - b| = ‖a • v + b • (-v)‖
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]

/-! ## 9. Models: the definitions are satisfiable and the claims are not vacuous -/

lemma vol_singleton (x : Point) : volume ({x} : Set Point) = 0 := by
  apply measure_mono_null (t := (Set.univ : Set Plane) ×ˢ ({x.2} : Set ℝ))
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- One expression place: height 0, distance 2 from the axis, departure 1. -/
def p0 : Point := ((2 : ℝ) • e0, 0)

lemma p0_beyond : 1 - p0.2 < ‖p0.1‖ := by
  show 1 - 0 < ‖(2 : ℝ) • e0‖
  rw [norm_smul, norm_e0]; norm_num

/-- A state space drawn as the cone plus that one expression point (it meets A5–A8). -/
def S0 : StateSpace where
  carrier := cone ∪ {p0}
  measurable := cone_isClosed.measurableSet.union (measurableSet_singleton p0)
  cone_subset := Set.subset_union_left
  slab := by
    rintro q (hq | hq)
    · exact ⟨hq.1, hq.2.1⟩
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      norm_num
  finite := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    rw [vol_singleton, add_zero, volume_cone]
    exact ENNReal.ofReal_ne_top

/-- **The gap misses it:** this drawing has residual volume 0, although the expression departs. -/
theorem S0_gap_zero : S0.residualVolume = 0 := by
  have h : volume S0.carrier = volume cone := by
    apply le_antisymm
    · calc volume S0.carrier = volume (cone ∪ ({p0} : Set Point)) := rfl
        _ ≤ volume cone + volume ({p0} : Set Point) := measure_union_le _ _
        _ = volume cone := by rw [vol_singleton, add_zero]
    · exact measure_mono S0.cone_subset
  unfold StateSpace.residualVolume
  rw [h, volume_cone, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The interior does not miss it:** the interior residual of the same drawing is positive. -/
theorem S0_irv_pos : 0 < volume (cone \ dualIn S0.carrier) :=
  carved_pos S0.carrier p0 (Set.mem_union_right _ (Set.mem_singleton p0))
    (by show (0 : ℝ) ≤ 1; norm_num) p0_beyond

/-- The same expression as a `Place` with a `Placement` (one content, one expression). -/
def pl0 : Place := ⟨0, globalDir, 2, ⟨le_refl 0, zero_le_one⟩, by norm_num⟩

lemma pl0_outside : pl0.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius 0 ≤ 2
    unfold coneRadius; norm_num
  · rintro ⟨h1, _⟩
    norm_num [pl0] at h1

def Pl0 : Placement Unit Unit where
  expresses := id
  place := fun _ => pl0
  ray := fun _ => ((0 : ℝ), globalDir)
  outside := fun _ => pl0_outside
  on_ray := fun _ => ⟨rfl, rfl⟩

lemma p0_represents : Represents p0 pl0 :=
  ⟨rfl, by show ‖(2 : ℝ) • e0‖ = 2; rw [norm_smul, norm_e0]; norm_num⟩

theorem model_interior_residual_pos :
    0 < volume (cone \ exprInterior ((fun _ : Unit => p0) '' Set.univ)) :=
  (interior_residual_pos_iff Pl0 Set.univ (fun _ => p0) (fun _ => p0_represents)).mpr
    ⟨(), Set.mem_univ _, by
      show (0 : ℝ) < pl0.departure
      norm_num [Place.departure, coneRadius, pl0]⟩

/-- An expression exactly on the surface leaves the interior whole. -/
def q1 : Point := (e0, 0)

theorem model_surface : exprInterior ({q1} : Set Point) = cone := by
  have hs : ({q1} : Set Point) ⊆ slab := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  rw [exprInterior_eq_cone_iff _ hs]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ 0; exact le_refl _
  · show (0 : ℝ) ≤ 1; exact zero_le_one
  · show ‖e0‖ ≤ 1 - 0
    rw [norm_e0]; norm_num

/-! ## 10. One expression carves at most half the cone -/

/-- Mirror across the axis: `(x, h) ↦ (−x, h)`. -/
def mirror (q : Point) : Point := (-q.1, q.2)

lemma mirror_measurePreserving : MeasurePreserving mirror volume volume := by
  have h1 : MeasurePreserving (fun x : Plane => -x) volume volume :=
    Measure.measurePreserving_neg volume
  exact h1.prod (MeasurePreserving.id (volume : Measure ℝ))

lemma mem_carved_single {p q : Point} :
    q ∈ cone \ exprInterior {p} ↔ q ∈ cone ∧ pair (fromA q) (fromA p) < 0 := by
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    by_contra h
    push_neg at h
    exact hn ⟨hq, fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun hI => absurd (hI.2 p (Set.mem_singleton p)) (not_le.mpr h)⟩

/-- **One expression carves at most half of the cone** (the share `f(a)` never exceeds ½): the
mirror image of a carved place is never carved. -/
theorem carved_single_le_half (p : Point) (hp : p ∈ slab) :
    2 * volume (cone \ exprInterior {p}) ≤ volume cone := by
  have hK : MeasurableSet (cone \ exprInterior {p}) :=
    cone_isClosed.measurableSet.diff
      (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {p})) = volume (cone \ exprInterior {p}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hdisj : Disjoint (cone \ exprInterior {p}) (mirror ⁻¹' (cone \ exprInterior {p})) := by
    rw [Set.disjoint_left]
    intro q h1 h2
    rw [Set.mem_preimage, mem_carved_single] at h2
    rw [mem_carved_single] at h1
    have a := h1.2
    have b := h2.2
    have hq := h1.1
    change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) < 0 at a
    change inner ℝ (-q.1) p.1 + (1 - q.2) * (1 - p.2) < 0 at b
    rw [inner_neg_left] at b
    have : 0 ≤ (1 - q.2) * (1 - p.2) := mul_nonneg (by linarith [hq.2.1]) (by linarith [hp.2])
    linarith
  have hsub : (cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p})) ⊆ cone := by
    rintro q (h | h)
    · exact h.1
    · obtain ⟨a, b, c⟩ := h.1
      change ‖-q.1‖ ≤ 1 - q.2 at c
      rw [norm_neg] at c
      exact ⟨a, b, c⟩
  calc 2 * volume (cone \ exprInterior {p})
      = volume (cone \ exprInterior {p}) + volume (mirror ⁻¹' (cone \ exprInterior {p})) := by
        rw [hpre, two_mul]
    _ = volume ((cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p}))) :=
        (measure_union hdisj (hK.preimage mirror_measurePreserving.measurable)).symm
    _ ≤ volume cone := measure_mono hsub

/-! ## 11. H1 and its interior reading -/

/-- A positive gap forces a positive interior residual (every drawing rule). -/
theorem irv_pos_of_gap_pos (S : StateSpace) (h : 0 < S.residualVolume) :
    0 < volume (cone \ dualIn S.carrier) := by
  rw [pos_iff_ne_zero, Ne, irv_zero_iff]
  intro hc
  have h0 : S.residualVolume = 0 := by
    unfold StateSpace.residualVolume
    rw [hc, volume_cone, ENNReal.toReal_ofReal (by positivity)]
    ring
  linarith

/-- **H1 implies its interior reading**, under every drawing rule: if the gap is never zero, the
interior residual is never zero. (H1 stays a hypothesis; this is a conditional.) The hypothesis
`hH1` is `Core.lean`'s `H1_SurfaceAsymptoticLimit` applied to the gap, written out (that module is
not imported by `Obelisk.Research`). -/
theorem H1_interior_of_H1 {M : Type*} (S : M → StateSpace)
    (hH1 : ∀ s, 0 < (S s).residualVolume) :
    ∀ s, 0 < volume (cone \ dualIn (S s).carrier) :=
  fun s => irv_pos_of_gap_pos (S s) (hH1 s)

/-- The converse fails: the model `S0` has gap 0 and a positive interior residual. -/
theorem interior_reading_strictly_weaker :
    ∃ S : StateSpace, S.residualVolume = 0 ∧ 0 < volume (cone \ dualIn S.carrier) :=
  ⟨S0, S0_gap_zero, S0_irv_pos⟩

end

end Obelisk.Deep.F1

#print axioms Obelisk.Deep.F1.restingInterior_iff
#print axioms Obelisk.Deep.F1.mirror_iff
#print axioms Obelisk.Deep.F1.exprInterior_eq_dualIn
#print axioms Obelisk.Deep.F1.dualIn_convexHull
#print axioms Obelisk.Deep.F1.dualIn_of_between
#print axioms Obelisk.Deep.F1.dualIn_hullRule
#print axioms Obelisk.Deep.F1.dualIn_shadowRule
#print axioms Obelisk.Deep.F1.exprInterior_eq_cone_iff
#print axioms Obelisk.Deep.F1.axis_mem
#print axioms Obelisk.Deep.F1.exprInterior_towardA_iff
#print axioms Obelisk.Deep.F1.exprInterior_ray
#print axioms Obelisk.Deep.F1.irv_single_le
#print axioms Obelisk.Deep.F1.irv_le_sum
#print axioms Obelisk.Deep.F1.iota_mem
#print axioms Obelisk.Deep.F1.totalGap_eq
#print axioms Obelisk.Deep.F1.carved_pos
#print axioms Obelisk.Deep.F1.irv_zero_iff
#print axioms Obelisk.Deep.F1.irvExpr_zero_iff
#print axioms Obelisk.Deep.F1.interior_full_iff
#print axioms Obelisk.Deep.F1.interior_residual_zero_iff
#print axioms Obelisk.Deep.F1.interior_residual_pos_iff
#print axioms Obelisk.Deep.F1.split
#print axioms Obelisk.Deep.F1.oppositionPoint
#print axioms Obelisk.Deep.F1.oppositionPoint_fst
#print axioms Obelisk.Deep.F1.oppositionPoint_axis_iff
#print axioms Obelisk.Deep.F1.oppositionPoint_surface
#print axioms Obelisk.Deep.F1.balance
#print axioms Obelisk.Deep.F1.balance_unique
#print axioms Obelisk.Deep.F1.S0_gap_zero
#print axioms Obelisk.Deep.F1.S0_irv_pos
#print axioms Obelisk.Deep.F1.model_interior_residual_pos
#print axioms Obelisk.Deep.F1.model_surface
#print axioms Obelisk.Deep.F1.carved_single_le_half
#print axioms Obelisk.Deep.F1.H1_interior_of_H1
#print axioms Obelisk.Deep.F1.interior_reading_strictly_weaker
