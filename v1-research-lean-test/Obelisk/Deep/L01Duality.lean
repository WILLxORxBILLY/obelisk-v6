import Obelisk.Research

/-!
# Deep pass, wave 1, lens L01 (convex geometry and duality): PROPOSED, not Obelisk theory

Every definition and theorem here is a research candidate (deep-pass/W1/L01-duality.md).
None is Obelisk's theory. Nothing here is a ruling; every added object is labelled ADDED in the
markdown. The approved modules are imported unchanged.

* L01-duality-a: the dual interior of a state space, `dualIn`, and its residual.
* L01-duality-b: the 45° cone is the largest round cone with no obtuse pair of directions at A;
  the two poles of each horizontal axis are perpendicular at A exactly at 45°; departure is the
  greatest opposition to a base point, seen from A.
* L01-duality-c: the split of an expression into a reference part and an opposing part, and the
  opposition point of a finite family of expressions.
-/

namespace Obelisk.Deep.L01

open Real Obelisk Obelisk.Research

noncomputable section

/-! ## Shared facts -/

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

lemma roundCone_mono {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') : roundCone k ⊆ roundCone k' := by
  intro q hq
  have h2 := nonneg_of_mem_roundCone hk hq
  change ‖q.1‖ ≤ k * q.2 at hq
  change ‖q.1‖ ≤ k' * q.2
  nlinarith

lemma dual_anti {K L : Set (Plane × ℝ)} (h : K ⊆ L) : dual L ⊆ dual K :=
  fun _ hy q hq => hy q (h hq)

lemma pair_smul (y q : Plane × ℝ) (c : ℝ) : pair y (c • q) = c * pair y q := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring

/-! ## L01-duality-b: what the 45° does -/

/-- **b1.** No two directions of the slope-`k` cone make an obtuse angle at the tip iff `k ≤ 1`
(half-angle at most 45°). -/
theorem acute_iff (k : ℝ) (hk : 0 < k) : roundCone k ⊆ dual (roundCone k) ↔ k ≤ 1 := by
  rw [dual_roundCone k hk]
  constructor
  · intro h
    have m : (k • e0, (1 : ℝ)) ∈ roundCone k := by
      simp [roundCone, norm_smul, norm_e0, abs_of_pos hk]
    have m' := h m
    change ‖k • e0‖ ≤ 1 / k * 1 at m'
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos hk, mul_one, mul_one] at m'
    have hkk : k * k ≤ 1 := (le_div_iff₀ hk).mp m'
    nlinarith
  · intro hk1
    apply roundCone_mono hk
    rw [le_div_iff₀ hk]; nlinarith

/-- **b2.** Every direction making no obtuse angle with the whole slope-`k` cone already lies in it
iff `k ≥ 1` (half-angle at least 45°). -/
theorem maximal_iff (k : ℝ) (hk : 0 < k) : dual (roundCone k) ⊆ roundCone k ↔ 1 ≤ k := by
  rw [dual_roundCone k hk]
  have hk' : 0 < 1 / k := one_div_pos.mpr hk
  constructor
  · intro h
    have m : ((1 / k) • e0, (1 : ℝ)) ∈ roundCone (1 / k) := by
      simp [roundCone, norm_smul, norm_e0, abs_of_pos hk]
    have m' := h m
    change ‖(1 / k) • e0‖ ≤ k * 1 at m'
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos hk', mul_one, mul_one] at m'
    have hkk : 1 ≤ k * k := (div_le_iff₀ hk).mp m'
    nlinarith
  · intro hk1
    apply roundCone_mono hk'
    rw [div_le_iff₀ hk]; nlinarith

/-- **b3.** The 45° cone is the only round cone that is both: no obtuse pair inside it, and
nothing outside it is non-obtuse to all of it. -/
theorem acute_and_maximal_iff (k : ℝ) (hk : 0 < k) :
    (roundCone k ⊆ dual (roundCone k) ∧ dual (roundCone k) ⊆ roundCone k) ↔ k = 1 := by
  rw [acute_iff k hk, maximal_iff k hk]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; norm_num

/-- **b4.** The surface lines at opposite directions (e.g. the global and local poles) make the
angle whose cosine has the sign of `1 − k²` at the tip: perpendicular iff `k = 1`. -/
theorem opposite_generators_pair (u : Plane) (hu : ‖u‖ = 1) (k : ℝ) :
    pair (k • u, 1) (-(k • u), 1) = 1 - k ^ 2 := by
  simp only [pair, inner_neg_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  simp; ring

theorem opposite_generators_perp_iff (u : Plane) (hu : ‖u‖ = 1) (k : ℝ) (hk : 0 < k) :
    pair (k • u, 1) (-(k • u), 1) = 0 ↔ k = 1 := by
  rw [opposite_generators_pair u hu k]
  constructor
  · intro h; nlinarith
  · rintro rfl; norm_num

/-- Signed departure in the flipped coordinates (`s = 1 − h`): distance from the axis minus the
cone's radius at that height. Positive outside, zero on the surface, negative inside. -/
def sdep (p : Plane × ℝ) : ℝ := ‖p.1‖ - p.2

/-- **b5.** No point of the 45° cone opposes `p` by more than its own depth times `p`'s signed
departure. -/
theorem opposition_le (p y : Plane × ℝ) (hy : y ∈ roundCone 1) : -pair y p ≤ y.2 * sdep p := by
  change ‖y.1‖ ≤ 1 * y.2 at hy
  have cs := abs_real_inner_le_norm y.1 p.1
  have h2 : ‖y.1‖ * ‖p.1‖ ≤ y.2 * ‖p.1‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h3 := neg_abs_le (inner ℝ y.1 p.1)
  unfold pair sdep
  nlinarith

/-- **b6.** The bound is reached at unit depth by the surface line at the opposite direction:
signed departure is the greatest opposition from a base point, seen from A. -/
theorem opposition_attained (p : Plane × ℝ) (hp : p.1 ≠ 0) :
    ((-(1 / ‖p.1‖)) • p.1, (1 : ℝ)) ∈ roundCone 1 ∧
      -pair ((-(1 / ‖p.1‖)) • p.1, (1 : ℝ)) p = sdep p := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  constructor
  · change ‖(-(1 / ‖p.1‖)) • p.1‖ ≤ 1 * 1
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hn), one_div,
      inv_mul_cancel₀ hn.ne'] <;> norm_num
  · have key : (1 / ‖p.1‖) * ‖p.1‖ ^ 2 = ‖p.1‖ := by
      rw [one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    dsimp only [pair, sdep]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, key]
    ring

/-! ## L01-duality-a: the dual interior -/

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
    rw [pair_smul] at h
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hcpos hneg]
  · intro y hy
    rw [← dual_roundCone k hk] at hy
    exact dual_anti (fun q hq => hq.1) hy

/-- **a0 (why 45°).** Take the resting state, the slope-`k` cone itself. The points of A's slab
that make no obtuse angle at the tip with any of its points are exactly that cone iff `k = 1`. -/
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

/-- Read a place of A's space downward from A: depth `1 − h` below the apex. -/
def flip (p : Point) : Plane × ℝ := (p.1, 1 - p.2)

/-- **ADDED object (a).** The dual interior of a region `C` of A's space: the places of the slab
whose direction from A makes no obtuse angle with the direction from A of any point of `C`. -/
def dualIn (C : Set Point) : Set Point :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ∀ p ∈ C, 0 ≤ pair (flip q) (flip p)}

lemma flip_mem_trunc_iff (q : Point) : q ∈ cone ↔ flip q ∈ trunc 1 ∧ 0 ≤ 1 - q.2 := by
  rw [mem_cone_iff_roundCone]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by simp [flip]; linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, by linarith⟩
    simp only [flip] at h2; linarith

/-- **a1.** If the region contains the cone (A5), its dual interior lies inside the cone. -/
theorem dualIn_subset_cone (C : Set Point) (h : cone ⊆ C) : dualIn C ⊆ cone := by
  intro q hq
  obtain ⟨hq0, hq1, hall⟩ := hq
  have hd : flip q ∈ dual (trunc 1) := by
    intro t ht
    have hp : ((t.1, 1 - t.2) : Point) ∈ cone := by
      have t2 := nonneg_of_mem_roundCone one_pos ht.1
      rw [mem_cone_iff_roundCone]
      refine ⟨?_, by linarith [ht.2], by linarith⟩
      have : (1 : ℝ) - (1 - t.2) = t.2 := by ring
      simp only [this]; exact ht.1
    have := hall _ (h hp)
    have e : flip ((t.1, 1 - t.2) : Point) = t := by
      simp only [flip]; ext <;> simp
    rwa [e] at this
  rw [dual_trunc 1 one_pos, div_one] at hd
  rw [mem_cone_iff_roundCone]
  exact ⟨hd, hq0, hq1⟩

/-- **a2.** The resting state is its own dual interior. -/
theorem dualIn_cone : dualIn cone = cone := by
  apply le_antisymm (dualIn_subset_cone cone le_rfl)
  intro q hq
  have hq' := (mem_cone_iff_roundCone q).mp hq
  refine ⟨hq'.2.1, hq'.2.2, ?_⟩
  intro p hp
  have hp' := (mem_cone_iff_roundCone p).mp hp
  have : (flip q) ∈ dual (roundCone 1) := by rw [dual_roundCone_one]; exact hq'.1
  exact this _ hp'.1

/-- **a3.** A larger region has a smaller dual interior. -/
theorem dualIn_anti {C C' : Set Point} (h : C ⊆ C') : dualIn C' ⊆ dualIn C :=
  fun _ hq => ⟨hq.1, hq.2.1, fun p hp => hq.2.2 p (h hp)⟩

/-- **a4.** A region containing the cone equals its own dual interior iff it is the cone. -/
theorem dualIn_eq_self_iff (C : Set Point) (h : cone ⊆ C) : dualIn C = C ↔ C = cone := by
  constructor
  · intro he
    exact le_antisymm (he ▸ dualIn_subset_cone C h) h
  · rintro rfl; exact dualIn_cone

/-- **a5.** One expression strictly beyond the surface removes a base point of the cone from the
dual interior: the base point at the opposite direction. This holds even when the expression adds
no volume (a single point), which the residual volume cannot see. -/
theorem dualIn_detects (C : Set Point) (p : Point) (hpC : p ∈ C) (hp1 : p.2 ≤ 1)
    (hout : 1 - p.2 < ‖p.1‖) :
    ((-(1 / ‖p.1‖)) • p.1, (0 : ℝ)) ∈ cone ∧ ((-(1 / ‖p.1‖)) • p.1, (0 : ℝ)) ∉ dualIn C := by
  have hn : 0 < ‖p.1‖ := by linarith
  have hp : p.1 ≠ 0 := norm_pos_iff.mp hn
  obtain ⟨hmem, hval⟩ := opposition_attained (flip p) hp
  constructor
  · rw [mem_cone_iff_roundCone]
    refine ⟨?_, le_refl _, zero_le_one⟩
    simpa [flip] using hmem
  · rintro ⟨_, _, hall⟩
    have := hall p hpC
    have e : flip (((-(1 / ‖p.1‖)) • p.1, (0 : ℝ)) : Point) =
        ((-(1 / ‖(flip p).1‖)) • (flip p).1, (1 : ℝ)) := by
      simp [flip]
    rw [e] at this
    have hs : sdep (flip p) = ‖p.1‖ - (1 - p.2) := rfl
    linarith

/-- **a6.** With the dual interior as the inner boundary, the total gap region is the symmetric
difference of the state space and its dual interior: outer residual plus inner residual. -/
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

/-! ## L01-duality-c: reference part and opposing part -/

/-- The reference part of `p` (on the surface line at `p`'s own direction). -/
def pplus (p : Plane × ℝ) : Plane × ℝ :=
  (((‖p.1‖ + p.2) / (2 * ‖p.1‖)) • p.1, (‖p.1‖ + p.2) / 2)

/-- The opposing part of `p` (on the surface line at the opposite direction). -/
def pminus (p : Plane × ℝ) : Plane × ℝ :=
  ((-(‖p.1‖ - p.2) / (2 * ‖p.1‖)) • p.1, (‖p.1‖ - p.2) / 2)

/-- **c1.** Every off-axis point is its reference part minus its opposing part, and the two parts
are perpendicular at A. -/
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

/-- **c2.** For a point on or beyond the surface, the opposing part lies in the cone, and its depth
below A is half the signed departure. -/
theorem pminus_mem (p : Plane × ℝ) (hp : p.1 ≠ 0) (hout : p.2 ≤ ‖p.1‖) :
    pminus p ∈ roundCone 1 ∧ (pminus p).2 = sdep p / 2 := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  refine ⟨?_, rfl⟩
  change ‖((-(‖p.1‖ - p.2) / (2 * ‖p.1‖)) • p.1)‖ ≤ 1 * ((‖p.1‖ - p.2) / 2)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ ‖p.1‖ - p.2),
    abs_of_pos (mul_pos two_pos hn)]
  apply le_of_eq
  field_simp

lemma roundCone_add {q q' : Plane × ℝ} (hq : q ∈ roundCone 1) (hq' : q' ∈ roundCone 1) :
    q + q' ∈ roundCone 1 := by
  change ‖q.1‖ ≤ 1 * q.2 at hq
  change ‖q'.1‖ ≤ 1 * q'.2 at hq'
  change ‖(q + q').1‖ ≤ 1 * (q + q').2
  simp only [Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le q.1 q'.1]

lemma zero_mem_roundCone : (0 : Plane × ℝ) ∈ roundCone 1 := by
  change ‖(0 : Plane × ℝ).1‖ ≤ 1 * (0 : Plane × ℝ).2; simp

/-- **c3.** The opposition point of finitely many points on or beyond the surface (the sum of their
opposing parts) lies in the cone, and its depth below A is half their total departure. -/
theorem oppositionPoint {ι : Type*} (s : Finset ι) (p : ι → Plane × ℝ)
    (hp : ∀ i ∈ s, (p i).1 ≠ 0) (hout : ∀ i ∈ s, (p i).2 ≤ ‖(p i).1‖) :
    (∑ i ∈ s, pminus (p i)) ∈ roundCone 1 ∧
      (∑ i ∈ s, pminus (p i)).2 = (∑ i ∈ s, sdep (p i)) / 2 := by
  constructor
  · exact Finset.sum_induction _ (· ∈ roundCone 1) (fun _ _ ha hb => roundCone_add ha hb)
      zero_mem_roundCone (fun i hi => (pminus_mem (p i) (hp i hi) (hout i hi)).1)
  · rw [Prod.snd_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i hi => (pminus_mem (p i) (hp i hi) (hout i hi)).2)

end

end Obelisk.Deep.L01

#print axioms Obelisk.Deep.L01.acute_and_maximal_iff
#print axioms Obelisk.Deep.L01.opposite_generators_perp_iff
#print axioms Obelisk.Deep.L01.opposition_le
#print axioms Obelisk.Deep.L01.opposition_attained
#print axioms Obelisk.Deep.L01.restingInterior_iff
#print axioms Obelisk.Deep.L01.dualIn_subset_cone
#print axioms Obelisk.Deep.L01.dualIn_cone
#print axioms Obelisk.Deep.L01.dualIn_eq_self_iff
#print axioms Obelisk.Deep.L01.dualIn_detects
#print axioms Obelisk.Deep.L01.symmDiff_dualIn
#print axioms Obelisk.Deep.L01.split
#print axioms Obelisk.Deep.L01.oppositionPoint
