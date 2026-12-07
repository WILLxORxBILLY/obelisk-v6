import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 1, lens P07 (stigmergy through the ruled interior). PROPOSED, NOT Obelisk theory.

Candidates P07-stigmergy-dual-a, -b and -c (deep-pass-2/W1/P07-stigmergy-dual.md). Every name here is
ADDED: `carvedBy`, `lev` (leverage), `core`. Nothing selects a driving law, drawing rule,
normalization or measurement method; nothing computes A.
-/

namespace Obelisk.Deep2.P07

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-- ADDED name. The part of the cone that one place opposes (its carving). -/
def carvedBy (p : Point) : Set Point := cone \ exprInterior {p}

lemma pair_add_right (y u v : Plane × ℝ) : pair y (u + v) = pair y u + pair y v := by
  simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

/-- **(a), compensation ⇒ independence.** If a positive mix of two places' directions from A lies
in the 45° cone, no place of the cone is opposed by both: their carvings are disjoint. -/
theorem carvings_disjoint_of_compensate {p p' : Point} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hmix : a • fromA p + b • fromA p' ∈ roundCone 1) :
    Disjoint (carvedBy p) (carvedBy p') := by
  rw [Set.disjoint_left]
  intro q h1 h2
  rw [carvedBy, mem_carved_single] at h1 h2
  have hq : fromA q ∈ dual (roundCone 1) := by
    rw [dual_roundCone_one]; exact ((mem_cone_iff_roundCone q).mp h1.1).1
  have h := hq _ hmix
  rw [pair_add_right, pair_smul_right, pair_smul_right] at h
  have n1 := h1.2
  have n2 := h2.2
  rcases lt_or_eq_of_le ha with ha' | ha'
  · nlinarith [mul_neg_of_pos_of_neg ha' n1, mul_nonpos_of_nonneg_of_nonpos hb n2.le]
  · subst ha'
    have hb' : 0 < b := by linarith
    nlinarith [mul_neg_of_pos_of_neg hb' n2]

/-- ADDED name. The leverage of a place `p` against the rest `R`: the part of the cone that the
rest leaves unopposed and `p` alone opposes (what `p`'s ceasing would release). -/
def lev (p : Point) (R : Set Point) : ENNReal := volume (exprInterior R \ exprInterior {p})

lemma exprInterior_isClosed (X : Set Point) : IsClosed (exprInterior X) := by
  rw [exprInterior_eq_dualIn]; exact dualIn_isClosed _

/-- **(a)/(b), screening.** The interior residual of `R ∪ {p}` is that of `R` plus `p`'s leverage:
`p` acts on the shared residual only through the interior the rest leaves. -/
theorem carved_insert (p : Point) (R : Set Point) :
    volume (cone \ exprInterior (insert p R)) =
      volume (cone \ exprInterior R) + lev p R := by
  have hset : cone \ exprInterior (insert p R) =
      (cone \ exprInterior R) ∪ (exprInterior R \ exprInterior {p}) := by
    ext q
    simp only [Set.mem_diff, Set.mem_union]
    constructor
    · rintro ⟨hq, hn⟩
      by_cases hR : q ∈ exprInterior R
      · refine Or.inr ⟨hR, fun hp => hn ⟨hq, fun x hx => ?_⟩⟩
        rcases hx with rfl | hx
        · exact hp.2 _ (Set.mem_singleton _)
        · exact hR.2 x hx
      · exact Or.inl ⟨hq, hR⟩
    · rintro (⟨hq, hR⟩ | ⟨hR, hp⟩)
      · exact ⟨hq, fun hI => hR (exprInterior_anti (Set.subset_insert p R) hI)⟩
      · refine ⟨hR.1, fun hI => hp ⟨hR.1, fun x hx => ?_⟩⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact hI.2 _ (Set.mem_insert _ _)
  rw [hset, lev]
  apply measure_union
  · rw [Set.disjoint_left]; rintro q ⟨_, hR⟩ ⟨hR', _⟩; exact hR hR'
  · exact (exprInterior_isClosed R).measurableSet.diff (exprInterior_isClosed {p}).measurableSet

/-- **(b), the cross-window law.** If the rest's interior grows (some other content ceased or moved
in, two-routes law), `p`'s leverage does not fall; if it shrinks, `p`'s leverage does not rise. -/
theorem lev_mono (p : Point) {R₀ R₁ : Set Point} (h : exprInterior R₀ ⊆ exprInterior R₁) :
    lev p R₀ ≤ lev p R₁ :=
  measure_mono (Set.diff_subset_diff_left h)

/-- **(b), another content's inward move raises `p`'s leverage (ray dominance).** -/
theorem lev_of_inward (p : Point) (R : Set Point) {d d' : Point} (hd : d.2 ≤ 1) (h : RayDom d d') :
    lev p (insert d' R) ≤ lev p (insert d R) := by
  apply lev_mono
  have hdom : Dominated (insert d R) (insert d' R) := by
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨d', Set.mem_insert _ _, h⟩
    · exact ⟨x, Set.mem_insert_of_mem _ hx, ⟨rfl, 1, le_rfl, by simp⟩⟩
  rintro q ⟨hq, hall⟩
  refine ⟨hq, fun x hx => ?_⟩
  rcases hx with rfl | hx
  · exact (exprInterior_rayDom hd h ⟨hq, fun y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy; exact hall _ (Set.mem_insert _ _)⟩).2 _
      (Set.mem_singleton _)
  · exact hall x (Set.mem_insert_of_mem _ hx)

/-- **(c), the core every place of slope at most `K` leaves unopposed.** -/
lemma pair_nonneg_of_slopes {K : ℝ} (hK : 0 < K) {q p : Point} (hq0 : q.2 ≤ 1) (hp0 : p.2 ≤ 1)
    (hq : ‖q.1‖ ≤ (1 - q.2) / K) (hp : ‖p.1‖ ≤ K * (1 - p.2)) :
    0 ≤ pair (fromA q) (fromA p) := by
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have h1 := neg_abs_le (inner ℝ q.1 p.1)
  have h2 := abs_real_inner_le_norm q.1 p.1
  have h3 : ‖q.1‖ * ‖p.1‖ ≤ ((1 - q.2) / K) * (K * (1 - p.2)) :=
    mul_le_mul hq hp (norm_nonneg _) (div_nonneg (by linarith) hK.le)
  have h4 : ((1 - q.2) / K) * (K * (1 - p.2)) = (1 - q.2) * (1 - p.2) := by
    field_simp
  linarith

/-- ADDED name. The core of slope `1/K`: the places of the slab within `(1 − h)/K` of the axis. -/
def core (K : ℝ) : Set Point := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖q.1‖ ≤ (1 - q.2) / K}

/-- **(c), the saturation ceiling (set form).** If every expression place has `tan α ≤ K`
(`axisDist ≤ K · (1 − h)`, i.e. relative departure at most `K − 1`), with `K ≥ 1`, the whole core of
slope `1/K` stays in the interior. -/
theorem core_subset_exprInterior {K : ℝ} (hK : 1 ≤ K) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ‖p.1‖ ≤ K * (1 - p.2)) : core K ⊆ exprInterior X := by
  rintro q ⟨hq0, hq1, hqx⟩
  have hKpos : 0 < K := by linarith
  refine ⟨⟨hq0, hq1, ?_⟩, fun p hp => pair_nonneg_of_slopes hKpos hq1 (hX p hp).1 hqx (hX p hp).2⟩
  calc ‖q.1‖ ≤ (1 - q.2) / K := hqx
    _ ≤ 1 - q.2 := div_le_self (by linarith) hK

/-- The core's volume: `π / (3 K²)`. -/
theorem volume_core {K : ℝ} (hK : 0 < K) : volume (core K) = ENNReal.ofReal (π / (3 * K ^ 2)) := by
  have hc : Continuous (fun z : ℝ => (1 - z) / K) := by fun_prop
  have h0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - z) / K :=
    fun z hz => div_nonneg (by linarith [hz.2]) hK.le
  have := volume_slices (fun z => (1 - z) / K) hc h0
  simp only [core]
  rw [this]
  congr 1
  have e : (fun z : ℝ => ((1 - z) / K) ^ 2 * π) = fun z => (π / K ^ 2) * (1 - z) ^ 2 := by
    funext z; field_simp
  rw [e, intervalIntegral.integral_const_mul]
  have : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 = 1 / 3 := by
    simp [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2)] <;> norm_num
  rw [this]; field_simp

/-- **(c), the saturation ceiling (volume form).** `vol(cone \ I(σ)) ≤ π/3 − π/(3K²)`, i.e.
`ι ≤ 1 − 1/K²` with `K = 1 + ρ_max`. -/
theorem carved_le_ceiling {K : ℝ} (hK : 1 ≤ K) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ‖p.1‖ ≤ K * (1 - p.2)) :
    volume (cone \ exprInterior X) ≤ volume (cone \ core K) :=
  measure_mono (Set.diff_subset_diff_right (core_subset_exprInterior hK X hX))

#print axioms carvings_disjoint_of_compensate
#print axioms carved_insert
#print axioms lev_mono
#print axioms lev_of_inward
#print axioms core_subset_exprInterior
#print axioms volume_core
#print axioms carved_le_ceiling

end

end Obelisk.Deep2.P07
