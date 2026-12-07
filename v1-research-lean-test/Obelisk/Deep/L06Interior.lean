import Obelisk.Research

/-!
# L06 (wave 1, lens: the interior and its residual). NOT Obelisk theory.

Every definition here is PROPOSED (deep-pass/W1/L06-interior.md). Nothing is ruled.

* L06-interior-a: the two-sided gap. For ANY region `S` of finite volume (A5 NOT assumed),
  `vol(S Δ cone) = ext + int` and `vol S − vol cone = ext − int`; under A5, `int = 0`.
* L06-interior-c: the dual (exclusion) reading. With the apex as origin, an expression `p`
  excludes the interior points `y` of the cone with `⟨y, p⟩ < 0`. Every place off the cone excludes
  some interior point, and no place on the cone excludes any, exactly when the cone is 45°.
* L06-interior-b: the span reading. The positive-volume claim for finite states is stated and
  reported UNPROVED (`sorry`).
-/

namespace Obelisk.Deep.Interior

open MeasureTheory Real Obelisk Obelisk.Research

noncomputable section

/-! ## L06-interior-a. The two-sided gap -/

/-- ADDED: the exterior residual of a region (the current residual space when A5 holds). -/
def extRes (S : Set Point) : Set Point := S \ cone

/-- ADDED: the interior residual of a region: the part of the cone the region does not reach. -/
def intRes (S : Set Point) : Set Point := cone \ S

/-- The symmetric-difference distance to the cone splits into exterior plus interior residual. -/
theorem twoSided_eq (S : Set Point) (hS : MeasurableSet S) :
    volume (symmDiff S cone) = volume (extRes S) + volume (intRes S) := by
  rw [Set.symmDiff_def]
  exact measure_union disjoint_sdiff_sdiff (cone_isClosed.measurableSet.diff hS)

/-- G08's own formula, `vol(state space) − vol(cone)`, is the NET residual: exterior minus
interior. No A5 needed. -/
theorem net_eq (S : Set Point) (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    (volume S).toReal - π / 3 = (volume (extRes S)).toReal - (volume (intRes S)).toReal := by
  have hC : MeasurableSet cone := cone_isClosed.measurableSet
  have h1 := measure_inter_add_sdiff (μ := volume) S hC
  have h2 := measure_inter_add_sdiff (μ := volume) cone hS
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hcone : (volume cone).toReal = π / 3 := by
    rw [volume_cone, ENNReal.toReal_ofReal (by positivity)]
  rw [Set.inter_comm] at h2
  have a : volume (S ∩ cone) ≠ ⊤ := ne_top_of_le_ne_top hc (measure_mono Set.inter_subset_right)
  have b : volume (S \ cone) ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono Set.sdiff_subset)
  have c : volume (cone \ S) ≠ ⊤ := ne_top_of_le_ne_top hc (measure_mono Set.sdiff_subset)
  have e1 := congrArg ENNReal.toReal h1
  have e2 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add a b] at e1
  rw [ENNReal.toReal_add a c] at e2
  unfold extRes intRes
  linarith

/-- Conservativity: A5 (`cone ⊆ S`) holds exactly when the interior residual is empty, so the
current theory is the special case `int = 0`. -/
theorem A5_iff_intRes_empty (S : Set Point) : cone ⊆ S ↔ intRes S = ∅ := by
  unfold intRes; exact Set.sdiff_eq_empty.symm

/-- The interior residual never exceeds the cone: its fraction of `π/3` lies in `[0,1]`. -/
theorem intRes_le_cone (S : Set Point) :
    (volume (intRes S)).toReal ≤ π / 3 := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hc (measure_mono (μ := volume) (Set.sdiff_subset : intRes S ⊆ cone))
  rwa [volume_cone, ENNReal.toReal_ofReal (by positivity)] at this

/-! ## L06-interior-c. The exclusion reading and the 45° mirror -/

theorem pair_comm (y q : Plane × ℝ) : pair y q = pair q y := by
  unfold pair; rw [real_inner_comm]; ring

/-- ADDED: with the apex as origin (depth `s = 1 − h` as the second coordinate), place `p`
excludes interior point `y` of the round cone `K` when their pairing is negative. -/
def Excludes (K : Set (Plane × ℝ)) (p : Plane × ℝ) : Prop := ∃ y ∈ K, pair y p < 0

theorem excludes_iff_not_mem_dual (K : Set (Plane × ℝ)) (p : Plane × ℝ) :
    Excludes K p ↔ p ∉ dual K := by
  unfold Excludes dual
  simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩

/-- **Mirror theorem.** "A place excludes part of the interior exactly when it lies off the cone"
holds for every place if and only if the cone's sides are at 45° (slope 1). -/
theorem mirror_iff (k : ℝ) (hk : 0 < k) :
    (∀ p, p ∉ roundCone k ↔ Excludes (roundCone k) p) ↔ k = 1 := by
  rw [← selfDual_iff k hk]
  constructor
  · intro H; ext p
    have := H p
    rw [excludes_iff_not_mem_dual] at this
    exact (not_iff_not.mp this).symm
  · intro H p; rw [excludes_iff_not_mem_dual, H]

/-- Monotonicity: more places can only exclude more (the inner region shrinks). -/
theorem inner_antitone (K : Set (Plane × ℝ)) (E₁ E₂ : Set (Plane × ℝ)) (h : E₁ ⊆ E₂) :
    {y ∈ K | ∀ p ∈ E₂, 0 ≤ pair y p} ⊆ {y ∈ K | ∀ p ∈ E₁, 0 ≤ pair y p} :=
  fun _ ⟨hy, hall⟩ => ⟨hy, fun p hp => hall p (h hp)⟩

/-! ## L06-interior-b. The span reading (UNPROVED statement) -/

/-- **UNPROVED (reported).** A finite set of places in the slab, none in the cone's interior:
the convex span differs from the cone by positive volume. -/
theorem span_twoSided_pos (E : Finset Point)
    (hE : ∀ p ∈ E, p ∉ interior cone ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    0 < volume (symmDiff (convexHull ℝ (E : Set Point)) cone) := by
  sorry

#print axioms twoSided_eq
#print axioms net_eq
#print axioms A5_iff_intRes_empty
#print axioms intRes_le_cone
#print axioms mirror_iff
#print axioms inner_antitone

end

end Obelisk.Deep.Interior
