import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage

/-!
# The unit-fixing linear maps of the closed region form a compact set

Mathlib. Continues `Analysis.Substrate.BoundarySymmetryAverage`, whose remaining hypothesis is a
compact group acting transitively on the boundary rays; its next item is that the linear maps of
the closed region `C = {(a, u) : a ≥ N(u)}` of `ℝ × V` that fix the unit `e = (1, 0)` form a
compact set.

Added structure, none of it from `Obelisk/Primitives.lean`: `V` a finite-dimensional real normed
space (any norm: all are equivalent), `N` a continuous, positively homogeneous gauge, positive
off zero.

* `rho`: the order-unit gauge of `e`, `ρ(a, u) = max(N(u) − a, N(−u) + a)`, the least `t` with
  `te ± x ∈ C` (`mem_C_of_rho`).
* `rho_le_of_preserves`: a linear map that keeps `C` and fixes `e` does not increase `ρ`.
* `rho_bounds`: `c‖x‖ ≤ ρ(x) ≤ K‖x‖` with `c, K > 0` (continuity and compactness of the sphere).
* `isCompact_preserving`: **the set of continuous linear maps of `ℝ × V` that keep `C` and fix
  `e` is compact** (closed, and bounded by `K / c` in operator norm).
* `isCompact_closure_aut`: so the automorphisms of the closed region fixing the unit lie in a
  compact set, and their closure is compact.
-/

namespace Obelisk.Substrate.RegionCompact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The closed region `C = {(a, u) : N(u) ≤ a}`. -/
def C (N : V → ℝ) : Set (ℝ × V) := {x | N x.2 ≤ x.1}

/-- The order-unit gauge of `e = (1, 0)`. -/
def rho (N : V → ℝ) (x : ℝ × V) : ℝ := max (N x.2 - x.1) (N (-x.2) + x.1)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem mem_C_of_rho (N : V → ℝ) (x : ℝ × V) :
    (rho N x, (0 : V)) + x ∈ C N ∧ (rho N x, (0 : V)) - x ∈ C N := by
  constructor
  · show N (0 + x.2) ≤ rho N x + x.1
    rw [zero_add]; have := le_max_left (N x.2 - x.1) (N (-x.2) + x.1); simp only [rho]; linarith
  · show N (0 - x.2) ≤ rho N x - x.1
    rw [zero_sub]; have := le_max_right (N x.2 - x.1) (N (-x.2) + x.1); simp only [rho]; linarith

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem rho_le_of_mem (N : V → ℝ) (x : ℝ × V) (t : ℝ)
    (h1 : (t, (0 : V)) + x ∈ C N) (h2 : (t, (0 : V)) - x ∈ C N) : rho N x ≤ t := by
  simp only [C, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    zero_add, zero_sub] at h1 h2
  simp only [rho, max_le_iff]; constructor <;> linarith

omit [FiniteDimensional ℝ V] in
/-- **A map that keeps `C` and fixes `e` does not increase `ρ`.** -/
theorem rho_le_of_preserves (N : V → ℝ) (T : (ℝ × V) →L[ℝ] (ℝ × V)) (he : T (1, 0) = (1, 0))
    (hC : ∀ x ∈ C N, T x ∈ C N) (x : ℝ × V) : rho N (T x) ≤ rho N x := by
  obtain ⟨h1, h2⟩ := mem_C_of_rho N x
  have hte : T (rho N x, (0 : V)) = (rho N x, 0) := by
    have : ((rho N x, (0 : V)) : ℝ × V) = rho N x • ((1 : ℝ), (0 : V)) := by simp
    rw [this, map_smul, he]
  apply rho_le_of_mem
  · have := hC _ h1; rwa [map_add, hte] at this
  · have := hC _ h2; rwa [map_sub, hte] at this

variable (N : V → ℝ) (hcont : Continuous N) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ u : V, u ≠ 0 → 0 < N u)

include hcont hhom hpos in
/-- **`ρ` is comparable with the norm.** -/
theorem rho_bounds : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ x : ℝ × V, c * ‖x‖ ≤ rho N x ∧ rho N x ≤ K * ‖x‖ := by
  have h0 : N 0 = 0 := by simpa using hhom 0 0 le_rfl
  -- bounds of `N` on the unit sphere
  obtain ⟨m, M, hm, hM, hmM⟩ : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ u : V, m * ‖u‖ ≤ N u ∧ N u ≤ M * ‖u‖ := by
    by_cases hV : ∃ u : V, u ≠ 0
    · obtain ⟨u0, hu0⟩ := hV
      have hS : (Metric.sphere (0 : V) 1).Nonempty :=
        ⟨‖u0‖⁻¹ • u0, by
          rw [mem_sphere_zero_iff_norm, _root_.norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
      have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
      obtain ⟨umin, humin, hmin⟩ := hK.exists_isMinOn hS hcont.continuousOn
      obtain ⟨umax, humax, hmax⟩ := hK.exists_isMaxOn hS hcont.continuousOn
      have humin0 : umin ≠ 0 := by
        intro h; rw [h] at humin; simp at humin
      refine ⟨N umin, max (N umax) 1, hpos _ humin0, lt_of_lt_of_le one_pos (le_max_right _ _),
        fun u => ?_⟩
      by_cases hu : u = 0
      · subst hu; simp [h0]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hw : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, _root_.norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        have e : N u = ‖u‖ * N (‖u‖⁻¹ • u) := by
          rw [hhom _ _ (inv_nonneg.mpr hnu.le), ← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul]
        have l1 := hmin hw
        have l2 := hmax hw
        simp only [Set.mem_ofPred_eq] at l1 l2
        constructor
        · rw [e, mul_comm]; exact mul_le_mul_of_nonneg_left l1 hnu.le
        · rw [e, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_trans l2 (le_max_left _ _)) hnu.le
    · push Not at hV
      refine ⟨1, 1, one_pos, one_pos, fun u => ?_⟩
      rw [hV u]; simp [h0]
  refine ⟨min 1 m, M + 1, lt_min one_pos hm, by linarith, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨a, u⟩ := x
    have hu1 := (hmM u).1
    have hu2 := (hmM (-u)).1
    rw [norm_neg] at hu2
    simp only [rho, Prod.norm_def, Real.norm_eq_abs]
    rcases le_total (|a|) ‖u‖ with h | h
    · rw [max_eq_right h]
      have := min_le_right 1 m
      have hnn := norm_nonneg u
      rcases le_total 0 a with ha | ha
      · calc min 1 m * ‖u‖ ≤ m * ‖u‖ := mul_le_mul_of_nonneg_right this hnn
          _ ≤ N (-u) + a := by linarith
          _ ≤ _ := le_max_right _ _
      · calc min 1 m * ‖u‖ ≤ m * ‖u‖ := mul_le_mul_of_nonneg_right this hnn
          _ ≤ N u - a := by linarith
          _ ≤ _ := le_max_left _ _
    · rw [max_eq_left h]
      have := min_le_left 1 m
      have hN1 := le_trans (mul_nonneg hm.le (norm_nonneg u)) hu1
      have hN2 := le_trans (mul_nonneg hm.le (norm_nonneg u)) hu2
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha]
        calc min 1 m * a ≤ 1 * a := mul_le_mul_of_nonneg_right this ha
          _ ≤ N (-u) + a := by linarith
          _ ≤ _ := le_max_right _ _
      · rw [abs_of_nonpos ha]
        calc min 1 m * -a ≤ 1 * -a := mul_le_mul_of_nonneg_right this (by linarith)
          _ ≤ N u - a := by linarith
          _ ≤ _ := le_max_left _ _
  · obtain ⟨a, u⟩ := x
    have hu1 := (hmM u).2
    have hu2 := (hmM (-u)).2
    rw [norm_neg] at hu2
    simp only [rho, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    have ha := le_max_left (|a|) ‖u‖
    have hu := le_max_right (|a|) ‖u‖
    have h1 := neg_abs_le a
    have h2 := le_abs_self a
    constructor <;> nlinarith [norm_nonneg u, abs_nonneg a]

/-- The continuous linear maps that keep `C` and fix `e`. -/
def Preserving : Set ((ℝ × V) →L[ℝ] (ℝ × V)) :=
  {T | T (1, 0) = (1, 0) ∧ ∀ x ∈ C N, T x ∈ C N}

include hcont hhom hpos in
/-- **The unit-fixing linear maps of the closed region form a compact set.** -/
theorem isCompact_preserving : IsCompact (Preserving N) := by
  obtain ⟨c, K, hc, hK, hb⟩ := rho_bounds N hcont hhom hpos
  have hCclosed : IsClosed (C N) :=
    isClosed_le (hcont.comp continuous_snd) continuous_fst
  apply Metric.isCompact_of_isClosed_isBounded
  · have : Preserving N = {T : (ℝ × V) →L[ℝ] (ℝ × V) | T (1, 0) = (1, 0)} ∩
        ⋂ x ∈ C N, {T | T x ∈ C N} := by
      ext T; simp [Preserving]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_eval_const _) continuous_const
    · exact isClosed_biInter fun x _ => hCclosed.preimage (continuous_eval_const x)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K / c, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK.le hc.le) fun x => ?_
    have h1 := (hb (T x)).1
    have h2 := rho_le_of_preserves N T hT.1 hT.2 x
    have h3 := (hb x).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith

/-- The automorphisms of the closed region fixing the unit. -/
def Aut : Set ((ℝ × V) →L[ℝ] (ℝ × V)) :=
  {T | T (1, 0) = (1, 0) ∧ ∀ x, x ∈ C N ↔ T x ∈ C N}

omit [FiniteDimensional ℝ V] in
theorem aut_subset : Aut N ⊆ Preserving N := fun _ hT => ⟨hT.1, fun x hx => (hT.2 x).1 hx⟩

include hcont hhom hpos in
/-- **The automorphisms fixing the unit lie in a compact set; their closure is compact.** -/
theorem isCompact_closure_aut : IsCompact (closure (Aut N)) :=
  (isCompact_preserving N hcont hhom hpos).closure_of_subset (aut_subset N)

end Obelisk.Substrate.RegionCompact
