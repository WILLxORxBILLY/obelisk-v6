import ObeliskV6.Analysis.Memory.FourStateSquareSixty

/-!
# Supporting directions of a four-state response polygon at sixty degrees

A support maximum on the four readout points bounds the same linear functional on the whole
polygon. The preparation diamond makes this maximum positive. Invariance under the two gates
bounds the images of every point. Invariance under their two products bounds the angle from
each maximizing point to the supporting normal by fifty degrees, modulo a full turn.
-/

namespace ObeliskV6.Analysis.Memory.FourStateSupport

open Matrix Real
open ObeliskV6.Analysis.Memory.FourStatePolygon
open ObeliskV6.Analysis.Memory.FourStateOperationalBound
open ObeliskV6.Analysis.Memory.FourStateOperationalBridge

open ObeliskV6.Analysis.Memory.FourStateSquareSixty

noncomputable section

private theorem polar (x y : ℝ) :
    ∃ r θ : ℝ, 0 ≤ r ∧ (0 ≤ θ ∧ θ < 2 * π) ∧ x = r * cos θ ∧ y = r * sin θ := by
  let p : ℂ := ⟨x, y⟩
  have hp := Real.pi_pos
  have hx : x = ‖p‖ * cos p.arg := (Complex.norm_mul_cos_arg p).symm
  have hy : y = ‖p‖ * sin p.arg := (Complex.norm_mul_sin_arg p).symm
  by_cases h : 0 ≤ p.arg
  · exact ⟨‖p‖, p.arg, norm_nonneg _, ⟨h, by linarith [Complex.arg_le_pi p]⟩, hx, hy⟩
  · refine ⟨‖p‖, p.arg + 2 * π, norm_nonneg _,
      ⟨by linarith [Complex.neg_pi_lt_arg p], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi, ← hx]
    · rw [Real.sin_add_two_pi, ← hy]

private def proj (u : ℝ) (v : Fin 3 → ℝ) : ℝ := cos u * v 1 + sin u * v 2

private theorem proj_le {v : Fin 4 → Fin 3 → ℝ} {u M : ℝ} (h : ∀ i, proj u (v i) ≤ M)
    {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (Set.range v)) : proj u x ≤ M := by
  obtain ⟨w, hw, hw1, rfl⟩ := (mem_hull_iff v x).mp hx
  calc
    _ = ∑ i, w i * proj u (v i) := by
      simp only [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem proj_pos {v : Fin 4 → Fin 3 → ℝ}
    (hp : ∀ i, diamond (1 / 2) i ∈ convexHull ℝ (Set.range v)) (u : ℝ) :
    ∃ i, 0 < proj u (v i) := by
  by_contra! h
  have h0 := proj_le h (hp 0)
  have h1 := proj_le h (hp 1)
  have h2 := proj_le h (hp 2)
  have h3 := proj_le h (hp 3)
  norm_num [diamond, proj] at h0 h1 h2 h3
  have hc : cos u = 0 := by linarith
  have hs : sin u = 0 := by linarith
  have he := Real.sin_sq_add_cos_sq u
  norm_num [hc, hs] at he

/-- The triple-angle identity at ten degrees gives a rational bound at one hundred degrees. -/
private theorem cos_gap_le {g : ℝ} (hl : 5 * π / 9 ≤ g) (hu : g ≤ π) :
    cos g ≤ -(1 / 6 : ℝ) := by
  have hp := Real.pi_pos
  have hs : 0 < sin (π / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht := Real.sin_three_mul (π / 18)
  rw [show 3 * (π / 18) = π / 6 by ring, Real.sin_pi_div_six] at ht
  have h10 : 1 / 6 ≤ sin (π / 18) := by linarith [pow_pos hs 3]
  refine (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hu hl).trans ?_
  rw [show 5 * π / 9 = π / 2 - -(π / 18) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  exact neg_le_neg h10

/-- At a maximizing point, comparing with the rotation towards the normal yields
`sin t · sin (π / 3) ≤ cos t`, hence `cos (2 * t) ≥ -1 / 7`. -/
private theorem angle_le {a t : ℝ} (ha : 2 ≤ 3 * a ^ 2) (ht : 0 ≤ t) (htπ : t ≤ π)
    (hp : 0 < cos t) (hrot : a ^ 2 * cos (t - π / 3) ≤ cos t) :
    t ≤ 5 * π / 18 := by
  have hπ := Real.pi_pos
  have ht2 : t < π / 2 := by
    by_contra! h
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) htπ h
    rw [Real.cos_pi_div_two] at hcos
    exact (not_le.mpr hp) hcos
  have hs := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht htπ)
    (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π / 3 by linarith) (by linarith))
  rw [Real.cos_sub, Real.cos_pi_div_three] at hrot
  have hn : 0 ≤ cos t * (1 / 2) + sin t * sin (π / 3) := by linarith
  have htan : sin t * sin (π / 3) ≤ cos t := by
    linarith only [hrot, mul_le_mul_of_nonneg_right ha hn]
  have hsq := pow_le_pow_left₀ hs htan 2
  rw [mul_pow, Real.sq_sin_pi_div_three] at hsq
  by_contra! h
  have hbad := cos_gap_le (g := 2 * t) (by linarith) (by linarith)
  rw [Real.cos_two_mul] at hbad
  linarith only [hsq, hbad, Real.sin_sq_add_cos_sq t]

private theorem angle_mod {a r d : ℝ} (ha : 2 ≤ 3 * a ^ 2) (hr : 0 ≤ r)
    (hp : 0 < r * cos d)
    (hsub : r * (a ^ 2 * cos (d - π / 3)) ≤ r * cos d)
    (hadd : r * (a ^ 2 * cos (d + π / 3)) ≤ r * cos d) :
    ∃ z : ℤ, |d - z * (2 * π)| ≤ 5 * π / 18 := by
  have hrp : 0 < r := lt_of_le_of_ne hr (by rintro h; rw [← h, zero_mul] at hp; exact lt_irrefl _ hp)
  have hcp := pos_of_mul_pos_right hp hr
  let z : ℤ := round (d / (2 * π))
  let t := d - z * (2 * π)
  have hπ : 0 < 2 * π := by positivity
  have ht : |t| ≤ π := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (d / (2 * π))) hπ.le
    change |d / (2 * π) - (z : ℝ)| * (2 * π) ≤ _ at h
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ, sub_mul, div_mul_cancel₀ _ hπ.ne'] at h
    simpa only [t, show (1 : ℝ) / 2 * (2 * π) = π by ring] using h
  have hc : cos |t| = cos d := by rw [Real.cos_abs, show t = d - z * (2 * π) from rfl,
    Real.cos_sub_int_mul_two_pi]
  refine ⟨z, angle_le ha (abs_nonneg t) ht (by rwa [hc]) ?_⟩
  rw [hc]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, show t - π / 3 = d - π / 3 - z * (2 * π) by unfold t; ring,
      Real.cos_sub_int_mul_two_pi]
    exact (mul_le_mul_iff_right₀ hrp).mp hsub
  · rw [abs_of_nonpos h, show -t - π / 3 = -(d + π / 3 - z * (2 * π)) by unfold t; ring,
      Real.cos_neg, Real.cos_sub_int_mul_two_pi]
    exact (mul_le_mul_iff_right₀ hrp).mp hadd

private theorem proj_gate {v : Fin 3 → ℝ} {r θ : ℝ}
    (hx : v 1 = r * cos θ) (hy : v 2 = r * sin θ) (a u : ℝ) :
    proj u (gates a 0 *ᵥ v) = a * r * cos (u + θ) ∧
    proj u (gates a 1 *ᵥ v) = a * r * cos (u + θ - π / 3) := by
  simp [proj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx, hy, Real.cos_sub, Real.cos_add,
    Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> ring

private theorem proj_rot {v : Fin 3 → ℝ} {r θ : ℝ}
    (hx : v 1 = r * cos θ) (hy : v 2 = r * sin θ) (a u : ℝ) :
    proj u (gates a 1 *ᵥ (gates a 0 *ᵥ v)) = r * (a ^ 2 * cos (u - θ - π / 3)) ∧
    proj u (gates a 0 *ᵥ (gates a 1 *ᵥ v)) = r * (a ^ 2 * cos (u - θ + π / 3)) := by
  simp [proj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx, hy, Real.cos_sub, Real.cos_add,
    Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> ring

/-- Polar support data for the response polygon, allowing repeated points and zero radii.
No sign hypothesis on the damping is needed for the angle estimate, since the two products
of reflections have damping `a ^ 2`. -/
theorem polar_data (a : ℝ) (ha : 2 ≤ 3 * a ^ 2)
    (h : BoundedRealizesN 4 (gates a) (diamond (1 / 2))) :
    ∃ r θ : Fin 4 → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ θ i ∧ θ i < 2 * π) ∧
      (∀ u : ℝ, ∃ i, 0 < r i * cos (u - θ i)) ∧
      (∀ (u : ℝ) (i j : Fin 4), (∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i)) →
        a * r j * cos (u + θ j) ≤ r i * cos (u - θ i) ∧
        a * r j * cos (u + θ j - π / 3) ≤ r i * cos (u - θ i)) ∧
      (∀ (u : ℝ) (i : Fin 4), (∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i)) →
        ∃ z : ℤ, |u - (θ i + z * (2 * π))| ≤ 5 * π / 18) := by
  obtain ⟨v, _, hinv, hp⟩ := (boundedRealizesN_iff_boundedPolygonN _ _ _).mp h
  choose r θ hr hθ hx hy using fun i => polar (v i 1) (v i 2)
  have hv (i : Fin 4) : v i ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have he (u : ℝ) (i : Fin 4) : proj u (v i) = r i * cos (u - θ i) := by
    rw [proj, hx i, hy i, Real.cos_sub]
    ring
  have hpos (u : ℝ) : ∃ i, 0 < r i * cos (u - θ i) := by
    obtain ⟨i, hi⟩ := proj_pos hp u
    exact ⟨i, by rwa [← he]⟩
  have hmax (u : ℝ) (i : Fin 4)
      (hi : ∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i))
      {x : Fin 3 → ℝ} (hxv : x ∈ convexHull ℝ (Set.range v)) :
      proj u x ≤ r i * cos (u - θ i) :=
    proj_le (fun k => (he u k).trans_le (hi k)) hxv
  refine ⟨r, θ, hr, hθ, hpos, ?_, ?_⟩
  · intro u i j hi
    obtain ⟨hA, hB⟩ := proj_gate (hx j) (hy j) a u
    rw [← hA, ← hB]
    exact ⟨hmax u i hi (hinv 0 _ (hv j)), hmax u i hi (hinv 1 _ (hv j))⟩
  · intro u i hi
    obtain ⟨j, hj⟩ := hpos u
    obtain ⟨hBA, hAB⟩ := proj_rot (hx i) (hy i) a u
    have hsub := hmax u i hi (hinv 1 _ (hinv 0 _ (hv i)))
    have hadd := hmax u i hi (hinv 0 _ (hinv 1 _ (hv i)))
    rw [hBA] at hsub
    rw [hAB] at hadd
    obtain ⟨z, hz⟩ := angle_mod ha (hr i) (hj.trans_le (hi j)) hsub hadd
    exact ⟨z, by rwa [← sub_sub]⟩

end

end ObeliskV6.Analysis.Memory.FourStateSupport
