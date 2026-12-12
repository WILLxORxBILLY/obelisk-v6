import Mathlib
import ObeliskV6.Analysis.Memory.FourStateSixty
import ObeliskV6.Analysis.Memory.ContractedPolygon

/-!
# Scale-free necessity and the complete `60°` hidden-state ladder (`3a² ≤ 1`, `3a² ≤ 2`)

Mathlib, over `ℝ`. Extends `FourStateSixty` (`BoundedRealizesN 4 (gates a) (diamond (1/2)) ↔
3a² ≤ 2`) and joins `FourStateSquareSixty.gates` to `ContractedPolygon.gram_triangle_bound` and
`FourStateOperationalBound.symmetric_ladder`.

1. **Holonomy and memory invariant (`gates_holonomy`, `gates_memory_invariant`).**
   `B_a A_a` and `A_a B_a` are damped `±60°` rotations of factor `a²`, with memory invariant
   `𝓘 = 2a²(1 + cos(π/3)) = 3a²`.
2. **Scale-free four-state necessity and unit-circle rotated-square attainment
   (`four_state_sixty_polygon_bound`, `rotatedSquare_attains`, `four_state_sixty_cutoff_iff`).**
   Polar support bounds via `FourStateAngles.of_polar_data` prove
   `InvariantPolygonN 4 (gates a) (diamond l) → 3a² ≤ 2` for every `0 ≤ a` and `l ≠ 0` with no
   `[−1, 1]²` readout restriction. Rotating the axis diamond `D = conv{±e₁, ±e₂}` by `−π/24`
   (`−7.5°`) gives a bounded four-state operational realisation for every `0 ≤ a` (`3a² ≤ 2`) and
   `0 ≤ l` (`2l² ≤ 1`), yielding the sharp operational equivalence up to `l = 1/√2`.
3. **Sharp three-state cutoff (`rotatedTriangle_attains`, `three_state_sixty_bound`,
   `three_state_sixty_iff`, `sixty_index_ladder`).**
   The unit-circle equilateral triangle at angles `45°, 165°, −75°` lies in `[−1, 1]²`, holds
   `diamond l` for `|l| ≤ 1/2`, and carries `gates a` via column-stochastic tables with entries
   `1/3` and `(1 ± √3 a)/3` whenever `0 ≤ a` and `3a² ≤ 1`. Conversely,
   `ContractedPolygon.gram_triangle_bound` proves `RealizesN 3 (gates a) (diamond l) → 3a² ≤ 1`
   for any `0 ≤ a` and `l ≠ 0` without assuming bounded response coordinates, completing the
   `m = 6` memory ladder across `n ≤ 2`, `n = 3`, `n = 4`, and `n ≥ 5`.
-/

namespace ObeliskV6.Analysis.Memory.FourStateSixtyCutoff

open Finset Matrix Real
open ObeliskV6.Analysis.Memory.FourStatePolygon
open ObeliskV6.Analysis.Memory.FourStateOperationalBound
open ObeliskV6.Analysis.Memory.FourStateOperationalBridge
open ObeliskV6.Analysis.Memory.FourStateSquareSixty

noncomputable section

/-! ## 1. Holonomy (`±60°` damped rotation) and memory invariant (`𝓘 = 3a²`) -/

/-- `B_a A_a` and `A_a B_a` are damped rotations by `+60°` and `−60°` on the response plane. -/
theorem gates_holonomy (a : ℝ) :
    gates a 1 * gates a 0 =
      !![1, 0, 0; 0, a ^ 2 * (1 / 2), -(a ^ 2 * (√3 / 2));
         0, a ^ 2 * (√3 / 2), a ^ 2 * (1 / 2)] ∧
    gates a 0 * gates a 1 =
      !![1, 0, 0; 0, a ^ 2 * (1 / 2), a ^ 2 * (√3 / 2);
         0, -(a ^ 2 * (√3 / 2)), a ^ 2 * (1 / 2)] := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gates, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)

/-- Memory invariant of the `60°` reflection pair: `𝓘 = 2a²(1 + cos(π/3)) = 3a²`. -/
theorem gates_memory_invariant (a : ℝ) :
    2 * a ^ 2 * (1 + Real.cos (Real.pi / 3)) = 3 * a ^ 2 := by
  rw [Real.cos_pi_div_three]; ring

/-! ## 2. Scale-free four-state necessity (`3a² ≤ 2`) for arbitrary `l ≠ 0` -/

private theorem polar_coord (x y : ℝ) :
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

private def supProj (u : ℝ) (v : Fin 3 → ℝ) : ℝ := cos u * v 1 + sin u * v 2

private theorem supProj_le {v : Fin 4 → Fin 3 → ℝ} {u M : ℝ} (h : ∀ i, supProj u (v i) ≤ M)
    {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (Set.range v)) : supProj u x ≤ M := by
  obtain ⟨w, hw, hw1, rfl⟩ := (mem_hull_iff v x).mp hx
  calc _ = ∑ i, w i * supProj u (v i) := by
        simp only [supProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem supProj_pos {v : Fin 4 → Fin 3 → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hp : ∀ i, diamond l i ∈ convexHull ℝ (Set.range v)) (u : ℝ) :
    ∃ i, 0 < supProj u (v i) := by
  by_contra! h
  have h0 := supProj_le h (hp 0)
  have h1 := supProj_le h (hp 1)
  have h2 := supProj_le h (hp 2)
  have h3 := supProj_le h (hp 3)
  simp [diamond, supProj] at h0 h1 h2 h3
  have hlc : cos u * l = 0 := by linarith
  have hls : sin u * l = 0 := by linarith
  have hc : cos u = 0 := (mul_eq_zero.mp hlc).resolve_right hl
  have hs : sin u = 0 := (mul_eq_zero.mp hls).resolve_right hl
  have he := Real.sin_sq_add_cos_sq u
  norm_num [hc, hs] at he

private theorem cos_hundred_le {g : ℝ} (hl : 5 * π / 9 ≤ g) (hu : g ≤ π) :
    cos g ≤ -(1 / 6 : ℝ) := by
  have hp := Real.pi_pos
  have hs : 0 < sin (π / 18) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht := Real.sin_three_mul (π / 18)
  rw [show 3 * (π / 18) = π / 6 by ring, Real.sin_pi_div_six] at ht
  have h10 : 1 / 6 ≤ sin (π / 18) := by linarith [pow_pos hs 3]
  refine (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hu hl).trans ?_
  rw [show 5 * π / 9 = π / 2 - -(π / 18) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  exact neg_le_neg h10

private theorem support_angle_le {a t : ℝ} (ha : 2 ≤ 3 * a ^ 2) (ht : 0 ≤ t) (htπ : t ≤ π)
    (hp : 0 < cos t) (hrot : a ^ 2 * cos (t - π / 3) ≤ cos t) :
    t ≤ 5 * π / 18 := by
  have hπ := Real.pi_pos
  have hs := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht htπ)
    (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π / 3 by linarith) (by linarith))
  rw [Real.cos_sub, Real.cos_pi_div_three] at hrot
  have hn : 0 ≤ cos t * (1 / 2) + sin t * sin (π / 3) := by linarith
  have htan : sin t * sin (π / 3) ≤ cos t := by
    linarith only [hrot, mul_le_mul_of_nonneg_right ha hn]
  have hsq := pow_le_pow_left₀ hs htan 2
  rw [mul_pow, Real.sq_sin_pi_div_three] at hsq
  by_contra! h
  have hbad := cos_hundred_le (g := 2 * t) (by linarith) (by
    have ht2 : t < π / 2 := by
      by_contra! hge
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) htπ hge
      rw [Real.cos_pi_div_two] at hcos
      exact (not_le.mpr hp) hcos
    linarith)
  rw [Real.cos_two_mul] at hbad
  linarith only [hsq, hbad, Real.sin_sq_add_cos_sq t]

private theorem support_angle_mod {a r d : ℝ} (ha : 2 ≤ 3 * a ^ 2) (hr : 0 ≤ r)
    (hp : 0 < r * cos d)
    (hsub : r * (a ^ 2 * cos (d - π / 3)) ≤ r * cos d)
    (hadd : r * (a ^ 2 * cos (d + π / 3)) ≤ r * cos d) :
    ∃ z : ℤ, |d - z * (2 * π)| ≤ 5 * π / 18 := by
  have hrp : 0 < r := lt_of_le_of_ne hr (by rintro rfl; rw [zero_mul] at hp; exact lt_irrefl _ hp)
  have hcp := pos_of_mul_pos_right hp hr
  let z : ℤ := round (d / (2 * π))
  let t := d - z * (2 * π)
  have hπ : 0 < 2 * π := by positivity
  have ht : |t| ≤ π := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (d / (2 * π))) hπ.le
    change |d / (2 * π) - (z : ℝ)| * (2 * π) ≤ _ at h
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ, sub_mul, div_mul_cancel₀ _ hπ.ne'] at h
    simpa only [t, show (1 : ℝ) / 2 * (2 * π) = π by ring] using h
  have hc : cos |t| = cos d := by
    rw [Real.cos_abs, show t = d - z * (2 * π) from rfl, Real.cos_sub_int_mul_two_pi]
  refine ⟨z, support_angle_le ha (abs_nonneg t) ht (by rwa [hc]) ?_⟩
  rw [hc]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, show t - π / 3 = d - π / 3 - z * (2 * π) by unfold t; ring,
      Real.cos_sub_int_mul_two_pi]
    exact (mul_le_mul_iff_right₀ hrp).mp hsub
  · rw [abs_of_nonpos h, show -t - π / 3 = -(d + π / 3 - z * (2 * π)) by unfold t; ring,
      Real.cos_neg, Real.cos_sub_int_mul_two_pi]
    exact (mul_le_mul_iff_right₀ hrp).mp hadd

/-- **Universal scale-free `4`-state polygon necessity (`3a² ≤ 2`):** any `4`-vertex invariant
polygon `InvariantPolygonN 4 (gates a) (diamond l)` (`0 ≤ a`, `l ≠ 0`) obeys `3a² ≤ 2` without
requiring bounded readout `[−1, 1]²`. -/
theorem four_state_sixty_polygon_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
    (hpoly : InvariantPolygonN 4 (gates a) (diamond l)) : 3 * a ^ 2 ≤ 2 := by
  rcases le_total (3 * a ^ 2) 2 with hle | hge
  · exact hle
  obtain ⟨v, _, hinv, hp⟩ := hpoly
  choose r θ hr hθ hx hy using fun i => polar_coord (v i 1) (v i 2)
  have hv (i : Fin 4) : v i ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have he (u : ℝ) (i : Fin 4) : supProj u (v i) = r i * cos (u - θ i) := by
    rw [supProj, hx i, hy i, Real.cos_sub]; ring
  have hpos (u : ℝ) : ∃ i, 0 < r i * cos (u - θ i) := by
    obtain ⟨i, hi⟩ := supProj_pos hl hp u
    exact ⟨i, by rwa [← he]⟩
  have hmax (u : ℝ) (i : Fin 4)
      (hi : ∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i))
      {x : Fin 3 → ℝ} (hxv : x ∈ convexHull ℝ (Set.range v)) :
      supProj u x ≤ r i * cos (u - θ i) :=
    supProj_le (fun k => (he u k).trans_le (hi k)) hxv
  apply FourStateAngles.of_polar_data a ha0 r θ hr hθ hpos
  · intro u i j hi
    have hA : supProj u (gates a 0 *ᵥ v j) = a * r j * cos (u + θ j) := by
      simp [supProj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx j, hy j, Real.cos_add]
      ring
    have hB : supProj u (gates a 1 *ᵥ v j) = a * r j * cos (u + θ j - π / 3) := by
      simp [supProj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx j, hy j, Real.cos_sub,
        Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    rw [← hA, ← hB]
    exact ⟨hmax u i hi (hinv 0 _ (hv j)), hmax u i hi (hinv 1 _ (hv j))⟩
  · intro u i hi
    obtain ⟨j, hj⟩ := hpos u
    have hBA : supProj u (gates a 1 *ᵥ (gates a 0 *ᵥ v i)) =
        r i * (a ^ 2 * cos (u - θ i - π / 3)) := by
      simp [supProj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx i, hy i, Real.cos_sub,
        Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hAB : supProj u (gates a 0 *ᵥ (gates a 1 *ᵥ v i)) =
        r i * (a ^ 2 * cos (u - θ i + π / 3)) := by
      simp [supProj, gates, mulVec, dotProduct, Fin.sum_univ_succ, hx i, hy i, Real.cos_sub,
        Real.cos_add, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hsub := hmax u i hi (hinv 1 _ (hinv 0 _ (hv i)))
    have hadd := hmax u i hi (hinv 0 _ (hinv 1 _ (hv i)))
    rw [hBA] at hsub
    rw [hAB] at hadd
    obtain ⟨z, hz⟩ := support_angle_mod hge (hr i) (hj.trans_le (hi j)) hsub hadd
    exact ⟨z, by rwa [← sub_sub]⟩

/-- **Unrestricted `4`-state hidden-Markov necessity (`3a² ≤ 2`):** any `RealizesN 4 (gates a)
(diamond l)` (`0 ≤ a`, `l ≠ 0`) obeys `3a² ≤ 2` without bounded readout. -/
theorem four_state_sixty_realizes_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
    (h : RealizesN 4 (gates a) (diamond l)) : 3 * a ^ 2 ≤ 2 :=
  four_state_sixty_polygon_bound ha0 hl ((realizesN_iff_polygonN 4 _ _).mp h)

/-- Above `3a² > 2`, no unrestricted hidden-Markov realisation `RealizesN n (gates a) (diamond l)`
exists for any `n ≤ 4` (`0 ≤ a`, `l ≠ 0`). -/
theorem five_states_needed_unrestricted {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
    (ha_gt : 2 < 3 * a ^ 2) :
    ∀ n ≤ 4, ¬ RealizesN n (gates a) (diamond l) := by
  intro n hn hr
  obtain ⟨v, hv0, hinv, hp⟩ := (realizesN_iff_polygonN n (gates a) (diamond l)).mp hr
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨μ, -, hμ1, -⟩ := (mem_hull_iff v _).mp (hp 0)
    simp at hμ1
  · let pad : Fin 4 → Fin n := fun j => ⟨min j.val (n - 1), by omega⟩
    let v4 : Fin 4 → Fin 3 → ℝ := fun j => v (pad j)
    have hrange : Set.range v4 = Set.range v := by
      ext x; constructor
      · rintro ⟨j, rfl⟩; exact ⟨pad j, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k.val, by omega⟩, ?_⟩
        dsimp [v4, pad]; congr 1; ext; dsimp; omega
    have hpoly4 : InvariantPolygonN 4 (gates a) (diamond l) :=
      ⟨v4, fun j => hv0 (pad j), fun c x hx => by rw [hrange] at hx ⊢; exact hinv c x hx,
        fun s => by rw [hrange]; exact hp s⟩
    exact not_lt_of_ge (four_state_sixty_polygon_bound ha0 hl hpoly4) ha_gt

/-! ## 3. Exact `π/12` and `π/24` trigonometric identities and unit-circle constructions -/

/-- `cos(π/12) = cos(15°)` and `sin(π/12) = sin(15°)`. -/
def c12 : ℝ := Real.cos (Real.pi / 12)
def s12 : ℝ := Real.sin (Real.pi / 12)

/-- `cos(π/24) = cos(7.5°)` and `sin(π/24) = sin(7.5°)`. -/
def c24 : ℝ := Real.cos (Real.pi / 24)
def s24 : ℝ := Real.sin (Real.pi / 24)

theorem c12_pos : 0 < c12 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem s12_pos : 0 < s12 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem c24_pos : 0 < c24 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem s24_pos : 0 < s24 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem c12_sq_add_s12_sq : c12 ^ 2 + s12 ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem two_s12_c12 : 2 * s12 * c12 = 1 / 2 := by
  unfold s12 c12
  rw [← Real.sin_two_mul, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]

theorem c24_sq_add_s24_sq : c24 ^ 2 + s24 ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem c12_eq_c24_s24 : c12 = c24 ^ 2 - s24 ^ 2 := by
  unfold c12 c24 s24
  rw [show Real.pi / 12 = 2 * (Real.pi / 24) by ring, Real.cos_two_mul']

theorem s12_eq_c24_s24 : s12 = 2 * s24 * c24 := by
  unfold s12 c24 s24
  rw [show Real.pi / 12 = 2 * (Real.pi / 24) by ring, Real.sin_two_mul]

theorem c12_add_s12_sq : (c12 + s12) ^ 2 = 3 / 2 := by
  nlinarith [c12_sq_add_s12_sq, two_s12_c12]

theorem half_c12_sub_s12 : (1 / 2 : ℝ) * c12 - (√3 / 2) * s12 = s12 := by
  have hc : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have hs : √3 / 2 = Real.sin (Real.pi / 3) := Real.sin_pi_div_three.symm
  rw [hc, hs]
  unfold c12 s12
  rw [← Real.cos_add, show Real.pi / 3 + Real.pi / 12 = Real.pi / 2 - Real.pi / 12 by ring,
    Real.cos_pi_div_two_sub]

theorem s3_c12_add_half_s12 : (√3 / 2) * c12 + (1 / 2 : ℝ) * s12 = c12 := by
  have hc : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have hs : √3 / 2 = Real.sin (Real.pi / 3) := Real.sin_pi_div_three.symm
  rw [hc, hs]
  unfold c12 s12
  have hcomm : Real.sin (Real.pi / 3) * Real.cos (Real.pi / 12) +
      Real.cos (Real.pi / 3) * Real.sin (Real.pi / 12) =
      Real.sin (Real.pi / 3 + Real.pi / 12) := (Real.sin_add _ _).symm
  rw [hcomm, show Real.pi / 3 + Real.pi / 12 = Real.pi / 2 - Real.pi / 12 by ring,
    Real.sin_pi_div_two_sub]

private theorem sqrt3_mul_c12 : √3 * c12 = 2 * c12 - s12 := by
  linarith [s3_c12_add_half_s12]

private theorem sqrt3_mul_s12 : √3 * s12 = c12 - 2 * s12 := by
  linarith [half_c12_sub_s12]

/-! ### Unit-circle rotated square `P = R_{−π/24} D` (`3a² ≤ 2`, `2l² ≤ 1`) -/

/-- Readout matrix of the unit-circle rotated square `P = R_{−π/24} D`:
vertices `(c24, −s24), (s24, c24), (−c24, s24), (−s24, −c24)`. -/
def rotSqW : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 1, 1, 1; c24, s24, -c24, -s24; -s24, c24, s24, -c24]

theorem rotSqW_bounded : BoundedReadout rotSqW := by
  intro j
  have hc : |c24| ≤ 1 := Real.abs_cos_le_one _
  have hs : |s24| ≤ 1 := Real.abs_sin_le_one _
  fin_cases j <;> simp [rotSqW, hc, hs]

/-- Column-stochastic transition table carrying `A_a` on `rotSqW` for `3a² ≤ 2`. -/
def rotSqTA (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := (1 - a * (c12 + s12)) / 2
  !![a * c12 + r, a * s12, r, 0;
     a * s12, r, 0, a * c12 + r;
     r, 0, a * c12 + r, a * s12;
     0, a * c12 + r, a * s12, r]

/-- Column-stochastic transition table carrying `B_a` on `rotSqW` for `3a² ≤ 2`. -/
def rotSqTB (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := (1 - a * (c12 + s12)) / 2
  !![a * s12 + r, a * c12, r, 0;
     a * c12, r, 0, a * s12 + r;
     r, 0, a * s12 + r, a * c12;
     0, a * s12 + r, a * c12, r]

/-- Preparation matrix preparing `diamond l` on `rotSqW` for `0 ≤ l` and `2l² ≤ 1`. -/
def rotSqP (l : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := (1 - l * (c24 + s24)) / 2
  !![l * c24 + r, r, 0, l * s24;
     l * s24, 0, l * c24 + r, r;
     r, l * c24 + r, l * s24, 0;
     0, l * s24, r, l * c24 + r]

theorem rotSqTA_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2) : ColStoch (rotSqTA a) := by
  have hc0 := c12_pos.le
  have hs0 := s12_pos.le
  have hsq : (a * (c12 + s12)) ^ 2 ≤ 1 := by rw [mul_pow, c12_add_s12_sq]; linarith
  have hle1 : a * (c12 + s12) ≤ 1 := by nlinarith [mul_nonneg ha0 (add_nonneg hc0 hs0)]
  have hr : 0 ≤ (1 - a * (c12 + s12)) / 2 := by linarith
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rotSqTA] <;> nlinarith
  · fin_cases j <;> simp [rotSqTA, Fin.sum_univ_four] <;> ring

theorem rotSqTB_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2) : ColStoch (rotSqTB a) := by
  have hc0 := c12_pos.le
  have hs0 := s12_pos.le
  have hsq : (a * (c12 + s12)) ^ 2 ≤ 1 := by rw [mul_pow, c12_add_s12_sq]; linarith
  have hle1 : a * (c12 + s12) ≤ 1 := by nlinarith [mul_nonneg ha0 (add_nonneg hc0 hs0)]
  have hr : 0 ≤ (1 - a * (c12 + s12)) / 2 := by linarith
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rotSqTB] <;> nlinarith
  · fin_cases j <;> simp [rotSqTB, Fin.sum_univ_four] <;> ring

theorem rotSqP_colStoch {l : ℝ} (hl0 : 0 ≤ l) (hl : 2 * l ^ 2 ≤ 1) : ColStoch (rotSqP l) := by
  have hc0 := c24_pos.le
  have hs0 := s24_pos.le
  have hcs_sq : (c24 + s24) ^ 2 ≤ 2 := by nlinarith [c24_sq_add_s24_sq, sq_nonneg (c24 - s24)]
  have hsq : (l * (c24 + s24)) ^ 2 ≤ 1 := by rw [mul_pow]; nlinarith [sq_nonneg l]
  have hle1 : l * (c24 + s24) ≤ 1 := by nlinarith [mul_nonneg hl0 (add_nonneg hc0 hs0)]
  have hr : 0 ≤ (1 - l * (c24 + s24)) / 2 := by linarith
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rotSqP] <;> nlinarith
  · fin_cases j <;> simp [rotSqP, Fin.sum_univ_four] <;> ring

theorem rotSq_carries_A (a : ℝ) : rotSqW * rotSqTA a = gates a 0 * rotSqW := by
  have h1 : c12 * c24 + s12 * s24 = c24 := by
    rw [c12_eq_c24_s24, s12_eq_c24_s24]; linear_combination c24 * c24_sq_add_s24_sq
  have h2 : -(c12 * s24) + s12 * c24 = s24 := by
    rw [c12_eq_c24_s24, s12_eq_c24_s24]; linear_combination s24 * c24_sq_add_s24_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotSqW, rotSqTA, gates, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  all_goals
    first
    | linear_combination
    | linear_combination a * h1
    | linear_combination -(a * h1)
    | linear_combination a * h2
    | linear_combination -(a * h2)

theorem rotSq_carries_B (a : ℝ) : rotSqW * rotSqTB a = gates a 1 * rotSqW := by
  have h1 : c12 * c24 + s12 * s24 = c24 := by
    rw [c12_eq_c24_s24, s12_eq_c24_s24]; linear_combination c24 * c24_sq_add_s24_sq
  have h2 : -(c12 * s24) + s12 * c24 = s24 := by
    rw [c12_eq_c24_s24, s12_eq_c24_s24]; linear_combination s24 * c24_sq_add_s24_sq
  have b0x : s12 * c24 + c12 * s24 = c24 / 2 - √3 / 2 * s24 := by
    calc s12 * c24 + c12 * s24
        = ((1 / 2 : ℝ) * c12 - (√3 / 2) * s12) * c24 +
            ((√3 / 2) * c12 + (1 / 2 : ℝ) * s12) * s24 := by
          rw [half_c12_sub_s12, s3_c12_add_half_s12]
      _ = (1 / 2 : ℝ) * (c12 * c24 + s12 * s24) - (√3 / 2) * (-(c12 * s24) + s12 * c24) := by ring
      _ = c24 / 2 - √3 / 2 * s24 := by rw [h1, h2]; ring
  have b0z : -(s12 * s24) + c12 * c24 = √3 / 2 * c24 + s24 / 2 := by
    calc -(s12 * s24) + c12 * c24
        = -(((1 / 2 : ℝ) * c12 - (√3 / 2) * s12) * s24) +
            ((√3 / 2) * c12 + (1 / 2 : ℝ) * s12) * c24 := by
          rw [half_c12_sub_s12, s3_c12_add_half_s12]
      _ = (√3 / 2) * (c12 * c24 + s12 * s24) + (1 / 2 : ℝ) * (-(c12 * s24) + s12 * c24) := by ring
      _ = √3 / 2 * c24 + s24 / 2 := by rw [h1, h2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotSqW, rotSqTB, gates, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  all_goals
    first
    | linear_combination
    | linear_combination a * b0x
    | linear_combination -(a * b0x)
    | linear_combination a * b0z
    | linear_combination -(a * b0z)

theorem rotSq_prep (l : ℝ) : rotSqW * rotSqP l = diamondMat l := by
  have hcs := c24_sq_add_s24_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotSqW, rotSqP, diamondMat, diamond, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals
    first
    | linear_combination
    | linear_combination l * hcs
    | linear_combination -(l * hcs)

/-- Explicit unit-circle rotated-square four-state operational model (`P = R_{−π/24} D`). -/
def rotatedSquareModel (a l : ℝ) : Model :=
  ⟨rotSqW, ![rotSqTA a, rotSqTB a], rotSqP l⟩

/-- **Unit-circle rotated-square attainment (`3a² ≤ 2`, `2l² ≤ 1`):** for `0 ≤ a`, `3a² ≤ 2`,
`0 ≤ l`, and `2l² ≤ 1` (up to `l = 1/√2`), `rotatedSquareModel a l` matches `gates a` on every
finite word and `BoundedRealizesN 4 (gates a) (diamond l)` holds. -/
theorem rotatedSquare_attains {a l : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2)
    (hl0 : 0 ≤ l) (hl : 2 * l ^ 2 ≤ 1) :
    BoundedOperational4 (gates a) (diamondMat l) (rotatedSquareModel a l) ∧
      (∀ w : List (Fin 2),
        (rotatedSquareModel a l).record w = gword (gates a) w * diamondMat l) ∧
      BoundedRealizesN 4 (gates a) (diamond l) := by
  have hWT : ∀ c : Fin 2, (rotatedSquareModel a l).W * (rotatedSquareModel a l).T c =
      gates a c * (rotatedSquareModel a l).W := by
    intro c; fin_cases c
    · exact rotSq_carries_A a
    · exact rotSq_carries_B a
  have hrec : ∀ w : List (Fin 2),
      (rotatedSquareModel a l).record w = gword (gates a) w * diamondMat l := by
    intro w
    rw [record_eq_gates (rotatedSquareModel a l) (gates a) hWT w]
    change gword (gates a) w * (rotSqW * rotSqP l) = _
    rw [rotSq_prep l]
  have hT : ∀ c : Fin 2, ColStoch ((rotatedSquareModel a l).T c) := by
    intro c; fin_cases c
    · exact rotSqTA_colStoch ha0 ha
    · exact rotSqTB_colStoch ha0 ha
  have hP : ColStoch (rotSqP l) := rotSqP_colStoch hl0 hl
  refine ⟨⟨rotSqW_bounded, hT, hP, fun w _ => hrec w⟩, hrec,
    ⟨rotSqW, ![rotSqTA a, rotSqTB a], rotSqW_bounded, hT, hWT, fun s => ?_⟩⟩
  refine ⟨fun j => rotSqP l j s, fun j => hP.1 j s, hP.2 s, ?_⟩
  funext r
  have := congrFun (congrFun (rotSq_prep l) r) s
  simpa [diamondMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- **Sharp `4`-state operational cutoff for every contrast `0 < l` with `2l² ≤ 1`:**
extends `FourStateSixty.operational_iff` (`l = 1/2`) to the full inscribed-disk range
`0 < l ≤ 1/√2`, and equates bounded operational models with unrestricted `RealizesN 4`. -/
theorem four_state_sixty_cutoff_iff {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : 0 < l) (hl : 2 * l ^ 2 ≤ 1) :
    ((∃ M : Model, BoundedOperational4 (gates a) (diamondMat l) M) ↔ 3 * a ^ 2 ≤ 2) ∧
      (BoundedRealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 2) ∧
      (RealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 2) := by
  have hreal : RealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 2 :=
    ⟨four_state_sixty_realizes_bound ha0 hl0.ne', fun ha =>
      boundedRealizesN_to_realizesN (rotatedSquare_attains ha0 ha hl0.le hl).2.2⟩
  have hbnd : BoundedRealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 2 :=
    ⟨fun h => hreal.mp (boundedRealizesN_to_realizesN h),
      fun ha => (rotatedSquare_attains ha0 ha hl0.le hl).2.2⟩
  obtain ⟨h1, h2⟩ := diamond_operational_iff_polygon (gates a) l hl0.ne'
  have hop : (∃ M : Model, BoundedOperational4 (gates a) (diamondMat l) M) ↔ 3 * a ^ 2 ≤ 2 :=
    h1.trans (h2.trans ((boundedRealizesN_iff_boundedPolygonN 4 _ _).symm.trans hbnd))
  exact ⟨hop, hbnd, hreal⟩

/-! ## 4. Three-state rotated-triangle attainment (`3a² ≤ 1`) and unrestricted necessity -/

/-- Readout matrix of the unit-circle equilateral triangle at `45°, 165°, −75°`:
vertices `(c12 − s12, c12 − s12)`, `(−c12, s12)`, `(s12, −c12)`. -/
def rotTriW : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; c12 - s12, -c12, s12; c12 - s12, s12, -c12]

theorem rotTriW_bounded : BoundedReadout rotTriW := by
  have hc0 := c12_pos.le
  have hs0 := s12_pos.le
  have hc1 : |c12| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |s12| ≤ 1 := Real.abs_sin_le_one _
  have hcs : |c12 - s12| ≤ 1 := by
    rw [abs_le] at hc1 hs1 ⊢
    constructor <;> linarith
  intro j
  fin_cases j <;> simp [rotTriW, hc1, hs1, hcs]

/-- Three-state column-stochastic table carrying `A_a` on `rotTriW` for `0 ≤ a` and `3a² ≤ 1`. -/
def rotTriTA (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := √3 * a / 3
  !![1 / 3, 1 / 3 - d, 1 / 3 + d;
     1 / 3 - d, 1 / 3 + d, 1 / 3;
     1 / 3 + d, 1 / 3, 1 / 3 - d]

/-- Three-state column-stochastic table carrying `B_a` on `rotTriW` for `0 ≤ a` and `3a² ≤ 1`. -/
def rotTriTB (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := √3 * a / 3
  !![1 / 3 + d, 1 / 3 - d, 1 / 3;
     1 / 3 - d, 1 / 3, 1 / 3 + d;
     1 / 3, 1 / 3 + d, 1 / 3 - d]

theorem rotTriTA_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1) : ColStoch (rotTriTA a) := by
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hd0 : 0 ≤ √3 * a := mul_nonneg hs3.le ha0
  have hd1 : √3 * a ≤ 1 := by
    have : (√3 * a) ^ 2 ≤ 1 := by rw [mul_pow, r3]; linarith
    nlinarith
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rotTriTA] <;> linarith
  · fin_cases j <;> simp [rotTriTA, Fin.sum_univ_three] <;> ring

theorem rotTriTB_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1) : ColStoch (rotTriTB a) := by
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hd0 : 0 ≤ √3 * a := mul_nonneg hs3.le ha0
  have hd1 : √3 * a ≤ 1 := by
    have : (√3 * a) ^ 2 ≤ 1 := by rw [mul_pow, r3]; linarith
    nlinarith
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [rotTriTB] <;> linarith
  · fin_cases j <;> simp [rotTriTB, Fin.sum_univ_three] <;> ring

theorem rotTri_carries_A (a : ℝ) : rotTriW * rotTriTA a = gates a 0 * rotTriW := by
  have ec := sqrt3_mul_c12
  have es := sqrt3_mul_s12
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotTriW, rotTriTA, gates, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    nlinarith only [congrArg (a * ·) ec, congrArg (a * ·) es]

theorem rotTri_carries_B (a : ℝ) : rotTriW * rotTriTB a = gates a 1 * rotTriW := by
  have ec := sqrt3_mul_c12
  have es := sqrt3_mul_s12
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotTriW, rotTriTB, gates, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    nlinarith only [congrArg (a * ·) ec, congrArg (a * ·) es]

/-- **Bounded three-state attainment (`3a² ≤ 1`):** for `0 ≤ a`, `3a² ≤ 1`, and `|l| ≤ 1/2`,
the unit-circle equilateral triangle `rotTriW` carries `gates a` and holds `diamond l`. -/
theorem rotatedTriangle_attains {a l : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1)
    (hl : |l| ≤ 1 / 2) :
    BoundedRealizesN 3 (gates a) (diamond l) := by
  have hbnd := rotTriW_bounded
  have hTA := rotTriTA_colStoch ha0 ha
  have hTB := rotTriTB_colStoch ha0 ha
  refine ⟨rotTriW, ![rotTriTA a, rotTriTB a], hbnd,
    fun c => by fin_cases c <;> simp [hTA, hTB],
    fun c => by fin_cases c <;> simp [rotTri_carries_A, rotTri_carries_B],
    fun s => ?_⟩
  let x : ℝ := diamond l s 1
  let y : ℝ := diamond l s 2
  have hxy : |x| ≤ 1 / 2 ∧ |y| ≤ 1 / 2 := by
    fin_cases s <;> simp [x, y, diamond] <;> linarith
  refine ⟨fun j => (1 + 2 * (rotTriW 1 j * x + rotTriW 2 j * y)) / 3, fun j => ?_, ?_, ?_⟩
  · dsimp only
    have hj := hbnd j
    have h1 : |rotTriW 1 j * x| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |rotTriW 1 j| * |x| ≤ 1 * (1 / 2) :=
            mul_le_mul hj.2.1 hxy.1 (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have h2 : |rotTriW 2 j * y| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |rotTriW 2 j| * |y| ≤ 1 * (1 / 2) :=
            mul_le_mul hj.2.2 hxy.2 (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have hx_lo := (abs_le.mp h1).1
    have hy_lo := (abs_le.mp h2).1
    have hor : x = 0 ∨ y = 0 := by fin_cases s <;> simp [x, y, diamond]
    rcases hor with hx0 | hy0
    · rw [hx0, mul_zero, zero_add]; linarith
    · rw [hy0, mul_zero, add_zero]; linarith
  · simp [Fin.sum_univ_three, rotTriW]; ring
  · have hcs := c12_sq_add_s12_sq
    have h2sc := two_s12_c12
    have hd0 : diamond l s 0 = 1 := by fin_cases s <;> rfl
    ext r; fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotTriW, hd0]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotTriW]
      change _ = x
      nlinarith only [congrArg (x * ·) hcs, congrArg (x * ·) h2sc,
        congrArg (y * ·) hcs, congrArg (y * ·) h2sc]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotTriW]
      change _ = y
      nlinarith only [congrArg (x * ·) hcs, congrArg (x * ·) h2sc,
        congrArg (y * ·) hcs, congrArg (y * ·) h2sc]

private theorem quot_norm_id (u00 u01 u02 u10 u11 u12 u20 u21 u22 : ℝ)
    (ru0 : u00 + u01 + u02 = 1) (ru1 : u10 + u11 + u12 = 1) (ru2 : u20 + u21 + u22 = 1)
    (tU : u00 + u11 + u22 = 1) :
    ((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21)) - 1) / 2 =
      ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) ^ 2 +
        (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) ^ 2 -
        (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) ^ 2 := by
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, r3]
  linear_combination ((5*u00 - u01 - u02 + 10*u10 - 8*u11 - 2*u12 + 22*u20 + 10*u21 + 4*u22 - 1)/18) / 2 * ru0 +
    (-(6*u00 - 12*u01 + u10 - 5*u11 + u12 - 10*u20 - 22*u21 - 4*u22 + 3)/18) / 2 * ru1 +
    (-(18*u00 + 12*u01 + 12*u10 + 18*u11 + u20 + u21 - 5*u22 - 31)/18) / 2 * ru2 +
    ((u00 + u11 + u22 - 1)/2) / 2 * tU

private theorem quot_dot_id
    (u00 u01 u02 u10 u11 u12 u20 u21 u22 v00 v01 v02 v10 v11 v12 v20 v21 v22 : ℝ)
    (ru0 : u00 + u01 + u02 = 1) (ru1 : u10 + u11 + u12 = 1) (ru2 : u20 + u21 + u22 = 1)
    (rv0 : v00 + v01 + v02 = 1) (rv1 : v10 + v11 + v12 = 1) (rv2 : v20 + v21 + v22 = 1)
    (tU : u00 + u11 + u22 = 1) :
    ((u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 +
        u20 * v02 + u21 * v12 + u22 * v22) - 1) / 2 =
      ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) *
          ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6) +
        (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) *
          (√3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) -
        (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) *
          (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) := by
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have g : ((u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 +
      u20 * v02 + u21 * v12 + u22 * v22) - 1) / 2 =
      ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) *
        ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6) +
      √3 ^ 2 * (((u00 - u02 - u11 + u12 - u20 + u21) / 6) *
          ((v00 - v02 - v11 + v12 - v20 + v21) / 6) -
        ((u01 - u02 - u10 + u12 + u20 - u21) / 6) *
          ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) := by
    rw [r3]
    linear_combination ((2*v00 - v01 - v02 + 5*v10 - 4*v11 - v12 + 11*v20 + 5*v21 + 2*v22)/36) * ru0 +
      (-(4*v00 - 5*v01 + v02 + v10 - 2*v11 + v12 - 5*v20 - 11*v21 - 2*v22)/36) * ru1 +
      (-(4*v00 + v01 - 5*v02 - 5*v10 - 2*v11 - 11*v12 + v20 + v21 - 2*v22)/36) * ru2 +
      ((2*v00 - v01 - v02 - 3*v10 - 3*v12 + v20 + v21 + 4*v22)/12) * tU +
      ((u00 + u10 + u20)/6) * rv0 + ((u00 + u01 + 2*u11 - u20)/6) * rv1 +
      (-(2*u00 + u01 + u10 + 2*u11 - 3)/6) * rv2
  rw [g]; ring

private theorem three_state_gram_core (a : ℝ) (ha_half : 1 / 2 < a) (ha1 : a ≤ 1)
    (u00 u01 u02 u10 u11 u12 u20 u21 u22 v00 v01 v02 v10 v11 v12 v20 v21 v22 : ℝ)
    (hu00 : 0 ≤ u00) (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02)
    (hu10 : 0 ≤ u10) (hu11 : 0 ≤ u11) (hu12 : 0 ≤ u12)
    (hu20 : 0 ≤ u20) (hu21 : 0 ≤ u21) (hu22 : 0 ≤ u22)
    (hv00 : 0 ≤ v00) (hv01 : 0 ≤ v01) (hv02 : 0 ≤ v02)
    (hv10 : 0 ≤ v10) (hv11 : 0 ≤ v11) (hv12 : 0 ≤ v12)
    (hv20 : 0 ≤ v20) (hv21 : 0 ≤ v21) (hv22 : 0 ≤ v22)
    (ru0 : u00 + u01 + u02 = 1) (ru1 : u10 + u11 + u12 = 1) (ru2 : u20 + u21 + u22 = 1)
    (rv0 : v00 + v01 + v02 = 1) (rv1 : v10 + v11 + v12 = 1) (rv2 : v20 + v21 + v22 = 1)
    (htU' : u00 + u11 + u22 = 1) (htV' : v00 + v11 + v22 = 1)
    (htUU' : ((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21)) - 1) / 2 = a ^ 2)
    (htVV' : ((v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21)) - 1) / 2 = a ^ 2)
    (htUV' : ((u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 +
        u20 * v02 + u21 * v12 + u22 * v22) - 1) / 2 = a ^ 2 / 2) :
    3 * a ^ 2 ≤ 1 := by
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu2 : (1 / 2 : ℝ) ^ 2 + √(a ^ 2 - 1 / 4) ^ 2 = a ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]; ring
  have hP_eq : ContractedPolygon.normSq
      ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6,
       √3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) =
      ContractedPolygon.normSq (a, (0 : ℝ)) +
        (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) ^ 2 := by
    have fid := quot_norm_id u00 u01 u02 u10 u11 u12 u20 u21 u22 ru0 ru1 ru2 htU'
    have hp_norm : ContractedPolygon.normSq (a, (0 : ℝ)) = a ^ 2 := by
      simp [ContractedPolygon.normSq]
    rw [hp_norm, ← htUU', fid]
    simp only [ContractedPolygon.normSq]
    ring
  have hQ_eq : ContractedPolygon.normSq
      ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6,
       √3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) =
      ContractedPolygon.normSq (a / 2, a * √3 / 2) +
        (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) ^ 2 := by
    have fid := quot_norm_id v00 v01 v02 v10 v11 v12 v20 v21 v22 rv0 rv1 rv2 htV'
    have hq_norm : ContractedPolygon.normSq (a / 2, a * √3 / 2) = a ^ 2 := by
      simp only [ContractedPolygon.normSq]
      linear_combination (a ^ 2 / 4) * r3
    rw [hq_norm, ← htVV', fid]
    simp only [ContractedPolygon.normSq]
    ring
  have hPQ_eq : ContractedPolygon.dot
      ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6,
       √3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6))
      ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6,
       √3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) =
      ContractedPolygon.dot (a, (0 : ℝ)) (a / 2, a * √3 / 2) +
        (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) *
        (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) := by
    have fid := quot_dot_id u00 u01 u02 u10 u11 u12 u20 u21 u22
      v00 v01 v02 v10 v11 v12 v20 v21 v22 ru0 ru1 ru2 rv0 rv1 rv2 htU'
    have hpq_dot : ContractedPolygon.dot (a, (0 : ℝ)) (a / 2, a * √3 / 2) = a ^ 2 / 2 := by
      simp only [ContractedPolygon.dot]; ring
    rw [hpq_dot, ← htUV', fid]
    simp only [ContractedPolygon.dot]
    ring
  have hdisj := ContractedPolygon.gram_triangle_bound
    ((1 / 2 : ℝ), √3 / 2) ((1 / 2 : ℝ), -(√3 / 2)) ((-1 : ℝ), (0 : ℝ))
    ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6,
     √3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6))
    ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6,
     √3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6))
    (a, (0 : ℝ)) (a / 2, a * √3 / 2)
    ((u00 + u12 + u21) / 3) ((u02 + u11 + u20) / 3) ((u01 + u10 + u22) / 3)
    ((v00 + v12 + v21) / 3) ((v02 + v11 + v20) / 3) ((v01 + v10 + v22) / 3)
    a a (√(a ^ 2 - 1 / 4)) (√(a ^ 2 - 1 / 4))
    (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6))
    (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6))
    (by ring) (by ring)
    (by simp only [ContractedPolygon.normSq]; linear_combination (1 / 4 : ℝ) * r3)
    (by simp only [ContractedPolygon.normSq]; linear_combination (1 / 4 : ℝ) * r3)
    (by simp only [ContractedPolygon.normSq]; norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by ext <;> simp only [ContractedPolygon.bary, ContractedPolygon.add,
          ContractedPolygon.scale] <;> ring)
    (by ext <;> simp only [ContractedPolygon.bary, ContractedPolygon.add,
          ContractedPolygon.scale] <;> ring)
    (by simp only [ContractedPolygon.cross]
        have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
        have ha_pos : 0 < a := by linarith
        have : 0 < a * (a * √3 / 2) := by positivity
        linarith)
    hP_eq hQ_eq hPQ_eq ha_half ha_half ha1 ha1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hu2 hu2
    (by simp only [ContractedPolygon.normSq]; ring)
    (by simp only [ContractedPolygon.normSq]; linear_combination (a ^ 2 / 4) * r3)
  have hpq_dot : ContractedPolygon.dot (a, (0 : ℝ)) (a / 2, a * √3 / 2) = a ^ 2 / 2 := by
    simp only [ContractedPolygon.dot]; ring
  rw [hpq_dot] at hdisj
  rcases hdisj with h1 | h2
  · linarith only [h1, hu2]
  · have hcu : ContractedPolygon.cornerUpper (√(a ^ 2 - 1 / 4)) (√(a ^ 2 - 1 / 4)) =
        -1 / 4 + (√3 / 2) * √(a ^ 2 - 1 / 4) + a ^ 2 / 2 := by
      have hs3_def : ContractedPolygon.s3 = √3 / 2 := rfl
      unfold ContractedPolygon.cornerUpper
      rw [hs3_def]
      linear_combination (1 / 2 : ℝ) * hu2 - (1 / 16 : ℝ) * r3 +
        (√(a ^ 2 - 1 / 4) ^ 2 / 4) * r3
    have hsu : √3 * √(a ^ 2 - 1 / 4) ≤ 1 / 2 := by linarith only [h2, hcu]
    have hsu2 : (√3 * √(a ^ 2 - 1 / 4)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h0 : 0 ≤ √3 * √(a ^ 2 - 1 / 4) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [h0, hsu]
    have hsq : a ^ 2 - 1 / 4 = √(a ^ 2 - 1 / 4) ^ 2 := by linarith only [hu2]
    rw [mul_pow, r3, ← hsq] at hsu2
    linarith only [hsu2]

/-- **Unrestricted three-state (`n = 3`) necessity (`3a² ≤ 1`):** any `RealizesN 3 (gates a)
(diamond l)` (`0 ≤ a`, `l ≠ 0`) forces `3a² ≤ 1` without assuming bounded readout or `a ≤ 1`. -/
theorem three_state_sixty_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
    (h : RealizesN 3 (gates a) (diamond l)) : 3 * a ^ 2 ≤ 1 := by
  by_cases ha_half : a ≤ 1 / 2
  · nlinarith
  push Not at ha_half
  have ha1 : a ≤ 1 := by
    by_contra! hgt1
    exact five_states_needed_unrestricted ha0 hl (by nlinarith) 3 (by decide) h
  obtain ⟨W, T, -, hT0, hT1, hWT, hp⟩ := h
  have hW : W.det ≠ 0 := det_ne_zero_of_holds l hl W fun i => by
    obtain ⟨μ, -, -, hμ⟩ := hp i; exact ⟨μ, hμ⟩
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have cyc : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, (W⁻¹ * N * W).trace = N.trace := fun N => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
  have r3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have eU : T 0 = W⁻¹ * gates a 0 * W := conj_of_intertwine W (T 0) _ hW (hWT 0)
  have eV : T 1 = W⁻¹ * gates a 1 * W := conj_of_intertwine W (T 1) _ hW (hWT 1)
  have tU : (T 0).trace = 1 := by
    rw [eU, cyc]; simp [gates, Matrix.trace, Fin.sum_univ_three]
  have tV : (T 1).trace = 1 := by
    rw [eV, cyc]; simp [gates, Matrix.trace, Fin.sum_univ_three]; ring
  have tUU : (T 0 * T 0).trace = 1 + 2 * a ^ 2 := by
    have hmul : T 0 * T 0 = W⁻¹ * (gates a 0 * gates a 0) * W := by
      rw [eU]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [hmul, cyc]; simp [gates, Matrix.trace, Fin.sum_univ_three]; ring
  have tVV : (T 1 * T 1).trace = 1 + 2 * a ^ 2 := by
    have hmul : T 1 * T 1 = W⁻¹ * (gates a 1 * gates a 1) * W := by
      rw [eV]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [hmul, cyc]; simp [gates, Matrix.trace, Fin.sum_univ_three]
    linear_combination (a ^ 2 / 2) * r3
  have tUV : (T 0 * T 1).trace = 1 + a ^ 2 := by
    have hmul : T 0 * T 1 = W⁻¹ * (gates a 0 * gates a 1) * W := by
      rw [eU, eV]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [hmul, cyc]; simp [gates, Matrix.trace, Fin.sum_univ_three]; ring
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply] at tU tV tUU tVV tUV
  exact three_state_gram_core a ha_half ha1
    (T 0 0 0) (T 0 1 0) (T 0 2 0) (T 0 0 1) (T 0 1 1) (T 0 2 1) (T 0 0 2) (T 0 1 2) (T 0 2 2)
    (T 1 0 0) (T 1 1 0) (T 1 2 0) (T 1 0 1) (T 1 1 1) (T 1 2 1) (T 1 0 2) (T 1 1 2) (T 1 2 2)
    (hT0 0 0 0) (hT0 0 1 0) (hT0 0 2 0) (hT0 0 0 1) (hT0 0 1 1) (hT0 0 2 1) (hT0 0 0 2) (hT0 0 1 2) (hT0 0 2 2)
    (hT0 1 0 0) (hT0 1 1 0) (hT0 1 2 0) (hT0 1 0 1) (hT0 1 1 1) (hT0 1 2 1) (hT0 1 0 2) (hT0 1 1 2) (hT0 1 2 2)
    (by simpa [Fin.sum_univ_three] using hT1 0 0)
    (by simpa [Fin.sum_univ_three] using hT1 0 1)
    (by simpa [Fin.sum_univ_three] using hT1 0 2)
    (by simpa [Fin.sum_univ_three] using hT1 1 0)
    (by simpa [Fin.sum_univ_three] using hT1 1 1)
    (by simpa [Fin.sum_univ_three] using hT1 1 2)
    tU tV (by linarith) (by linarith) (by linarith)

/-- **Sharp three-state equivalence (`3a² ≤ 1`):** for `0 ≤ a` and `0 < |l| ≤ 1/2`, both bounded
and unrestricted three-state realisations exist if and only if `3a² ≤ 1`. -/
theorem three_state_sixty_iff {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : l ≠ 0) (hl : |l| ≤ 1 / 2) :
    (BoundedRealizesN 3 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 1) ∧
      (RealizesN 3 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 1) := by
  have hr : RealizesN 3 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 1 :=
    ⟨three_state_sixty_bound ha0 hl0,
      fun ha => boundedRealizesN_to_realizesN (rotatedTriangle_attains ha0 ha hl)⟩
  exact ⟨⟨fun hb => hr.mp (boundedRealizesN_to_realizesN hb),
    fun ha => rotatedTriangle_attains ha0 ha hl⟩, hr⟩

/-- **The `60°` (`m = 6`) reflection pair on the index ladder** (companion to
`FourStateOperationalBound.symmetric_ladder` at `90°`, `m = 4`): for `0 ≤ a` and `0 < l ≤ 1/2`,
`𝓘 = 3a²`, `n ≤ 2` never realises the pair, `n = 3` realises it iff `𝓘 ≤ 4 cos²(π/3) = 1`,
`n = 4` realises it (both operationally on the `56` short-word probabilities and unrestricted)
iff `𝓘 ≤ 4 cos²(π/4) = 2`, and `n ≥ 5` is required whenever `3a² > 2`. -/
theorem sixty_index_ladder {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : 0 < l) (hl1 : l ≤ 1 / 2) :
    2 * a ^ 2 * (1 + Real.cos (Real.pi / 3)) = 3 * a ^ 2 ∧
      (∀ n ≤ 2, ¬ RealizesN n (gates a) (diamond l)) ∧
      (BoundedRealizesN 3 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
      (RealizesN 3 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
      ((∃ M : Model, BoundedOperational4 (gates a) (diamondMat l) M) ↔
        3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) ∧
      (BoundedRealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) ∧
      (RealizesN 4 (gates a) (diamond l) ↔ 3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) := by
  have hl_abs : |l| ≤ 1 / 2 := by rw [abs_of_pos hl0]; exact hl1
  have hl_sq : 2 * l ^ 2 ≤ 1 := by nlinarith
  have hc3 : 4 * Real.cos (Real.pi / 3) ^ 2 = 1 := by rw [Real.cos_pi_div_three]; norm_num
  have hc4 : 4 * Real.cos (Real.pi / 4) ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hb3, hr3⟩ := three_state_sixty_iff ha0 hl0.ne' hl_abs
  obtain ⟨hop4, hb4, hr4⟩ := four_state_sixty_cutoff_iff ha0 hl0 hl_sq
  refine ⟨gates_memory_invariant a, fun n hn hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, -, -, -, -, -, hp⟩ := hr
    have h3 : 3 ≤ n := three_le_of_holds l hl0.ne' W fun i =>
      let ⟨μ, _, _, hμ⟩ := hp i; ⟨μ, hμ⟩
    omega
  · rwa [hc3]
  · rwa [hc3]
  · rwa [hc4]
  · rwa [hc4]
  · rwa [hc4]

end

end ObeliskV6.Analysis.Memory.FourStateSixtyCutoff
