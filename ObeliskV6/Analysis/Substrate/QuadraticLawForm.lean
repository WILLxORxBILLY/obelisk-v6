import ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage

/-!
# The square law is a quadratic gauge: equivalence, parallelogram law, and the converse symmetry

Mathlib. Continues `Analysis.Substrate.BoundarySymmetryAverage`, which leaves open the
equivalence of the square law with the parallelogram law for `N²`, and the converse of the
boundary-symmetry theorem.

Added structure, none of it from `Obelisk/Primitives.lean`: a real vector space `V` and a gauge
`N : V → ℝ`; the law lives on `ℝ × V` with unit `(1, 0)`.

* `law_iff_form`: the planewise square map `(a, u) ↦ (a² + N(u)², 2a u)` is the square of a
  `QuadraticLaw` with unit `(1, 0)` exactly when `N²` is the diagonal of a symmetric bilinear
  form. (One direction is `formLaw`; the other reads the form off the law as
  `B(u, v) = (J.mul (0, u) (0, v)).1`.)
* `parallelogram_of_law`: then `N²` obeys the parallelogram law
  `N(u + v)² + N(u − v)² = 2N(u)² + 2N(v)²`.
* `reflection_isometry`, `transitive_of_form` (**the converse**): if `N² = B(u, u)` with `B`
  positive definite, then the linear maps that keep `N` (reflections of `B`) act transitively on
  `{N = 1}`; each keeps the closed region `{a ≥ N(u)}` of `ℝ × V` and fixes the unit when it acts
  as the identity on the `ℝ` factor (`region_preserved`). So the boundary-symmetry hypothesis is
  also necessary for the square law.
-/

namespace Obelisk.Substrate.QuadraticLawForm

open Obelisk.Substrate

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The square law is a quadratic gauge.** -/
theorem law_iff_form (N : V → ℝ) :
    (∃ J : QuadraticLaw (ℝ × V), J.e = (1, 0) ∧
        ∀ x, J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)) ↔
      ∃ B : LinearMap.BilinForm ℝ V, (∀ u v, B u v = B v u) ∧ ∀ u, N u ^ 2 = B u u := by
  constructor
  · rintro ⟨J, -, hJ⟩
    let f : V → V → ℝ := fun u v => (J.mul (0, u) (0, v)).1
    let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ f
      (fun u u' v => by
        simp only [f]
        rw [show ((0 : ℝ), u + u') = ((0 : ℝ), u) + (0, u') by simp, J.mul_add]; rfl)
      (fun c u v => by
        simp only [f, smul_eq_mul]
        rw [show ((0 : ℝ), c • u) = c • ((0 : ℝ), u) by simp, J.mul_smul]; rfl)
      (fun u v v' => by
        simp only [f]
        rw [show ((0 : ℝ), v + v') = ((0 : ℝ), v) + (0, v') by simp, mul_add_right J];
        rfl)
      (fun c u v => by
        simp only [f, smul_eq_mul]
        rw [show ((0 : ℝ), c • v) = c • ((0 : ℝ), v) by simp, mul_smul_right J]; rfl)
    refine ⟨B, fun u v => ?_, fun u => ?_⟩
    · simp only [B, LinearMap.mk₂_apply, f]; rw [J.mul_comm]
    · simp only [B, LinearMap.mk₂_apply, f]
      rw [hJ]; simp
  · rintro ⟨B, hB, hN⟩
    refine ⟨formLaw B hB, rfl, fun x => ?_⟩
    refine Prod.ext ?_ ?_
    · change x.1 * x.1 + B x.2 x.2 = x.1 ^ 2 + N x.2 ^ 2
      rw [hN]; ring
    · change x.1 • x.2 + x.1 • x.2 = (2 * x.1) • x.2
      rw [mul_smul, two_smul]

/-- **The parallelogram law** for a quadratic gauge. -/
theorem parallelogram_of_form (N : V → ℝ) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ u v, B u v = B v u) (hN : ∀ u, N u ^ 2 = B u u) (u v : V) :
    N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  rw [hN, hN, hN, hN]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hB v u]; ring

theorem parallelogram_of_law (N : V → ℝ) (J : QuadraticLaw (ℝ × V)) (hJe : J.e = (1, 0))
    (hJ : ∀ x, J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)) (u v : V) :
    N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  obtain ⟨B, hB, hN⟩ := (law_iff_form N).1 ⟨J, hJe, hJ⟩
  exact parallelogram_of_form N B hB hN u v

/-! ## The converse: the square law forces the symmetry -/

/-- The reflection of `B` along `w`: `x ↦ x − (2 B(x, w) / B(w, w)) w`. -/
noncomputable def refl (B : LinearMap.BilinForm ℝ V) (w : V) : V →ₗ[ℝ] V where
  toFun x := x - (2 * B x w / B w w) • w
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
    rw [mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul]
    congr 2; ring

theorem reflection_isometry (B : LinearMap.BilinForm ℝ V) (hB : ∀ u v, B u v = B v u) (w : V)
    (hw : B w w ≠ 0) (x : V) : B (refl B w x) (refl B w x) = B x x := by
  simp only [refl, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB w x]
  field_simp
  ring

/-- **The converse**: a quadratic gauge with positive definite form has a transitive group of
`N`-preserving linear maps on `{N = 1}`. -/
theorem transitive_of_form (N : V → ℝ) (hN0 : ∀ u, 0 ≤ N u) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u) (hN : ∀ u, N u ^ 2 = B u u)
    (u v : V) (hu : N u = 1) (hv : N v = 1) :
    ∃ g : V →ₗ[ℝ] V, (∀ x, N (g x) = N x) ∧ g u = v := by
  by_cases huv : u = v
  · exact ⟨LinearMap.id, fun x => rfl, by simp [huv]⟩
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hwpos := hBpos _ hw
    refine ⟨refl B (u - v), fun x => ?_, ?_⟩
    · have h1 := reflection_isometry B hB (u - v) hwpos.ne' x
      rw [← hN, ← hN] at h1
      have := hN0 (refl B (u - v) x)
      have := hN0 x
      nlinarith [sq_nonneg (N (refl B (u - v) x) - N x), sq_nonneg (N (refl B (u - v) x) + N x)]
    · have hBu : B u u = 1 := by rw [← hN, hu]; norm_num
      have hBv : B v v = 1 := by rw [← hN, hv]; norm_num
      have hww : B (u - v) (u - v) = 2 - 2 * B u v := by
        simp only [map_sub, LinearMap.sub_apply]; rw [hB v u, hBu, hBv]; ring
      have huw : B u (u - v) = 1 - B u v := by
        simp only [map_sub]; rw [hBu]
      simp only [refl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [huw, hww]
      have hne : (2 : ℝ) - 2 * B u v ≠ 0 := by rw [← hww]; exact hwpos.ne'
      have h1 : (1 : ℝ) - B u v ≠ 0 := fun h => hne (by linarith)
      rw [show (2 : ℝ) - 2 * B u v = 2 * (1 - B u v) by ring,
        mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), div_self h1, one_smul]
      abel

/-- Each `N`-preserving linear map, acting as the identity on the `ℝ` factor, keeps the closed
region `{a ≥ N(u)}` and fixes the unit `(1, 0)`. -/
theorem region_preserved (N : V → ℝ) (g : V →ₗ[ℝ] V) (hg : ∀ x, N (g x) = N x) (a : ℝ) (x : V) :
    (N x ≤ a ↔ N (g x) ≤ a) ∧ (LinearMap.prodMap LinearMap.id g) ((1 : ℝ), (0 : V)) = (1, 0) := by
  refine ⟨by rw [hg], ?_⟩
  simp

end Obelisk.Substrate.QuadraticLawForm
