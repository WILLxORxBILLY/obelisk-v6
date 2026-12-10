import ObeliskV6.Analysis.Substrate.BoundarySymmetry

/-!
# Boundary symmetry forces the square law: the invariant inner product is derived

Follows `BoundarySymmetry`. That file takes an inner product that the symmetry preserves. Here
the inner product is built by averaging, so it is no longer a hypothesis.

Added structure, none of it from `Obelisk/Primitives.lean`: a finite-dimensional real space `V`,
a gauge `N` on it (positively homogeneous, positive off zero), and a group that acts on `V` by
linear maps, transitively on the level set `{N = 1}`. The closed region is `{(a, u) : a ≥ N(u)}`
in `ℝ × V`, with unit `(1, 0)`; `{N = 1}` is its set of boundary rays.

Proved
- `coordForm`, `coordForm_pos`: a finite-dimensional real space has a positive definite
  symmetric form (the sum of squares of the coordinates in a basis).
- `avgForm`, `avgForm_invariant`, `avgForm_symm`, `avgForm_pos`,
  `exists_invariant_form_of_finite`: for a finite group of linear automorphisms, the sum of a
  positive definite symmetric form over the group is positive definite, symmetric and invariant.
  The proof does not use that the automorphisms preserve the closed region or fix the unit; it
  holds for every finite group of linear automorphisms.
- `haarForm`, `haarForm_invariant`, `haarForm_symm`, `haarForm_pos`,
  `exists_invariant_form_of_compact`: the same for a compact group that acts linearly and
  continuously, with the Haar integral in place of the sum.
- `formLaw`: the law on `ℝ × V` of a symmetric form. `gauge_sq_eq_const_mul_form`: if maps that
  preserve a positive definite form act transitively on `{N = 1}`, then `N²` is a constant
  multiple of the form.
- `exists_quadraticLaw_of_transitive_finite_group`,
  `exists_quadraticLaw_of_transitive_compact_group`: **the boundary-symmetry theorem with the
  inner product discharged.** If a finite group, or a compact group acting continuously, acts
  linearly and transitively on `{N = 1}`, then the planewise square map
  `(a, u) ↦ (a² + N(u)², 2a u)` is the square of a `QuadraticLaw` on `ℝ × V` with unit `(1, 0)`.

The hypothesis that remains is the symmetry: a compact (or finite) group acts linearly and
transitively on the boundary rays. The rival `l1PlanewiseSquare` of `PrimitivesBridge`
(`no_bilinear_mul_for_l1PlanewiseSquare`) shows it cannot be dropped: its gauge
`|u₁| + |u₂|` has a symmetry group of order 8, which is not transitive on `{N = 1}`.

A finite group is transitive on `{N = 1}` only when that set is finite, so the finite statement
has content only when `V` has dimension at most 1. The compact statement is the one for
dimension 2 and higher (the circle of meridians).

Not proved here: that the group of all linear automorphisms of the closed region that fix the
unit is compact. With that, "compact" would follow from "preserves the closed region and fixes
the unit", and transitivity would be the only hypothesis.
-/

namespace Obelisk.Substrate

open MeasureTheory

noncomputable section

/-! ### A positive definite form on a finite-dimensional space -/

section Coord

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The sum of squares of the coordinates in a basis, as a bilinear form. -/
def coordForm : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ
    (fun u v => ∑ i, (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v i)
    (fun u u' v => by simp [add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm])

theorem coordForm_apply (u v : E) :
    coordForm u v = ∑ i, (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v i := rfl

theorem coordForm_symm (u v : E) : coordForm u v = coordForm v u := by
  simp only [coordForm_apply, mul_comm]

theorem coordForm_pos (u : E) (hu : u ≠ 0) : 0 < coordForm u u := by
  rw [coordForm_apply]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      0 ≤ (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr u i :=
    fun i _ => mul_self_nonneg _
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hu
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
    apply (Module.finBasis ℝ E).repr.injective
    ext i
    simpa using hz i (Finset.mem_univ i)

end Coord

/-! ### The sum over a finite group -/

section Finite

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype G]

/-- The sum of a bilinear form over a finite group of linear automorphisms. -/
def avgForm (B : LinearMap.BilinForm ℝ E) : LinearMap.BilinForm ℝ E :=
  ∑ g : G, B.compl₁₂ ((g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) ((g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)

theorem avgForm_apply (B : LinearMap.BilinForm ℝ E) (u v : E) :
    avgForm G B u v = ∑ g : G, B ((g : E ≃ₗ[ℝ] E) u) ((g : E ≃ₗ[ℝ] E) v) := by
  simp [avgForm, LinearMap.sum_apply]

/-- **The sum over the group is invariant under the group.** -/
theorem avgForm_invariant (B : LinearMap.BilinForm ℝ E) (h : E ≃ₗ[ℝ] E) (hh : h ∈ G) (u v : E) :
    avgForm G B (h u) (h v) = avgForm G B u v := by
  rw [avgForm_apply, avgForm_apply]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : G)) _ _ (fun g => rfl)

theorem avgForm_symm (B : LinearMap.BilinForm ℝ E) (hB : ∀ u v, B u v = B v u) (u v : E) :
    avgForm G B u v = avgForm G B v u := by
  rw [avgForm_apply, avgForm_apply]
  exact Finset.sum_congr rfl (fun g _ => hB _ _)

theorem avgForm_pos (B : LinearMap.BilinForm ℝ E) (hB : ∀ u, u ≠ 0 → 0 < B u u) (u : E)
    (hu : u ≠ 0) : 0 < avgForm G B u u := by
  rw [avgForm_apply]
  refine Finset.sum_pos (fun g _ => hB _ ?_) ⟨1, Finset.mem_univ _⟩
  intro h0
  exact hu ((g : E ≃ₗ[ℝ] E).injective (by simpa using h0))

/-- A finite group of linear automorphisms of a finite-dimensional real space preserves a
positive definite symmetric form. -/
theorem exists_invariant_form_of_finite [FiniteDimensional ℝ E] :
    ∃ B : LinearMap.BilinForm ℝ E, (∀ u v, B u v = B v u) ∧ (∀ u, u ≠ 0 → 0 < B u u) ∧
      ∀ g ∈ G, ∀ u v, B ((g : E ≃ₗ[ℝ] E) u) (g v) = B u v :=
  ⟨avgForm G coordForm, avgForm_symm G _ coordForm_symm, avgForm_pos G _ coordForm_pos,
    fun g hg u v => avgForm_invariant G _ g hg u v⟩

end Finite

/-! ### The Haar integral over a compact group -/

section Compact

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : G →* (E →ₗ[ℝ] E)) (B : LinearMap.BilinForm ℝ E)

/-- The function that is integrated. -/
def haarIntegrand (u v : E) (g : G) : ℝ := B (ρ g⁻¹ u) (ρ g⁻¹ v)

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem haarIntegrand_continuous (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v))
    (u v : E) : Continuous (haarIntegrand ρ B u v) :=
  (hcont u v).comp continuous_inv

theorem haarIntegrand_integrable (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v))
    (u v : E) : Integrable (haarIntegrand ρ B u v) (Measure.haar : Measure G) :=
  (haarIntegrand_continuous ρ B hcont u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The Haar integral of a bilinear form over a compact group that acts linearly. -/
def haarForm (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v)) :
    LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v => ∫ g, haarIntegrand ρ B u v g ∂(Measure.haar : Measure G))
    (fun u u' v => by
      rw [← integral_add (haarIntegrand_integrable ρ B hcont u v)
        (haarIntegrand_integrable ρ B hcont u' v)]
      simp [haarIntegrand])
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp [haarIntegrand])
    (fun u v v' => by
      rw [← integral_add (haarIntegrand_integrable ρ B hcont u v)
        (haarIntegrand_integrable ρ B hcont u v')]
      simp [haarIntegrand])
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp [haarIntegrand])

theorem haarForm_apply (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v)) (u v : E) :
    haarForm ρ B hcont u v = ∫ g, haarIntegrand ρ B u v g ∂(Measure.haar : Measure G) := rfl

/-- **The Haar integral is invariant under the group.** -/
theorem haarForm_invariant (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v)) (h : G)
    (u v : E) : haarForm ρ B hcont (ρ h u) (ρ h v) = haarForm ρ B hcont u v := by
  rw [haarForm_apply, haarForm_apply,
    ← integral_mul_left_eq_self (haarIntegrand ρ B u v) h⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp [haarIntegrand, mul_inv_rev, map_mul]

theorem haarForm_symm (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v))
    (hB : ∀ u v, B u v = B v u) (u v : E) : haarForm ρ B hcont u v = haarForm ρ B hcont v u := by
  rw [haarForm_apply, haarForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact hB _ _

theorem haarForm_pos (hcont : ∀ u v, Continuous fun g : G => B (ρ g u) (ρ g v))
    (hB : ∀ u, u ≠ 0 → 0 < B u u) (u : E) (hu : u ≠ 0) : 0 < haarForm ρ B hcont u u := by
  have hpos : ∀ g : G, 0 < haarIntegrand ρ B u u g := by
    intro g
    refine hB _ (fun h0 => hu ?_)
    have h2 : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h1 : ρ g (ρ g⁻¹ u) = u := by
      calc ρ g (ρ g⁻¹ u) = (ρ g * ρ g⁻¹) u := rfl
        _ = u := by rw [h2]; rfl
    rw [← h1, h0, map_zero]
  rw [haarForm_apply, integral_pos_iff_support_of_nonneg (fun g => (hpos g).le)
    (haarIntegrand_integrable ρ B hcont u u)]
  have hs : Function.support (haarIntegrand ρ B u u) = Set.univ :=
    Set.eq_univ_of_forall fun g => (hpos g).ne'
  rw [hs]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

/-- A compact group that acts linearly and continuously on a finite-dimensional real space
preserves a positive definite symmetric form. Continuity is asked of every coordinate:
`g ↦ f (ρ g u)` is continuous for every linear functional `f` and every `u`. -/
theorem exists_invariant_form_of_compact [FiniteDimensional ℝ E]
    (hρ : ∀ (f : E →ₗ[ℝ] ℝ) (u : E), Continuous fun g : G => f (ρ g u)) :
    ∃ B : LinearMap.BilinForm ℝ E, (∀ u v, B u v = B v u) ∧ (∀ u, u ≠ 0 → 0 < B u u) ∧
      ∀ (g : G) (u v : E), B (ρ g u) (ρ g v) = B u v := by
  have hcont : ∀ u v : E, Continuous fun g : G => coordForm (ρ g u) (ρ g v) := by
    intro u v
    simp only [coordForm_apply]
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact (hρ ((Module.finBasis ℝ E).coord i) u).mul (hρ ((Module.finBasis ℝ E).coord i) v)
  exact ⟨haarForm ρ coordForm hcont, haarForm_symm ρ _ hcont coordForm_symm,
    haarForm_pos ρ _ hcont coordForm_pos, haarForm_invariant ρ _ hcont⟩

end Compact

/-! ### The law of a symmetric form, and the boundary-symmetry theorem -/

section Law

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The law on `ℝ × V` with coefficient form `B`. -/
def formLaw (B : LinearMap.BilinForm ℝ V) (hB : ∀ u v, B u v = B v u) : QuadraticLaw (ℝ × V) where
  mul x y := (x.1 * y.1 + B x.2 y.2, x.1 • y.2 + y.1 • x.2)
  e := (1, 0)
  mul_e x := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  mul_comm x y := by
    refine Prod.ext ?_ ?_
    · change x.1 * y.1 + B x.2 y.2 = y.1 * x.1 + B y.2 x.2
      rw [hB x.2 y.2]
      ring
    · change x.1 • y.2 + y.1 • x.2 = y.1 • x.2 + x.1 • y.2
      exact add_comm _ _
  mul_add x y z := by
    refine Prod.ext ?_ ?_
    · change (x.1 + y.1) * z.1 + B (x.2 + y.2) z.2 =
        (x.1 * z.1 + B x.2 z.2) + (y.1 * z.1 + B y.2 z.2)
      rw [map_add, LinearMap.add_apply]
      ring
    · change (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2) =
        (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
      module
  mul_smul a x y := by
    refine Prod.ext ?_ ?_
    · change (a * x.1) * y.1 + B (a • x.2) y.2 = a * (x.1 * y.1 + B x.2 y.2)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · change (a * x.1) • y.2 + y.1 • (a • x.2) = a • (x.1 • y.2 + y.1 • x.2)
      module
  trace := LinearMap.fst ℝ ℝ V
  trace_e := rfl
  norm x := x.1 ^ 2 - B x.2 x.2
  square x := by
    rw [two_nsmul]
    refine Prod.ext ?_ ?_
    · change x.1 * x.1 + B x.2 x.2 = (x.1 * x.1 + x.1 * x.1) - (x.1 ^ 2 - B x.2 x.2) * 1
      ring
    · change x.1 • x.2 + x.1 • x.2 = (x.1 • x.2 + x.1 • x.2) - (x.1 ^ 2 - B x.2 x.2) • (0 : V)
      simp

/-- If linear maps that preserve a positive definite form `B` act transitively on the level set
`{N = 1}` of a positively homogeneous, positive gauge `N`, then `N²` is a constant multiple of
`B`. -/
theorem gauge_sq_eq_const_mul_form (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    (B : LinearMap.BilinForm ℝ V) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (G : Set (V →ₗ[ℝ] V)) (hinv : ∀ g ∈ G, ∀ u, B (g u) (g u) = B u u)
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g ∈ G, g u = v) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, N u ^ 2 = c * B u u := by
  have h0 : N (0 : V) = 0 := by simpa using hhom 0 0 le_rfl
  by_cases hV : ∀ u : V, u = 0
  · refine ⟨1, one_pos, fun u => ?_⟩
    rw [hV u, h0]
    simp
  · push Not at hV
    obtain ⟨u0, hu0⟩ := hV
    have hN0 := hpos u0 hu0
    have hNw0 : N ((N u0)⁻¹ • u0) = 1 := by
      rw [hhom _ _ (inv_nonneg.mpr hN0.le)]
      exact inv_mul_cancel₀ hN0.ne'
    have hw0ne : (N u0)⁻¹ • u0 ≠ 0 := by
      intro h
      rw [h, h0] at hNw0
      exact zero_ne_one hNw0
    have hρ : 0 < B ((N u0)⁻¹ • u0) ((N u0)⁻¹ • u0) := hBpos _ hw0ne
    refine ⟨(B ((N u0)⁻¹ • u0) ((N u0)⁻¹ • u0))⁻¹, inv_pos.mpr hρ, fun u => ?_⟩
    by_cases hu : u = 0
    · rw [hu, h0]
      simp
    · have hNu := hpos u hu
      have hNw : N ((N u)⁻¹ • u) = 1 := by
        rw [hhom _ _ (inv_nonneg.mpr hNu.le)]
        exact inv_mul_cancel₀ hNu.ne'
      obtain ⟨g, hg, hgw⟩ := htrans _ _ hNw0 hNw
      have hform : B ((N u)⁻¹ • u) ((N u)⁻¹ • u) = B ((N u0)⁻¹ • u0) ((N u0)⁻¹ • u0) := by
        rw [← hgw, hinv g hg]
      rw [← hform]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hBu : 0 < B u u := hBpos u hu
      field_simp

/-- The boundary-symmetry theorem for maps that preserve a positive definite symmetric form. -/
theorem exists_quadraticLaw_of_transitive_form_isometries (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    (B : LinearMap.BilinForm ℝ V) (hBsymm : ∀ u v, B u v = B v u)
    (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (G : Set (V →ₗ[ℝ] V)) (hinv : ∀ g ∈ G, ∀ u, B (g u) (g u) = B u u)
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g ∈ G, g u = v) :
    ∃ J : QuadraticLaw (ℝ × V), J.e = (1, 0) ∧
      ∀ x, J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2) := by
  obtain ⟨c, _, hc⟩ := gauge_sq_eq_const_mul_form N hhom hpos B hBpos G hinv htrans
  refine ⟨formLaw (c • B) (fun u v => by simp [hBsymm u v]), rfl, fun x => ?_⟩
  refine Prod.ext ?_ ?_
  · change x.1 * x.1 + (c • B) x.2 x.2 = x.1 ^ 2 + N x.2 ^ 2
    rw [hc x.2]
    simp
    ring
  · change x.1 • x.2 + x.1 • x.2 = (2 * x.1) • x.2
    module

/-- **Boundary symmetry forces the square law: finite group.** `V` is a finite-dimensional real
space and `N` a positively homogeneous, positive gauge on it. If a finite group of linear
automorphisms of `V` acts transitively on `{N = 1}` (the boundary rays of the closed region
`{a ≥ N(u)}` in `ℝ × V`), then the planewise square map of `N` is the square of a
`QuadraticLaw` on `ℝ × V` with unit `(1, 0)`.

No inner product is assumed. The one hypothesis that remains is the symmetry `htrans`. -/
theorem exists_quadraticLaw_of_transitive_finite_group [FiniteDimensional ℝ V] (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    (G : Subgroup (V ≃ₗ[ℝ] V)) [Fintype G]
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g ∈ G, (g : V ≃ₗ[ℝ] V) u = v) :
    ∃ J : QuadraticLaw (ℝ × V), J.e = (1, 0) ∧
      ∀ x, J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2) := by
  obtain ⟨B, hBsymm, hBpos, hBinv⟩ := exists_invariant_form_of_finite G
  refine exists_quadraticLaw_of_transitive_form_isometries N hhom hpos B hBsymm hBpos
    {f | ∃ g ∈ G, f = ((g : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)} ?_ ?_
  · rintro f ⟨g, hg, rfl⟩ u
    exact hBinv g hg u u
  · intro u v hu hv
    obtain ⟨g, hg, hguv⟩ := htrans u v hu hv
    exact ⟨_, ⟨g, hg, rfl⟩, hguv⟩

/-- **Boundary symmetry forces the square law: compact group.** `V` is a finite-dimensional
real space and `N` a positively homogeneous, positive gauge on it. If a compact group acts on
`V` linearly and continuously, and transitively on `{N = 1}` (the boundary rays of the closed
region `{a ≥ N(u)}` in `ℝ × V`), then the planewise square map of `N` is the square of a
`QuadraticLaw` on `ℝ × V` with unit `(1, 0)`.

No inner product is assumed: it is the Haar integral of the sum of squares of coordinates. The
hypothesis that remains is the symmetry: `ρ`, its continuity `hρ` and `htrans`. It cannot be
dropped (`no_bilinear_mul_for_l1PlanewiseSquare`). Not proved here: that the group of all linear
automorphisms of the closed region that fix the unit is such a compact group. -/
theorem exists_quadraticLaw_of_transitive_compact_group [FiniteDimensional ℝ V] (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ : G →* (V →ₗ[ℝ] V))
    (hρ : ∀ (f : V →ₗ[ℝ] ℝ) (u : V), Continuous fun g : G => f (ρ g u))
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g : G, ρ g u = v) :
    ∃ J : QuadraticLaw (ℝ × V), J.e = (1, 0) ∧
      ∀ x, J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2) := by
  obtain ⟨B, hBsymm, hBpos, hBinv⟩ := exists_invariant_form_of_compact ρ hρ
  refine exists_quadraticLaw_of_transitive_form_isometries N hhom hpos B hBsymm hBpos
    (Set.range ρ) ?_ ?_
  · rintro f ⟨g, rfl⟩ u
    exact hBinv g u u
  · intro u v hu hv
    obtain ⟨g, hguv⟩ := htrans u v hu hv
    exact ⟨_, ⟨g, rfl⟩, hguv⟩

end Law

end

end Obelisk.Substrate
