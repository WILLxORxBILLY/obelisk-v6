import ObeliskV6.Analysis.Substrate.Quadratic

/-!
# Boundary symmetry forces the square law, given an invariant inner product

Added structure, none of it from `Obelisk/Primitives.lean`: a real inner product space `V`, a
gauge `N` on it (positively homogeneous, positive off zero), and a set `G` of linear maps of `V`
that preserve the norm and act transitively on the level set `{N = 1}`. The convex cone is
`{(a, u) : a ≥ N(u)}` in `ℝ × V`, with unit `(1, 0)`; `{N = 1}` is its set of boundary rays.

Results
- `gauge_eq_const_mul_norm`: under these hypotheses `N` is a constant multiple of the norm.
- `exists_quadraticLaw_of_transitive_isometries`: so the planewise square map
  `(a, u) ↦ (a² + N(u)², 2a u)` is the square of a `QuadraticLaw` on `ℝ × V` (`innerLaw`).

This is half of the statement `OPEN.md` names. The other half is not proved here: that the
linear automorphisms of a closed pointed convex cone that fix an interior point preserve some
inner product (the stabiliser is compact; average over it). Here that is a hypothesis: `G`
preserves the given norm. The rival `l1PlanewiseSquare` of `PrimitivesBridge` shows the
symmetry hypothesis cannot be dropped.
-/

namespace Obelisk.Substrate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The planewise square map of a gauge `N` on `V`, on `ℝ × V`: `(a, u) ↦ (a² + N(u)², 2a u)`.
In each plane spanned by `(1, 0)` and `(0, u)` it is the square of the two-dimensional law whose
idempotents lie on the two boundary rays of the convex cone `{a ≥ N(u)}`. -/
def gaugeSquare (N : V → ℝ) (x : ℝ × V) : ℝ × V := (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)

/-- The law on `ℝ × V` with coefficient form `c² ⟪u, v⟫`. -/
def innerLaw (c : ℝ) : QuadraticLaw (ℝ × V) where
  mul x y := (x.1 * y.1 + c ^ 2 * inner ℝ x.2 y.2, x.1 • y.2 + y.1 • x.2)
  e := (1, 0)
  mul_e x := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  mul_comm x y := by
    refine Prod.ext ?_ ?_
    · change x.1 * y.1 + c ^ 2 * inner ℝ x.2 y.2 = y.1 * x.1 + c ^ 2 * inner ℝ y.2 x.2
      rw [real_inner_comm x.2 y.2]
      ring
    · change x.1 • y.2 + y.1 • x.2 = y.1 • x.2 + x.1 • y.2
      exact add_comm _ _
  mul_add x y z := by
    refine Prod.ext ?_ ?_
    · change (x.1 + y.1) * z.1 + c ^ 2 * inner ℝ (x.2 + y.2) z.2 =
        (x.1 * z.1 + c ^ 2 * inner ℝ x.2 z.2) + (y.1 * z.1 + c ^ 2 * inner ℝ y.2 z.2)
      rw [inner_add_left]
      ring
    · change (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2) =
        (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
      module
  mul_smul a x y := by
    refine Prod.ext ?_ ?_
    · change (a * x.1) * y.1 + c ^ 2 * inner ℝ (a • x.2) y.2 =
        a * (x.1 * y.1 + c ^ 2 * inner ℝ x.2 y.2)
      rw [real_inner_smul_left]
      ring
    · change (a * x.1) • y.2 + y.1 • (a • x.2) = a • (x.1 • y.2 + y.1 • x.2)
      module
  trace := LinearMap.fst ℝ ℝ V
  trace_e := rfl
  norm x := x.1 ^ 2 - c ^ 2 * inner ℝ x.2 x.2
  square x := by
    rw [two_nsmul]
    refine Prod.ext ?_ ?_
    · change x.1 * x.1 + c ^ 2 * inner ℝ x.2 x.2 =
        (x.1 * x.1 + x.1 * x.1) - (x.1 ^ 2 - c ^ 2 * inner ℝ x.2 x.2) * 1
      ring
    · change x.1 • x.2 + x.1 • x.2 =
        (x.1 • x.2 + x.1 • x.2) - (x.1 ^ 2 - c ^ 2 * inner ℝ x.2 x.2) • (0 : V)
      simp

/-- If linear maps that preserve the norm act transitively on the level set `{N = 1}` of a
positively homogeneous, positive gauge `N`, then `N` is a constant multiple of the norm. -/
theorem gauge_eq_const_mul_norm (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ u, ‖g u‖ = ‖u‖)
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g ∈ G, g u = v) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, N u = c * ‖u‖ := by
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
    have hρ : 0 < ‖(N u0)⁻¹ • u0‖ := norm_pos_iff.mpr hw0ne
    refine ⟨‖(N u0)⁻¹ • u0‖⁻¹, inv_pos.mpr hρ, fun u => ?_⟩
    by_cases hu : u = 0
    · rw [hu, h0]
      simp
    · have hNu := hpos u hu
      have hNw : N ((N u)⁻¹ • u) = 1 := by
        rw [hhom _ _ (inv_nonneg.mpr hNu.le)]
        exact inv_mul_cancel₀ hNu.ne'
      obtain ⟨g, hg, hgw⟩ := htrans _ _ hNw0 hNw
      have hnorm : ‖(N u)⁻¹ • u‖ = ‖(N u0)⁻¹ • u0‖ := by
        rw [← hgw, hiso g hg]
      rw [_root_.norm_smul (N u)⁻¹ u, Real.norm_of_nonneg (inv_nonneg.mpr hNu.le)] at hnorm
      rw [← hnorm]
      field_simp

/-- **Boundary symmetry forces the square law, given an invariant inner product.**
Let `N` be a positively homogeneous, positive gauge on an inner product space `V`, and suppose
linear maps preserving the norm act transitively on `{N = 1}` (the boundary rays of the convex cone
`{a ≥ N(u)}` in `ℝ × V`). Then the planewise square map of `N` is the square of a
`QuadraticLaw` on `ℝ × V` with unit `(1, 0)`.

This is a theorem under two added hypotheses, neither of which comes from
`Obelisk/Primitives.lean`: the symmetry, and that the symmetry preserves an inner product. -/
theorem exists_quadraticLaw_of_transitive_isometries (N : V → ℝ)
    (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
    (hpos : ∀ u : V, u ≠ 0 → 0 < N u)
    (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ u, ‖g u‖ = ‖u‖)
    (htrans : ∀ u v : V, N u = 1 → N v = 1 → ∃ g ∈ G, g u = v) :
    ∃ J : QuadraticLaw (ℝ × V), J.e = (1, 0) ∧ ∀ x, J.mul x x = gaugeSquare N x := by
  obtain ⟨c, _, hc⟩ := gauge_eq_const_mul_norm N hhom hpos G hiso htrans
  refine ⟨innerLaw c, rfl, fun x => ?_⟩
  refine Prod.ext ?_ ?_
  · change x.1 * x.1 + c ^ 2 * inner ℝ x.2 x.2 = x.1 ^ 2 + N x.2 ^ 2
    rw [hc x.2, real_inner_self_eq_norm_sq]
    ring
  · change x.1 • x.2 + x.1 • x.2 = (2 * x.1) • x.2
    module

end

end Obelisk.Substrate
