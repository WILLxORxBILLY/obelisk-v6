import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/GapSelection.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Selection rules for a response that a symmetry keeps

Nothing here is canon. These are the abstract theorems from `StrandedV1/GapSelection.lean`
that do not depend on the v1 place, residual, or approved-direction encoding.

An arbitrary map `Φ` is any system under test. A response `F` unchanged by a linear involution
`σ`, at a base `σ` fixes, has vanishing odd-order derivatives along a direction `σ` reverses.
For a smooth response, a `k`-linear derivative on eigenvectors vanishes unless the product of
the eigenvalues is `1`. An odd number of reversed directions is therefore invisible at order
`k`. A square of one reversed direction is not ruled out: two factors of `-1` multiply to `1`.

The v1 file's statements about global/local/input/output labels, residual volume, and a chosen
normalization are not restated. They depend on modules that are not in this repository, and
those labels are not part of the current canon.
-/

namespace ObeliskV3M.GapSelection

open scoped BigOperators

noncomputable section

section Abstract

variable {X : Type*}

/-- `T` moments commute with the half-turn when one moment does. -/
theorem iterate_comm (σ Φ : X → X) (h : ∀ x, Φ (σ x) = σ (Φ x)) (T : ℕ) (x : X) :
    Φ^[T] (σ x) = σ (Φ^[T] x) := by
  induction T with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

/-- The gap `T` moments on. -/
def futureGap (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) : ℝ := G (Φ^[T] x)

/-- The raw change over the window: the gap at the start less the gap `T` moments on. -/
def rawChange (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) : ℝ := G x - G (Φ^[T] x)

/-- The future gap is the same for a configuration and its half-turn. -/
theorem futureGap_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (T : ℕ) (x : X) :
    futureGap Φ G T (σ x) = futureGap Φ G T x := by
  unfold futureGap
  rw [iterate_comm σ Φ hΦ, hG]

/-- So is the raw change. -/
theorem rawChange_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (T : ℕ) (x : X) :
    rawChange Φ G T (σ x) = rawChange Φ G T x := by
  unfold rawChange
  rw [iterate_comm σ Φ hΦ, hG, hG]

/-- So is any function of the raw change. -/
theorem function_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (n : ℝ → ℝ) (T : ℕ) (x : X) :
    n (rawChange Φ G T (σ x)) = n (rawChange Φ G T x) := by
  rw [rawChange_blind σ Φ G hΦ hG]


end Abstract

section Linear

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Every disturbance is a part the half-turn keeps plus a part it reverses. -/
theorem split (σ : X →ₗ[ℝ] X) (hσ : ∀ x, σ (σ x) = x) (δ : X) :
    σ ((1 / 2 : ℝ) • (δ + σ δ)) = (1 / 2 : ℝ) • (δ + σ δ) ∧
      σ ((1 / 2 : ℝ) • (δ - σ δ)) = -((1 / 2 : ℝ) • (δ - σ δ)) ∧
      (1 / 2 : ℝ) • (δ + σ δ) + (1 / 2 : ℝ) • (δ - σ δ) = δ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, map_add, hσ, add_comm]
  · rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  · rw [← smul_add]
    have : δ + σ δ + (δ - σ δ) = (2 : ℝ) • δ := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num

/-- **Mirror law.** `F` is unchanged by the half-turn; the base `x₀` and the disturbance `a`
are kept by it, the disturbance `b` is reversed. Then the response to `s a + t b` is the response
to `s a − t b`, at every size. -/
theorem mirror_law (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (s t : ℝ) :
    F (x₀ + s • a + t • b) = F (x₀ + s • a + (-t) • b) := by
  rw [← hF (x₀ + s • a + t • b)]
  congr 1
  rw [map_add, map_add, map_smul, map_smul, hx, ha, hb, smul_neg, neg_smul]

/-- A reversed disturbance and its opposite give the same response. -/
theorem sign_blind (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ δ : X)
    (hx : σ x₀ = x₀) (hδ : σ δ = -δ) : F (x₀ + δ) = F (x₀ - δ) := by
  rw [← hF (x₀ + δ), map_add, hx, hδ, sub_eq_add_neg]

/-- **First order, where there is one.** If the response along a reversed disturbance has a
derivative at the base, that derivative is zero. -/
theorem first_order_zero (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ b : X)
    (hx : σ x₀ = x₀) (hb : σ b = -b) (c : ℝ)
    (h : HasDerivAt (fun t : ℝ => F (x₀ + t • b)) c 0) : c = 0 := by
  have hev : (fun t : ℝ => F (x₀ + (-t) • b)) = fun t : ℝ => F (x₀ + t • b) := by
    funext t
    have h0 := mirror_law F σ hF x₀ 0 b hx (map_zero σ) hb 0 t
    simp only [smul_zero, add_zero] at h0
    exact h0.symm
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
  have h' : HasDerivAt (fun t : ℝ => F (x₀ + t • b)) c ((fun t : ℝ => -t) 0) := by
    simpa using h
  have h3 := HasDerivAt.comp (0 : ℝ) h' hneg
  have h2 : HasDerivAt (fun t : ℝ => F (x₀ + (-t) • b)) (c * -1) 0 := h3
  rw [hev] at h2
  have := h.unique h2
  linarith

/-- Every derivative of odd order of the response along a reversed disturbance is zero,
whatever kept disturbance is also present. Stated with Mathlib's derivative, which is zero
where no derivative exists: it carries content only where the derivative exists. -/
theorem odd_orders_vanish (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (s : ℝ) (k : ℕ) (hk : Odd k) :
    iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0 = 0 := by
  set g : ℝ → ℝ := fun t => F (x₀ + s • a + t • b) with hg
  have hev : (fun t : ℝ => g (-t)) = g := by
    funext t
    exact (mirror_law F σ hF x₀ a b hx ha hb s t).symm
  have h := iteratedDeriv_comp_neg k g (0 : ℝ)
  rw [hev, neg_zero, hk.neg_one_pow, neg_one_smul] at h
  linarith

/-- The first-order case of `odd_orders_vanish`, with the same caution: it says something only
where the derivative exists (`first_order_zero` is the statement with that hypothesis). -/
theorem first_order_invisible (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ b : X)
    (hx : σ x₀ = x₀) (hb : σ b = -b) : deriv (fun t : ℝ => F (x₀ + t • b)) 0 = 0 := by
  have h := odd_orders_vanish F σ hF x₀ 0 b hx (map_zero σ) hb 0 1 odd_one
  simp only [smul_zero, add_zero] at h
  rw [iteratedDeriv_one] at h
  exact h

/-- Any derivative that takes the reversed disturbance an odd number of times is zero, however
many times it takes the kept one. Same caution as `odd_orders_vanish`. -/
theorem mixed_vanish (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (j k : ℕ) (hk : Odd k) :
    iteratedDeriv j
      (fun s : ℝ => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0) 0 = 0 := by
  have h0 : (fun s : ℝ => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0) =
      (0 : ℝ → ℝ) := by
    funext s
    exact odd_orders_vanish F σ hF x₀ a b hx ha hb s k hk
  rw [h0]
  exact iteratedDeriv_const_zero

/-- The second-order cross term between a kept and a reversed disturbance is zero. Same caution
as `odd_orders_vanish`. -/
theorem cross_second_order_vanishes (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x)
    (x₀ a b : X) (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => F (x₀ + s • a + t • b)) 0) 0 = 0 := by
  have h := mixed_vanish F σ hF x₀ a b hx ha hb 1 1 odd_one
  simp only [iteratedDeriv_one] at h
  exact h

end Linear

/-! ### The same for any linear symmetry and any order -/

section Multilinear

/-- **Selection rule for a response coefficient.** A `k`-linear form unchanged by `g`, on
disturbances that `g` multiplies by `c i`, is multiplied by the product of the `c i`. -/
theorem multilinear_selection {𝕜 V W ι : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid W] [Module 𝕜 W] [Fintype ι] (M : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => V) W)
    (g : V → V) (hM : ∀ v : ι → V, M (fun i => g (v i)) = M v) (v : ι → V) (c : ι → 𝕜)
    (hv : ∀ i, g (v i) = c i • v i) : (∏ i, c i) • M v = M v := by
  have h := hM v
  simp only [hv] at h
  rw [M.map_smul_univ] at h
  exact h

/-- So it vanishes unless the product of the factors is one. -/
theorem multilinear_selection_zero {𝕜 V W ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [Fintype ι] (M : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => V) W)
    (g : V → V) (hM : ∀ v : ι → V, M (fun i => g (v i)) = M v) (v : ι → V) (c : ι → 𝕜)
    (hv : ∀ i, g (v i) = c i • v i) (hc : ∏ i, c i ≠ 1) : M v = 0 := by
  have h := multilinear_selection M g hM v c hv
  have h2 : ((∏ i, c i) - 1) • M v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h' | h'
  · exact absurd (sub_eq_zero.mp h') hc
  · exact h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th derivative, at a base the symmetry keeps, of a function the symmetry keeps is
itself kept by the symmetry. -/
theorem iteratedFDeriv_invariant (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) :
    iteratedFDeriv ℝ k F x₀ (fun i => g (v i)) = iteratedFDeriv ℝ k F x₀ v := by
  have h := g.iteratedFDeriv_comp_right hc x₀ (le_refl _)
  have hFg : F ∘ g = F := funext hF
  rw [hFg, hx] at h
  have h2 := DFunLike.congr_fun h v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h2
  exact h2.symm

/-- **Selection rule at order `k`.** If the symmetry multiplies the `k` disturbances by
`c 0, …, c (k−1)` and the product is not one, the `k`-th order response to them is zero. -/
theorem higher_order_selection (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) (c : Fin k → ℝ)
    (hv : ∀ i, g (v i) = c i • v i) (hprod : ∏ i, c i ≠ 1) :
    iteratedFDeriv ℝ k F x₀ v = 0 :=
  multilinear_selection_zero (iteratedFDeriv ℝ k F x₀).toMultilinearMap g
    (fun w => iteratedFDeriv_invariant F g hF x₀ hx k hc w) v c hv hprod

/-- **The half-turn at order `k`.** If each of the `k` disturbances is kept (`c i = 1`) or
reversed (`c i = −1`) and an odd number are reversed, the `k`-th order response is zero. -/
theorem parity_selection (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) (c : Fin k → ℝ)
    (hv : ∀ i, g (v i) = c i • v i) (hprod : ∏ i, c i = -1) :
    iteratedFDeriv ℝ k F x₀ v = 0 :=
  higher_order_selection F g hF x₀ hx k hc v c hv (by rw [hprod]; norm_num)

/-- `T` moments of smooth dynamics are smooth. -/
theorem contDiff_iterate (Φ : E → E) (k : ℕ) (hΦ : ContDiff ℝ k Φ) (T : ℕ) :
    ContDiff ℝ k (Φ^[T]) := by
  induction T with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hΦ.comp ih

/-- **The rule for the future gap itself.** Dynamics of class D1 and a gap rule of class G1,
both `k` times continuously differentiable, a base the half-turn keeps: the `k`-th order
response of the gap `T` moments on, to `k` disturbances of which an odd number are reversed,
is zero. -/
theorem futureGap_parity_selection (σ : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) (hG : ∀ x, G (σ x) = G x) (T k : ℕ)
    (hΦc : ContDiff ℝ k Φ) (hGc : ContDiff ℝ k G) (x₀ : E) (hx : σ x₀ = x₀) (v : Fin k → E)
    (c : Fin k → ℝ) (hv : ∀ i, σ (v i) = c i • v i) (hprod : ∏ i, c i = -1) :
    iteratedFDeriv ℝ k (futureGap Φ G T) x₀ v = 0 :=
  parity_selection (futureGap Φ G T) σ
    (fun x => futureGap_blind (fun y => σ y) Φ G hΦ hG T x) x₀ hx k
    (hGc.comp (contDiff_iterate Φ k hΦc T)) v c hv hprod

end Multilinear

end

end ObeliskV3M.GapSelection
