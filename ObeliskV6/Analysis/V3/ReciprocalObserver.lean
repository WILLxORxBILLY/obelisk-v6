import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ReciprocalObserver.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The reciprocal observer: write-back, proximal minimizer, kept quadrature, contraction, odd invisibility

Not canon. This machine-checks Theorems R1–R4 of `theory/dynamics/reciprocal-observer.md`, which
were previously hand-proved and checked numerically in `engine/coherent_bridge/test_reciprocal.py`.
R4 is the algebraic statement only: an involution, commutation with the generator, and even sensor
rows. The 8-cell ring rank table is not checked here.

## How the objects are represented

* The write-back identity (`write_back`) is stated for matrices over any commutative ring:
  `B = Q S`, observation selector `M` and dual vector `v`.
* The optimization statements use real inner-product spaces. `A : E →L[ℝ] F` is the
  observation-return map `M S` (real, because the footprints are square roots of densities).
  `R` is the reliability, `Rinv` its inverse on the needed vectors, and `A†` the adjoint.
  Finite-dimensional Euclidean spaces with matrices are the case used in the engine.
* A complex cell state `a = p + i q` is the pair `(p, q)`. `re_mulVec_ofReal` shows that a real
  return operator sees only `p`, which is why the objective's data term involves `p` alone.
* The reciprocal update: solve `R v + η A A† v = y − A p₀`, then `p₁ = p₀ + η A† v`, and keep `q`.
* R4 is square real matrices. `σ` is an involution, `K` the generator, `s` a sensor row. Stages of
  the evolution are the powers `K ^ t`.

## What is proved

1. **R1.** `write_back`: `Q δa = η B Mᵀ v` for `δa = η S Mᵀ v`, so the correction enters the
   interior through the observed footprints. `objective_expand` is the exact quadratic expansion
   around the update. `objective_min`: the update is the unique minimizer of
   `(‖p − p₀‖² + ‖q − q₀‖²)/(2η) + ½⟨y − A p, R⁻¹(y − A p)⟩`.
2. **R2.** The minimizer keeps `q = q₀` (`objective_min`). `re_mulVec_ofReal`: a real return
   operator sees only the real part. `im_add_ofReal`: a real correction leaves imaginary parts
   exactly unchanged.
3. **R3.** `reciprocal_error_identity` gives
   `‖e₀‖² = ‖e₁‖² + 2η⟨R v, v⟩ + η²‖A† v‖²` for consistent data `y = A p⋆`, so the reciprocal
   update contracts the error for **every** `η ≥ 0` (`reciprocal_contracts`). The step-size
   condition `0 < η < 2/‖A‖²` belongs to the **explicit** gradient step
   `p₁ = p₀ + η A†(y − A p₀)`: `gradient_step_bound` and `gradient_step_contracts`.
4. **R4.** `even_odd_decomp` splits a state into `(v ± σ v) / 2`. For an involution,
   `odd_part_is_odd` says the second summand is `σ`-odd. `even_sensor_kills_odd`: a sensor row
   fixed by `σ` reads zero on any `σ`-odd vector. `odd_invariant`: an operator that commutes with
   `σ` leaves that subspace invariant. `evolution_commutes`: `σ K = K σ` implies
   `σ K ^ t = K ^ t σ`. `odd_component_invisible`: the odd part stays odd under every stage
   `K ^ t`, every fixed sensor reads zero there, and the reading of `K ^ t v` equals the reading
   of the evolved even part.

## What is not covered

* The existence and uniqueness of `v` (invertibility of `R + η A A†`); `v` is given.
* Noise: the contraction statements use consistent data `y = A p⋆`.
* The 8-cell ring observation ranks. Those four numbers stay a certified computation outside Lean.
-/

namespace ObeliskV3M.ReciprocalObserver

open Matrix
open scoped RealInnerProductSpace

/-! ## R1: the correction writes back through the observed footprints -/

/-- **Write-back (R1).** With `B = Q S` and `δa = η S Mᵀ v`, the interior correction `Q δa` equals
`η B Mᵀ v`. -/
theorem write_back {T m p R : Type*} [Fintype m] [Fintype p] [CommRing R]
    (B Q : Matrix T m R) (S : Matrix m m R) (M : Matrix p m R) (hB : B = Q * S) (η : R)
    (v : p → R) :
    Q *ᵥ (η • (S *ᵥ (Mᵀ *ᵥ v))) = η • (B *ᵥ (Mᵀ *ᵥ v)) := by
  rw [mulVec_smul, mulVec_mulVec, ← hB]

/-! ## R2 bridge: a real return operator sees only the real part -/

/-- For a real matrix `S` acting on a complex vector, the real part of the result is `S` applied
to the real part. -/
theorem re_mulVec_ofReal {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (a : n → ℂ) (i : m) :
    (((S.map ((↑) : ℝ → ℂ)) *ᵥ a) i).re = (S *ᵥ fun j => (a j).re) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

/-- A real correction leaves every imaginary part exactly unchanged. -/
theorem im_add_ofReal {n : Type*} (a : n → ℂ) (δ : n → ℝ) (j : n) :
    (a j + (δ j : ℂ)).im = (a j).im := by
  simp

/-! ## The proximal objective -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The reciprocal objective on the real and imaginary parts `(p, q)` of the cell state. -/
noncomputable def objective (η : ℝ) (A : E →L[ℝ] F) (Rinv : F →L[ℝ] F) (y : F) (p₀ q₀ p q : E) : ℝ :=
  (‖p - p₀‖ ^ 2 + ‖q - q₀‖ ^ 2) / (2 * η) + (1 / 2) * ⟪y - A p, Rinv (y - A p)⟫

/-- **Exact expansion around the reciprocal update.** If `R v + η A A† v = y − A p₀` and
`p₁ = p₀ + η A† v`, then moving away by `(d, e)` costs exactly
`(‖d‖² + ‖e‖²)/(2η) + ½⟨A d, R⁻¹ A d⟩`. -/
theorem objective_expand {η : ℝ} (hη : η ≠ 0) (A : E →L[ℝ] F) (R Rinv : F →L[ℝ] F)
    (hsym : ∀ u w, ⟪Rinv u, w⟫ = ⟪u, Rinv w⟫) (hinv : ∀ w, Rinv (R w) = w)
    (y : F) (p₀ q₀ : E) (v : F)
    (hv : R v + η • A (ContinuousLinearMap.adjoint A v) = y - A p₀) (d e : E) :
    objective η A Rinv y p₀ q₀ (p₀ + η • ContinuousLinearMap.adjoint A v + d) (q₀ + e)
      = objective η A Rinv y p₀ q₀ (p₀ + η • ContinuousLinearMap.adjoint A v) q₀
        + (‖d‖ ^ 2 + ‖e‖ ^ 2) / (2 * η) + (1 / 2) * ⟪A d, Rinv (A d)⟫ := by
  set g := ContinuousLinearMap.adjoint A v with hg
  have he : y - A (p₀ + η • g) = R v := by
    rw [map_add, map_smul, ← sub_sub, ← hv, add_sub_cancel_right]
  have hRe : Rinv (y - A (p₀ + η • g)) = v := by rw [he, hinv]
  have h1 : p₀ + η • g + d - p₀ = η • g + d := by abel
  have h2 : p₀ + η • g - p₀ = η • g := by abel
  have h3 : q₀ + e - q₀ = e := by abel
  have h4 : y - A (p₀ + η • g + d) = (y - A (p₀ + η • g)) - A d := by rw [map_add]; abel
  have h5 : ⟪η • g, d⟫ = η * ⟪v, A d⟫ := by
    rw [real_inner_smul_left, hg, ContinuousLinearMap.adjoint_inner_left]
  simp only [objective]
  rw [h1, h2, h3, sub_self, norm_zero, h4, norm_add_sq_real, h5, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, hRe, ← hsym (y - A (p₀ + η • g)) (A d), hRe,
    real_inner_comm (A d) v]
  field_simp
  ring

/-- **R1 and R2: the reciprocal update is the unique minimizer.** With `R⁻¹` positive and `η > 0`,
`(p₁, q₀)` minimizes the objective, and every other state does strictly worse. In particular the
minimizer keeps the imaginary part `q₀`. -/
theorem objective_min {η : ℝ} (hη : 0 < η) (A : E →L[ℝ] F) (R Rinv : F →L[ℝ] F)
    (hsym : ∀ u w, ⟪Rinv u, w⟫ = ⟪u, Rinv w⟫) (hinv : ∀ w, Rinv (R w) = w)
    (hpos : ∀ w, 0 ≤ ⟪w, Rinv w⟫) (y : F) (p₀ q₀ : E) (v : F)
    (hv : R v + η • A (ContinuousLinearMap.adjoint A v) = y - A p₀) (p q : E) :
    objective η A Rinv y p₀ q₀ (p₀ + η • ContinuousLinearMap.adjoint A v) q₀
        ≤ objective η A Rinv y p₀ q₀ p q ∧
      (objective η A Rinv y p₀ q₀ p q
          = objective η A Rinv y p₀ q₀ (p₀ + η • ContinuousLinearMap.adjoint A v) q₀ →
        p = p₀ + η • ContinuousLinearMap.adjoint A v ∧ q = q₀) := by
  set p₁ := p₀ + η • ContinuousLinearMap.adjoint A v with hp₁
  have hx := objective_expand hη.ne' A R Rinv hsym hinv y p₀ q₀ v hv (p - p₁) (q - q₀)
  rw [← hp₁, add_sub_cancel, add_sub_cancel] at hx
  have hq : 0 ≤ (1 / 2) * ⟪A (p - p₁), Rinv (A (p - p₁))⟫ := by
    have := hpos (A (p - p₁)); positivity
  have hn : 0 ≤ (‖p - p₁‖ ^ 2 + ‖q - q₀‖ ^ 2) / (2 * η) := by positivity
  refine ⟨by rw [hx]; linarith, fun heq => ?_⟩
  have hzero : (‖p - p₁‖ ^ 2 + ‖q - q₀‖ ^ 2) / (2 * η) = 0 := by linarith
  have hsum : ‖p - p₁‖ ^ 2 + ‖q - q₀‖ ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp hzero with h | h
    · exact h
    · linarith
  have hp0 : ‖p - p₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p - p₁‖, sq_nonneg ‖q - q₀‖]
  have hq0 : ‖q - q₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p - p₁‖, sq_nonneg ‖q - q₀‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hp0)),
    sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hq0))⟩

/-! ## R3: error contraction -/

/-- **R3, exact error identity for the reciprocal update.** With consistent data `y = A p⋆`,
`‖p₀ − p⋆‖² = ‖p₁ − p⋆‖² + 2η⟨R v, v⟩ + η²‖A† v‖²`. -/
theorem reciprocal_error_identity (η : ℝ) (A : E →L[ℝ] F) (R : F →L[ℝ] F) (y : F) (p₀ pstar : E)
    (hy : y = A pstar) (v : F)
    (hv : R v + η • A (ContinuousLinearMap.adjoint A v) = y - A p₀) :
    ‖p₀ - pstar‖ ^ 2
      = ‖p₀ + η • ContinuousLinearMap.adjoint A v - pstar‖ ^ 2 + 2 * η * ⟪R v, v⟫
        + η ^ 2 * ‖ContinuousLinearMap.adjoint A v‖ ^ 2 := by
  set g := ContinuousLinearMap.adjoint A v with hg
  have hAg : η • A g = y - A p₀ - R v := by rw [← hv]; abel
  have hAe : A (p₀ + η • g - pstar) = -(R v) := by
    rw [map_sub, map_add, map_smul, hAg, ← hy]; abel
  have key : p₀ - pstar = (p₀ + η • g - pstar) - η • g := by abel
  rw [key, norm_sub_sq_real, real_inner_smul_right, hg, ContinuousLinearMap.adjoint_inner_right,
    ← hg, hAe, inner_neg_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **R3: the reciprocal update contracts for every `η ≥ 0`.** No step-size bound is needed. -/
theorem reciprocal_contracts {η : ℝ} (hη : 0 ≤ η) (A : E →L[ℝ] F) (R : F →L[ℝ] F) (y : F)
    (p₀ pstar : E) (hy : y = A pstar) (v : F) (hR : 0 ≤ ⟪R v, v⟫)
    (hv : R v + η • A (ContinuousLinearMap.adjoint A v) = y - A p₀) :
    ‖p₀ + η • ContinuousLinearMap.adjoint A v - pstar‖ ≤ ‖p₀ - pstar‖ := by
  have h := reciprocal_error_identity η A R y p₀ pstar hy v hv
  have h2 : ‖p₀ + η • ContinuousLinearMap.adjoint A v - pstar‖ ^ 2 ≤ ‖p₀ - pstar‖ ^ 2 := by
    rw [h]
    have : 0 ≤ 2 * η * ⟪R v, v⟫ := by positivity
    nlinarith [sq_nonneg η, sq_nonneg ‖ContinuousLinearMap.adjoint A v‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

/-- **Explicit gradient step, error bound.** For `e⁺ = e − η A†(A e)` (consistent data),
`‖e⁺‖² ≤ ‖e‖² − η (2 − η‖A‖²) ‖A e‖²`, for every real `η`. -/
theorem gradient_step_bound (η : ℝ) (A : E →L[ℝ] F) (e : E) :
    ‖e - η • ContinuousLinearMap.adjoint A (A e)‖ ^ 2
      ≤ ‖e‖ ^ 2 - η * (2 - η * ‖A‖ ^ 2) * ‖A e‖ ^ 2 := by
  have hadj : ‖ContinuousLinearMap.adjoint A (A e)‖ ≤ ‖A‖ * ‖A e‖ := by
    have := (ContinuousLinearMap.adjoint A).le_opNorm (A e)
    rwa [LinearIsometryEquiv.norm_map] at this
  have hsq : ‖ContinuousLinearMap.adjoint A (A e)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖A e‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hadj 2
  rw [norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg η]

/-- **Explicit gradient step contracts for `0 < η < 2/‖A‖²`** (with `A = M S`, the requested
condition). -/
theorem gradient_step_contracts {η : ℝ} (hη : 0 < η) (A : E →L[ℝ] F) (hηA : η < 2 / ‖A‖ ^ 2)
    (e : E) : ‖e - η • ContinuousLinearMap.adjoint A (A e)‖ ≤ ‖e‖ := by
  have hA : 0 < ‖A‖ ^ 2 := by
    rcases (sq_nonneg ‖A‖).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hηA; linarith
  have hlt : η * ‖A‖ ^ 2 < 2 := by rwa [lt_div_iff₀ hA] at hηA
  have h := gradient_step_bound η A e
  have h2 : ‖e - η • ContinuousLinearMap.adjoint A (A e)‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    have : 0 ≤ η * (2 - η * ‖A‖ ^ 2) * ‖A e‖ ^ 2 := by
      have : 0 < 2 - η * ‖A‖ ^ 2 := by linarith
      positivity
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

/-! ## R4: a symmetry-odd component never reaches an even sensor

A layout symmetry is an involution `σ` (`σ * σ = 1`). A sensor row it fixes satisfies `s ᵥ* σ = s`.
A vector is `σ`-odd when `σ *ᵥ v = -v`. The odd part of a state is `(v − σ v) / 2`. If `σ` commutes
with the generator `K`, every stage `K ^ t` commutes with `σ`, so an odd component stays odd and
every fixed sensor keeps reading zero. Feedback is a function of those readings, so it never
acquires the odd component. The 8-cell ring rank table is not formalized here.
-/

section R4

variable {n : Type*} [Fintype n]

/-- The `σ`-even part of a state, `(v + σ v) / 2`. -/
noncomputable def evenPart (σ : Matrix n n ℝ) (v : n → ℝ) : n → ℝ :=
  (2⁻¹ : ℝ) • (v + σ *ᵥ v)

/-- The `σ`-odd part of a state, `(v − σ v) / 2`. -/
noncomputable def oddPart (σ : Matrix n n ℝ) (v : n → ℝ) : n → ℝ :=
  (2⁻¹ : ℝ) • (v - σ *ᵥ v)

/-- **R4.** Even and odd parts sum to the state. -/
theorem even_odd_decomp (σ : Matrix n n ℝ) (v : n → ℝ) :
    evenPart σ v + oddPart σ v = v := by
  unfold evenPart oddPart
  rw [← smul_add]
  have hsum : (v + σ *ᵥ v) + (v - σ *ᵥ v) = (2 : ℝ) • v := by
    rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, two_smul ℝ]
  have hcoef : (2⁻¹ : ℝ) * 2 = 1 := inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [hsum, smul_smul, hcoef, one_smul]

/-- **R4.** For an involution, `(v − σ v) / 2` is `σ`-odd. -/
theorem odd_part_is_odd [DecidableEq n] (σ : Matrix n n ℝ) (hσ : σ * σ = 1) (v : n → ℝ) :
    σ *ᵥ oddPart σ v = -oddPart σ v := by
  unfold oddPart
  have hσv : σ *ᵥ (σ *ᵥ v) = v := by
    rw [mulVec_mulVec, hσ, one_mulVec]
  rw [mulVec_smul, mulVec_sub, hσv, ← neg_sub, smul_neg]

/-- **R4.** A sensor row fixed by `σ` reads zero on every `σ`-odd vector. -/
theorem even_sensor_kills_odd (σ : Matrix n n ℝ) (s v : n → ℝ)
    (hs : s ᵥ* σ = s) (hv : σ *ᵥ v = -v) : s ⬝ᵥ v = 0 := by
  have h : s ⬝ᵥ v = -(s ⬝ᵥ v) := by
    calc
      s ⬝ᵥ v = (s ᵥ* σ) ⬝ᵥ v := by rw [hs]
      _ = s ⬝ᵥ σ *ᵥ v := by rw [← dotProduct_mulVec]
      _ = s ⬝ᵥ (-v) := by rw [hv]
      _ = -(s ⬝ᵥ v) := by rw [dotProduct_neg]
  exact CharZero.eq_neg_self_iff.mp h

/-- **R4.** An operator that commutes with `σ` leaves the `σ`-odd subspace invariant.
In particular this holds for a generator `K`. -/
theorem odd_invariant (σ K : Matrix n n ℝ) (hK : σ * K = K * σ) (v : n → ℝ)
    (hv : σ *ᵥ v = -v) : σ *ᵥ K *ᵥ v = -(K *ᵥ v) := by
  calc
    σ *ᵥ K *ᵥ v = (σ * K) *ᵥ v := by rw [mulVec_mulVec]
    _ = (K * σ) *ᵥ v := by rw [hK]
    _ = K *ᵥ σ *ᵥ v := by rw [← mulVec_mulVec]
    _ = K *ᵥ (-v) := by rw [hv]
    _ = -(K *ᵥ v) := by rw [mulVec_neg]

/-- **R4.** Commutation with the generator passes to every stage `K ^ t` of the evolution. -/
theorem evolution_commutes [DecidableEq n] (σ K : Matrix n n ℝ) (hK : σ * K = K * σ) (t : ℕ) :
    σ * K ^ t = K ^ t * σ :=
  (Commute.pow_right ((commute_iff_eq σ K).mpr hK) t).eq

/-- **R4.** The odd part stays odd under every stage `K ^ t`, every sensor fixed by `σ` reads
zero on it, and the reading of the evolved state is the reading of the evolved even part.
A feedback map that sees only those readings is therefore independent of the odd component. -/
theorem odd_component_invisible [DecidableEq n] (σ K : Matrix n n ℝ) (hσ : σ * σ = 1)
    (hK : σ * K = K * σ) (s : n → ℝ) (hs : s ᵥ* σ = s) (v : n → ℝ) (t : ℕ) :
    σ *ᵥ (K ^ t *ᵥ oddPart σ v) = -(K ^ t *ᵥ oddPart σ v) ∧
      s ⬝ᵥ (K ^ t *ᵥ oddPart σ v) = 0 ∧
      s ⬝ᵥ (K ^ t *ᵥ v) = s ⬝ᵥ (K ^ t *ᵥ evenPart σ v) := by
  have hodd : σ *ᵥ oddPart σ v = -oddPart σ v := odd_part_is_odd σ hσ v
  have hcomm : σ * K ^ t = K ^ t * σ := evolution_commutes σ K hK t
  have hstay := odd_invariant σ (K ^ t) hcomm (oddPart σ v) hodd
  have hread := even_sensor_kills_odd σ s (K ^ t *ᵥ oddPart σ v) hs hstay
  refine ⟨hstay, hread, ?_⟩
  have hsplit : K ^ t *ᵥ v = K ^ t *ᵥ evenPart σ v + K ^ t *ᵥ oddPart σ v := by
    rw [← mulVec_add, even_odd_decomp]
  rw [hsplit, dotProduct_add, hread, add_zero]

end R4

end ObeliskV3M.ReciprocalObserver
