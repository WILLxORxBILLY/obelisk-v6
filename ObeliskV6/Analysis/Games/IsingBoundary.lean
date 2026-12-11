import Mathlib

/-!
# Games — a quadratic auxiliary boundary leaves a pairwise Ising law, and every pairing arises

Mathlib. Agents' answers `σ ∈ {±1}ⁿ` couple to a real auxiliary field `b ∈ ℝᵏ` (the boundary they
share) with weight `exp(−½ bᵀC⁻¹b + bᵀWσ + hᵀσ)`, `C⁻¹` symmetric.

**Integrating the boundary out.** When `C⁻¹` is positive definite (`Ci.PosDef`, symmetric and
invertible with inverse `C`):
* `complete_square`: `E(b + CWσ, σ) = −½ bᵀC⁻¹b + ½ σᵀ(WᵀCW)σ + hᵀσ`.
* `integrable_gaussian`, `integral_gaussian_pos`: the Gaussian weight `exp(−½ bᵀC⁻¹b)` is
  integrable on `ℝᵏ` and has strictly positive integral `Z_C > 0`.
* `integrate_out`: `exp E(b, σ)` is integrable, `Z_C > 0`, and
  `∫ exp E(b, σ) db = exp(½ σᵀJσ + hᵀσ) · Z_C` with `J = WᵀCW`: the marginal on the answers is
  strictly positive and proportional to the pairwise Ising law with couplings `J` and fields `h`,
  with the factor `Z_C` independent of `σ`. No interaction of order above two appears.

**Every pairing arises.** For a symmetric `J`:
* `diag_invisible`: on answers `±1`, `σᵀDσ = tr D` for a diagonal `D`, so a diagonal shift does not
  change the Ising law;
* `shift_posDef`: `C = J + λI` is positive definite for `λ = 1 + Σᵢⱼ |Jᵢⱼ|`;
* `every_pairing`: with `C = J + λI`, `Ci = C⁻¹` (`Ci.PosDef`), and `W = I`, there is a constant
  `Z₀ > 0` independent of `σ` and `h` such that for every `σ ∈ {±1}ⁿ`, `exp E(b, σ)` is integrable
  and `∫ exp E(b, σ) db = Z₀ · exp(½ σᵀJσ + hᵀσ)`: every pairwise Ising law is the actual marginal
  integral of a positive-definite quadratic boundary.

The relation of `ObeliskV6.Bridges.Games.SharedParity` is not of this kind: its only interaction has
order `n`, and `ObeliskV6.Analysis.Games.ParityFit.best_fit` shows every model of lower order,
pairwise Ising included, fits it no better than the uniform law.
-/

namespace ObeliskV6.Analysis.Games.IsingBoundary

open Matrix MeasureTheory

set_option linter.unusedSectionVars false

variable {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]

/-- The boundary weight's exponent. -/
noncomputable def E (Ci : Matrix k k ℝ) (W : Matrix k n ℝ) (h : n → ℝ) (b : k → ℝ) (σ : n → ℝ) : ℝ :=
  -(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)) + b ⬝ᵥ (W *ᵥ σ) + h ⬝ᵥ σ

/-- **Completing the square.** -/
theorem complete_square (C Ci : Matrix k k ℝ) (hCi : Ciᵀ = Ci) (hinv : Ci * C = 1)
    (W : Matrix k n ℝ) (h : n → ℝ) (b : k → ℝ) (σ : n → ℝ) :
    E Ci W h (b + C *ᵥ (W *ᵥ σ)) σ =
      -(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)) + (1 / 2) * (σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ)) + h ⬝ᵥ σ := by
  set m := C *ᵥ (W *ᵥ σ)
  have hCim : Ci *ᵥ m = W *ᵥ σ := by
    simp only [m, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hsym : m ⬝ᵥ (Ci *ᵥ b) = b ⬝ᵥ (W *ᵥ σ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hCi, hCim, dotProduct_comm]
  have hJ : σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ) = m ⬝ᵥ (W *ᵥ σ) := by
    simp only [m, ← mulVec_mulVec, Matrix.mul_assoc]
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  unfold E
  rw [hJ, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hCim, hsym,
    add_dotProduct]
  ring_nf

/-- A positive-definite real matrix satisfies a uniform lower quadratic bound
`c · (b ⬝ᵥ b) ≤ b ⬝ᵥ (Ci *ᵥ b)` for some `c > 0`. -/
theorem posDef_coercive {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : k → ℝ, c * (b ⬝ᵥ b) ≤ b ⬝ᵥ (Ci *ᵥ b) := by
  by_cases hk : IsEmpty k
  · refine ⟨1, zero_lt_one, fun b => ?_⟩
    simp [dotProduct]
  · rw [not_isEmpty_iff] at hk
    let f : (k → ℝ) → ℝ := fun b => b ⬝ᵥ (Ci *ᵥ b)
    have hf_cont : Continuous f := by
      have : f = fun b => ∑ i : k, b i * ∑ j : k, Ci i j * b j := by
        funext b; simp [f, dotProduct, mulVec]
      rw [this]
      fun_prop
    have hS_ne : (Metric.sphere (0 : k → ℝ) 1).Nonempty := by
      refine ⟨fun _ => 1, ?_⟩
      simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    have hS_comp : IsCompact (Metric.sphere (0 : k → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨b0, hb0_mem, hb0_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    have hb0_ne : b0 ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hb0_mem
      norm_num at hb0_mem
    have hc0 : 0 < f b0 := by
      simpa [f, star_trivial] using hCi.dotProduct_mulVec_pos hb0_ne
    have hcard_pos : (0 : ℝ) < (Fintype.card k : ℝ) := by
      exact_mod_cast Fintype.card_pos
    refine ⟨f b0 / (Fintype.card k : ℝ), div_pos hc0 hcard_pos, fun b => ?_⟩
    by_cases hb : b = 0
    · simp [hb]
    · have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
      let u : k → ℝ := ‖b‖⁻¹ • b
      have hu_mem : u ∈ Metric.sphere (0 : k → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hbn.ne']
      have hfu : f b0 ≤ f u := hb0_min hu_mem
      have hscale : f u = ‖b‖⁻¹ ^ 2 * f b := by
        simp only [f, u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hlb : f b0 * ‖b‖ ^ 2 ≤ f b := by
        rw [hscale] at hfu
        have hsq : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hbn
        have := mul_le_mul_of_nonneg_right hfu hsq.le
        have hcancel : ‖b‖⁻¹ ^ 2 * f b * ‖b‖ ^ 2 = f b := by field_simp
        linarith
      have hdot : b ⬝ᵥ b ≤ (Fintype.card k : ℝ) * ‖b‖ ^ 2 := by
        have hle : ∀ i : k, b i * b i ≤ ‖b‖ ^ 2 := fun i => by
          have hi : |b i| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i
          have : b i * b i = |b i| ^ 2 := by rw [sq_abs]; ring
          rw [this]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hbn.le] using hi)
        calc b ⬝ᵥ b = ∑ i : k, b i * b i := rfl
          _ ≤ ∑ _i : k, ‖b‖ ^ 2 := Finset.sum_le_sum fun i _ => hle i
          _ = (Fintype.card k : ℝ) * ‖b‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hstep : f b0 / (Fintype.card k : ℝ) * (b ⬝ᵥ b) ≤ f b0 * ‖b‖ ^ 2 := by
        have h1 : f b0 / (Fintype.card k : ℝ) * (b ⬝ᵥ b) ≤
            f b0 / (Fintype.card k : ℝ) * ((Fintype.card k : ℝ) * ‖b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdot (div_pos hc0 hcard_pos).le
        have h2 : f b0 / (Fintype.card k : ℝ) * ((Fintype.card k : ℝ) * ‖b‖ ^ 2) =
            f b0 * ‖b‖ ^ 2 := by field_simp
        linarith
      exact hstep.trans hlb

/-- **Gaussian integrability:** for positive-definite `Ci`, `exp(−½ bᵀ Ci b)` is integrable. -/
theorem integrable_gaussian {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) :
    Integrable (fun b : k → ℝ => Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)))) := by
  obtain ⟨c, hc, hbound⟩ := posDef_coercive hCi
  have h1d : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hdom : Integrable (fun b : k → ℝ => ∏ i : k, Real.exp (-(c / 2) * (b i) ^ 2)) := by
    simpa [MeasureTheory.volume_pi] using
      (MeasureTheory.Integrable.fintype_prod (f := fun (_ : k) (x : ℝ) =>
        Real.exp (-(c / 2) * x ^ 2)) (μ := fun _ : k => (volume : Measure ℝ)) (fun _ => h1d))
  have hcont : Continuous (fun b : k → ℝ => Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)))) := by
    have hq : Continuous (fun b : k → ℝ => b ⬝ᵥ (Ci *ᵥ b)) := by
      have : (fun b : k → ℝ => b ⬝ᵥ (Ci *ᵥ b)) =
          fun b => ∑ i : k, b i * ∑ j : k, Ci i j * b j := by
        funext b; simp [dotProduct, mulVec]
      rw [this]
      fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul hq)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i : k, -(c / 2) * (b i) ^ 2 = -(c / 2) * (b ⬝ᵥ b) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [dotProduct, sq]
  rw [hsum]
  have := hbound b
  linarith

/-- **Gaussian positivity:** for positive-definite `Ci`, `∫ exp(−½ bᵀ Ci b) db > 0`. -/
theorem integral_gaussian_pos {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) :
    0 < ∫ b : k → ℝ, Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) := by
  have hint := integrable_gaussian hCi
  have hnn : 0 ≤ fun b : k → ℝ => Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) :=
    fun b => (Real.exp_pos _).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun b : k → ℝ => Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)))) =
      Set.univ := by
    ext b; simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- **Integrating a positive-definite boundary out leaves a strictly positive pairwise Ising
marginal weight.** -/
theorem integrate_out (C Ci : Matrix k k ℝ) (hCi : Ci.PosDef) (hinv : Ci * C = 1)
    (W : Matrix k n ℝ) (h : n → ℝ) (σ : n → ℝ) :
    Integrable (fun b => Real.exp (E Ci W h b σ)) ∧
      0 < ∫ b, Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) ∧
      ∫ b, Real.exp (E Ci W h b σ) =
        Real.exp ((1 / 2) * (σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ)) + h ⬝ᵥ σ) *
          ∫ b, Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) := by
  have hsym : Ciᵀ = Ci := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hCi.isHermitian.eq
  have hshift :
      (fun b => Real.exp (E Ci W h (b + C *ᵥ (W *ᵥ σ)) σ)) =
        fun b => Real.exp ((1 / 2) * (σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ)) + h ⬝ᵥ σ) *
          Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) := by
    funext b
    rw [complete_square C Ci hsym hinv W h b σ, ← Real.exp_add]
    ring_nf
  have hint_shift : Integrable (fun b => Real.exp (E Ci W h (b + C *ᵥ (W *ᵥ σ)) σ)) := by
    rw [hshift]
    exact (integrable_gaussian hCi).const_mul _
  have hint : Integrable (fun b => Real.exp (E Ci W h b σ)) := by
    have hcomp := hint_shift.comp_add_right (-(C *ᵥ (W *ᵥ σ)))
    simpa [add_assoc, add_neg_cancel, add_zero] using hcomp
  refine ⟨hint, integral_gaussian_pos hCi, ?_⟩
  rw [← integral_add_right_eq_self (fun b => Real.exp (E Ci W h b σ)) (C *ᵥ (W *ᵥ σ)), hshift,
    integral_const_mul]

/-! ## Every pairing arises -/

/-- On answers `±1` a diagonal matrix contributes only its trace. -/
theorem diag_invisible (d : n → ℝ) (σ : n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    σ ⬝ᵥ (diagonal d *ᵥ σ) = ∑ i, d i := by
  simp only [mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hσ i with h | h <;> rw [h] <;> ring

theorem quad_bound (J : Matrix n n ℝ) (x : n → ℝ) :
    -(∑ i, ∑ j, |J i j|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (J *ᵥ x) := by
  have hx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := by
    intro i j
    have hi : x i ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i) |>.trans_eq' (by ring)
    have hj : x j ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ j) |>.trans_eq' (by ring)
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
      sq_nonneg (|x i| - |x j|)]
  have key : x ⬝ᵥ (J *ᵥ x) = ∑ i, ∑ j, x i * (J i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [key, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h2 : |x i * (J i j * x j)| ≤ |J i j| * (x ⬝ᵥ x) := by
    rw [show x i * (J i j * x j) = J i j * (x i * x j) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)
  have h3 := neg_abs_le (x i * (J i j * x j))
  linarith

/-- **A large enough diagonal shift makes any symmetric pairing positive definite.** -/
theorem shift_posDef (J : Matrix n n ℝ) (hJ : J.IsHermitian) :
    (J + (1 + ∑ i, ∑ j, |J i j|) • (1 : Matrix n n ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simp only [IsHermitian, conjTranspose_add, hJ.eq, conjTranspose_smul, conjTranspose_one,
      star_trivial]
  · simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hq := quad_bound J x
    have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hc; push Not at hc; exact hx (funext hc)
      simp only [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i))
    nlinarith

/-- **Every pairwise Ising law is the actual marginal integral of a positive-definite quadratic
boundary.** With `C = J + λI`, `Ci = C⁻¹` (`Ci.PosDef`), and `W = I`, there exists a constant
`Z₀ > 0` independent of `σ` and `h` such that for every `σ ∈ {±1}ⁿ`, `exp E(b, σ)` is integrable
and `∫ exp E(b, σ) db = Z₀ · exp(½ σᵀJσ + hᵀσ)`. -/
theorem every_pairing (J : Matrix n n ℝ) (hJ : J.IsHermitian) :
    ∃ Ci : Matrix n n ℝ, Ci.PosDef ∧ ∃ Z₀ : ℝ, 0 < Z₀ ∧
      ∀ (h : n → ℝ) (σ : n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        Integrable (fun b => Real.exp (E Ci 1 h b σ)) ∧
        ∫ b, Real.exp (E Ci 1 h b σ) =
          Z₀ * Real.exp ((1 / 2) * (σ ⬝ᵥ (J *ᵥ σ)) + h ⬝ᵥ σ) := by
  let lam : ℝ := 1 + ∑ i, ∑ j, |J i j|
  let C : Matrix n n ℝ := J + lam • (1 : Matrix n n ℝ)
  have hC : C.PosDef := shift_posDef J hJ
  have hCi : C⁻¹.PosDef := hC.inv
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  let c : ℝ := lam * (Fintype.card n : ℝ)
  let Zg : ℝ := ∫ b : n → ℝ, Real.exp (-(1 / 2) * (b ⬝ᵥ (C⁻¹ *ᵥ b)))
  have hZg : 0 < Zg := integral_gaussian_pos hCi
  refine ⟨C⁻¹, hCi, Real.exp ((1 / 2) * c) * Zg, mul_pos (Real.exp_pos _) hZg, fun h σ hσ => ?_⟩
  obtain ⟨hint, _, heq⟩ := integrate_out C C⁻¹ hCi hinv (1 : Matrix n n ℝ) h σ
  refine ⟨hint, ?_⟩
  have hquad : σ ⬝ᵥ (((1 : Matrix n n ℝ)ᵀ * C * 1) *ᵥ σ) = σ ⬝ᵥ (J *ᵥ σ) + c := by
    have hd := diag_invisible (fun _ => lam) σ hσ
    have hdiag : lam • (1 : Matrix n n ℝ) = diagonal (fun _ => lam) := by
      ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
    simp only [C, hdiag, transpose_one, Matrix.one_mul, Matrix.mul_one, add_mulVec, dotProduct_add,
      hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    ring
  rw [heq, hquad]
  have hexp :
      Real.exp ((1 / 2) * (σ ⬝ᵥ (J *ᵥ σ) + c) + h ⬝ᵥ σ) =
        Real.exp ((1 / 2) * c) * Real.exp ((1 / 2) * (σ ⬝ᵥ (J *ᵥ σ)) + h ⬝ᵥ σ) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp]
  ring

end ObeliskV6.Analysis.Games.IsingBoundary
