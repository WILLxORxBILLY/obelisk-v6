import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/TheoremR1AndAdjoint.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Theorem R1 (Minimal Hidden Dimension) and an adjoint-Lyapunov trace identity

Not canon. This file machine-checks two structural statements:

1. **Theorem R1** (`theory/dynamics/mediated-relations-and-reflection-memory.md` §2.4):
   for any linear involution on `E × H` whose expressed compression is `Q`,
   `rank(I - Q²) ≤ dim H`, and `H = range(I - Q²)` attains such an involution.
2. An adjoint-Lyapunov trace identity: for `A = K + iH` with Hermitian `K, H, T, C, Y`,
   the stationary, adjoint, and differentiated Lyapunov equations imply
   `Tr(T C') = s Tr(Y²) + 2 Tr(Y K Y C)`.
-/

namespace ObeliskV3M.TheoremR1AndAdjoint

section TheoremR1

open Module

/-- **Theorem R1 (lower bound)** (`mediated-relations-and-reflection-memory.md` §2.4):
if `R` is a linear involution on `E × H` whose expressed `E → E` compression is `Q`, then
`1 - Q²` factors through `H`, so `rank(I - Q²) ≤ dim H`. -/
theorem involution_min_hidden_dim_lower {k E H : Type*} [Field k]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    [AddCommGroup H] [Module k H] [Module.Finite k H]
    (R : Module.End k (E × H)) (hR : R * R = 1) :
    let Q : Module.End k E := (LinearMap.fst k E H).comp (R.comp (LinearMap.inl k E H))
    Module.finrank k (LinearMap.range (1 - Q ^ 2)) ≤ Module.finrank k H := by
  intro Q
  let U : H →ₗ[k] E := (LinearMap.fst k E H).comp (R.comp (LinearMap.inr k E H))
  let V : E →ₗ[k] H := (LinearMap.snd k E H).comp (R.comp (LinearMap.inl k E H))
  have hUV : (1 - Q ^ 2 : Module.End k E) = U.comp V := by
    ext e
    have hRR : R (R (e, (0 : H))) = (e, (0 : H)) := by
      have := LinearMap.congr_fun hR (e, (0 : H))
      simpa [Module.End.mul_apply] using this
    have hfst := congrArg Prod.fst hRR
    have hsplit : R (e, (0 : H)) = (Q e, V e) := by
      ext <;> rfl
    have hadd : (Q e, V e) = (Q e, (0 : H)) + ((0 : E), V e) := by
      ext <;> simp
    have hR2 : R (Q e, V e) = R (Q e, (0 : H)) + R ((0 : E), V e) := by
      rw [hadd, map_add]
    have hfst' : Q (Q e) + U (V e) = e := by
      have := hfst
      rw [hsplit, hR2, Prod.fst_add] at this
      exact this
    simp only [LinearMap.sub_apply, Module.End.one_apply, pow_two, Module.End.mul_apply,
      LinearMap.comp_apply]
    rw [add_comm] at hfst'
    exact sub_eq_of_eq_add hfst'.symm
  have hrange : LinearMap.range (1 - Q ^ 2) ≤ LinearMap.range U := by
    rw [hUV]
    rintro _ ⟨e, rfl⟩
    exact ⟨V e, rfl⟩
  exact (Submodule.finrank_mono hrange).trans (LinearMap.finrank_range_le U)

/-- **Theorem R1 (attainment)** (`mediated-relations-and-reflection-memory.md` §2.4):
taking `H := range (1 - Q²)` gives a linear involution `R` on `E × H` with expressed
compression `Q` and `dim H = rank(I - Q²)`. -/
theorem involution_min_hidden_dim_attainment {k E : Type*} [Field k]
    [AddCommGroup E] [Module k E]
    (Q : Module.End k E) :
    ∃ (R : Module.End k (E × LinearMap.range (1 - Q ^ 2))),
      R * R = 1 ∧
      (LinearMap.fst k E (LinearMap.range (1 - Q ^ 2))).comp
        (R.comp (LinearMap.inl k E (LinearMap.range (1 - Q ^ 2)))) = Q := by
  let D : Module.End k E := 1 - Q ^ 2
  have hQD : ∀ h ∈ LinearMap.range D, Q h ∈ LinearMap.range D := by
    rintro _ ⟨e, rfl⟩
    refine ⟨Q e, ?_⟩
    simp [D, pow_two, Module.End.mul_apply]
  let R : Module.End k (E × LinearMap.range D) :=
    { toFun := fun ⟨e, h⟩ =>
        (Q e + h.1, ⟨D e - Q h.1, Submodule.sub_mem _ ⟨e, rfl⟩ (hQD h.1 h.2)⟩)
      map_add' := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => by
        ext <;> simp [map_add] <;> abel
      map_smul' := fun c ⟨e, h⟩ => by
        ext <;> simp [map_smul, smul_sub, smul_add] }
  refine ⟨R, ?_, ?_⟩
  · refine LinearMap.ext fun ⟨e, h⟩ => Prod.ext ?_ (Subtype.ext ?_)
    · change Q (Q e + h.1) + (D e - Q h.1) = e
      have hD : Q (Q e) + D e = e := by
        simp [D, pow_two, Module.End.mul_apply]
      calc Q (Q e + h.1) + (D e - Q h.1)
          = (Q (Q e) + D e) + (Q h.1 - Q h.1) := by rw [map_add]; abel
        _ = e := by rw [hD]; simp
    · change D (Q e + h.1) - Q (D e - Q h.1) = h.1
      rcases h with ⟨_, ⟨x, rfl⟩⟩
      have hDQ : D (Q e) - Q (D e) = 0 := by
        simp [D, pow_two, Module.End.mul_apply, map_sub]
      have hDD : D (D x) + Q (Q (D x)) = D x := by
        simp [D, pow_two, Module.End.mul_apply]
      calc D (Q e + D x) - Q (D e - Q (D x))
          = (D (Q e) - Q (D e)) + (D (D x) + Q (Q (D x))) := by rw [map_add, map_sub]; abel
        _ = D x := by rw [hDQ, hDD, zero_add]
  · ext e
    simp [R]

end TheoremR1

section AcquisitionDerivative

open scoped Matrix

/-- For any two Hermitian matrices `M` and `H`, `Tr(M * H)` is self-adjoint (`star = id`). -/
theorem trace_mul_hermitian_star {n : Type*} [Fintype n] [DecidableEq n]
    (M H : Matrix n n ℂ) (hM : Mᴴ = M) (hH : Hᴴ = H) :
    star (Matrix.trace (M * H)) = Matrix.trace (M * H) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM, hH, Matrix.trace_mul_comm]

private theorem trace_ycy_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    (Y C M : Matrix n n ℂ) (hY : Yᴴ = Y) (hC : Cᴴ = C) (hM : Mᴴ = M) :
    Matrix.trace (Y * C * Y * M) = Matrix.trace (Y * M * Y * C) := by
  have hYCY : (Y * C * Y)ᴴ = Y * C * Y := by
    simp [Matrix.conjTranspose_mul, hY, hC, Matrix.mul_assoc]
  have hreal := trace_mul_hermitian_star (Y * C * Y) M hYCY hM
  have hconj : star (Matrix.trace (Y * C * Y * M)) = Matrix.trace (Y * M * Y * C) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hYCY, hM]
    calc Matrix.trace (M * (Y * C * Y))
        = Matrix.trace ((M * Y * C) * Y) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Y * (M * Y * C)) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (Y * M * Y * C) := by simp [Matrix.mul_assoc]
  exact hreal.symm.trans hconj

/-- Adjoint-Lyapunov trace identity: for `A = K + iH` with Hermitian `K, H, T, C, Y`,
stationary Lyapunov `A C + C Aᴴ = s • 1`, adjoint Lyapunov `Aᴴ Y + Y A = T`, and
differentiated Lyapunov `A C' + C' Aᴴ = T C + C T`,
`Tr(T C') = s Tr(Y Y) + 2 Tr(Y K Y C)`. -/
theorem acquisition_derivative_adjoint_identity {n : Type*} [Fintype n] [DecidableEq n]
    (K H T C C' Y : Matrix n n ℂ) (s : ℂ)
    (hK : Kᴴ = K) (hH : Hᴴ = H) (hC : Cᴴ = C) (hY : Yᴴ = Y)
    (hStat : (K + Complex.I • H) * C + C * (K + Complex.I • H)ᴴ = s • 1)
    (hAdj : (K + Complex.I • H)ᴴ * Y + Y * (K + Complex.I • H) = T)
    (hDiff : (K + Complex.I • H) * C' + C' * (K + Complex.I • H)ᴴ = T * C + C * T) :
    Matrix.trace (T * C') = s * Matrix.trace (Y * Y) + 2 * Matrix.trace (Y * K * Y * C) := by
  set A : Matrix n n ℂ := K + Complex.I • H
  have hA : Aᴴ = K - Complex.I • H := by
    simp [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK, hH, sub_eq_add_neg]
  have step1 : Matrix.trace (T * C') = Matrix.trace (Y * (T * C + C * T)) := by
    nth_rw 1 [← hAdj]
    rw [add_mul, Matrix.trace_add]
    have h1 : Matrix.trace (Aᴴ * Y * C') = Matrix.trace (Y * (C' * Aᴴ)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have h2 : Matrix.trace (Y * A * C') = Matrix.trace (Y * (A * C')) := by
      rw [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_add, ← mul_add, add_comm (C' * Aᴴ) (A * C'), hDiff]
  have step2 : Matrix.trace (Y * (T * C + C * T)) =
      Matrix.trace (Y * Y * (A * C + C * Aᴴ)) + Matrix.trace (Y * Aᴴ * Y * C + Y * C * Y * A) := by
    rw [← hAdj]
    have hexp : Y * ((Aᴴ * Y + Y * A) * C + C * (Aᴴ * Y + Y * A)) =
        (Y * Aᴴ * Y * C + Y * Y * (A * C)) + (Y * C * Aᴴ * Y + Y * C * Y * A) := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hcyc : Matrix.trace (Y * C * Aᴴ * Y) = Matrix.trace (Y * Y * (C * Aᴴ)) := by
      calc Matrix.trace (Y * C * Aᴴ * Y)
          = Matrix.trace (Y * (Y * (C * Aᴴ))) := by
              rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (Y * Y * (C * Aᴴ)) := by simp [Matrix.mul_assoc]
    rw [hcyc]
    simp only [mul_add, Matrix.trace_add]
    ring
  have step3 : Matrix.trace (Y * Y * (A * C + C * Aᴴ)) = s * Matrix.trace (Y * Y) := by
    rw [hStat, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have step4 : Matrix.trace (Y * Aᴴ * Y * C + Y * C * Y * A) = 2 * Matrix.trace (Y * K * Y * C) := by
    rw [hA]
    have hexp : Y * (K - Complex.I • H) * Y * C + Y * C * Y * (K + Complex.I • H) =
        (Y * K * Y * C + Y * C * Y * K) +
        (Complex.I • (Y * C * Y * H) - Complex.I • (Y * H * Y * C)) := by
      simp only [sub_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, trace_ycy_mul_comm Y C H hY hC hH, sub_self, add_zero,
      trace_ycy_mul_comm Y C K hY hC hK, two_mul]
  rw [step1, step2, step3, step4]

/-- For any Hermitian matrix `Y`, `(Tr(Y * Y)).re = ∑ i, ∑ j, ((Y i j).re ^ 2 + (Y i j).im ^ 2)`. -/
theorem trace_hermitian_sq_re {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) (hY : Yᴴ = Y) :
    (Matrix.trace (Y * Y)).re = ∑ i : n, ∑ j : n, ((Y i j).re ^ 2 + (Y i j).im ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : Y j i = star (Y i j) := by
    have := congrFun (congrFun hY j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hij, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- If `Y` is Hermitian and nonzero, then `0 < (Tr(Y * Y)).re`. -/
theorem trace_hermitian_sq_re_pos {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) (hY : Yᴴ = Y) (hYne : Y ≠ 0) :
    0 < (Matrix.trace (Y * Y)).re := by
  rw [trace_hermitian_sq_re Y hY]
  have hex : ∃ i j : n, Y i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hYne (Matrix.ext h)
  rcases hex with ⟨i₀, j₀, hij⟩
  have hterm_pos : 0 < (Y i₀ j₀).re ^ 2 + (Y i₀ j₀).im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hij
  have hrow_pos : 0 < ∑ j : n, ((Y i₀ j).re ^ 2 + (Y i₀ j).im ^ 2) :=
    Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => by positivity)
    ⟨i₀, Finset.mem_univ i₀, hrow_pos⟩

/-- For any matrix `M`, `0 ≤ (Tr(M * Mᴴ)).re`. -/
theorem trace_mul_conjTranspose_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    0 ≤ (Matrix.trace (M * Mᴴ)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hsq : (M i j).re * (M i j).re - (M i j).im * -(M i j).im =
      (M i j).re ^ 2 + (M i j).im ^ 2 := by ring
  rw [hsq]
  positivity

/-- **Strict monotonicity of acquisition** (`ACQUISITION_LAW`):
for `K = B₁ * B₁ᴴ` and `C = B₂ * B₂ᴴ` (positive semidefinite), Hermitian `H` and `Y`,
`s = (r : ℂ)` with `0 < r`, and `T ≠ 0`, we have `0 < (Tr(T * C')).re`. -/
theorem acquisition_derivative_pos {n : Type*} [Fintype n] [DecidableEq n]
    (B₁ B₂ H T C' Y : Matrix n n ℂ) (r : ℝ)
    (hr : 0 < r) (hH : Hᴴ = H) (hY : Yᴴ = Y) (hTne : T ≠ 0)
    (hStat : (B₁ * B₁ᴴ + Complex.I • H) * (B₂ * B₂ᴴ) +
      (B₂ * B₂ᴴ) * (B₁ * B₁ᴴ + Complex.I • H)ᴴ = (r : ℂ) • 1)
    (hAdj : (B₁ * B₁ᴴ + Complex.I • H)ᴴ * Y + Y * (B₁ * B₁ᴴ + Complex.I • H) = T)
    (hDiff : (B₁ * B₁ᴴ + Complex.I • H) * C' + C' * (B₁ * B₁ᴴ + Complex.I • H)ᴴ =
      T * (B₂ * B₂ᴴ) + (B₂ * B₂ᴴ) * T) :
    0 < (Matrix.trace (T * C')).re := by
  set K : Matrix n n ℂ := B₁ * B₁ᴴ
  set C : Matrix n n ℂ := B₂ * B₂ᴴ
  have hK : Kᴴ = K := by simp [K, Matrix.conjTranspose_mul]
  have hC : Cᴴ = C := by simp [C, Matrix.conjTranspose_mul]
  have hYne : Y ≠ 0 := by
    intro h0
    apply hTne
    rw [← hAdj, h0, mul_zero, zero_mul, add_zero]
  have hid := acquisition_derivative_adjoint_identity K H T C C' Y (r : ℂ) hK hH hC hY hStat hAdj hDiff
  rw [hid, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : 0 < r * (Matrix.trace (Y * Y)).re := mul_pos hr (trace_hermitian_sq_re_pos Y hY hYne)
  set M : Matrix n n ℂ := B₂ᴴ * Y * B₁
  have hM : Mᴴ = B₁ᴴ * Y * B₂ := by
    simp [M, Matrix.conjTranspose_mul, hY, Matrix.mul_assoc]
  have hcyc : Matrix.trace (Y * K * Y * C) = Matrix.trace (M * Mᴴ) := by
    calc Matrix.trace (Y * (B₁ * B₁ᴴ) * Y * (B₂ * B₂ᴴ))
        = Matrix.trace ((Y * B₁ * B₁ᴴ * Y * B₂) * B₂ᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (B₂ᴴ * (Y * B₁ * B₁ᴴ * Y * B₂)) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((B₂ᴴ * Y * B₁) * (B₁ᴴ * Y * B₂)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (M * Mᴴ) := by rw [← hM]
  have h2_nonneg : 0 ≤ (2 * Matrix.trace (Y * K * Y * C)).re := by
    rw [hcyc]
    have htr : 0 ≤ (Matrix.trace (M * Mᴴ)).re := trace_mul_conjTranspose_re_nonneg M
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htr
  linarith

end AcquisitionDerivative

section CriticalAnchoredGauge

/-- **Anchored-gauge majorant polynomial** (`theory/acquisition/critical-anchored-gauge.md`):
`P₂(g) = (15 - 10 g² + 3 g⁴) / 8`. -/
noncomputable def anchoredGaugeP2 (g : ℝ) : ℝ := (15 - 10 * g ^ 2 + 3 * g ^ 4) / 8

/-- Exact factorization of `1 - g * P₂(g)`. -/
theorem anchored_gauge_poly_id (g : ℝ) :
    1 - g * anchoredGaugeP2 g = (1 - g) ^ 3 * (3 * g ^ 2 + 9 * g + 8) / 8 := by
  unfold anchoredGaugeP2
  ring

/-- On `0 ≤ g ≤ 1`, `0 ≤ 1 - g * P₂(g) ≤ (1 - g²)³`. -/
theorem anchored_gauge_poly_bounds (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 ≤ 1 - g * anchoredGaugeP2 g ∧ 1 - g * anchoredGaugeP2 g ≤ (1 - g ^ 2) ^ 3 := by
  have h1 : 0 ≤ 1 - g := sub_nonneg.mpr hg1
  constructor
  · rw [anchored_gauge_poly_id]
    positivity
  · have hdiff : (1 - g ^ 2) ^ 3 - (1 - g * anchoredGaugeP2 g) =
        (1 - g) ^ 3 * g * (8 * g ^ 2 + 21 * g + 15) / 8 := by
      unfold anchoredGaugeP2
      ring
    have hdiff_nonneg : 0 ≤ (1 - g ^ 2) ^ 3 - (1 - g * anchoredGaugeP2 g) := by
      rw [hdiff]
      positivity
    linarith

/-- Exact defect-cap margins at `g = 37/200` (`1/225`) and `g = 73/400` (`1/450`). -/
theorem anchored_gauge_thresholds :
    (1 / 20 - (21 / 100 - 8 * (37 / 200 : ℝ) / 9) = 1 / 225) ∧
    (1 / 20 - (21 / 100 - 8 * (73 / 400 : ℝ) / 9) = 1 / 450) := by
  constructor <;> norm_num

end CriticalAnchoredGauge

section MiddleFactorDefect

open scoped Matrix

/-- **Middle-factor defect Proposition 1a** (`theory/acquisition/middle-factor-defect-cap.md` §1):
if `A = K + i H` (`K, H` Hermitian) and `A * S + S * Aᴴ = T`, then
`A * S² + S² * Aᴴ = T * S + S * T - 2 * (S * K * S)`. -/
theorem middle_factor_lyap_S_sq {n : Type*} [Fintype n] [DecidableEq n]
    (K H T S : Matrix n n ℂ) (hK : Kᴴ = K) (hH : Hᴴ = H)
    (hS : (K + Complex.I • H) * S + S * (K + Complex.I • H)ᴴ = T) :
    (K + Complex.I • H) * (S * S) + (S * S) * (K + Complex.I • H)ᴴ =
      T * S + S * T - (2 : ℂ) • (S * K * S) := by
  set A : Matrix n n ℂ := K + Complex.I • H
  have hsum : A + Aᴴ = (2 : ℂ) • K := by
    have hA : Aᴴ = K - Complex.I • H := by
      simp [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK, hH, sub_eq_add_neg]
    rw [hA, two_smul]
    ext i j
    simp [A]
  have h1 : A * (S * S) + (S * S) * Aᴴ =
      (A * S + S * Aᴴ) * S + S * (A * S + S * Aᴴ) - S * (A + Aᴴ) * S := by
    noncomm_ring
  rw [h1, hS, hsum, Matrix.mul_smul, Matrix.smul_mul]

/-- **Middle-factor defect Proposition 1b**:
differentiating `A * S + S * Aᴴ = T` gives `A * S' + S' * Aᴴ = T * S + S * T`, so
`A * (S' - S²) + (S' - S²) * Aᴴ = 2 • (S * K * S)`. -/
theorem middle_factor_lyap_diff_S {n : Type*} [Fintype n] [DecidableEq n]
    (K H T S S' : Matrix n n ℂ) (hK : Kᴴ = K) (hH : Hᴴ = H)
    (hS : (K + Complex.I • H) * S + S * (K + Complex.I • H)ᴴ = T)
    (hS' : (K + Complex.I • H) * S' + S' * (K + Complex.I • H)ᴴ = T * S + S * T) :
    (K + Complex.I • H) * (S' - S * S) + (S' - S * S) * (K + Complex.I • H)ᴴ =
      (2 : ℂ) • (S * K * S) := by
  have hsq := middle_factor_lyap_S_sq K H T S hK hH hS
  have hexp : (K + Complex.I • H) * (S' - S * S) + (S' - S * S) * (K + Complex.I • H)ᴴ =
      ((K + Complex.I • H) * S' + S' * (K + Complex.I • H)ᴴ) -
      ((K + Complex.I • H) * (S * S) + (S * S) * (K + Complex.I • H)ᴴ) := by
    noncomm_ring
  rw [hexp, hS', hsq]
  ext i j
  simp

/-- **Middle-factor defect Proposition 1c**:
with `C = 1 + (2 * g) • S` and `C' = 2 • S + (2 * g) • (S² + 2 • P)`,
`C - C² + g • C' = (4 * g ^ 2) • (P - (1 / 2 : ℂ) • (S * S))`. -/
theorem middle_factor_CDC_identity {R : Type*} [Ring R] [Algebra ℂ R]
    (S P : R) (g : ℂ) :
    let C := (1 : R) + (2 * g) • S
    let C' := (2 : ℂ) • S + (2 * g) • (S * S + (2 : ℂ) • P)
    C - C * C + g • C' = (4 * g ^ 2) • (P - (1 / 2 : ℂ) • (S * S)) := by
  intro C C'
  dsimp [C, C']
  simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> ring

end MiddleFactorDefect

section MiddleFactorLowerBound

/-- **Theorem 3a** (`theory/acquisition/middle-factor-defect-cap.md` §2):
`c(g) = (1 - √(1 - g²)) / 2 ≤ g / 4` for all `0 ≤ g ≤ 4 / 5`. -/
theorem middle_factor_c_le_quarter_g (g : ℝ) (hg0 : 0 ≤ g) (hg45 : g ≤ 4 / 5) :
    (1 - Real.sqrt (1 - g ^ 2)) / 2 ≤ g / 4 := by
  have h1 : 0 ≤ 1 - g ^ 2 := by nlinarith
  have h2g : 0 ≤ 2 - g := by linarith
  have hsq : (2 - g) ^ 2 ≤ (2 * Real.sqrt (1 - g ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1]
    nlinarith
  have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (1 - g ^ 2) := by positivity
  have hlin : 2 - g ≤ 2 * Real.sqrt (1 - g ^ 2) := by
    nlinarith [sq_nonneg (2 * Real.sqrt (1 - g ^ 2) - (2 - g))]
  linarith

/-- **Theorem 3b**: `c(g) ≤ 1 / 4` whenever `g² ≤ 3 / 4`. -/
theorem middle_factor_c_le_quarter (g : ℝ) (hg : g ^ 2 ≤ 3 / 4) :
    (1 - Real.sqrt (1 - g ^ 2)) / 2 ≤ 1 / 4 := by
  have h14 : (1 / 2 : ℝ) ^ 2 ≤ 1 - g ^ 2 := by linarith
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - g ^ 2) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt h14
  linarith

/-- **Theorem 3c**: `c(g) < g² / 2` strictly for all `0 < g < 1`. -/
theorem middle_factor_c_lt_half_sq (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) :
    (1 - Real.sqrt (1 - g ^ 2)) / 2 < g ^ 2 / 2 := by
  have hpos : 0 < 1 - g ^ 2 := by nlinarith
  have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos hg0
  have hsq_lt : (1 - g ^ 2) ^ 2 < 1 - g ^ 2 := by nlinarith [mul_pos hpos hg2_pos]
  have hlt : 1 - g ^ 2 < Real.sqrt (1 - g ^ 2) :=
    (Real.lt_sqrt (by linarith)).mpr hsq_lt
  linarith

/-- **Theorem 3d (Energy nonnegativity)** (`theory/acquisition/middle-factor-defect-cap.md` §2):
for any real inner-product space `E`, unit vector `v` (`‖v‖ = 1`), vector `w = Op v`,
`g` with `g² ≤ 1`, and `π ≤ 1`, writing `c = (1 - √(1 - g²)) / 2` and `Δ = 2 * ⟪v, w⟫ - 1`,
we have `0 ≤ ‖w‖² - (1 - c) * Δ - (g² / 4) * π`. -/
theorem middle_factor_energy_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (hv : ‖v‖ = 1) (g π : ℝ) (hg : g ^ 2 ≤ 1) (hπ : π ≤ 1) :
    let c := (1 - Real.sqrt (1 - g ^ 2)) / 2
    0 ≤ ‖w‖ ^ 2 - (1 - c) * (2 * @inner ℝ E _ v w - 1) - (g ^ 2 / 4) * π := by
  intro c
  have hpos : 0 ≤ 1 - g ^ 2 := by linarith
  have hc_prod : c * (1 - c) = g ^ 2 / 4 := by
    dsimp [c]
    have hsq : (Real.sqrt (1 - g ^ 2)) ^ 2 = 1 - g ^ 2 := Real.sq_sqrt hpos
    linarith [show (1 - Real.sqrt (1 - g ^ 2)) / 2 * (1 - (1 - Real.sqrt (1 - g ^ 2)) / 2) =
      (1 - (Real.sqrt (1 - g ^ 2)) ^ 2) / 4 by ring]
  have hv_inner : @inner ℝ E _ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hnorm_sq : ‖w - (1 - c) • v‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * (1 - c) * @inner ℝ E _ v w + (1 - c) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm]
    ring
  have hid : ‖w‖ ^ 2 - (1 - c) * (2 * @inner ℝ E _ v w - 1) - (g ^ 2 / 4) * π =
      ‖w - (1 - c) • v‖ ^ 2 + (g ^ 2 / 4) * (1 - π) := by
    linarith
  rw [hid]
  have h1 : 0 ≤ ‖w - (1 - c) • v‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (g ^ 2 / 4) * (1 - π) := mul_nonneg (by positivity) (sub_nonneg.mpr hπ)
  linarith

/-- **Exact Rayleigh-defect identity** (`middle-factor-defect-cap.md` §1 & §5):
writing `Op v = v + R v` (`R = L + (g/2) T`) on a unit vector `v` (`‖v‖ = 1`),
`Δ = 2 ⟨v, Op v⟩ - 1 = 1 + 2 ⟨v, R v⟩` and `‖Op v‖² = Δ + ‖R v‖²`.
Hence the eigenvector equation `‖Op v‖² = (1 + λ) * Δ + (g² / 4) * π` is equivalent to
`λ * Δ = ‖R v‖² - (g² / 4) * π`. -/
theorem middle_factor_rayleigh_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v rv : E) (hv : ‖v‖ = 1) (lam g π : ℝ)
    (heig : ‖v + rv‖ ^ 2 = (1 + lam) * (2 * @inner ℝ E _ v (v + rv) - 1) + (g ^ 2 / 4) * π) :
    let delta := 1 + 2 * @inner ℝ E _ v rv
    delta = 2 * @inner ℝ E _ v (v + rv) - 1 ∧
      lam * delta = ‖rv‖ ^ 2 - (g ^ 2 / 4) * π := by
  intro delta
  have hv_inner : @inner ℝ E _ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hdelta : delta = 2 * @inner ℝ E _ v (v + rv) - 1 := by
    dsimp [delta]
    rw [inner_add_right, hv_inner]
    ring
  have hnorm : ‖v + rv‖ ^ 2 = delta + ‖rv‖ ^ 2 := by
    dsimp [delta]
    rw [norm_add_sq_real, hv, one_pow]
  refine ⟨hdelta, ?_⟩
  rw [← hdelta, hnorm] at heig
  linarith

end MiddleFactorLowerBound

end ObeliskV3M.TheoremR1AndAdjoint
