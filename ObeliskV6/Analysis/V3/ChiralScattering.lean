import Mathlib
import ObeliskV6.Analysis.V3.PolarBridge

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ChiralScattering.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Topological chiral polarity: Gram blindness, Maxwell–Calladine index, and port reflection

Not canon. This machine-checks the exact matrix algebra behind
`theory/dynamics/topological-chiral-polarity.md`:

1. **Gram blindness of chiral bridge polarity (`gram_plus_eq_triv`, `gram_minus_eq_triv`):**
   For any unitary shift `U` (`Uᴴ U = I`, `U Uᴴ = I`) and real weights `u, v`, the three footprint
   operators `B_triv = v I + u U`, `B_+ = u I + v U`, and `B_- = u I + v Uᴴ` share the exact same
   cell overlap Gram matrix `Bᴴ B`. Topological winding lives in `Q = B G^{-1/2}`, not in `G`.
2. **Maxwell–Calladine index on `ker R` (`ker_chiral_index`):**
   For `PolarBridge.PolarData` on `T ⊕ m` with chiral grading `Γ = I_T ⊕ (−I_m)` and active
   projector `Π = Π_int ⊕ Π_cell`, `Tr(Γ (I − Π)) = card T − card m`, independent of `B`.
3. **Scattering unitarity and Fulga–Akhmerov–Beenakker chiral port reflection
   (`scattering_unitary`, `chiral_scattering_herm`, `left_reflection_herm`,
   `left_reflection_defect_eq`, `left_reflection_sq_eq_one`):**
   For Hermitian `K` anticommuting with `Γ`, port coupling `W` intertwining `Γ W = W τ`, and
   resolvent `R_res` inverting `W Wᴴ + i K`, the scattering matrix `S = I − 2 Wᴴ R_res W` is
   unitary, `τ S` is Hermitian, and on a split port `P_L ⊕ P_R` the left chiral reflection block
   `H_L = τ_L r_L` is Hermitian with `I − H_L² = t_RLᴴ t_RL ⪰ 0` (and `H_L² = I` when `t_RL = 0`).
-/

namespace ObeliskV3M.ChiralScattering

open Matrix
open scoped ComplexOrder

/-! ## 1. Gram blindness of polarized ring bridges -/

section GramBlindness

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `B_triv = v I + u U`. -/
def Btriv (u v : ℝ) (U : Matrix m m ℂ) : Matrix m m ℂ :=
  (v : ℂ) • (1 : Matrix m m ℂ) + (u : ℂ) • U

/-- `B_+ = u I + v U`. -/
def Bplus (u v : ℝ) (U : Matrix m m ℂ) : Matrix m m ℂ :=
  (u : ℂ) • (1 : Matrix m m ℂ) + (v : ℂ) • U

/-- `B_- = u I + v Uᴴ`. -/
def Bminus (u v : ℝ) (U : Matrix m m ℂ) : Matrix m m ℂ :=
  (u : ℂ) • (1 : Matrix m m ℂ) + (v : ℂ) • Uᴴ

/-- **Gram blindness (`+` vs trivial).** `(u I + v U)ᴴ(u I + v U) = (v I + u U)ᴴ(v I + u U)`. -/
theorem gram_plus_eq_triv (u v : ℝ) (U : Matrix m m ℂ) (hU : Uᴴ * U = 1) :
    (Bplus u v U)ᴴ * Bplus u v U = (Btriv u v U)ᴴ * Btriv u v U := by
  simp only [Bplus, Btriv, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hU]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Gram blindness (`−` vs trivial).** `(u I + v Uᴴ)ᴴ(u I + v Uᴴ) = (v I + u U)ᴴ(v I + u U)`. -/
theorem gram_minus_eq_triv (u v : ℝ) (U : Matrix m m ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    (Bminus u v U)ᴴ * Bminus u v U = (Btriv u v U)ᴴ * Btriv u v U := by
  simp only [Bminus, Btriv, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hU₁, hU₂]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end GramBlindness

/-! ## 2. Chiral grading and Maxwell–Calladine index on `ker R` -/

section Index

variable {T m : Type*} [Fintype T] [Fintype m] [DecidableEq T] [DecidableEq m]

/-- Joint interior–exterior chiral grading `Γ = I_T ⊕ (−I_m)`. -/
def chiralGrading : Matrix (T ⊕ m) (T ⊕ m) ℂ :=
  fromBlocks (1 : Matrix T T ℂ) 0 0 (-(1 : Matrix m m ℂ))

theorem chiralGrading_anticomm_K (B : Matrix T m ℂ) :
    chiralGrading * fromBlocks 0 B Bᴴ 0 + fromBlocks 0 B Bᴴ 0 * chiralGrading = 0 := by
  simp [chiralGrading, fromBlocks_multiply, fromBlocks_add]

/-- **Maxwell–Calladine index on `ker R`.** For any polar data `d`, the active chiral trace
`Tr(Γ Π)` vanishes (`Tr(Q Qᴴ) = Tr(Qᴴ Q)`), so `Tr(Γ (I − Π)) = card T − card m`. -/
theorem ker_chiral_index (d : PolarBridge.PolarData T m) :
    (chiralGrading * (1 - d.Pfull)).trace = (Fintype.card T : ℂ) - (Fintype.card m : ℂ) := by
  have hPi_eq : d.Pi.trace = d.Pc.trace := by
    rw [← d.hPi, ← d.hPc, trace_mul_comm]
  have hprod : chiralGrading * (1 - d.Pfull) = fromBlocks (1 - d.Pi) 0 0 (-(1 - d.Pc)) := by
    ext (i | i) (j | j)
    · simp [chiralGrading, PolarBridge.PolarData.Pfull, Matrix.mul_sub, fromBlocks_multiply]
    · simp [chiralGrading, PolarBridge.PolarData.Pfull, Matrix.mul_sub, fromBlocks_multiply]
    · simp [chiralGrading, PolarBridge.PolarData.Pfull, Matrix.mul_sub, fromBlocks_multiply]
    · simp [chiralGrading, PolarBridge.PolarData.Pfull, Matrix.mul_sub, fromBlocks_multiply]
      ring
  have htr : (fromBlocks (1 - d.Pi) 0 0 (-(1 - d.Pc))).trace
      = (1 - d.Pi).trace + (-(1 - d.Pc)).trace := by
    simp [trace, Fintype.sum_sum_type]
  rw [hprod, htr, trace_neg, trace_sub, trace_sub, trace_one, trace_one, hPi_eq]
  ring

end Index

/-! ## 3. Cayley scattering unitarity and chiral port reflection -/

section Scattering

variable {N P : Type*} [Fintype N] [Fintype P] [DecidableEq N]

/-- Scattering matrix `S = I − 2 Wᴴ R_res W` associated with resolvent `R_res = (W Wᴴ + i K)⁻¹`. -/
def scatter [DecidableEq P] (W : Matrix N P ℂ) (Rres : Matrix N N ℂ) : Matrix P P ℂ :=
  1 - (2 : ℂ) • (Wᴴ * Rres * W)

/-- Key resolvent identity: `(W Wᴴ + i K) R = I` and `Kᴴ = K` imply `R + Rᴴ = 2 Rᴴ W Wᴴ R`. -/
theorem resolvent_sum_eq (K : Matrix N N ℂ) (W : Matrix N P ℂ) (Rres : Matrix N N ℂ)
    (hK : Kᴴ = K) (hR : (W * Wᴴ + Complex.I • K) * Rres = 1) :
    Rres + Rresᴴ = (2 : ℂ) • (Rresᴴ * W * Wᴴ * Rres) := by
  have hAdj : Rresᴴ * (W * Wᴴ - Complex.I • K) = 1 := by
    have hc := congrArg conjTranspose hR
    rwa [conjTranspose_mul, conjTranspose_one, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_smul, Complex.star_def, Complex.conj_I, hK,
      neg_smul, ← sub_eq_add_neg] at hc
  calc
    Rres + Rresᴴ = Rresᴴ * 1 + 1 * Rres := by rw [Matrix.mul_one, Matrix.one_mul, add_comm]
    _ = Rresᴴ * ((W * Wᴴ + Complex.I • K) * Rres) + (Rresᴴ * (W * Wᴴ - Complex.I • K)) * Rres := by
      rw [hR, hAdj]
    _ = Rresᴴ * ((W * Wᴴ + Complex.I • K) + (W * Wᴴ - Complex.I • K)) * Rres := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (2 : ℂ) • (Rresᴴ * W * Wᴴ * Rres) := by
      have hmid : (W * Wᴴ + Complex.I • K) + (W * Wᴴ - Complex.I • K) = (2 : ℂ) • (W * Wᴴ) := by
        ext i j; simp; ring
      rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]

/-- **Scattering unitarity.** `Sᴴ S = I`. -/
theorem scattering_unitary [DecidableEq P] (K : Matrix N N ℂ) (W : Matrix N P ℂ)
    (Rres : Matrix N N ℂ) (hK : Kᴴ = K) (hR : (W * Wᴴ + Complex.I • K) * Rres = 1) :
    (scatter W Rres)ᴴ * scatter W Rres = 1 := by
  have hsum := resolvent_sum_eq K W Rres hK hR
  have hconj : (scatter W Rres)ᴴ = 1 - (2 : ℂ) • (Wᴴ * Rresᴴ * W) := by
    simp [scatter, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, Matrix.mul_assoc]
  have hcore : (2 : ℂ) • (Wᴴ * Rres * W) + (2 : ℂ) • (Wᴴ * Rresᴴ * W) -
      (2 * 2 : ℂ) • ((Wᴴ * Rresᴴ * W) * (Wᴴ * Rres * W)) = 0 := by
    have h4 : (Wᴴ * Rresᴴ * W) * (Wᴴ * Rres * W) = Wᴴ * (Rresᴴ * W * Wᴴ * Rres) * W := by
      simp only [Matrix.mul_assoc]
    have h2 : Wᴴ * Rres * W + Wᴴ * Rresᴴ * W = (2 : ℂ) • (Wᴴ * (Rresᴴ * W * Wᴴ * Rres) * W) := by
      calc
        Wᴴ * Rres * W + Wᴴ * Rresᴴ * W = Wᴴ * (Rres + Rresᴴ) * W := by
          simp only [Matrix.mul_add, Matrix.add_mul]
        _ = (2 : ℂ) • (Wᴴ * (Rresᴴ * W * Wᴴ * Rres) * W) := by
          rw [hsum, Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_add, h2, h4, smul_smul]
    norm_num
  rw [hconj, scatter]
  have hexp : (1 - (2 : ℂ) • (Wᴴ * Rresᴴ * W)) * (1 - (2 : ℂ) • (Wᴴ * Rres * W))
      = 1 - ((2 : ℂ) • (Wᴴ * Rres * W) + (2 : ℂ) • (Wᴴ * Rresᴴ * W) -
        (2 * 2 : ℂ) • ((Wᴴ * Rresᴴ * W) * (Wᴴ * Rres * W))) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hcore, sub_zero]

/-- **Chiral scattering Hermiticity.** When `Γ K + K Γ = 0` and `Γ W = W τ`, `τ S` is Hermitian. -/
theorem chiral_scattering_herm [DecidableEq P] (K Γ : Matrix N N ℂ) (W : Matrix N P ℂ)
    (τ : Matrix P P ℂ) (Rres : Matrix N N ℂ) (hK : Kᴴ = K) (hΓ : Γᴴ = Γ) (hΓ2 : Γ * Γ = 1)
    (hanti : Γ * K + K * Γ = 0) (hτ : τᴴ = τ) (hτ2 : τ * τ = 1) (hGW : Γ * W = W * τ)
    (hR_left : (W * Wᴴ + Complex.I • K) * Rres = 1) :
    (τ * scatter W Rres)ᴴ = τ * scatter W Rres := by
  have hGK : Γ * K * Γ = -K := by
    have h1 : (Γ * K + K * Γ) * Γ = 0 := by rw [hanti, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_assoc K Γ Γ, hΓ2, Matrix.mul_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hWG : Wᴴ * Γ = τ * Wᴴ := by
    have hc := congrArg conjTranspose hGW
    rwa [conjTranspose_mul, conjTranspose_mul, hΓ, hτ] at hc
  have hGAG : Γ * (W * Wᴴ + Complex.I • K) * Γ = W * Wᴴ - Complex.I • K := by
    calc
      Γ * (W * Wᴴ + Complex.I • K) * Γ
          = (Γ * W) * (Wᴴ * Γ) + Complex.I • (Γ * K * Γ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
      _ = W * (τ * τ) * Wᴴ - Complex.I • K := by
        rw [hGW, hWG, hGK, smul_neg, ← sub_eq_add_neg]
        simp only [Matrix.mul_assoc]
      _ = W * Wᴴ - Complex.I • K := by rw [hτ2, Matrix.mul_one]
  have hR_adj : Rresᴴ = Γ * Rres * Γ := by
    have hc := congrArg conjTranspose hR_left
    rw [conjTranspose_mul, conjTranspose_one, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_smul, Complex.star_def, Complex.conj_I, hK,
      neg_smul, ← sub_eq_add_neg] at hc
    have hinv : (W * Wᴴ - Complex.I • K) * (Γ * Rres * Γ) = 1 := by
      rw [← hGAG]
      calc
        (Γ * (W * Wᴴ + Complex.I • K) * Γ) * (Γ * Rres * Γ)
            = Γ * ((W * Wᴴ + Complex.I • K) * (Γ * Γ) * Rres) * Γ := by
          simp only [Matrix.mul_assoc]
        _ = Γ * (1 * Γ) := by
          rw [hΓ2, Matrix.mul_one]
          have hmid : (W * Wᴴ + Complex.I • K) * Rres * Γ = 1 * Γ := by rw [hR_left]
          simpa only [Matrix.mul_assoc] using congrArg (fun M => Γ * M) hmid
        _ = 1 := by rw [Matrix.one_mul, hΓ2]
    calc
      Rresᴴ = Rresᴴ * 1 := (Matrix.mul_one _).symm
      _ = Rresᴴ * ((W * Wᴴ - Complex.I • K) * (Γ * Rres * Γ)) := by rw [hinv]
      _ = (Rresᴴ * (W * Wᴴ - Complex.I • K)) * (Γ * Rres * Γ) := by simp only [Matrix.mul_assoc]
      _ = Γ * Rres * Γ := by rw [hc, Matrix.one_mul]
  have hS_adj : (scatter W Rres)ᴴ = 1 - (2 : ℂ) • (Wᴴ * Rresᴴ * W) := by
    simp [scatter, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, Matrix.mul_assoc]
  have hcore : Wᴴ * Rresᴴ * W * τ = τ * (Wᴴ * Rres * W) := by
    rw [hR_adj]
    calc
      Wᴴ * (Γ * Rres * Γ) * W * τ = (Wᴴ * Γ) * Rres * (Γ * W) * τ := by
        simp only [Matrix.mul_assoc]
      _ = τ * Wᴴ * Rres * W * (τ * τ) := by
        rw [hWG, hGW]
        simp only [Matrix.mul_assoc]
      _ = τ * (Wᴴ * Rres * W) := by rw [hτ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, hτ, hS_adj, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hcore,
    scatter, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

end Scattering

/-! ## 4. Split-port boundary reflection block and zero-transmission quantization -/

section SplitPort

variable {PL PR : Type*} [Fintype PL] [Fintype PR]

/-- Left chiral reflection block `H_L = τ_L r_L` extracted from a unitary chiral scattering matrix. -/
def leftChiralReflection (τL : Matrix PL PL ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ) :
    Matrix PL PL ℂ :=
  τL * S.toBlocks₁₁

/-- **Hermiticity of `H_L`.** If `(τ_L ⊕ τ_R) S` is Hermitian, then `H_L = τ_L r_L` is Hermitian. -/
theorem left_reflection_herm (τL : Matrix PL PL ℂ) (τR : Matrix PR PR ℂ)
    (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)
    (hH : (fromBlocks τL 0 0 τR * S)ᴴ = fromBlocks τL 0 0 τR * S) :
    (leftChiralReflection τL S)ᴴ = leftChiralReflection τL S := by
  have hblk := congrArg toBlocks₁₁ hH
  have hS : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
    (fromBlocks_toBlocks S).symm
  conv_lhs at hblk => rw [hS]
  conv_rhs at hblk => rw [hS]
  simpa [leftChiralReflection, fromBlocks_multiply, fromBlocks_conjTranspose] using hblk

/-- **Unitarity defect of `H_L`.** When `Sᴴ S = I`, `τ_Lᴴ = τ_L`, `τ_L² = I`, and `H_Lᴴ = H_L`,
we have `I − H_L² = t_RLᴴ t_RL ⪰ 0`. -/
theorem left_reflection_defect_eq [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ)
    (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ) (hU : Sᴴ * S = 1) (hτL : τLᴴ = τL) (hτL2 : τL * τL = 1)
    (hHL : (leftChiralReflection τL S)ᴴ = leftChiralReflection τL S) :
    1 - leftChiralReflection τL S * leftChiralReflection τL S = S.toBlocks₂₁ᴴ * S.toBlocks₂₁ := by
  have h11_one : ((1 : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h11 : S.toBlocks₁₁ᴴ * S.toBlocks₁₁ + S.toBlocks₂₁ᴴ * S.toBlocks₂₁ = 1 := by
    have hblk := congrArg toBlocks₁₁ hU
    have hS : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
      (fromBlocks_toBlocks S).symm
    conv_lhs at hblk => rw [hS]
    rw [h11_one] at hblk
    simpa [fromBlocks_conjTranspose, fromBlocks_multiply] using hblk
  have hsq : leftChiralReflection τL S * leftChiralReflection τL S = S.toBlocks₁₁ᴴ * S.toBlocks₁₁ := by
    calc
      leftChiralReflection τL S * leftChiralReflection τL S
          = (leftChiralReflection τL S)ᴴ * leftChiralReflection τL S := by rw [hHL]
      _ = S.toBlocks₁₁ᴴ * (τLᴴ * τL) * S.toBlocks₁₁ := by
        simp [leftChiralReflection, conjTranspose_mul, Matrix.mul_assoc]
      _ = S.toBlocks₁₁ᴴ * S.toBlocks₁₁ := by rw [hτL, hτL2, Matrix.mul_one]
  rw [hsq]
  exact (eq_sub_of_add_eq' h11).symm

/-- Consequently `I − H_L²` is positive semidefinite (`‖H_L‖_op ≤ 1`). -/
theorem left_reflection_defect_posSemidef [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ)
    (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ) (hU : Sᴴ * S = 1) (hτL : τLᴴ = τL) (hτL2 : τL * τL = 1)
    (hHL : (leftChiralReflection τL S)ᴴ = leftChiralReflection τL S) :
    (1 - leftChiralReflection τL S * leftChiralReflection τL S).PosSemidef := by
  rw [left_reflection_defect_eq τL S hU hτL hτL2 hHL]
  exact posSemidef_conjTranspose_mul_self _

/-- **Zero-transmission quantization.** When bulk transmission `t_RL = S₂₁` vanishes, `H_L² = I`,
so every eigenvalue of `H_L` is `±1` and its half-signature is an exact integer. -/
theorem left_reflection_sq_eq_one [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ)
    (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ) (hU : Sᴴ * S = 1) (hτL : τLᴴ = τL) (hτL2 : τL * τL = 1)
    (hHL : (leftChiralReflection τL S)ᴴ = leftChiralReflection τL S)
    (ht : S.toBlocks₂₁ = 0) :
    leftChiralReflection τL S * leftChiralReflection τL S = 1 := by
  have hd := left_reflection_defect_eq τL S hU hτL hτL2 hHL
  rw [ht, conjTranspose_zero, Matrix.zero_mul] at hd
  exact (sub_eq_zero.mp hd).symm

end SplitPort

/-! ## 5. Cone-taper Burgers sum, exact apex-to-base zero mode, and damped port reflection -/

section ConeTaper

/-- **Telescoping taper-Burgers charge.** Across `R` ring-coarsening steps `m_0 → m_1 → … → m_R`,
the local sector deficits `m_r − m_{r+1}` sum to `m_0 − m_R` (`m_0 − 1` when `m_R = 1` at the apex,
and `0` across interior steps of a constant-`m` cylinder). -/
theorem taper_burgers_sum (R : ℕ) (m : ℕ → ℤ) :
    (∑ r ∈ Finset.range R, (m r - m (r + 1))) = m 0 - m R := by
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Axisymmetric `(R + 1) × R` scale-transfer matrix `B_0(u, v)` coupling `R` exterior rings into
`R` interior rings plus the interior-only apex channel `Fin.last R`. -/
def apexChainB (R : ℕ) (u v : ℝ) : Matrix (Fin (R + 1)) (Fin R) ℂ :=
  of fun i j =>
    if i.val = j.val then (u : ℂ)
    else if i.val = j.val + 1 then (v : ℂ)
    else 0

/-- Unnormalized exact interior zero mode `ψ_r = (−u)^r v^{R − r}` on `Fin (R + 1)`. -/
def apexZeroVec (R : ℕ) (u v : ℝ) : Fin (R + 1) → ℂ :=
  fun i => (-(u : ℂ)) ^ i.val * (v : ℂ) ^ (R - i.val)

/-- **Endpoint localization ratio.** `ψ_0 = v^R` (base) and `ψ_R = (−u)^R` (apex): `|u| > |v|`
pins `ψ` exponentially to the apex, while `|u| < |v|` pumps `ψ` exponentially to the base. -/
theorem apex_zero_endpoints (R : ℕ) (u v : ℝ) :
    apexZeroVec R u v ⟨0, Nat.zero_lt_succ R⟩ = (v : ℂ) ^ R ∧
      apexZeroVec R u v (Fin.last R) = (-(u : ℂ)) ^ R := by
  simp [apexZeroVec, Fin.last]

/-- **Exact kernel identity (`B_0ᴴ ψ = 0`).** `ψ(u, v)` is an exact interior self-stress zero mode
for every `R`, `u`, and `v`. -/
theorem apex_chain_adj_ker (R : ℕ) (u v : ℝ) :
    (apexChainB R u v)ᴴ *ᵥ apexZeroVec R u v = 0 := by
  ext j
  have hj1 : j.val + 1 < R + 1 := Nat.succ_lt_succ j.isLt
  let i0 : Fin (R + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let i1 : Fin (R + 1) := ⟨j.val + 1, hj1⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  rw [Pi.zero_apply, mulVec, dotProduct]
  have hvanish : ∀ k : Fin (R + 1), k ≠ i0 ∧ k ≠ i1 →
      (apexChainB R u v)ᴴ j k * apexZeroVec R u v k = 0 := by
    intro k ⟨hk0, hk1⟩
    have h0 : k.val ≠ j.val := fun h => hk0 (Fin.ext h)
    have h1 : k.val ≠ j.val + 1 := fun h => hk1 (Fin.ext h)
    simp [apexChainB, conjTranspose_apply, h0, h1]
  rw [Fintype.sum_eq_add i0 i1 hne hvanish]
  have hsub : R - j.val = (R - (j.val + 1)) + 1 := by omega
  have hi0 : (apexChainB R u v)ᴴ j i0 = (u : ℂ) := by
    simp [i0, apexChainB, conjTranspose_apply]
  have hi1 : (apexChainB R u v)ᴴ j i1 = (v : ℂ) := by
    simp [i1, apexChainB, conjTranspose_apply]
  rw [hi0, hi1]
  simp only [apexZeroVec, i0, i1, pow_succ, hsub]
  ring

/-- **Exact zero eigenstate of the chiral bridge (`K_0 (ψ, 0) = 0`).** -/
theorem apex_chain_chiral_ker (R : ℕ) (u v : ℝ) :
    fromBlocks (0 : Matrix (Fin (R + 1)) (Fin (R + 1)) ℂ) (apexChainB R u v)
        (apexChainB R u v)ᴴ (0 : Matrix (Fin R) (Fin R) ℂ) *ᵥ
      Sum.elim (apexZeroVec R u v) (0 : Fin R → ℂ) = 0 := by
  simp [fromBlocks_mulVec, apex_chain_adj_ker]

/-- **Damped single-port chiral Hermiticity.** Adding isotropic Obelisk damping `k_0 I`
(`(k_0 I + W Wᴴ + i K) R_res = I`) preserves `(τ S)ᴴ = τ S`; in particular, a single-channel apex
interior port (`τ = +1`) has a strictly real reflection scalar `r_apex ∈ ℝ` for every `B`. -/
theorem damped_chiral_scattering_herm {N P : Type*} [Fintype N] [Fintype P] [DecidableEq N]
    [DecidableEq P] (k0 : ℝ) (K Γ : Matrix N N ℂ) (W : Matrix N P ℂ) (τ : Matrix P P ℂ)
    (Rres : Matrix N N ℂ) (hK : Kᴴ = K) (hΓ : Γᴴ = Γ) (hΓ2 : Γ * Γ = 1)
    (hanti : Γ * K + K * Γ = 0) (hτ : τᴴ = τ) (hτ2 : τ * τ = 1) (hGW : Γ * W = W * τ)
    (hR : ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * Rres = 1) :
    (τ * scatter W Rres)ᴴ = τ * scatter W Rres := by
  have hGK : Γ * K * Γ = -K := by
    have h1 : (Γ * K + K * Γ) * Γ = 0 := by rw [hanti, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_assoc K Γ Γ, hΓ2, Matrix.mul_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hWG : Wᴴ * Γ = τ * Wᴴ := by
    have hc := congrArg conjTranspose hGW
    rwa [conjTranspose_mul, conjTranspose_mul, hΓ, hτ] at hc
  have hGAG : Γ * ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * Γ
      = (k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K := by
    calc
      Γ * ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * Γ
          = (k0 : ℂ) • (Γ * Γ) + (Γ * W) * (Wᴴ * Γ) + Complex.I • (Γ * K * Γ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc]
      _ = (k0 : ℂ) • (1 : Matrix N N ℂ) + W * (τ * τ) * Wᴴ - Complex.I • K := by
        rw [hΓ2, hGW, hWG, hGK, smul_neg, ← sub_eq_add_neg]
        simp only [Matrix.mul_assoc]
      _ = (k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K := by
        rw [hτ2, Matrix.mul_one]
  have hR_adj : Rresᴴ = Γ * Rres * Γ := by
    have hc : Rresᴴ * ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K) = 1 := by
      have h0 := congrArg conjTranspose hR
      simpa only [conjTranspose_mul, conjTranspose_one, conjTranspose_add, conjTranspose_smul,
        conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, hK,
        neg_smul, ← sub_eq_add_neg] using h0
    have hinv : ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K) * (Γ * Rres * Γ) = 1 := by
      rw [← hGAG]
      calc
        (Γ * ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * Γ) * (Γ * Rres * Γ)
            = Γ * (((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * (Γ * Γ) * Rres) * Γ := by
          simp only [Matrix.mul_assoc]
        _ = Γ * (1 * Γ) := by
          rw [hΓ2, Matrix.mul_one]
          have hmid : ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ + Complex.I • K) * Rres * Γ
              = 1 * Γ := by rw [hR]
          simpa only [Matrix.mul_assoc] using congrArg (fun M => Γ * M) hmid
        _ = 1 := by rw [Matrix.one_mul, hΓ2]
    calc
      Rresᴴ = Rresᴴ * 1 := (Matrix.mul_one _).symm
      _ = Rresᴴ * (((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K) * (Γ * Rres * Γ)) := by
        rw [hinv]
      _ = (Rresᴴ * ((k0 : ℂ) • (1 : Matrix N N ℂ) + W * Wᴴ - Complex.I • K)) * (Γ * Rres * Γ) := by
        simp only [Matrix.mul_assoc]
      _ = Γ * Rres * Γ := by rw [hc, Matrix.one_mul]
  have hS_adj : (scatter W Rres)ᴴ = 1 - (2 : ℂ) • (Wᴴ * Rresᴴ * W) := by
    simp [scatter, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, Matrix.mul_assoc]
  have hcore : Wᴴ * Rresᴴ * W * τ = τ * (Wᴴ * Rres * W) := by
    rw [hR_adj]
    calc
      Wᴴ * (Γ * Rres * Γ) * W * τ = (Wᴴ * Γ) * Rres * (Γ * W) * τ := by
        simp only [Matrix.mul_assoc]
      _ = τ * Wᴴ * Rres * W * (τ * τ) := by
        rw [hWG, hGW]
        simp only [Matrix.mul_assoc]
      _ = τ * (Wᴴ * Rres * W) := by rw [hτ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, hτ, hS_adj, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hcore,
    scatter, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

end ConeTaper

end ObeliskV3M.ChiralScattering

#print axioms ObeliskV3M.ChiralScattering.gram_plus_eq_triv
#print axioms ObeliskV3M.ChiralScattering.gram_minus_eq_triv
#print axioms ObeliskV3M.ChiralScattering.ker_chiral_index
#print axioms ObeliskV3M.ChiralScattering.scattering_unitary
#print axioms ObeliskV3M.ChiralScattering.chiral_scattering_herm
#print axioms ObeliskV3M.ChiralScattering.left_reflection_herm
#print axioms ObeliskV3M.ChiralScattering.left_reflection_defect_posSemidef
#print axioms ObeliskV3M.ChiralScattering.left_reflection_sq_eq_one
#print axioms ObeliskV3M.ChiralScattering.taper_burgers_sum
#print axioms ObeliskV3M.ChiralScattering.apex_zero_endpoints
#print axioms ObeliskV3M.ChiralScattering.apex_chain_adj_ker
#print axioms ObeliskV3M.ChiralScattering.apex_chain_chiral_ker
#print axioms ObeliskV3M.ChiralScattering.damped_chiral_scattering_herm

