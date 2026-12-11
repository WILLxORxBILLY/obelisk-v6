import ObeliskV6.Analysis.Substrate.CliffordMultiplierChannel
import ObeliskV6.Analysis.Memory.NonInvertibleCharge

/-!
# Join: the `d = 2` doubled Clifford sign projections are the fusion channels of `ρ ⊗ ρ`

Mathlib (`ObeliskV6.Analysis.Substrate`). JOIN between the cube frame of
`CliffordCubeMatrix` at `d = 2` and `ObeliskV6.Analysis.Memory.NonInvertibleCharge`.

On the cube frame `Γ_i = gen (balancedCube 2) i` the doubled operators are `L_i = Γ_i ⊗ Γ_i`
(`Γ_iᵀ = Γ_i`, `cube_transpose`), and the Hermitian phase-adjusted pair word
`W₁₂ = √−1 · Γ₀ Γ₁` satisfies `W₁₂ᵀ ⊗ W₁₂ = L₀ L₁`.

**Proved.**
* `doubled_cube_eq`, `pair_word_doubled`: the two identities above, and
  `word (doubled) (full) = L₀ L₁`.
* `channel_reads`: the labelling `ℓ : Mask 2 → Option (Fin 3)` (`ff ↦ 1`, `ft ↦ e`, `tf ↦ m`,
  `tt ↦ f`) is a bijection onto the four `1`-dimensional representations of `Q₈`, with
  `χ_{ℓ s}(i) = sign s₀`, `χ_{ℓ s}(j) = sign s₁`, `χ_{ℓ s}(k) = sign s₀ · sign s₁`.
* `q8_fusion_join`: the four doubled sign projections `P_s` resolve the identity, and on `P_s`
  the operators `L₀`, `L₁`, `L₀ L₁` act as `χ_{ℓ s}(i)`, `χ_{ℓ s}(j)`, `χ_{ℓ s}(k)`; on characters
  `χ_ρ(g)² = Σ_s χ_{ℓ s}(g)`, the fusion rule `ρ ⊗ ρ = χ₁ ⊕ χₑ ⊕ χₘ ⊕ χ_f`.
* `fermion_mass`: for every sign law on two bits, `4 μ(f) = 1 − c₁ − c₂ + c₁₂`, the mass of the
  `(−1, −1)` channel; `pair_moment_lower_iff_fermion` : the pair bound `c₁₂ ≥ c₁ + c₂ − 1` of
  `CliffordSignLaw.pair_moment_lower` is exactly `μ(f) ≥ 0`.
* `choi_fermion_channel`: for a normalized positive matrix `J` on the doubled carrier, the fermion
  channel weight is `tr (P_f J) = (1 − tr (L₀ J) − tr (L₁ J) + tr (L₀ L₁ J)) / 4 ≥ 0`.
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Obelisk.Substrate.CliffordCarrier.Cube
open Matrix
open scoped BigOperators ComplexOrder Kronecker
open ObeliskV6.Bridges.QuaternionClass (Q)
open ObeliskV6.Analysis.Memory.NonInvertibleCharge (lin unitQ rhoChar rho_rho)

noncomputable section

/-! ## The doubled cube operators at `d = 2` -/

/-- The cube frame on two bits. -/
abbrev Γ (i : Fin 2) : Mat (Index 2) := gen (balancedCube 2) i

/-- The doubled operators `L_i = Γ_iᵀ ⊗ Γ_i`. -/
abbrev Ld (i : Fin 2) : Mat (Index 2 × Index 2) := doubled (balancedCube 2) (balancedCube 2) i

/-- The four doubled sign projections. -/
abbrev P (s : Mask 2) : Mat (Index 2 × Index 2) :=
  joint (doubled (balancedCube 2) (balancedCube 2)) s

theorem gen_cube_transpose {n : Nat} (i : Fin n) :
    (gen (balancedCube n) i)ᵀ = gen (balancedCube n) i := by
  change (complexMatrix n (axis i))ᵀ = complexMatrix n (axis i)
  rw [complexMatrix_eq_cube, cube_transpose]

/-- `L_i = Γ_i ⊗ Γ_i`. -/
theorem doubled_cube_eq (i : Fin 2) : Ld i = Γ i ⊗ₖ Γ i := by
  change (Γ i)ᵀ ⊗ₖ Γ i = _
  rw [gen_cube_transpose]

/-- The Hermitian phase-adjusted pair word. -/
def W₁₂ : Mat (Index 2) := Complex.I • (Γ 0 * Γ 1)

theorem W₁₂_hermitian : W₁₂ᴴ = W₁₂ := by
  unfold W₁₂
  rw [conjTranspose_smul, conjTranspose_mul, gen_hermitian, gen_hermitian,
    gen_anticomm _ (by decide : (1 : Fin 2) ≠ 0)]
  simp [Complex.conj_I]

/-- **`W₁₂ᵀ ⊗ W₁₂ = L₀ L₁`.** -/
theorem pair_word_doubled : W₁₂ᵀ ⊗ₖ W₁₂ = Ld 0 * Ld 1 := by
  rw [doubled_cube_eq, doubled_cube_eq, ← Matrix.mul_kronecker_mul]
  unfold W₁₂
  rw [transpose_smul, transpose_mul, gen_cube_transpose, gen_cube_transpose,
    gen_anticomm _ (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Complex.I_mul_I]
  ext p q
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem word_doubled_full : word (doubled (balancedCube 2) (balancedCube 2)) (fullMask 2) =
    Ld 0 * Ld 1 := by
  simp [word, fullMask, Fin.tail]

/-! ## The labelling by the `1`-dimensional representations of `Q₈` -/

/-- `ff ↦ 1`, `ft ↦ e`, `tf ↦ m`, `tt ↦ f`. -/
def ℓ (s : Mask 2) : Option (Fin 3) :=
  if s 0 then (if s 1 then some 2 else some 1) else (if s 1 then some 0 else none)

def signInt (b : Bool) : Int := if b then -1 else 1

theorem sign_eq_signInt (b : Bool) : sign b = (signInt b : ℝ) := by
  cases b <;> simp [sign, signInt]

theorem ℓ_injective : Function.Injective ℓ := by
  intro s t h
  revert s t
  decide

theorem ℓ_surjective : Function.Surjective ℓ := by
  intro a
  revert a
  decide

theorem ℓ_bijective : Function.Bijective ℓ := ⟨ℓ_injective, ℓ_surjective⟩

theorem lin_ℓ_table : ∀ s : Mask 2,
    lin (ℓ s) (unitQ 0) = signInt (s 0) ∧ lin (ℓ s) (unitQ 1) = signInt (s 1) ∧
      lin (ℓ s) (unitQ 2) = signInt (s 0) * signInt (s 1) := by
  decide +kernel

/-- **The labelling reads the characters.** -/
theorem channel_reads (s : Mask 2) :
    ((lin (ℓ s) (unitQ 0) : Int) : ℝ) = sign (s 0) ∧
      ((lin (ℓ s) (unitQ 1) : Int) : ℝ) = sign (s 1) ∧
      ((lin (ℓ s) (unitQ 2) : Int) : ℝ) = sign (s 0) * sign (s 1) := by
  obtain ⟨h0, h1, h2⟩ := lin_ℓ_table s
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, sign_eq_signInt]
  · rw [h1, sign_eq_signInt]
  · rw [h2, sign_eq_signInt, sign_eq_signInt]
    push_cast
    ring

/-- **`ρ ⊗ ρ` through the labelling.** -/
theorem rho_rho_channels (g : Q) :
    rhoChar g * rhoChar g = ∑ s : Mask 2, lin (ℓ s) g := by
  rw [ℓ_bijective.sum_comp (fun a => lin a g), Fintype.sum_option, Fin.sum_univ_three, rho_rho g]
  ring

theorem Ld_mul_P (i : Fin 2) (s : Mask 2) : Ld i * P s = sign (s i) • P s := by
  have h := word_mul_joint (balancedCube 2) (balancedCube 2) s (singletonMask i)
  rw [word_single, chi_single] at h
  exact h

/-- **The join.** The four doubled sign projections resolve the identity, and on `P_s` the
doubled operators `L₀`, `L₁`, `L₀ L₁` act by the character `χ_{ℓ s}` on `i`, `j`, `k`; the labels
are the four `1`-dimensional representations into which `ρ ⊗ ρ` fuses. -/
theorem q8_fusion_join :
    Function.Bijective ℓ ∧ (∑ s : Mask 2, P s) = 1 ∧
      (∀ s, Ld 0 * P s = ((lin (ℓ s) (unitQ 0) : Int) : ℝ) • P s) ∧
      (∀ s, Ld 1 * P s = ((lin (ℓ s) (unitQ 1) : Int) : ℝ) • P s) ∧
      (∀ s, (Ld 0 * Ld 1) * P s = ((lin (ℓ s) (unitQ 2) : Int) : ℝ) • P s) ∧
      ∀ g : Q, rhoChar g * rhoChar g = ∑ s : Mask 2, lin (ℓ s) g := by
  refine ⟨ℓ_bijective, joint_total _, fun s => ?_, fun s => ?_, fun s => ?_, rho_rho_channels⟩
  · rw [(channel_reads s).1, Ld_mul_P]
  · rw [(channel_reads s).2.1, Ld_mul_P]
  · rw [(channel_reads s).2.2, mul_assoc, Ld_mul_P, mul_smul_comm, Ld_mul_P, smul_smul,
      mul_comm]

/-! ## The fermion channel and the pair bound -/

theorem fermion_point (s : Mask 2) :
    (1 - sign (s 0)) * (1 - sign (s 1)) = 4 * (if s = fullMask 2 then 1 else 0) := by
  have hs : s = fullMask 2 ↔ s 0 = true ∧ s 1 = true := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  by_cases h : s = fullMask 2
  · rw [ite_eq_left h, (hs.mp h).1, (hs.mp h).2]
    norm_num [sign]
  · rw [ite_eq_right h]
    have : ¬ (s 0 = true ∧ s 1 = true) := fun h' => h (hs.mpr h')
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp_all [sign]

/-- **The mass of the `(−1, −1)` fermion channel.** -/
theorem fermion_mass (μ : Law 2) :
    4 * μ.mass (fullMask 2) =
      1 - moment μ.mass (singletonMask 0) - moment μ.mass (singletonMask 1) +
        moment μ.mass (xorMask (singletonMask 0) (singletonMask 1)) := by
  classical
  have hxor (s : Mask 2) : chi (xorMask (singletonMask 0) (singletonMask 1)) s =
      sign (s 0) * sign (s 1) := by
    rw [chi_symm, chi_xor, chi_symm s, chi_symm s, chi_single, chi_single]
  unfold moment
  simp_rw [chi_single, hxor]
  have hpt : ∀ s : Mask 2, (1 - sign (s 0)) * (1 - sign (s 1)) * μ.mass s =
      μ.mass s - sign (s 0) * μ.mass s - sign (s 1) * μ.mass s +
        sign (s 0) * sign (s 1) * μ.mass s := by
    intro s
    ring
  have hsum := Finset.sum_congr rfl (fun s (_ : s ∈ (Finset.univ : Finset (Mask 2))) => hpt s)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, μ.total] at hsum
  rw [← hsum]
  simp_rw [fermion_point]
  simp [Finset.sum_ite_eq']

/-- **The pair bound is positivity of the fermion channel.** -/
theorem pair_moment_lower_iff_fermion (μ : Law 2) :
    (moment μ.mass (singletonMask 0) + moment μ.mass (singletonMask 1) - 1 ≤
      moment μ.mass (xorMask (singletonMask 0) (singletonMask 1))) ↔
      0 ≤ μ.mass (fullMask 2) := by
  have h := fermion_mass μ
  constructor <;> intro hh <;> linarith

/-- **The fermion channel of a doubled Choi state.** -/
theorem choi_fermion_channel (J : Mat (Index 2 × Index 2)) (hJ : J.PosSemidef)
    (ht : tr J = 1) :
    4 * tr (P (fullMask 2) * J) = 1 - tr (Ld 0 * J) - tr (Ld 1 * J) + tr ((Ld 0 * Ld 1) * J) ∧
      0 ≤ tr (P (fullMask 2) * J) := by
  let μ := doubledLaw (balancedCube 2) (balancedCube 2) J hJ ht
  have hm (a : Mask 2) : moment μ.mass a =
      tr (word (doubled (balancedCube 2) (balancedCube 2)) a * J) :=
    matrixLaw_moment _ J _ _ _ hJ ht a
  have h := fermion_mass μ
  rw [hm, hm, hm, word_single, word_single] at h
  have hx : xorMask (singletonMask (0 : Fin 2)) (singletonMask 1) = fullMask 2 := by decide
  rw [hx, word_doubled_full] at h
  exact ⟨h, μ.nonneg _⟩

end
end Obelisk.Substrate.CliffordSign
