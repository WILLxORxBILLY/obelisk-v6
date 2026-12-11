import Mathlib
import ObeliskV6.Bridges.Games.MagicSquare

/-!
# Games — Exact Mixed-Flux Multiplicity Law and Sharp `n = 6` Threshold

Mathlib. Standalone universal all-`n` formalization of the mixed-flux fusion multiplicity law,
endomorphism-algebra decomposition, same-flux minimality (`m = 1`), and sharp `n = 6` threshold
(`m = 1` for all `n ≤ 5`, `m = 2` and `m = 4` realized at `n = 6`) for twisted quantum doubles
`Z(Vec_{(Z_2)^n}^ω)` of finite elementary abelian 2-groups `ElemAb2 n := Fin n → ZMod 2`.

## Main results
1. `projChar_eq_zero_of_not_mem_rad`, `irred_card_sq_mul_rad`:
   Projective irreducible characters vanish outside the commutator radical `rad c g`, and
   `(Fintype.card ι)^2 * Fintype.card (rad c g) = 2 ^ n`, giving `Fintype.card ι = 2 ^ r_g`.
2. `mixed_flux_multiplicity_law`:
   For irreducible projective representations `a` (flux `g`), `b` (flux `h`), and `d` (flux `k = g + h`),
   let `S := rad c g ⊓ rad c h`, `ℓ := Module.finrank (ZMod 2) S`, and `ξ` be the central character
   ratio `gamma c g h x * λ_a x * λ_b x * star (λ_d x)` on `S`. Then
   `finrank ℂ (IntertwinerSpace (tensorRep c a b) d) = if (∀ x : S, ξ x = 1) then 2 ^ (r_g + r_h + r_k + ℓ - n) else 0`.
3. `mixed_flux_end_dim_and_summands`:
   `finrank ℂ (EndSpace (tensorRep c a b)) = L * m ^ 2`, where `m = 2 ^ (r_g + r_h + r_k + ℓ - n)`
   and `L = 2 ^ (n - 2 * r_k - ℓ)`, with `L * m * 2 ^ r_k = 2 ^ r_g * 2 ^ r_h`.
4. `same_flux_multiplicity_one`:
   For `h = g`, `m = 1` and `EndSpace (tensorRep c a b)` has dimension `2 ^ (2 * r_g)`.
5. `multExp_le_zero_of_n_le_four`, `multExp_le_zero_of_n_eq_five`, `n6_witness_m2`, `n6_witness_m4`:
   Every alternating trilinear form on `(ZMod 2)^n` for `n ≤ 5` forces `r_g + r_h + r_{g+h} + ℓ ≤ n`
   (hence `m = 1`), whereas `n = 6` achieves `m = 2` and `m = 4` (`End(a ⊗ b) ≅ M_4(ℂ)`).
-/

namespace ObeliskV6.Analysis.Games.MixedFluxMultiplicity

noncomputable section

open Matrix BigOperators

abbrev ElemAb2 (n : ℕ) := Fin n → ZMod 2

lemma elemAb2_add_self {n : ℕ} (x : ElemAb2 n) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

lemma card_elemAb2 (n : ℕ) : Fintype.card (ElemAb2 n) = 2 ^ n := by
  simp [ElemAb2, Fintype.card_fun, ZMod.card]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## 1. Normalized 3-cocycles, transgressed commutator, and projective representations -/

structure NormalizedCocycle3 (n : ℕ) where
  ω : ElemAb2 n → ElemAb2 n → ElemAb2 n → ℂ
  unit_mod : ∀ a b d, ω a b d * star (ω a b d) = 1
  cocycle : ∀ a b d e,
    ω b d e * ω a (b + d) e * ω a b d = ω (a + b) d e * ω a b (d + e)
  norm_left : ∀ b d, ω 0 b d = 1
  norm_mid : ∀ a d, ω a 0 d = 1
  norm_right : ∀ a b, ω a b 0 = 1

namespace NormalizedCocycle3

variable {n : ℕ} (c : NormalizedCocycle3 n)

lemma ω_ne_zero (a b d : ElemAb2 n) : c.ω a b d ≠ 0 := by
  intro h
  have h1 := c.unit_mod a b d
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma star_eq_inv (a b d : ElemAb2 n) : star (c.ω a b d) = (c.ω a b d)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (c.unit_mod a b d)).symm

end NormalizedCocycle3

section CocycleAlgebra

variable {n : ℕ} (c : NormalizedCocycle3 n)

def alpha (g x y : ElemAb2 n) : ℂ :=
  c.ω g x y * c.ω x y g * (c.ω x g y)⁻¹

def gamma (g h x : ElemAb2 n) : ℂ :=
  c.ω g h x * c.ω x g h * (c.ω g x h)⁻¹

def B (g x y : ElemAb2 n) : ℂ :=
  alpha c g x y * (alpha c g y x)⁻¹

lemma alpha_ne_zero (g x y : ElemAb2 n) : alpha c g x y ≠ 0 := by
  unfold alpha
  simp [c.ω_ne_zero]

lemma gamma_ne_zero (g h x : ElemAb2 n) : gamma c g h x ≠ 0 := by
  unfold gamma
  simp [c.ω_ne_zero]

lemma B_ne_zero (g x y : ElemAb2 n) : B c g x y ≠ 0 := by
  unfold B
  simp [alpha_ne_zero]

lemma alpha_unit_mod (g x y : ElemAb2 n) : alpha c g x y * star (alpha c g x y) = 1 := by
  unfold alpha
  simp only [star_mul, star_inv₀, c.star_eq_inv]
  have hz := c.ω_ne_zero
  field_simp [hz]

lemma gamma_unit_mod (g h x : ElemAb2 n) : gamma c g h x * star (gamma c g h x) = 1 := by
  unfold gamma
  simp only [star_mul, star_inv₀, c.star_eq_inv]
  have hz := c.ω_ne_zero
  field_simp [hz]

lemma alpha_star_eq_inv (g x y : ElemAb2 n) : star (alpha c g x y) = (alpha c g x y)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (alpha_unit_mod c g x y)).symm

lemma gamma_star_eq_inv (g h x : ElemAb2 n) : star (gamma c g h x) = (gamma c g h x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (gamma_unit_mod c g h x)).symm

@[simp]
lemma gamma_zero (g h : ElemAb2 n) : gamma c g h 0 = 1 := by
  simp [gamma, c.norm_left, c.norm_mid, c.norm_right]

lemma alpha_cocycle (g x y z : ElemAb2 n) :
    alpha c g y z * alpha c g x (y + z) = alpha c g (x + y) z * alpha c g x y := by
  unfold alpha
  have h1 := c.cocycle g x y z
  have h2 := c.cocycle x y z g
  have h3 := c.cocycle x g y z
  have h4 := c.cocycle x y g z
  rw [add_comm x g] at h3
  rw [add_comm y g] at h4
  rw [add_comm z g] at h2
  have hz := c.ω_ne_zero
  have e1 : c.ω g x (y + z) = (c.ω x y z * c.ω g (x + y) z * c.ω g x y) * (c.ω (g + x) y z)⁻¹ := by
    field_simp [hz]; linear_combination -h1
  have e2 : c.ω x (y + z) g = (c.ω (x + y) z g * c.ω x y (g + z)) * (c.ω y z g * c.ω x y z)⁻¹ := by
    field_simp [hz]; linear_combination h2
  have e3 : c.ω x g (y + z) = (c.ω g y z * c.ω x (g + y) z * c.ω x g y) * (c.ω (g + x) y z)⁻¹ := by
    field_simp [hz]; linear_combination -h3
  have e4 : c.ω x y (g + z) = (c.ω y g z * c.ω x (g + y) z * c.ω x y g) * (c.ω (x + y) g z)⁻¹ := by
    field_simp [hz]; linear_combination -h4
  rw [e1, e2, e3, e4]
  field_simp [hz]

lemma gamma_tensor_cocycle (g h x y : ElemAb2 n) :
    gamma c g h x * gamma c g h y * alpha c g x y * alpha c h x y =
      gamma c g h (x + y) * alpha c (g + h) x y := by
  unfold gamma alpha
  have h1 := c.cocycle g h x y
  have h2 := c.cocycle x g h y
  have h3 := c.cocycle g x h y
  have h4 := c.cocycle x y g h
  have h5 := c.cocycle g x y h
  have h6 := c.cocycle x g y h
  rw [add_comm x g] at h2 h6
  rw [add_comm h x] at h1
  rw [add_comm y g] at h4
  rw [add_comm y h] at h5 h6
  have hz := c.ω_ne_zero
  have e1 : c.ω g h (x + y) = (c.ω h x y * c.ω g (x + h) y * c.ω g h x) * (c.ω (g + h) x y)⁻¹ := by
    field_simp [hz]; linear_combination -h1
  have e2 : c.ω x g (h + y) = (c.ω g h y * c.ω x (g + h) y * c.ω x g h) * (c.ω (g + x) h y)⁻¹ := by
    field_simp [hz]; linear_combination -h2
  have e3 : c.ω g x (h + y) = (c.ω x h y * c.ω g (x + h) y * c.ω g x h) * (c.ω (g + x) h y)⁻¹ := by
    field_simp [hz]; linear_combination -h3
  have e4 : c.ω x y (g + h) = (c.ω y g h * c.ω x (g + y) h * c.ω x y g) * (c.ω (x + y) g h)⁻¹ := by
    field_simp [hz]; linear_combination -h4
  have e5 : c.ω g x (h + y) = (c.ω x y h * c.ω g (x + y) h * c.ω g x y) * (c.ω (g + x) y h)⁻¹ := by
    field_simp [hz]; linear_combination -h5
  have e6 : c.ω x g (h + y) = (c.ω g y h * c.ω x (g + y) h * c.ω x g y) * (c.ω (g + x) y h)⁻¹ := by
    field_simp [hz]; linear_combination -h6
  have eq26 : (c.ω g h y * c.ω x (g + h) y * c.ω x g h) * (c.ω (g + x) h y)⁻¹ =
      (c.ω g y h * c.ω x (g + y) h * c.ω x g y) * (c.ω (g + x) y h)⁻¹ := by rw [← e2, e6]
  have eq35 : (c.ω x h y * c.ω g (x + h) y * c.ω g x h) * (c.ω (g + x) h y)⁻¹ =
      (c.ω x y h * c.ω g (x + y) h * c.ω g x y) * (c.ω (g + x) y h)⁻¹ := by rw [← e3, e5]
  have ex : c.ω x (g + h) y = (c.ω g y h * c.ω x (g + y) h * c.ω x g y * c.ω (g + x) h y) *
      (c.ω (g + x) y h * c.ω g h y * c.ω x g h)⁻¹ := by
    field_simp [hz] at eq26 ⊢; linear_combination eq26
  have eg : c.ω g (x + h) y = (c.ω x y h * c.ω g (x + y) h * c.ω g x y * c.ω (g + x) h y) *
      (c.ω (g + x) y h * c.ω x h y * c.ω g x h)⁻¹ := by
    field_simp [hz] at eq35 ⊢; linear_combination eq35
  rw [e1, e4, ex, eg]
  field_simp [hz]

lemma B_alt_self (g x : ElemAb2 n) : B c g x x = 1 := by
  unfold B
  rw [mul_inv_cancel₀ (alpha_ne_zero c g x x)]

lemma B_antisymm (g x y : ElemAb2 n) : B c g x y = (B c g y x)⁻¹ := by
  unfold B
  field_simp [alpha_ne_zero]

lemma B_bimult_right (g x y z : ElemAb2 n) :
    B c g x (y + z) = B c g x y * B c g x z := by
  unfold B
  have ha1 := alpha_cocycle c g x y z
  have ha2 := alpha_cocycle c g y z x
  have ha3 := alpha_cocycle c g y x z
  rw [add_comm y z, add_comm z x, add_comm z y] at ha2
  rw [add_comm y x] at ha3
  have hz := alpha_ne_zero c g
  have e1 : alpha c g x (y + z) = alpha c g (x + y) z * alpha c g x y * (alpha c g y z)⁻¹ := by
    field_simp [hz]; linear_combination ha1
  have e2 : alpha c g (y + z) x = alpha c g z x * alpha c g y (x + z) * (alpha c g y z)⁻¹ := by
    field_simp [hz]; linear_combination -ha2
  have e3 : alpha c g (x + y) z = alpha c g y (x + z) * alpha c g x z * (alpha c g y x)⁻¹ := by
    field_simp [hz]; rw [← ha3]; ring
  rw [e1, e2, e3]
  field_simp [hz]

lemma B_sq_one (g x y : ElemAb2 n) : (B c g x y) ^ 2 = 1 := by
  have h := B_bimult_right c g x y y
  have hb0 : B c g x 0 = 1 := by
    unfold B alpha
    simp [c.norm_left, c.norm_mid, c.norm_right]
  rw [elemAb2_add_self, hb0] at h
  rw [sq, ← h]

lemma B_eq_inv (g x y : ElemAb2 n) : (B c g x y)⁻¹ = B c g x y :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using B_sq_one c g x y)

lemma B_symm (g x y : ElemAb2 n) : B c g y x = B c g x y := by
  rw [B_antisymm, B_eq_inv]

lemma B_bimult_left (g x y z : ElemAb2 n) :
    B c g (x + y) z = B c g x z * B c g y z := by
  rw [B_symm, B_bimult_right, B_symm c g x z, B_symm c g y z]

lemma B_trilinear_flux (g h x y : ElemAb2 n) :
    B c (g + h) x y = B c g x y * B c h x y := by
  unfold B
  have h1 := gamma_tensor_cocycle c g h x y
  have h2 := gamma_tensor_cocycle c g h y x
  rw [add_comm y x] at h2
  have hza := alpha_ne_zero c
  have hzg := gamma_ne_zero c g h
  have e1 : alpha c (g + h) x y =
      gamma c g h x * gamma c g h y * alpha c g x y * alpha c h x y * (gamma c g h (x + y))⁻¹ := by
    field_simp [hza, hzg]; linear_combination -h1
  have e2 : alpha c (g + h) y x =
      gamma c g h y * gamma c g h x * alpha c g y x * alpha c h y x * (gamma c g h (x + y))⁻¹ := by
    field_simp [hza, hzg]; linear_combination -h2
  rw [e1, e2]
  field_simp [hza, hzg]

lemma B_self_flux (g y : ElemAb2 n) : B c g g y = 1 := by
  unfold B alpha
  have hz := c.ω_ne_zero
  field_simp [hz]

def rad (g : ElemAb2 n) : Submodule (ZMod 2) (ElemAb2 n) where
  carrier := {z | ∀ y, B c g z y = 1}
  zero_mem' y := by
    unfold B alpha
    simp [c.norm_left, c.norm_mid, c.norm_right]
  add_mem' ha hb y := by rw [B_bimult_left, ha y, hb y, mul_one]
  smul_mem' r z hz y := by
    rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
    · simp only [zero_smul]; unfold B alpha; simp [c.norm_left, c.norm_mid, c.norm_right]
    · simp only [one_smul]; exact hz y

noncomputable instance instFintypeRad (g : ElemAb2 n) : Fintype (rad c g) := by
  classical exact Fintype.ofFinite _

noncomputable instance instFintypeSubmodule (S : Submodule (ZMod 2) (ElemAb2 n)) : Fintype S := by
  classical exact Fintype.ofFinite _

lemma mem_rad_iff (g z : ElemAb2 n) : z ∈ rad c g ↔ ∀ y, B c g z y = 1 := Iff.rfl

lemma rad_inter_le_rad_add (g h : ElemAb2 n) : rad c g ⊓ rad c h ≤ rad c (g + h) := by
  intro z hz y
  rw [B_trilinear_flux, hz.1 y, hz.2 y, mul_one]

end CocycleAlgebra

/-! ## 2. Projective representations, tensor products, and intertwiner spaces -/

section ProjReps

variable {n : ℕ} (c : NormalizedCocycle3 n)

structure ProjRep (g : ElemAb2 n) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] where
  U : ElemAb2 n → Matrix ι ι ℂ
  unitary : ∀ x, U x * (U x)ᴴ = 1
  one_law : U 0 = 1
  mul_law : ∀ x y, U x * U y = alpha c g x y • U (x + y)

def IsIrreducible {g : ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) : Prop :=
  ∀ M : Matrix ι ι ℂ, (∀ x, M * ρ.U x = ρ.U x * M) → ∃ lam : ℂ, M = lam • 1

lemma ProjRep.unitary_left {c : NormalizedCocycle3 n} {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (x : ElemAb2 n) : (ρ.U x)ᴴ * ρ.U x = 1 :=
  mul_eq_one_comm.mp (ρ.unitary x)

lemma ProjRep.comm_of_B_eq_one {c : NormalizedCocycle3 n} {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (z y : ElemAb2 n) (hB : B c g z y = 1) :
    ρ.U z * ρ.U y = ρ.U y * ρ.U z := by
  rw [ρ.mul_law z y, ρ.mul_law y z, add_comm y z]
  have hα : alpha c g z y = alpha c g y z := by
    unfold B at hB
    have hz := alpha_ne_zero c g y z
    calc alpha c g z y = alpha c g z y * (alpha c g y z)⁻¹ * alpha c g y z := by field_simp [hz]
      _ = 1 * alpha c g y z := by rw [hB]
      _ = alpha c g y z := one_mul _
  rw [hα]

lemma irred_central_scalar {g : ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (z : ElemAb2 n)
    (hz : z ∈ rad c g) :
    ∃ lam : ℂ, lam * star lam = 1 ∧ ρ.U z = lam • 1 := by
  have hcomm : ∀ y, ρ.U z * ρ.U y = ρ.U y * ρ.U z := fun y => ρ.comm_of_B_eq_one z y (hz y)
  rcases hIrr (ρ.U z) hcomm with ⟨lam, hlam⟩
  refine ⟨lam, ?_, hlam⟩
  have hunit := ρ.unitary z
  rw [hlam, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one] at hunit
  have hi : ι := Classical.arbitrary ι
  simpa using congrArg (fun M : Matrix ι ι ℂ => M hi hi) hunit

lemma kron_conjTranspose {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

lemma kron_mul_mul {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (A₁ A₂ : Matrix ι₁ ι₁ ℂ) (B₁ B₂ : Matrix ι₂ ι₂ ℂ) :
    Matrix.kroneckerMap (· * ·) (A₁ * A₂) (B₁ * B₂) =
      Matrix.kroneckerMap (· * ·) A₁ B₁ * Matrix.kroneckerMap (· * ·) A₂ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring

lemma kron_one_one {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] :
    Matrix.kroneckerMap (· * ·) (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, Matrix.one_apply]

def tensorRep {g h : ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c h ι₂) :
    ProjRep c (g + h) (ι₁ × ι₂) where
  U x := gamma c g h x • Matrix.kroneckerMap (· * ·) (ρ₁.U x) (ρ₂.U x)
  unitary x := by
    rw [Matrix.conjTranspose_smul, kron_conjTranspose, smul_mul_smul_comm,
      gamma_unit_mod, one_smul, ← kron_mul_mul, ρ₁.unitary x, ρ₂.unitary x, kron_one_one]
  one_law := by simp [ρ₁.one_law, ρ₂.one_law]
  mul_law x y := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    have h1 : (∑ k₁ : ι₁, ∑ k₂ : ι₂,
        (gamma c g h x * (ρ₁.U x i₁ k₁ * ρ₂.U x i₂ k₂)) *
        (gamma c g h y * (ρ₁.U y k₁ j₁ * ρ₂.U y k₂ j₂))) =
        (gamma c g h x * gamma c g h y) *
          ((∑ k₁ : ι₁, ρ₁.U x i₁ k₁ * ρ₁.U y k₁ j₁) * (∑ k₂ : ι₂, ρ₂.U x i₂ k₂ * ρ₂.U y k₂ j₂)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [h1]
    have hm1 := congrArg (fun M : Matrix ι₁ ι₁ ℂ => M i₁ j₁) (ρ₁.mul_law x y)
    have hm2 := congrArg (fun M : Matrix ι₂ ι₂ ℂ => M i₂ j₂) (ρ₂.mul_law x y)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm1 hm2
    rw [hm1, hm2]
    have hgt := gamma_tensor_cocycle c g h x y
    calc (gamma c g h x * gamma c g h y) *
          ((alpha c g x y * ρ₁.U (x + y) i₁ j₁) * (alpha c h x y * ρ₂.U (x + y) i₂ j₂))
        = (gamma c g h x * gamma c g h y * alpha c g x y * alpha c h x y) *
            (ρ₁.U (x + y) i₁ j₁ * ρ₂.U (x + y) i₂ j₂) := by ring
      _ = (gamma c g h (x + y) * alpha c (g + h) x y) *
            (ρ₁.U (x + y) i₁ j₁ * ρ₂.U (x + y) i₂ j₂) := by rw [hgt]
      _ = alpha c (g + h) x y * (gamma c g h (x + y) * (ρ₁.U (x + y) i₁ j₁ * ρ₂.U (x + y) i₂ j₂)) := by ring

/-- Intertwiner space `Hom(ρ₂, ρ₁)` of linear maps `M : Matrix ι₁ ι₂ ℂ` with `ρ₁.U x * M = M * ρ₂.U x`. -/
def IntertwinerSpace {g : ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) : Submodule ℂ (Matrix ι₁ ι₂ ℂ) where
  carrier := {M | ∀ x, ρ₁.U x * M = M * ρ₂.U x}
  zero_mem' x := by simp
  add_mem' ha hb x := by rw [Matrix.mul_add, Matrix.add_mul, ha x, hb x]
  smul_mem' a M hM x := by rw [Matrix.mul_smul, Matrix.smul_mul, hM x]

abbrev EndSpace {g : ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) : Submodule ℂ (Matrix ι ι ℂ) :=
  IntertwinerSpace c ρ ρ

end ProjReps

/-! ## 3. Projective Character Orthogonality and Radical Dimension Law -/

section CharacterOrthogonality

variable {n : ℕ} (c : NormalizedCocycle3 n)

def projChar {g : ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (x : ElemAb2 n) : ℂ :=
  Matrix.trace (ρ.U x)

/-- Projective characters vanish outside the commutator radical `rad c g`. -/
theorem projChar_eq_zero_of_not_mem_rad {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (x : ElemAb2 n) (hx : x ∉ rad c g) :
    projChar c ρ x = 0 := by
  rw [mem_rad_iff] at hx
  push Not at hx
  rcases hx with ⟨y, hy⟩
  have hy_neg : B c g x y = -1 := by
    rcases sq_eq_one_iff.mp (B_sq_one c g x y) with h | h
    · exact absurd h hy
    · exact h
  have hconj : ρ.U y * ρ.U x * (ρ.U y)ᴴ = (-1 : ℂ) • ρ.U x := by
    have hcomm : ρ.U y * ρ.U x = (-1 : ℂ) • (ρ.U x * ρ.U y) := by
      rw [ρ.mul_law y x, ρ.mul_law x y, add_comm y x]
      have hα : alpha c g y x = -alpha c g x y := by
        unfold B at hy_neg
        have hz := alpha_ne_zero c g y x
        field_simp [hz] at hy_neg
        linear_combination hy_neg
      rw [hα, neg_smul, ← neg_one_smul ℂ (alpha c g x y • ρ.U (x + y))]
    calc ρ.U y * ρ.U x * (ρ.U y)ᴴ
        = ((-1 : ℂ) • (ρ.U x * ρ.U y)) * (ρ.U y)ᴴ := by rw [hcomm]
      _ = (-1 : ℂ) • (ρ.U x * (ρ.U y * (ρ.U y)ᴴ)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-1 : ℂ) • ρ.U x := by rw [ρ.unitary y, Matrix.mul_one]
  have htr : Matrix.trace (ρ.U y * ρ.U x * (ρ.U y)ᴴ) = Matrix.trace (ρ.U x) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ρ.unitary_left y, Matrix.one_mul]
  rw [hconj, Matrix.trace_smul, smul_eq_mul] at htr
  have h2 : (2 : ℂ) * projChar c ρ x = 0 := by
    unfold projChar
    linear_combination -htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma projChar_on_rad {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (x : ElemAb2 n) (hx : x ∈ rad c g) :
    ∃ lam : ℂ, lam * star lam = 1 ∧ ρ.U x = lam • 1 ∧
      projChar c ρ x = (Fintype.card ι : ℂ) * lam := by
  rcases irred_central_scalar c ρ hIrr x hx with ⟨lam, hlamu, hlam⟩
  refine ⟨lam, hlamu, hlam, ?_⟩
  simp [projChar, hlam, Matrix.trace_smul, mul_comm]

/-- Reynolds averaging operator onto `IntertwinerSpace c ρ₁ ρ₂`. -/
def reynoldsProj {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) :
    Matrix ι₁ ι₂ ℂ →ₗ[ℂ] Matrix ι₁ ι₂ ℂ where
  toFun M := ((2 ^ n : ℂ)⁻¹) • ∑ x : ElemAb2 n, ρ₁.U x * M * (ρ₂.U x)ᴴ
  map_add' M N := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' a M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum, smul_comm, RingHom.id_apply]

lemma reynoldsProj_shift {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) (y : ElemAb2 n) (M : Matrix ι₁ ι₂ ℂ) :
    ρ₁.U y * reynoldsProj c ρ₁ ρ₂ M * (ρ₂.U y)ᴴ = reynoldsProj c ρ₁ ρ₂ M := by
  simp only [reynoldsProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc (ρ₁.U y * ∑ x : ElemAb2 n, ρ₁.U x * M * (ρ₂.U x)ᴴ) * (ρ₂.U y)ᴴ
      = (∑ x : ElemAb2 n, ρ₁.U y * (ρ₁.U x * M * (ρ₂.U x)ᴴ)) * (ρ₂.U y)ᴴ := by rw [Matrix.mul_sum]
    _ = ∑ x : ElemAb2 n, ρ₁.U y * (ρ₁.U x * M * (ρ₂.U x)ᴴ) * (ρ₂.U y)ᴴ := by rw [Matrix.sum_mul]
  have hterm : ∀ x : ElemAb2 n, ρ₁.U y * (ρ₁.U x * M * (ρ₂.U x)ᴴ) * (ρ₂.U y)ᴴ =
      ρ₁.U (y + x) * M * (ρ₂.U (y + x))ᴴ := by
    intro x
    have h2 : (ρ₂.U x)ᴴ * (ρ₂.U y)ᴴ = (alpha c g y x)⁻¹ • (ρ₂.U (y + x))ᴴ := by
      rw [← Matrix.conjTranspose_mul, ρ₂.mul_law y x, Matrix.conjTranspose_smul,
        alpha_star_eq_inv c g y x]
    calc ρ₁.U y * (ρ₁.U x * M * (ρ₂.U x)ᴴ) * (ρ₂.U y)ᴴ
        = (ρ₁.U y * ρ₁.U x) * M * ((ρ₂.U x)ᴴ * (ρ₂.U y)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (alpha c g y x • ρ₁.U (y + x)) * M * ((alpha c g y x)⁻¹ • (ρ₂.U (y + x))ᴴ) := by
            rw [ρ₁.mul_law y x, h2]
      _ = (alpha c g y x * (alpha c g y x)⁻¹) • (ρ₁.U (y + x) * M * (ρ₂.U (y + x))ᴴ) := by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ρ₁.U (y + x) * M * (ρ₂.U (y + x))ᴴ := by
            rw [mul_inv_cancel₀ (alpha_ne_zero c g y x), one_smul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => rfl

lemma mem_range_reynoldsProj_iff {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) (M : Matrix ι₁ ι₂ ℂ) :
    M ∈ LinearMap.range (reynoldsProj c ρ₁ ρ₂) ↔ M ∈ IntertwinerSpace c ρ₁ ρ₂ := by
  constructor
  · rintro ⟨N, rfl⟩ y
    have h := reynoldsProj_shift c ρ₁ ρ₂ y N
    calc ρ₁.U y * reynoldsProj c ρ₁ ρ₂ N
        = ρ₁.U y * reynoldsProj c ρ₁ ρ₂ N * ((ρ₂.U y)ᴴ * ρ₂.U y) := by rw [ρ₂.unitary_left y, Matrix.mul_one]
      _ = (ρ₁.U y * reynoldsProj c ρ₁ ρ₂ N * (ρ₂.U y)ᴴ) * ρ₂.U y := by simp only [Matrix.mul_assoc]
      _ = reynoldsProj c ρ₁ ρ₂ N * ρ₂.U y := by rw [h]
  · intro hM
    refine ⟨M, ?_⟩
    simp only [reynoldsProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ x : ElemAb2 n, ρ₁.U x * M * (ρ₂.U x)ᴴ = M := fun x => by
      rw [hM x, Matrix.mul_assoc, ρ₂.unitary x, Matrix.mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, card_elemAb2]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← smul_assoc, smul_eq_mul]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]

lemma reynoldsProj_idempotent {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) :
    (reynoldsProj c ρ₁ ρ₂).comp (reynoldsProj c ρ₁ ρ₂) = reynoldsProj c ρ₁ ρ₂ := by
  ext M i j
  have hmem : reynoldsProj c ρ₁ ρ₂ M ∈ IntertwinerSpace c ρ₁ ρ₂ :=
    (mem_range_reynoldsProj_iff c ρ₁ ρ₂ _).mp ⟨M, rfl⟩
  have hfix : ∀ N ∈ IntertwinerSpace c ρ₁ ρ₂, reynoldsProj c ρ₁ ρ₂ N = N := by
    intro N hN
    simp only [reynoldsProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ x : ElemAb2 n, ρ₁.U x * N * (ρ₂.U x)ᴴ = N := fun x => by
      rw [hN x, Matrix.mul_assoc, ρ₂.unitary x, Matrix.mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, card_elemAb2]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← smul_assoc, smul_eq_mul]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]
  simp [LinearMap.comp_apply, hfix _ hmem]

/-- Trace of an idempotent linear operator equals the `finrank` of its range. -/
lemma trace_idempotent_eq_finrank_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P.comp P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  classical
  have hproj : ∀ v ∈ LinearMap.range P, P v = v := by
    rintro v ⟨w, rfl⟩
    exact congrArg (fun f : V →ₗ[ℂ] V => f w) hP
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun ⟨hr, hk⟩ => by rw [← hproj v hr, hk], fun h => by subst h; exact ⟨zero_mem _, map_zero _⟩⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P v + (v - P v) := (add_sub_cancel (P v) v).symm
      rw [hv]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right ?_)
      have hPv : P (P v) = P v := congrArg (fun f : V →ₗ[ℂ] V => f v) hP
      simp [LinearMap.mem_ker, map_sub, hPv]
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
    (Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl)
  let Q : (LinearMap.range P × LinearMap.ker P) →ₗ[ℂ] (LinearMap.range P × LinearMap.ker P) :=
    e.symm.toLinearMap.comp (P.comp e.toLinearMap)
  let bR := Module.Basis.ofVectorSpace ℂ (LinearMap.range P)
  let bK := Module.Basis.ofVectorSpace ℂ (LinearMap.ker P)
  let b := bR.prod bK
  have htr_eq : LinearMap.trace ℂ V P = LinearMap.trace ℂ (LinearMap.range P × LinearMap.ker P) Q := by
    rw [← LinearMap.trace_conj' P e.symm]
    rfl
  rw [htr_eq, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hR_diag : ∀ i, (b.repr (Q (b (Sum.inl i)))) (Sum.inl i) = 1 := by
    intro i
    have hQi : Q (b (Sum.inl i)) = b (Sum.inl i) := by
      have he : e (b (Sum.inl i)) = (bR i).1 := by
        simp [e, b, Module.Basis.prod_apply]
      have hPe : P (e (b (Sum.inl i))) = (bR i).1 := by
        rw [he]; exact hproj (bR i).1 (bR i).2
      change e.symm (P (e (b (Sum.inl i)))) = b (Sum.inl i)
      apply e.injective
      rw [e.apply_symm_apply, hPe, he]
    rw [hQi, b.repr_self, Finsupp.single_eq_same]
  have hK_diag : ∀ j, (b.repr (Q (b (Sum.inr j)))) (Sum.inr j) = 0 := by
    intro j
    have hQj : Q (b (Sum.inr j)) = 0 := by
      have he : e (b (Sum.inr j)) = (bK j).1 := by
        simp [e, b, Module.Basis.prod_apply]
      have hPe : P (e (b (Sum.inr j))) = 0 := by
        rw [he]; exact LinearMap.mem_ker.mp (bK j).2
      change e.symm (P (e (b (Sum.inr j)))) = 0
      rw [hPe, map_zero]
    rw [hQj, map_zero, Finsupp.zero_apply]
  simp_rw [hR_diag, hK_diag]
  simp [bR, Module.finrank_eq_card_basis bR]

/-- Trace of `reynoldsProj c ρ₁ ρ₂` computed in the standard basis via `Pi.basisFun`. -/
lemma trace_reynoldsProj {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) :
    LinearMap.trace ℂ (Matrix ι₁ ι₂ ℂ) (reynoldsProj c ρ₁ ρ₂) =
      ((2 ^ n : ℂ)⁻¹) * ∑ x : ElemAb2 n, projChar c ρ₁ x * star (projChar c ρ₂ x) := by
  let e : Matrix ι₁ ι₂ ℂ ≃ₗ[ℂ] (ι₁ × ι₂ → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by ext ⟨i, j⟩; rfl }
  let Q : (ι₁ × ι₂ → ℂ) →ₗ[ℂ] (ι₁ × ι₂ → ℂ) :=
    e.toLinearMap.comp ((reynoldsProj c ρ₁ ρ₂).comp e.symm.toLinearMap)
  have htr : LinearMap.trace ℂ (Matrix ι₁ ι₂ ℂ) (reynoldsProj c ρ₁ ρ₂) =
      LinearMap.trace ℂ (ι₁ × ι₂ → ℂ) Q := by
    rw [← LinearMap.trace_conj' (reynoldsProj c ρ₁ ρ₂) e]
    rfl
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ι₁ × ι₂))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have hdiag : ∀ p : ι₁ × ι₂,
      Q (Pi.single p (1 : ℂ)) p =
        ((2 ^ n : ℂ)⁻¹) * ∑ x : ElemAb2 n, ρ₁.U x p.1 p.1 * star (ρ₂.U x p.2 p.2) := by
    intro ⟨i, j⟩
    have hq : Q (Pi.single (i, j) (1 : ℂ)) (i, j) =
        (((2 ^ n : ℂ)⁻¹ • ∑ x : ElemAb2 n,
          ρ₁.U x * (Matrix.of fun (a : ι₁) (b : ι₂) => (Pi.single (i, j) (1 : ℂ) : ι₁ × ι₂ → ℂ) (a, b)) * (ρ₂.U x)ᴴ :
          Matrix ι₁ ι₂ ℂ) i j) := by
      dsimp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, reynoldsProj,
        LinearMap.coe_mk, AddHom.coe_mk]
      rfl
    rw [hq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        have hne : (k, j) ≠ (i, j) := fun h => hk (Prod.ext_iff.mp h).1
        simp [Pi.single_apply, hne]
      · simp
    · intro l _ hl
      rw [Finset.sum_eq_zero (fun k _ => by
        have hne : (k, l) ≠ (i, j) := fun h => hl (Prod.ext_iff.mp h).2
        simp [Pi.single_apply, hne]), zero_mul]
    · simp
  simp_rw [hdiag]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  unfold projChar Matrix.trace Matrix.diag
  rw [star_sum, Finset.sum_mul_sum]

/-- **Master intertwiner-dimension / character-inner-product identity.** -/
theorem finrank_intertwiner_eq_char_inner {g : ElemAb2 n} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c g ι₂) :
    (Module.finrank ℂ (IntertwinerSpace c ρ₁ ρ₂) : ℂ) =
      ((2 ^ n : ℂ)⁻¹) * ∑ x : ElemAb2 n, projChar c ρ₁ x * star (projChar c ρ₂ x) := by
  have hr : LinearMap.range (reynoldsProj c ρ₁ ρ₂) = IntertwinerSpace c ρ₁ ρ₂ := by
    ext M; exact mem_range_reynoldsProj_iff c ρ₁ ρ₂ M
  rw [← hr, ← trace_idempotent_eq_finrank_range _ (reynoldsProj_idempotent c ρ₁ ρ₂),
    trace_reynoldsProj]

/-- For any irreducible `ρ : ProjRep c g ι`, `(card ι)^2 * card (rad c g) = 2 ^ n`. -/
theorem irred_card_sq_mul_rad {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) :
    (Fintype.card ι) ^ 2 * Fintype.card (rad c g) = 2 ^ n := by
  classical
  have hdim1 : Module.finrank ℂ (EndSpace c ρ) = 1 := by
    have htop : EndSpace c ρ = Submodule.span ℂ {(1 : Matrix ι ι ℂ)} := by
      ext M
      simp only [EndSpace, IntertwinerSpace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
      constructor
      · intro hM
        rcases hIrr M (fun x => (hM x).symm) with ⟨lam, rfl⟩
        exact ⟨lam, rfl⟩
      · rintro ⟨lam, rfl⟩ x
        simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [htop, finrank_span_singleton (by
      intro h0
      have hi : ι := Classical.arbitrary ι
      have := congrArg (fun M : Matrix ι ι ℂ => M hi hi) h0
      simp at this)]
  have hid := finrank_intertwiner_eq_char_inner c ρ ρ
  rw [hdim1, Nat.cast_one] at hid
  have hsum : (∑ x : ElemAb2 n, projChar c ρ x * star (projChar c ρ x)) =
      ((Fintype.card ι) ^ 2 * Fintype.card (rad c g) : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => x ∈ rad c g)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ rad c g),
        projChar c ρ x * star (projChar c ρ x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [projChar_eq_zero_of_not_mem_rad c ρ x (Finset.mem_filter.mp hx).2, zero_mul]
    rw [hzero, add_zero]
    have hrad : ∀ x ∈ Finset.univ.filter (fun x => x ∈ rad c g),
        projChar c ρ x * star (projChar c ρ x) = ((Fintype.card ι : ℂ) ^ 2) := by
      intro x hx
      rcases projChar_on_rad c ρ hIrr x (Finset.mem_filter.mp hx).2 with ⟨lam, hlamu, _, hch⟩
      rw [hch, star_mul, Complex.star_def, Complex.conj_natCast]
      calc ((Fintype.card ι : ℂ) * lam) * (star lam * (Fintype.card ι : ℂ))
          = (Fintype.card ι : ℂ) ^ 2 * (lam * star lam) := by ring
        _ = (Fintype.card ι : ℂ) ^ 2 := by rw [hlamu, mul_one]
    rw [Finset.sum_congr rfl hrad, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x => x ∈ rad c g)).card = Fintype.card (rad c g) := by
      rw [Fintype.card_subtype]
    rw [hcard, mul_comm]
  rw [hsum] at hid
  have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hceq : ((2 ^ n : ℕ) : ℂ) = (((Fintype.card ι) ^ 2 * Fintype.card (rad c g) : ℕ) : ℂ) := by
    push_cast
    field_simp [h2n] at hid
    exact hid
  exact (Nat.cast_injective hceq).symm

end CharacterOrthogonality

/-! ## 4. Exact Mixed-Flux Multiplicity Law and Endomorphism Algebra Decomposition -/

section MixedFluxLaw

lemma card_submodule_zmod2 {n : ℕ} (S : Submodule (ZMod 2) (ElemAb2 n)) [Fintype S] :
    Fintype.card S = 2 ^ Module.finrank (ZMod 2) S := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
  simpa [ZMod.card] using hcard

lemma card_rad_eq_pow {n : ℕ} (c : NormalizedCocycle3 n) (g : ElemAb2 n) [Fintype (rad c g)] :
    Fintype.card (rad c g) = 2 ^ Module.finrank (ZMod 2) (rad c g) :=
  card_submodule_zmod2 (rad c g)

lemma fin_char_sum_dichotomy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → ℂ) (h0 : ξ 0 = 1) (hmul : ∀ x y, ξ (x + y) = ξ x * ξ y) :
    (∑ x : G, ξ x) = if (∀ x : G, ξ x = 1) then (Fintype.card G : ℂ) else 0 := by
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    rcases hall with ⟨y, hy⟩
    have hshift : ξ y * ∑ x : G, ξ x = ∑ x : G, ξ x := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : G, ξ y * ξ x = ξ (y + x) := fun x => (hmul y x).symm
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl
    have hmul0 : (ξ y - 1) * ∑ x : G, ξ x = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hy)

lemma projChar_tensorRep {n : ℕ} (c : NormalizedCocycle3 n) {g h : ElemAb2 n}
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ProjRep c g ι₁) (ρ₂ : ProjRep c h ι₂) (x : ElemAb2 n) :
    projChar c (tensorRep c ρ₁ ρ₂) x =
      gamma c g h x * projChar c ρ₁ x * projChar c ρ₂ x := by
  unfold projChar tensorRep Matrix.trace Matrix.diag
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

noncomputable def centralScalar {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (x : ElemAb2 n) (hx : x ∈ rad c g) : ℂ :=
  Classical.choose (irred_central_scalar c ρ hIrr x hx)

lemma centralScalar_unit {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (x : ElemAb2 n) (hx : x ∈ rad c g) :
    centralScalar c ρ hIrr x hx * star (centralScalar c ρ hIrr x hx) = 1 :=
  (Classical.choose_spec (irred_central_scalar c ρ hIrr x hx)).1

lemma centralScalar_spec {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (x : ElemAb2 n) (hx : x ∈ rad c g) :
    ρ.U x = centralScalar c ρ hIrr x hx • 1 :=
  (Classical.choose_spec (irred_central_scalar c ρ hIrr x hx)).2

lemma centralScalar_zero {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) (h0 : (0 : ElemAb2 n) ∈ rad c g) :
    centralScalar c ρ hIrr 0 h0 = 1 := by
  have h1 := centralScalar_spec c ρ hIrr 0 h0
  rw [ρ.one_law] at h1
  have hi : ι := Classical.arbitrary ι
  simpa using (congrArg (fun M : Matrix ι ι ℂ => M hi hi) h1).symm

lemma centralScalar_mul {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ProjRep c g ι) (hIrr : IsIrreducible c ρ) {u v : ElemAb2 n}
    (hu : u ∈ rad c g) (hv : v ∈ rad c g) (huv : u + v ∈ rad c g) :
    centralScalar c ρ hIrr (u + v) huv =
      (alpha c g u v)⁻¹ * centralScalar c ρ hIrr u hu * centralScalar c ρ hIrr v hv := by
  have h1 := ρ.mul_law u v
  rw [centralScalar_spec c ρ hIrr u hu, centralScalar_spec c ρ hIrr v hv,
    centralScalar_spec c ρ hIrr (u + v) huv, smul_mul_smul_comm, mul_one] at h1
  have hi : ι := Classical.arbitrary ι
  have h2 := congrArg (fun M : Matrix ι ι ℂ => M hi hi) h1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one] at h2
  have hz := alpha_ne_zero c g u v
  field_simp [hz]
  linear_combination -h2

/-- **Exact Mixed-Flux Multiplicity Law (all `n`, all `ω`, arbitrary irreducible `a, b, d`).** -/
theorem mixed_flux_multiplicity_law {n : ℕ} (c : NormalizedCocycle3 n) {g h : ElemAb2 n}
    {ιa ιb ιd : Type}
    [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    [Fintype ιd] [DecidableEq ιd] [Nonempty ιd]
    (a : ProjRep c g ιa) (b : ProjRep c h ιb) (d : ProjRep c (g + h) ιd)
    (ha : IsIrreducible c a) (hb : IsIrreducible c b) (hd : IsIrreducible c d)
    (rg rh rk : ℕ)
    (hca : Fintype.card ιa = 2 ^ rg) (hcb : Fintype.card ιb = 2 ^ rh) (hcd : Fintype.card ιd = 2 ^ rk) :
    let S := rad c g ⊓ rad c h
    let _ : Fintype S := by classical exact Fintype.ofFinite S
    let ℓ := Module.finrank (ZMod 2) S
    let ξ : S → ℂ := fun x =>
      gamma c g h x.1 *
        centralScalar c a ha x.1 x.2.1 *
        centralScalar c b hb x.1 x.2.2 *
        star (centralScalar c d hd x.1 (rad_inter_le_rad_add c g h x.2))
    ((∀ x : S, ξ x = 1) →
      n ≤ rg + rh + rk + ℓ ∧
      Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) = 2 ^ (rg + rh + rk + ℓ - n)) ∧
    ((¬ ∀ x : S, ξ x = 1) →
      Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) = 0) := by
  classical
  intro S _ ℓ ξ
  have hS_card : Fintype.card S = 2 ^ ℓ := card_submodule_zmod2 S
  have hξ_zero : ξ 0 = 1 := by
    simp only [ξ]
    change gamma c g h 0 * centralScalar c a ha 0 _ * centralScalar c b hb 0 _ *
        star (centralScalar c d hd 0 _) = 1
    rw [gamma_zero, centralScalar_zero c a ha _, centralScalar_zero c b hb _,
      centralScalar_zero c d hd _]
    simp
  have hξ_mul : ∀ x y : S, ξ (x + y) = ξ x * ξ y := by
    intro x y
    dsimp only [ξ]
    have ha_mul := centralScalar_mul c a ha x.2.1 y.2.1 (x + y).2.1
    have hb_mul := centralScalar_mul c b hb x.2.2 y.2.2 (x + y).2.2
    have hd_mul := centralScalar_mul c d hd (rad_inter_le_rad_add c g h x.2)
      (rad_inter_le_rad_add c g h y.2) (rad_inter_le_rad_add c g h (x + y).2)
    have hgt := gamma_tensor_cocycle c g h x.1 y.1
    change gamma c g h (x.1 + y.1) *
        centralScalar c a ha (x.1 + y.1) (x + y).2.1 *
        centralScalar c b hb (x.1 + y.1) (x + y).2.2 *
        star (centralScalar c d hd (x.1 + y.1) (rad_inter_le_rad_add c g h (x + y).2)) = _
    rw [ha_mul, hb_mul, hd_mul]
    simp only [star_mul, star_inv₀, alpha_star_eq_inv]
    have hza := alpha_ne_zero c
    have hzg := gamma_ne_zero c g h
    have hinv_d : (alpha c (g + h) x.1 y.1)⁻¹⁻¹ = alpha c (g + h) x.1 y.1 := inv_inv _
    rw [hinv_d]
    field_simp [hza, hzg]
    linear_combination -(centralScalar c a ha x.1 x.2.1 * centralScalar c a ha y.1 y.2.1 *
      centralScalar c b hb x.1 x.2.2 * centralScalar c b hb y.1 y.2.2 *
      star (centralScalar c d hd x.1 (rad_inter_le_rad_add c g h x.2)) *
      star (centralScalar c d hd y.1 (rad_inter_le_rad_add c g h y.2))) * hgt
  have hid := finrank_intertwiner_eq_char_inner c (tensorRep c a b) d
  have hsum_eq : (∑ x : ElemAb2 n, projChar c (tensorRep c a b) x * star (projChar c d x)) =
      (2 ^ (rg + rh + rk) : ℂ) * ∑ x : S, ξ x := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => x ∈ S)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ S),
        projChar c (tensorRep c a b) x * star (projChar c d x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnx : ¬ (x ∈ rad c g ∧ x ∈ rad c h) := (Finset.mem_filter.mp hx).2
      rw [projChar_tensorRep]
      by_cases hxg : x ∈ rad c g
      · have hxh : x ∉ rad c h := fun h => hnx ⟨hxg, h⟩
        rw [projChar_eq_zero_of_not_mem_rad c b x hxh, mul_zero, zero_mul]
      · rw [projChar_eq_zero_of_not_mem_rad c a x hxg, mul_zero, zero_mul, zero_mul]
    rw [hzero, add_zero]
    have hsub : (∑ x ∈ Finset.univ.filter (fun x => x ∈ S),
          projChar c (tensorRep c a b) x * star (projChar c d x)) =
        ∑ x : S, projChar c (tensorRep c a b) x.1 * star (projChar c d x.1) := by
      symm
      exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [projChar_tensorRep]
    have hca_x : projChar c a x.1 = (2 ^ rg : ℂ) * centralScalar c a ha x.1 x.2.1 := by
      unfold projChar
      rw [centralScalar_spec c a ha x.1 x.2.1, Matrix.trace_smul, Matrix.trace_one, hca]
      push_cast; ring
    have hcb_x : projChar c b x.1 = (2 ^ rh : ℂ) * centralScalar c b hb x.1 x.2.2 := by
      unfold projChar
      rw [centralScalar_spec c b hb x.1 x.2.2, Matrix.trace_smul, Matrix.trace_one, hcb]
      push_cast; ring
    have hcd_x : projChar c d x.1 = (2 ^ rk : ℂ) *
        centralScalar c d hd x.1 (rad_inter_le_rad_add c g h x.2) := by
      unfold projChar
      rw [centralScalar_spec c d hd x.1 (rad_inter_le_rad_add c g h x.2),
        Matrix.trace_smul, Matrix.trace_one, hcd]
      push_cast; ring
    rw [hca_x, hcb_x, hcd_x, star_mul, star_pow,
      show star (2 : ℂ) = 2 from by simp]
    dsimp only [ξ]
    rw [pow_add, pow_add]
    ring
  rw [hsum_eq, fin_char_sum_dichotomy ξ hξ_zero hξ_mul] at hid
  constructor
  · intro hall
    rw [if_pos hall, hS_card] at hid
    have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have hnat : Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) * 2 ^ n =
        2 ^ (rg + rh + rk + ℓ) := by
      have hc : ((Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) * 2 ^ n : ℕ) : ℂ) =
          ((2 ^ (rg + rh + rk + ℓ) : ℕ) : ℂ) := by
        push_cast
        field_simp [h2n] at hid
        calc (Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) : ℂ) * (2 : ℂ) ^ n
            = (2 : ℂ) ^ (rg + rh + rk) * ((2 ^ ℓ : ℕ) : ℂ) := hid
          _ = (2 : ℂ) ^ (rg + rh + rk + ℓ) := by
              push_cast; rw [← pow_add]
      exact Nat.cast_injective hc
    have hpos : 0 < Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) := by
      by_contra h0
      have h0' : Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) = 0 := by omega
      rw [h0', zero_mul] at hnat
      exact absurd hnat.symm (by positivity)
    have hle_pow : 2 ^ n ≤ 2 ^ (rg + rh + rk + ℓ) := by
      calc 2 ^ n = 1 * 2 ^ n := (one_mul _).symm
        _ ≤ Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) * 2 ^ n :=
            Nat.mul_le_mul_right _ hpos
        _ = 2 ^ (rg + rh + rk + ℓ) := hnat
    have hle : n ≤ rg + rh + rk + ℓ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_pow
    refine ⟨hle, ?_⟩
    have hdiv : Module.finrank ℂ (IntertwinerSpace c (tensorRep c a b) d) * 2 ^ n =
        2 ^ (rg + rh + rk + ℓ - n) * 2 ^ n := by
      rw [hnat, ← pow_add, Nat.sub_add_cancel hle]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hdiv
  · intro hnot
    rw [if_neg hnot, mul_zero, mul_zero] at hid
    exact Nat.cast_eq_zero.mp hid

/-- **Exact dimension of `End(a ⊗ b)`, number of simple summands `L`, and `L * m^2` decomposition.** -/
theorem mixed_flux_end_dim_and_summands {n : ℕ} (c : NormalizedCocycle3 n) {g h : ElemAb2 n}
    {ιa ιb : Type}
    [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    (a : ProjRep c g ιa) (b : ProjRep c h ιb)
    (ha : IsIrreducible c a) (hb : IsIrreducible c b)
    (rg rh rk : ℕ)
    (hca : Fintype.card ιa = 2 ^ rg) (hcb : Fintype.card ιb = 2 ^ rh)
    (hrk : (2 ^ rk) ^ 2 * Fintype.card (rad c (g + h)) = 2 ^ n) :
    let S := rad c g ⊓ rad c h
    let _ : Fintype S := by classical exact Fintype.ofFinite S
    let ℓ := Module.finrank (ZMod 2) S
    n ≤ 2 * rg + 2 * rh + ℓ ∧
    2 * rk + ℓ ≤ n ∧
    Module.finrank ℂ (EndSpace c (tensorRep c a b)) = 2 ^ (2 * rg + 2 * rh + ℓ - n) ∧
    (let m := 2 ^ (rg + rh + rk + ℓ - n)
     let L := 2 ^ (n - 2 * rk - ℓ)
     (n ≤ rg + rh + rk + ℓ →
       L * m * 2 ^ rk = 2 ^ rg * 2 ^ rh ∧
       L * m ^ 2 = Module.finrank ℂ (EndSpace c (tensorRep c a b)))) := by
  classical
  intro S _ ℓ
  have hS_card : Fintype.card S = 2 ^ ℓ := card_submodule_zmod2 S
  have hS_le_rk : ℓ ≤ Module.finrank (ZMod 2) (rad c (g + h)) :=
    Submodule.finrank_mono (rad_inter_le_rad_add c g h)
  have hrk_dim : 2 * rk + Module.finrank (ZMod 2) (rad c (g + h)) = n := by
    rw [card_rad_eq_pow, ← pow_mul, mul_comm rk 2, ← pow_add] at hrk
    exact Nat.pow_right_injective (by norm_num) hrk
  have h2rk_ell : 2 * rk + ℓ ≤ n := by omega
  have hid := finrank_intertwiner_eq_char_inner c (tensorRep c a b) (tensorRep c a b)
  have hsum : (∑ x : ElemAb2 n, projChar c (tensorRep c a b) x * star (projChar c (tensorRep c a b) x)) =
      (2 ^ (2 * rg + 2 * rh + ℓ) : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => x ∈ S)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ S),
        projChar c (tensorRep c a b) x * star (projChar c (tensorRep c a b) x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnx : ¬ (x ∈ rad c g ∧ x ∈ rad c h) := (Finset.mem_filter.mp hx).2
      rw [projChar_tensorRep]
      by_cases hxg : x ∈ rad c g
      · simp [projChar_eq_zero_of_not_mem_rad c b x (fun h => hnx ⟨hxg, h⟩)]
      · simp [projChar_eq_zero_of_not_mem_rad c a x hxg]
    rw [hzero, add_zero]
    have hsub : (∑ x ∈ Finset.univ.filter (fun x => x ∈ S),
          projChar c (tensorRep c a b) x * star (projChar c (tensorRep c a b) x)) =
        ∑ x : S, projChar c (tensorRep c a b) x.1 * star (projChar c (tensorRep c a b) x.1) := by
      symm
      exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    have hterm : ∀ x : S, projChar c (tensorRep c a b) x.1 * star (projChar c (tensorRep c a b) x.1) =
        (2 ^ (2 * rg + 2 * rh) : ℂ) := by
      intro x
      rcases projChar_on_rad c a ha x.1 x.2.1 with ⟨la, hlau, _, hcha⟩
      rcases projChar_on_rad c b hb x.1 x.2.2 with ⟨lb, hlbu, _, hchb⟩
      rw [projChar_tensorRep, hcha, hchb, hca, hcb]
      simp only [star_mul, star_pow, star_natCast]
      push_cast
      calc (gamma c g h x.1 * ((2 : ℂ) ^ rg * la) * ((2 : ℂ) ^ rh * lb)) *
            (star lb * (2 : ℂ) ^ rh * (star la * (2 : ℂ) ^ rg * star (gamma c g h x.1)))
          = (2 : ℂ) ^ (2 * rg + 2 * rh) * (gamma c g h x.1 * star (gamma c g h x.1)) *
              (la * star la) * (lb * star lb) := by ring
        _ = (2 : ℂ) ^ (2 * rg + 2 * rh) := by
              rw [gamma_unit_mod c g h x.1, hlau, hlbu]; ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hS_card]
    push_cast
    rw [← pow_add, add_comm ℓ]
  rw [hsum] at hid
  have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnat : Module.finrank ℂ (EndSpace c (tensorRep c a b)) * 2 ^ n = 2 ^ (2 * rg + 2 * rh + ℓ) := by
    have hc : ((Module.finrank ℂ (EndSpace c (tensorRep c a b)) * 2 ^ n : ℕ) : ℂ) =
        ((2 ^ (2 * rg + 2 * rh + ℓ) : ℕ) : ℂ) := by
      push_cast
      field_simp [h2n] at hid
      exact hid
    exact Nat.cast_injective hc
  have hpos : 0 < Module.finrank ℂ (EndSpace c (tensorRep c a b)) := by
    by_contra h0
    have h0' : Module.finrank ℂ (EndSpace c (tensorRep c a b)) = 0 := by omega
    rw [h0', zero_mul] at hnat
    exact absurd hnat.symm (by positivity)
  have hle : n ≤ 2 * rg + 2 * rh + ℓ :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (le_trans (by simpa using Nat.mul_le_mul_right (2 ^ n) hpos) hnat.le)
  have hdim : Module.finrank ℂ (EndSpace c (tensorRep c a b)) = 2 ^ (2 * rg + 2 * rh + ℓ - n) := by
    have hdiv : Module.finrank ℂ (EndSpace c (tensorRep c a b)) * 2 ^ n =
        2 ^ (2 * rg + 2 * rh + ℓ - n) * 2 ^ n := by
      rw [hnat, ← pow_add, Nat.sub_add_cancel hle]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hdiv
  refine ⟨hle, h2rk_ell, hdim, ?_⟩
  dsimp only
  intro hle_m
  rw [hdim]
  constructor
  · rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  · rw [← pow_mul, ← pow_add]
    congr 1
    omega

/-- **Same-flux single-species minimality (`h = g`):** `m = 1` and `End(a ⊗ b)` is commutative of dim `2^(2*r_g)`. -/
theorem same_flux_multiplicity_one {n : ℕ} (c : NormalizedCocycle3 n) {g : ElemAb2 n}
    {ιa ιb : Type}
    [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    (a : ProjRep c g ιa) (b : ProjRep c g ιb)
    (ha : IsIrreducible c a) (hb : IsIrreducible c b)
    (rg : ℕ) (hca : Fintype.card ιa = 2 ^ rg) (hcb : Fintype.card ιb = 2 ^ rg) :
    let S := rad c g ⊓ rad c g
    let _ : Fintype S := by classical exact Fintype.ofFinite S
    let ℓ := Module.finrank (ZMod 2) S
    rg + rg + 0 + ℓ = n ∧
    2 ^ (rg + rg + 0 + ℓ - n) = 1 ∧
    Module.finrank ℂ (EndSpace c (tensorRep c a b)) = 2 ^ (2 * rg) := by
  classical
  intro S _ ℓ
  have hS : S = rad c g := inf_idem (rad c g)
  have hℓ : ℓ = Module.finrank (ZMod 2) (rad c g) := by dsimp only [ℓ]; rw [hS]
  have hrad := irred_card_sq_mul_rad c a ha
  rw [hca, card_rad_eq_pow, ← pow_mul, mul_comm rg 2, ← pow_add] at hrad
  have hdim_rad : 2 * rg + Module.finrank (ZMod 2) (rad c g) = n :=
    Nat.pow_right_injective (by norm_num) hrad
  have hsum : rg + rg + 0 + ℓ = n := by omega
  have hrad0 : (2 ^ 0) ^ 2 * Fintype.card (rad c (g + g)) = 2 ^ n := by
    have htop : rad c (g + g) = ⊤ := by
      rw [elemAb2_add_self, eq_top_iff]
      intro z _ y
      unfold B alpha; simp [c.norm_left, c.norm_mid, c.norm_right]
    have hcard : Fintype.card (rad c (g + g)) = 2 ^ n := by
      rw [card_rad_eq_pow, htop, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]]
    rw [hcard]; norm_num
  have hres := mixed_flux_end_dim_and_summands c a b ha hb rg rg 0 hca hcb hrad0
  have hdim_ab := hres.2.2.1
  refine ⟨hsum, by rw [hsum, Nat.sub_self, pow_zero], ?_⟩
  have hsum' : 2 * rg + 2 * rg + Module.finrank (ZMod 2) ((rad c g ⊓ rad c g : Submodule (ZMod 2) (ElemAb2 n))) - n = 2 * rg := by
    rw [inf_idem]; omega
  rw [hdim_ab, hsum']

end MixedFluxLaw

/-! ## 5. Sharp `n = 6` Threshold: Universal `m = 1` for `n ≤ 5` and Explicit `n = 6` Witnesses -/

section SharpThreshold

structure AltTrilinear (n : ℕ) where
  T : ElemAb2 n → ElemAb2 n → ElemAb2 n → ZMod 2
  add_1 : ∀ g₁ g₂ x y, T (g₁ + g₂) x y = T g₁ x y + T g₂ x y
  add_2 : ∀ g x₁ x₂ y, T g (x₁ + x₂) y = T g x₁ y + T g x₂ y
  add_3 : ∀ g x y₁ y₂, T g x (y₁ + y₂) = T g x y₁ + T g x y₂
  alt_12 : ∀ g y, T g g y = 0
  alt_23 : ∀ g x, T g x x = 0

namespace AltTrilinear

variable {n : ℕ} (T : AltTrilinear n)

lemma alt_13 (g x : ElemAb2 n) : T.T g x g = 0 := by
  have h2 := T.alt_23 g (g + x)
  rw [T.add_2, T.add_3, T.add_3, T.alt_12, T.alt_12, T.alt_23, zero_add, zero_add, add_zero] at h2
  exact h2

lemma skew_23 (g x y : ElemAb2 n) : T.T g x y = T.T g y x := by
  have h := T.alt_23 g (x + y)
  rw [T.add_2, T.add_3, T.add_3, T.alt_23, T.alt_23, zero_add, add_zero] at h
  exact CharTwo.add_eq_zero.mp h

lemma skew_12 (g h y : ElemAb2 n) : T.T g h y = T.T h g y := by
  have h0 := T.alt_12 (g + h) y
  rw [T.add_1, T.add_2, T.add_2, T.alt_12, T.alt_12, zero_add, add_zero] at h0
  exact CharTwo.add_eq_zero.mp h0

def sliceMap (g : ElemAb2 n) : ElemAb2 n →ₗ[ZMod 2] ElemAb2 n where
  toFun x := fun j => T.T g x (Pi.single j 1)
  map_add' x y := by ext j; exact T.add_2 g x y (Pi.single j 1)
  map_smul' r x := by
    rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
    · ext j; simp only [zero_smul, Pi.zero_apply, smul_eq_mul, zero_mul]
      have h := T.add_2 g 0 0 (Pi.single j 1); rw [zero_add] at h
      have := congrArg (· + T.T g 0 (Pi.single j 1)) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    · ext j; simp

def radT (g : ElemAb2 n) : Submodule (ZMod 2) (ElemAb2 n) where
  carrier := {x | ∀ y, T.T g x y = 0}
  zero_mem' y := by
    have h := T.add_2 g 0 0 y
    rw [zero_add] at h
    have := congrArg (· + T.T g 0 y) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  add_mem' ha hb y := by rw [T.add_2, ha y, hb y, add_zero]
  smul_mem' r z hz y := by
    rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
    · simp only [zero_smul]
      have h := T.add_2 g 0 0 y; rw [zero_add] at h
      have := congrArg (· + T.T g 0 y) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    · simp only [one_smul]; exact hz y

lemma mem_radT_iff (g x : ElemAb2 n) : x ∈ T.radT g ↔ ∀ y, T.T g x y = 0 := Iff.rfl

lemma g_mem_radT (g : ElemAb2 n) : g ∈ T.radT g := fun y => T.alt_12 g y

lemma radT_inter_le_add (g h : ElemAb2 n) : T.radT g ⊓ T.radT h ≤ T.radT (g + h) := by
  intro x hx y
  rw [T.add_1, hx.1 y, hx.2 y, add_zero]

/-- Kernel of `sliceMap T g` equals `radT T g`. -/
lemma ker_sliceMap_eq_radT (g : ElemAb2 n) : LinearMap.ker (T.sliceMap g) = T.radT g := by
  ext x
  simp only [LinearMap.mem_ker, mem_radT_iff, sliceMap, LinearMap.coe_mk, AddHom.coe_mk, funext_iff]
  constructor
  · intro hx y
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ZMod 2) := by
      ext i; simp [Pi.single_apply]
    rw [hy]
    clear hy
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      have h := T.add_3 g x 0 0
      rw [zero_add] at h
      have := congrArg (· + T.T g x 0) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, T.add_3, ih, add_zero]
      rcases zmod2_eq_zero_or_one (y j) with hy0 | hy1
      · rw [hy0, zero_smul]
        have h := T.add_3 g x 0 0; rw [zero_add] at h
        have := congrArg (· + T.T g x 0) h
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
      · rw [hy1, one_smul]; exact hx j
  · intro hx j
    exact hx (Pi.single j 1)

def radOn {n : ℕ} (B : ElemAb2 n → ElemAb2 n → ZMod 2)
    (hadd1 : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (V : Submodule (ZMod 2) (ElemAb2 n)) : Submodule (ZMod 2) (ElemAb2 n) where
  carrier := {x | x ∈ V ∧ ∀ y ∈ V, B x y = 0}
  zero_mem' := ⟨V.zero_mem, fun y _ => by
    have h := hadd1 0 0 y; rw [zero_add] at h
    have := congrArg (· + B 0 y) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm⟩
  add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, fun y hy => by
    rw [hadd1, ha.2 y hy, hb.2 y hy, add_zero]⟩
  smul_mem' := fun r {x} hx => ⟨V.smul_mem r hx.1, fun y hy => by
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul]
      have h := hadd1 0 0 y; rw [zero_add] at h
      have := congrArg (· + B 0 y) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    · simp only [one_smul]; exact hx.2 y hy⟩

lemma exists_symplectic_rank_of_altBilin {n : ℕ} (B : ElemAb2 n → ElemAb2 n → ZMod 2)
    (hadd1 : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hadd2 : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (halt : ∀ x, B x x = 0) :
    ∀ d : ℕ, ∀ V : Submodule (ZMod 2) (ElemAb2 n),
      Module.finrank (ZMod 2) V = d →
      ∃ r : ℕ, Module.finrank (ZMod 2) V = 2 * r + Module.finrank (ZMod 2) (radOn B hadd1 V) := by
  have hzero1 : ∀ y, B 0 y = 0 := fun y => by
    have h := hadd1 0 0 y; rw [zero_add] at h
    have := congrArg (· + B 0 y) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  have hzero2 : ∀ x, B x 0 = 0 := fun x => by
    have h := hadd2 x 0 0; rw [zero_add] at h
    have := congrArg (· + B x 0) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  have hskew : ∀ x y, B x y = B y x := fun x y => by
    have h := halt (x + y)
    rw [hadd1, hadd2, hadd2, halt x, halt y, zero_add, add_zero] at h
    exact CharTwo.add_eq_zero.mp h
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V hd
    let RV := radOn B hadd1 V
    by_cases hflat : ∀ u ∈ V, ∀ v ∈ V, B u v = 0
    · refine ⟨0, ?_⟩
      have heq : RV = V := by
        ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y hy => hflat x hx y hy⟩⟩
      change Module.finrank (ZMod 2) V = 2 * 0 + Module.finrank (ZMod 2) RV
      rw [heq, mul_zero, zero_add]
    · push Not at hflat
      rcases hflat with ⟨u, hu, v, hv, huv⟩
      have huv1 : B u v = 1 := by
        rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
        · exact absurd h0 huv
        · exact h1
      let W : Submodule (ZMod 2) (ElemAb2 n) :=
        { carrier := {w | w ∈ V ∧ B u w = 0 ∧ B v w = 0}
          zero_mem' := ⟨V.zero_mem, hzero2 u, hzero2 v⟩
          add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1,
            by rw [hadd2, ha.2.1, hb.2.1, add_zero],
            by rw [hadd2, ha.2.2, hb.2.2, add_zero]⟩
          smul_mem' := fun r {w} hw => by
            rcases zmod2_eq_zero_or_one r with rfl | rfl
            · simp only [zero_smul]; exact ⟨V.zero_mem, hzero2 u, hzero2 v⟩
            · simpa using hw }
      let φ : V →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (B u w.1, B v w.1)
          map_add' := fun x y => by ext <;> simp [hadd2]
          map_smul' := fun r x => by
            rcases zmod2_eq_zero_or_one r with rfl | rfl <;> ext <;>
              simp [RingHom.id_apply, hzero2] }
      have hker : LinearMap.ker φ = W.comap V.subtype := by
        ext ⟨w, hw⟩; simp [LinearMap.mem_ker, φ, W, Prod.ext_iff, hw]
      have hsurj : Function.Surjective φ := by
        intro ⟨a, b⟩
        refine ⟨⟨a • v + b • u, V.add_mem (V.smul_mem a hv) (V.smul_mem b hu)⟩, ?_⟩
        ext
        · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hadd2]
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp [halt, huv1, hzero2]
        · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hadd2]
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp [halt, hskew v u, huv1, hzero2]
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
      have hfin_prod : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by simp
      have hW_le : W ≤ V := fun w hw => hw.1
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) W := by
        rw [hker, ← Submodule.finrank_map_subtype_eq V (W.comap V.subtype),
          Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW_le]
      rw [hfin_prod, hker_dim, hd] at hrank
      have hWd : Module.finrank (ZMod 2) W < d := by omega
      rcases ih (Module.finrank (ZMod 2) W) hWd W rfl with ⟨rW, hrW⟩
      have hR_eq : RV = radOn B hadd1 W := by
        ext x
        simp only [RV, radOn, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq]
        constructor
        · intro hx
          refine ⟨⟨hx.1, by rw [hskew]; exact hx.2 u hu, by rw [hskew]; exact hx.2 v hv⟩,
            fun y hy => hx.2 y hy.1⟩
        · intro hx
          refine ⟨hx.1.1, fun y hy => ?_⟩
          let yW : ElemAb2 n := y + B y v • u + B u y • v
          have hyW : yW ∈ W := by
            refine ⟨V.add_mem (V.add_mem hy (V.smul_mem _ hu)) (V.smul_mem _ hv), ?_, ?_⟩
            · have hy_u : B u yW = B u y + B y v * B u u + B u y * B u v := by
                rcases zmod2_eq_zero_or_one (B y v) with hyv | hyv <;>
                  rcases zmod2_eq_zero_or_one (B u y) with huy | huy <;>
                  simp [yW, hadd2, hyv, huy, hzero2]
              rw [hy_u, halt u, huv1, mul_zero, mul_one, add_zero, CharTwo.add_self_eq_zero]
            · have hvu : B v u = 1 := by rw [hskew v u, huv1]
              have hvy : B v y = B y v := hskew v y
              have hy_v : B v yW = B v y + B y v * B v u + B u y * B v v := by
                rcases zmod2_eq_zero_or_one (B y v) with hyv | hyv <;>
                  rcases zmod2_eq_zero_or_one (B u y) with huy | huy <;>
                  simp [yW, hadd2, hyv, huy, hzero2]
              rw [hy_v, hvy, hvu, halt v, mul_one, mul_zero, add_zero, CharTwo.add_self_eq_zero]
          have hy_eq : y = B y v • u + B u y • v + yW := by
            dsimp only [yW]; ext i; simp [Pi.add_apply]; ring_nf
            have h2z : (2 : ZMod 2) = 0 := rfl
            simp [h2z]
          rw [hy_eq, hadd2, hadd2]
          have h1 : B x (B y v • u) = 0 := by
            rcases zmod2_eq_zero_or_one (B y v) with h0 | h1
            · rw [h0, zero_smul, hzero2]
            · rw [h1, one_smul, hskew]; exact hx.1.2.1
          have h2 : B x (B u y • v) = 0 := by
            rcases zmod2_eq_zero_or_one (B u y) with h0 | h1
            · rw [h0, zero_smul, hzero2]
            · rw [h1, one_smul, hskew]; exact hx.1.2.2
          rw [h1, h2, hx.2 yW hyW, zero_add, add_zero]
      refine ⟨rW + 1, ?_⟩
      change Module.finrank (ZMod 2) V = 2 * (rW + 1) + Module.finrank (ZMod 2) RV
      rw [hR_eq]
      omega

/-- Alternating bilinear form on `ElemAb2 n / radT g` has even rank `2 * r`. -/
lemma sliceMap_rank_even (g : ElemAb2 n) :
    ∃ r : ℕ, Module.finrank (ZMod 2) (LinearMap.range (T.sliceMap g)) = 2 * r ∧
      2 * r + Module.finrank (ZMod 2) (T.radT g) = n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (T.sliceMap g)
  rw [T.ker_sliceMap_eq_radT] at hrk
  have htop : Module.finrank (ZMod 2) (ElemAb2 n) = n := by simp [ElemAb2]
  rw [htop] at hrk
  rcases exists_symplectic_rank_of_altBilin (T.T g) (T.add_2 g) (T.add_3 g) (T.alt_23 g)
      n ⊤ (by rw [finrank_top, htop]) with ⟨r, hr⟩
  have hreq : radOn (T.T g) (T.add_2 g) (⊤ : Submodule (ZMod 2) (ElemAb2 n)) = T.radT g := by
    ext x; simp [radOn, mem_radT_iff]
  rw [hreq, finrank_top, htop] at hr
  exact ⟨r, by omega, hr.symm⟩

noncomputable def rankHalf (g : ElemAb2 n) : ℕ :=
  Classical.choose (T.sliceMap_rank_even g)

lemma rankHalf_spec (g : ElemAb2 n) :
    Module.finrank (ZMod 2) (LinearMap.range (T.sliceMap g)) = 2 * T.rankHalf g ∧
      2 * T.rankHalf g + Module.finrank (ZMod 2) (T.radT g) = n :=
  Classical.choose_spec (T.sliceMap_rank_even g)

lemma rankHalf_zero : T.rankHalf 0 = 0 := by
  have hspec := T.rankHalf_spec 0
  have hrad : T.radT 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _ y
    have h := T.add_1 0 0 x y
    rw [zero_add] at h
    have := congrArg (· + T.T 0 x y) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  rw [hrad, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]] at hspec
  omega

/-- If `T.radT g = T.radT h` and `2 * T.rankHalf g + dim(radT g) = n` with `dim(ElemAb2 n / radT g) = 2`,
    then `T.T g` and `T.T h` coincide on all pairs (uniqueness of nonzero alternating form on `F_2^2`). -/
lemma eq_of_radT_eq_codim_two (g h : ElemAb2 n)
    (hgh : T.radT g = T.radT h) (hrg : T.rankHalf g = 1) (hrh : T.rankHalf h = 1) :
    ∀ x y, T.T g x y = T.T h x y := by
  have h1 := T.rankHalf_spec g
  rw [hrg] at h1
  have hdim_rad : Module.finrank (ZMod 2) (T.radT g) + 2 = n := by omega
  -- Pick u, v with T g u v = 1!
  have hex : ∃ u v, T.T g u v = 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ u v, T.T g u v = 0 := fun u v => by
      rcases zmod2_eq_zero_or_one (T.T g u v) with h0 | h1
      · exact h0
      · exact absurd h1 (hnone u v)
    have htop : T.radT g = ⊤ := by rw [eq_top_iff]; intro x _ y; exact h0 x y
    rw [htop, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]] at hdim_rad
    omega
  rcases hex with ⟨u, v, huv⟩
  -- For any x, decompose x = a • u + b • v + w with w ∈ radT g!
  -- Wait: {w | T g u w = 0 ∧ T g v w = 0} has dim n - 2 = dim (radT g) and contains radT g,
  -- so W = radT g!
  let W : Submodule (ZMod 2) (ElemAb2 n) :=
    { carrier := {w | T.T g u w = 0 ∧ T.T g v w = 0}
      zero_mem' := ⟨by
        have hz := (T.radT g).zero_mem
        rw [T.skew_23]; exact hz u, by
        have hz := (T.radT g).zero_mem
        rw [T.skew_23]; exact hz v⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [T.add_3, ha.1, hb.1, add_zero],
        by rw [T.add_3, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun r {w} hw => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul]
          exact ⟨by rw [T.skew_23]; exact (T.radT g).zero_mem u,
                 by rw [T.skew_23]; exact (T.radT g).zero_mem v⟩
        · simpa using hw }
  have hrad_le_W : T.radT g ≤ W := fun w hw =>
    ⟨by rw [T.skew_23]; exact hw u, by rw [T.skew_23]; exact hw v⟩
  let φ : ElemAb2 n →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun w => (T.T g u w, T.T g v w)
      map_add' := fun x y => by ext <;> simp [T.add_3]
      map_smul' := fun r x => by
        have hu0 : T.T g u 0 = 0 := by rw [T.skew_23]; exact (T.radT g).zero_mem u
        have hv0 : T.T g v 0 = 0 := by rw [T.skew_23]; exact (T.radT g).zero_mem v
        rcases zmod2_eq_zero_or_one r with rfl | rfl <;> ext <;> simp [RingHom.id_apply, hu0, hv0] }
  have hsurj : Function.Surjective φ := by
    intro ⟨a, b⟩
    refine ⟨a • v + b • u, ?_⟩
    ext
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, T.add_3]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        simp [T.alt_23, huv, show T.T g u 0 = 0 from by
          rw [T.skew_23]; exact (T.radT g).zero_mem u]
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, T.add_3]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        simp [T.alt_23, T.skew_23, huv, show T.T g v 0 = 0 from by
          rw [T.skew_23]; exact (T.radT g).zero_mem v]
  have hker : LinearMap.ker φ = W := by
    ext w
    simp [LinearMap.mem_ker, φ, W, Prod.ext_iff]
  have hrk_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top,
    show Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 from by simp,
    show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]] at hrk_φ
  have hW_eq : T.radT g = W := Submodule.eq_of_le_of_finrank_eq hrad_le_W (by omega)
  have hproj_mem : ∀ z : ElemAb2 n, z + T.T g z v • u + T.T g u z • v ∈ T.radT g := by
    intro z
    rw [hW_eq]
    have hu0 : T.T g u 0 = 0 := by rw [T.skew_23]; exact (T.radT g).zero_mem u
    have hv0 : T.T g v 0 = 0 := by rw [T.skew_23]; exact (T.radT g).zero_mem v
    have hvu : T.T g v u = 1 := by rw [T.skew_23, huv]
    have hvz : T.T g v z = T.T g z v := T.skew_23 g v z
    refine ⟨?_, ?_⟩
    · have hz_u : T.T g u (z + T.T g z v • u + T.T g u z • v) =
          T.T g u z + T.T g z v * T.T g u u + T.T g u z * T.T g u v := by
        rcases zmod2_eq_zero_or_one (T.T g z v) with hzv | hzv <;>
          rcases zmod2_eq_zero_or_one (T.T g u z) with huz | huz <;>
          simp [T.add_3, hzv, huz, hu0]
      rw [hz_u, T.alt_23, huv, mul_zero, mul_one, add_zero, CharTwo.add_self_eq_zero]
    · have hz_v : T.T g v (z + T.T g z v • u + T.T g u z • v) =
          T.T g v z + T.T g z v * T.T g v u + T.T g u z * T.T g v v := by
        rcases zmod2_eq_zero_or_one (T.T g z v) with hzv | hzv <;>
          rcases zmod2_eq_zero_or_one (T.T g u z) with huz | huz <;>
          simp [T.add_3, hzv, huz, hv0]
      rw [hz_v, hvz, hvu, T.alt_23, mul_one, mul_zero, add_zero, CharTwo.add_self_eq_zero]
  -- Also T h u v = 1 (otherwise T h = 0 on all of ElemAb2 n since u, v generate modulo W = radT h!):
  have hh_uv : T.T h u v = 1 := by
    by_contra hne
    have hh0 : T.T h u v = 0 := by
      rcases zmod2_eq_zero_or_one (T.T h u v) with h0 | h1
      · exact h0
      · exact absurd h1 hne
    have htop : T.radT h = ⊤ := by
      rw [eq_top_iff]
      intro x _ y
      let wx := x + T.T g x v • u + T.T g u x • v
      let wy := y + T.T g y v • u + T.T g u y • v
      have hwx : wx ∈ T.radT h := hgh ▸ hproj_mem x
      have hwy : wy ∈ T.radT h := hgh ▸ hproj_mem y
      have hx : x = T.T g x v • u + T.T g u x • v + wx := by
        dsimp only [wx]; ext i; simp [Pi.add_apply]; ring_nf; have h2z : (2 : ZMod 2) = 0 := rfl; simp [h2z]
      have hy : y = T.T g y v • u + T.T g u y • v + wy := by
        dsimp only [wy]; ext i; simp [Pi.add_apply]; ring_nf; have h2z : (2 : ZMod 2) = 0 := rfl; simp [h2z]
      have hwy_r : ∀ z, T.T h z wy = 0 := fun z => by rw [T.skew_23]; exact hwy z
      rw [hx, hy, T.add_2, hwx _, add_zero, T.add_3, hwy_r, add_zero,
        T.add_2, T.add_3, T.add_3]
      have hvu_h : T.T h v u = 0 := by rw [T.skew_23, hh0]
      rcases zmod2_eq_zero_or_one (T.T g x v) with hxv | hxv <;>
        rcases zmod2_eq_zero_or_one (T.T g u x) with hux | hux <;>
        rcases zmod2_eq_zero_or_one (T.T g y v) with hyv | hyv <;>
        rcases zmod2_eq_zero_or_one (T.T g u y) with huy | huy <;>
        simp [hxv, hux, hyv, huy, T.alt_23, hh0, hvu_h,
          show T.T h 0 u = 0 from (T.radT h).zero_mem u,
          show T.T h 0 v = 0 from (T.radT h).zero_mem v,
          show T.T h u 0 = 0 from by rw [T.skew_23]; exact (T.radT h).zero_mem u,
          show T.T h v 0 = 0 from by rw [T.skew_23]; exact (T.radT h).zero_mem v]
    have h2 := T.rankHalf_spec h
    rw [hrh, htop, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]] at h2
    omega
  -- Now compare T g x y and T h x y by expanding x, y modulo W = radT g = radT h!
  intro x y
  let wx := x + T.T g x v • u + T.T g u x • v
  let wy := y + T.T g y v • u + T.T g u y • v
  have hwx_g : wx ∈ T.radT g := hproj_mem x
  have hwy_g : wy ∈ T.radT g := hproj_mem y
  have hwx_h : wx ∈ T.radT h := hgh ▸ hwx_g
  have hwy_h : wy ∈ T.radT h := hgh ▸ hwy_g
  have hx : x = T.T g x v • u + T.T g u x • v + wx := by
    dsimp only [wx]; ext i; simp [Pi.add_apply]; ring_nf; have h2z : (2 : ZMod 2) = 0 := rfl; simp [h2z]
  have hy : y = T.T g y v • u + T.T g u y • v + wy := by
    dsimp only [wy]; ext i; simp [Pi.add_apply]; ring_nf; have h2z : (2 : ZMod 2) = 0 := rfl; simp [h2z]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  have hwy_gr : ∀ z, T.T g z wy = 0 := fun z => by rw [T.skew_23]; exact hwy_g z
  have hwy_hr : ∀ z, T.T h z wy = 0 := fun z => by rw [T.skew_23]; exact hwy_h z
  rw [T.add_2, hwx_g _, add_zero, T.add_3, hwy_gr, add_zero, T.add_2, T.add_3, T.add_3]
  rw [T.add_2, hwx_h _, add_zero, T.add_3, hwy_hr, add_zero, T.add_2, T.add_3, T.add_3]
  have hvu_g : T.T g v u = 1 := by rw [T.skew_23, huv]
  have hvu_h : T.T h v u = 1 := by rw [T.skew_23, hh_uv]
  rcases zmod2_eq_zero_or_one (T.T g x v) with hxv | hxv <;>
    rcases zmod2_eq_zero_or_one (T.T g u x) with hux | hux <;>
    rcases zmod2_eq_zero_or_one (T.T g y v) with hyv | hyv <;>
    rcases zmod2_eq_zero_or_one (T.T g u y) with huy | huy <;>
    simp [hxv, hux, hyv, huy, T.alt_23, huv, hh_uv, hvu_g, hvu_h,
      show T.T g 0 u = 0 from (T.radT g).zero_mem u, show T.T g 0 v = 0 from (T.radT g).zero_mem v,
      show T.T h 0 u = 0 from (T.radT h).zero_mem u, show T.T h 0 v = 0 from (T.radT h).zero_mem v,
      show T.T g u 0 = 0 from by rw [T.skew_23]; exact (T.radT g).zero_mem u,
      show T.T g v 0 = 0 from by rw [T.skew_23]; exact (T.radT g).zero_mem v,
      show T.T h u 0 = 0 from by rw [T.skew_23]; exact (T.radT h).zero_mem u,
      show T.T h v 0 = 0 from by rw [T.skew_23]; exact (T.radT h).zero_mem v]

/-- **Universal bound for `n ≤ 4`:** `r_g + r_h + r_{g+h} + ℓ ≤ n` (so `m = 1` always). -/
theorem multExp_le_zero_of_n_le_four {n : ℕ} (hn : n ≤ 4) (T : AltTrilinear n) (g h : ElemAb2 n) :
    T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) ≤ n := by
  rcases T.rankHalf_spec g with ⟨_, hg⟩
  rcases T.rankHalf_spec h with ⟨_, hh⟩
  rcases T.rankHalf_spec (g + h) with ⟨_, hk⟩
  have hS_le : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) ≤
      Module.finrank (ZMod 2) (T.radT (g + h)) :=
    Submodule.finrank_mono (T.radT_inter_le_add g h)
  have hSg : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) ≤
      Module.finrank (ZMod 2) (T.radT g) :=
    Submodule.finrank_mono inf_le_left
  have hSh : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) ≤
      Module.finrank (ZMod 2) (T.radT h) :=
    Submodule.finrank_mono inf_le_right
  -- If any of g, h, g+h has rankHalf = 0, say r_k = 0:
  by_cases hg0 : T.rankHalf g = 0
  · have hrad_g : T.radT g = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hg, hg0])
    have hrad_eq : T.radT (g + h) = T.radT h := by
      ext x; simp only [mem_radT_iff, T.add_1]
      have h0 : ∀ y, T.T g x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_g x) y
      simp [h0]
    rw [hrad_eq] at hk hS_le
    have hrhk : T.rankHalf (g + h) = T.rankHalf h := by linarith [hh, hk]
    calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
          Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n)))
        = 0 + T.rankHalf h + T.rankHalf h +
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) := by rw [hg0, hrhk]
      _ ≤ 2 * T.rankHalf h + Module.finrank (ZMod 2) (T.radT h) := by linarith [hSh]
      _ = n := hh
  · by_cases hh0 : T.rankHalf h = 0
    · have hrad_h : T.radT h = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hh, hh0])
      have hrad_eq : T.radT (g + h) = T.radT g := by
        ext x; simp only [mem_radT_iff, T.add_1]
        have h0 : ∀ y, T.T h x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_h x) y
        simp [h0]
      rw [hrad_eq] at hk hS_le
      have hrgk : T.rankHalf (g + h) = T.rankHalf g := by linarith [hg, hk]
      calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n)))
          = T.rankHalf g + 0 + T.rankHalf g +
              Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) := by rw [hh0, hrgk]
        _ ≤ 2 * T.rankHalf g + Module.finrank (ZMod 2) (T.radT g) := by linarith [hSg]
        _ = n := hg
    · by_cases hk0 : T.rankHalf (g + h) = 0
      · have hrad_k : T.radT (g + h) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hk, hk0])
        have hrad_eq : T.radT g = T.radT h := by
          ext x; simp only [mem_radT_iff]
          have h0 : ∀ y, T.T (g + h) x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_k x) y
          simp only [T.add_1] at h0
          constructor <;> intro hx y <;> have hy := h0 y
          · rw [hx y, zero_add] at hy; exact hy
          · rw [hx y, add_zero] at hy; exact hy
        rw [hrad_eq] at hg
        have hrgh : T.rankHalf g = T.rankHalf h := by linarith [hg, hh]
        calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
              Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n)))
            = T.rankHalf h + T.rankHalf h + 0 +
                Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) := by rw [hrgh, hk0]
          _ ≤ 2 * T.rankHalf h + Module.finrank (ZMod 2) (T.radT h) := by linarith [hSh]
          _ = n := hh
      · have hg_ne0 : g ≠ 0 := fun h0 => hg0 (by rw [h0, T.rankHalf_zero])
        have hh_ne0 : h ≠ 0 := fun h0 => hh0 (by rw [h0, T.rankHalf_zero])
        have hgh_ne0 : g + h ≠ 0 := fun h0 => hk0 (by rw [h0, T.rankHalf_zero])
        have hdg1 : 1 ≤ Module.finrank (ZMod 2) (T.radT g) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hg_ne0 (by simpa [hbot] using T.g_mem_radT g))
        have hdh1 : 1 ≤ Module.finrank (ZMod 2) (T.radT h) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hh_ne0 (by simpa [hbot] using T.g_mem_radT h))
        have hdk1 : 1 ≤ Module.finrank (ZMod 2) (T.radT (g + h)) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hgh_ne0 (by simpa [hbot] using T.g_mem_radT (g + h)))
        -- Since n ≤ 4 and 2 * r + dim(rad) = n with dim(rad) ≥ 1, r_g = r_h = r_k = 1 and n = 3 or 4!
        have hrg1 : T.rankHalf g = 1 := by omega
        have hrh1 : T.rankHalf h = 1 := by omega
        have hrk1 : T.rankHalf (g + h) = 1 := by omega
        by_cases hℓ : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) ≤ n - 3
        · omega
        · -- Then ℓ ≥ n - 2, while dim(radT g) = dim(radT h) = n - 2, so radT g = radT h!
          have hℓ_eq : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 n))) = n - 2 := by omega
          have hSg_eq : T.radT g ⊓ T.radT h = T.radT g :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
          have hSh_eq : T.radT g ⊓ T.radT h = T.radT h :=
            Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
          have hrad_eq : T.radT g = T.radT h := hSg_eq.symm.trans hSh_eq
          have hTeq := T.eq_of_radT_eq_codim_two g h hrad_eq hrg1 hrh1
          have hTk0 : ∀ x y, T.T (g + h) x y = 0 := fun x y => by
            rw [T.add_1, hTeq x y, CharTwo.add_self_eq_zero]
          have hrad_k : T.radT (g + h) = ⊤ := by rw [eq_top_iff]; intro x _ y; exact hTk0 x y
          rw [hrad_k, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 n) = n from by simp [ElemAb2]] at hk
          omega

/-- Hodge-dual `5 × 5` alternating matrix of `T : AltTrilinear 5`. -/
def hodgeCoeff (T : AltTrilinear 5) (a b : Fin 5) : ZMod 2 :=
  if a = b then 0 else
    ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      if i < j ∧ j < k ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b then
        T.T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      else 0

lemma hodgeCoeff_self (T : AltTrilinear 5) (a : Fin 5) : hodgeCoeff T a a = 0 := by
  simp [hodgeCoeff]

lemma hodgeCoeff_symm (T : AltTrilinear 5) (a b : Fin 5) : hodgeCoeff T a b = hodgeCoeff T b a := by
  unfold hodgeCoeff
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, Ne.symm hab, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : i < j ∧ j < k ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b
    · have h2 : i < j ∧ j < k ∧ i ≠ b ∧ i ≠ a ∧ j ≠ b ∧ j ≠ a ∧ k ≠ b ∧ k ≠ a :=
        ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.2, h1.2.2.2.2.2.2.1⟩
      simp [h1, h2]
    · have h2 : ¬ (i < j ∧ j < k ∧ i ≠ b ∧ i ≠ a ∧ j ≠ b ∧ j ≠ a ∧ k ≠ b ∧ k ≠ a) := fun hc =>
        h1 ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1⟩
      simp [h1, h2]

/-- Every alternating bilinear form on `ElemAb2 5` has a nonzero radical vector (since `5` is odd). -/
lemma exists_ker_hodge (T : AltTrilinear 5) :
    ∃ v₀ : ElemAb2 5, v₀ ≠ 0 ∧ ∀ a : Fin 5, (∑ b : Fin 5, hodgeCoeff T a b * v₀ b) = 0 := by
  let BH : ElemAb2 5 → ElemAb2 5 → ZMod 2 := fun x y => ∑ a : Fin 5, ∑ b : Fin 5, x a * y b * hodgeCoeff T a b
  have hadd1 : ∀ x₁ x₂ y, BH (x₁ + x₂) y = BH x₁ y + BH x₂ y := fun x₁ x₂ y => by
    simp only [BH, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hadd2 : ∀ x y₁ y₂, BH x (y₁ + y₂) = BH x y₁ + BH x y₂ := fun x y₁ y₂ => by
    simp only [BH, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have halt : ∀ x, BH x x = 0 := fun x => by
    simp only [BH, Fin.sum_univ_five, hodgeCoeff_self, mul_zero, add_zero, zero_add]
    have hs : ∀ a b : Fin 5, a < b →
        x a * x b * hodgeCoeff T a b + x b * x a * hodgeCoeff T b a = 0 := by
      intro a b _; rw [hodgeCoeff_symm, mul_comm (x b) (x a)]; exact CharTwo.add_self_eq_zero _
    ring_nf
    simp only [hodgeCoeff_symm]
    ring_nf
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp [h2z]
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ElemAb2 5)) = 5 := by
    rw [finrank_top]; simp [ElemAb2]
  rcases exists_symplectic_rank_of_altBilin BH hadd1 hadd2 halt 5 ⊤ htop with ⟨r, hr⟩
  rw [htop] at hr
  have hrad_pos : 1 ≤ Module.finrank (ZMod 2) (radOn BH hadd1 ⊤) := by omega
  have hne_bot : radOn BH hadd1 ⊤ ≠ ⊥ := Submodule.one_le_finrank_iff.mp hrad_pos
  have hex_v0 : ∃ v₀ ∈ radOn BH hadd1 ⊤, v₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hne_bot; rw [eq_bot_iff]; exact hnone
  rcases hex_v0 with ⟨v₀, hv₀, hv₀_ne⟩
  refine ⟨v₀, hv₀_ne, fun a => ?_⟩
  have h := hv₀.2 (Pi.single a (1 : ZMod 2) : ElemAb2 5) Submodule.mem_top
  simp only [BH] at h
  have h1 : (∑ x : Fin 5, ∑ b : Fin 5, v₀ x * ((Pi.single a (1 : ZMod 2) : ElemAb2 5) b) * hodgeCoeff T x b) =
      ∑ x : Fin 5, v₀ x * hodgeCoeff T x a := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [h1] at h
  calc ∑ b : Fin 5, hodgeCoeff T a b * v₀ b
      = ∑ b : Fin 5, v₀ b * hodgeCoeff T b a := by
        refine Finset.sum_congr rfl fun b _ => by rw [hodgeCoeff_symm, mul_comm]
    _ = 0 := h

/-- On `ElemAb2 5`, `T` vanishes identically on the 4D hyperplane `H = {x | dot v₀ x = 0}`. -/
theorem exists_vanishing_hyperplane_five (T : AltTrilinear 5) :
    ∃ v₀ : ElemAb2 5, v₀ ≠ 0 ∧
      ∀ x y z : ElemAb2 5,
        (∑ i : Fin 5, v₀ i * x i) = 0 →
        (∑ i : Fin 5, v₀ i * y i) = 0 →
        (∑ i : Fin 5, v₀ i * z i) = 0 →
        T.T x y z = 0 := by
  rcases exists_ker_hodge T with ⟨v₀, hv₀_ne, hv₀_ker⟩
  refine ⟨v₀, hv₀_ne, fun x y z hx hy hz => ?_⟩
  -- Pick a₀ with v₀ a₀ = 1:
  have hex_a : ∃ a₀ : Fin 5, v₀ a₀ = 1 := by
    by_contra hnone
    push Not at hnone
    apply hv₀_ne
    ext i
    rcases zmod2_eq_zero_or_one (v₀ i) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone i)
  rcases hex_a with ⟨a₀, ha₀⟩
  let w : Fin 5 → ElemAb2 5 := fun b => Pi.single b 1 + v₀ b • Pi.single a₀ 1
  have expand : ∀ u : ElemAb2 5, (∑ i : Fin 5, v₀ i * u i) = 0 →
      u = ∑ b ∈ Finset.univ.erase a₀, u b • w b := by
    intro u hu
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, Pi.add_apply, Pi.single_apply]
    by_cases hj : j = a₀
    · rw [hj]
      have hterm : ∀ b ∈ Finset.univ.erase a₀,
          u b * ((if a₀ = b then (1 : ZMod 2) else 0) + v₀ b * if a₀ = a₀ then 1 else 0) =
            v₀ b * u b := by
        intro b hb
        have hne : a₀ ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp [hne, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      have hsplit := Finset.add_sum_erase Finset.univ (fun b => v₀ b * u b) (Finset.mem_univ a₀)
      rw [ha₀, one_mul, hu] at hsplit
      exact CharTwo.add_eq_zero.mp hsplit
    · have hmem : j ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b hb hbj
        have hjb : j ≠ b := fun h => hbj h.symm
        simp [hj, hjb]
      · intro hnj; exact absurd hmem hnj
  have hz1 : ∀ u v : ElemAb2 5, T.T 0 u v = 0 := fun u v => by
    have h := T.add_1 0 0 u v; rw [zero_add] at h
    have := congrArg (· + T.T 0 u v) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  have hz2 : ∀ u v : ElemAb2 5, T.T u 0 v = 0 := fun u v => by
    have h := T.add_2 u 0 0 v; rw [zero_add] at h
    have := congrArg (· + T.T u 0 v) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  have hz3 : ∀ u v : ElemAb2 5, T.T u v 0 = 0 := fun u v => by
    have h := T.add_3 u v 0 0; rw [zero_add] at h
    have := congrArg (· + T.T u v 0) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  -- Key: T(w b, w c, w d) = 0 for all b, c, d ∈ Finset.univ.erase a₀!
  have hw_zero : ∀ b c d : Fin 5, b ≠ a₀ → c ≠ a₀ → d ≠ a₀ → T.T (w b) (w c) (w d) = 0 := by
    intro b c d hb hc hd
    by_cases hbc : b = c
    · subst hbc; exact T.alt_12 _ _
    · by_cases hbd : b = d
      · subst hbd; exact T.alt_13 _ _
      · by_cases hcd : c = d
        · subst hcd; exact T.alt_23 _ _
        · have he_ex : ∃ e : Fin 5, e ≠ a₀ ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
            fin_cases a₀ <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
          rcases he_ex with ⟨e, hea, heb, hec, hed⟩
          have hker := hv₀_ker e
          have hcoef : ∀ p q r s : Fin 5,
              p ≠ q → p ≠ r → q ≠ r → p ≠ s → q ≠ s → r ≠ s →
              p ≠ e → q ≠ e → r ≠ e → s ≠ e →
              T.T (Pi.single p 1) (Pi.single q 1) (Pi.single r 1) = hodgeCoeff T e s := by
            intro p q r s hpq hpr hqr hps hqs hrs hpe hqe hre hse
            unfold hodgeCoeff
            simp only [hse.symm, ↓reduceIte]
            -- Sort (p, q, r) into i₀ < j₀ < k₀
            have hperm3 : ∀ u v w : Fin 5,
                T.T (Pi.single u 1) (Pi.single v 1) (Pi.single w 1) =
                  T.T (Pi.single p 1) (Pi.single q 1) (Pi.single r 1) ∨
                ¬ (u ∈ ({p, q, r} : Finset (Fin 5)) ∧ v ∈ ({p, q, r} : Finset (Fin 5)) ∧
                    w ∈ ({p, q, r} : Finset (Fin 5)) ∧ u < v ∧ v < w) := by
              intro u v w
              by_cases hc : u ∈ ({p, q, r} : Finset (Fin 5)) ∧ v ∈ ({p, q, r} : Finset (Fin 5)) ∧
                  w ∈ ({p, q, r} : Finset (Fin 5)) ∧ u < v ∧ v < w
              · left
                rcases hc with ⟨hu, hv, hw, huv, hvw⟩
                have huv_ne : u ≠ v := huv.ne
                have huw_ne : u ≠ w := (huv.trans hvw).ne
                have hvw_ne : v ≠ w := hvw.ne
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
                rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                  rcases hw with rfl | rfl | rfl <;>
                  first
                  | exact absurd rfl huv_ne
                  | exact absurd rfl huw_ne
                  | exact absurd rfl hvw_ne
                  | exact rfl
                  | exact T.skew_23 _ _ _
                  | exact T.skew_12 _ _ _
                  | exact (T.skew_12 _ _ _).trans (T.skew_23 _ _ _)
                  | exact (T.skew_23 _ _ _).trans (T.skew_12 _ _ _)
                  | exact ((T.skew_12 _ _ _).trans (T.skew_23 _ _ _)).trans (T.skew_12 _ _ _)
              · exact Or.inr hc
            -- Show there is a unique (i₀ < j₀ < k₀) in {p, q, r} and every x ∉ {e, s} is in {p, q, r}!
            have hmem5 : ∀ x : Fin 5, x ≠ e → x ≠ s → x ∈ ({p, q, r} : Finset (Fin 5)) := by
              intro x hxe hxs
              by_contra hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              -- 6 distinct elements in Fin 5: x, p, q, r, s, e -> impossible!
              have hcard : ({x, p, q, r, s, e} : Finset (Fin 5)).card = 6 := by
                rw [Finset.card_insert_of_notMem (by simp [hx.1, hx.2.1, hx.2.2, hxs, hxe]),
                  Finset.card_insert_of_notMem (by simp [hpq, hpr, hps, hpe]),
                  Finset.card_insert_of_notMem (by simp [hqr, hqs, hqe]),
                  Finset.card_insert_of_notMem (by simp [hrs, hre]),
                  Finset.card_insert_of_notMem (by simp [hse]),
                  Finset.card_singleton]
              have hle : ({x, p, q, r, s, e} : Finset (Fin 5)).card ≤ 5 := by
                simpa using Finset.card_le_univ ({x, p, q, r, s, e} : Finset (Fin 5))
              omega
            -- Construct the sorted triple (i₀, j₀, k₀) of {p, q, r}:
            let i₀ := min p (min q r)
            let k₀ := max p (max q r)
            let j₀ := if p ≠ i₀ ∧ p ≠ k₀ then p else if q ≠ i₀ ∧ q ≠ k₀ then q else r
            have hsort : i₀ < j₀ ∧ j₀ < k₀ ∧ i₀ ∈ ({p, q, r} : Finset (Fin 5)) ∧
                j₀ ∈ ({p, q, r} : Finset (Fin 5)) ∧ k₀ ∈ ({p, q, r} : Finset (Fin 5)) := by
              rcases lt_or_gt_of_ne hpq with hpq' | hqp' <;>
                rcases lt_or_gt_of_ne hpr with hpr' | hrp' <;>
                rcases lt_or_gt_of_ne hqr with hqr' | hrq' <;>
                simp [i₀, j₀, k₀, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
                  le_of_lt, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm,
                  lt_asymm, *] <;>
                omega
            rcases hsort with ⟨hij₀, hjk₀, hi₀m, hj₀m, hk₀m⟩
            have hi₀_ne : i₀ ≠ e ∧ i₀ ≠ s := by
              rcases Finset.mem_insert.mp hi₀m with h' | h'
              · rw [h']; exact ⟨hpe, hps⟩
              · rcases Finset.mem_insert.mp h' with h'' | h''
                · rw [h'']; exact ⟨hqe, hqs⟩
                · rw [Finset.mem_singleton] at h''; rw [h'']; exact ⟨hre, hrs⟩
            have hj₀_ne : j₀ ≠ e ∧ j₀ ≠ s := by
              rcases Finset.mem_insert.mp hj₀m with h' | h'
              · rw [h']; exact ⟨hpe, hps⟩
              · rcases Finset.mem_insert.mp h' with h'' | h''
                · rw [h'']; exact ⟨hqe, hqs⟩
                · rw [Finset.mem_singleton] at h''; rw [h'']; exact ⟨hre, hrs⟩
            have hk₀_ne : k₀ ≠ e ∧ k₀ ≠ s := by
              rcases Finset.mem_insert.mp hk₀m with h' | h'
              · rw [h']; exact ⟨hpe, hps⟩
              · rcases Finset.mem_insert.mp h' with h'' | h''
                · rw [h'']; exact ⟨hqe, hqs⟩
                · rw [Finset.mem_singleton] at h''; rw [h'']; exact ⟨hre, hrs⟩
            have huniq : ∀ i j k : Fin 5, i < j → j < k →
                i ∈ ({p, q, r} : Finset (Fin 5)) → j ∈ ({p, q, r} : Finset (Fin 5)) →
                k ∈ ({p, q, r} : Finset (Fin 5)) → i = i₀ ∧ j = j₀ ∧ k = k₀ := by
              intro i j k hij hjk him hjm hkm
              have hcard_pqr : ({p, q, r} : Finset (Fin 5)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
                  Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
              have hset : ({i, j, k} : Finset (Fin 5)) = {p, q, r} := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                · have hc3 : ({i, j, k} : Finset (Fin 5)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hij.ne, (hij.trans hjk).ne]),
                      Finset.card_insert_of_notMem (by simp [hjk.ne]), Finset.card_singleton]
                  omega
              have hset₀ : ({i₀, j₀, k₀} : Finset (Fin 5)) = {p, q, r} := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                · have hc3 : ({i₀, j₀, k₀} : Finset (Fin 5)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hij₀.ne, (hij₀.trans hjk₀).ne]),
                      Finset.card_insert_of_notMem (by simp [hjk₀.ne]), Finset.card_singleton]
                  omega
              have hsub : ({i, j, k} : Finset (Fin 5)) = {i₀, j₀, k₀} := hset.trans hset₀.symm
              have hi_in : i ∈ ({i₀, j₀, k₀} : Finset (Fin 5)) := hsub ▸ (by simp)
              have hj_in : j ∈ ({i₀, j₀, k₀} : Finset (Fin 5)) := hsub ▸ (by simp)
              have hk_in : k ∈ ({i₀, j₀, k₀} : Finset (Fin 5)) := hsub ▸ (by simp)
              have hi₀_in : i₀ ∈ ({i, j, k} : Finset (Fin 5)) := hsub.symm ▸ (by simp)
              have hk₀_in : k₀ ∈ ({i, j, k} : Finset (Fin 5)) := hsub.symm ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in hj_in hk_in hi₀_in hk₀_in
              omega
            rw [Finset.sum_eq_single i₀]
            · rw [Finset.sum_eq_single j₀]
              · rw [Finset.sum_eq_single k₀]
                · simp only [hij₀, hjk₀, hi₀_ne.1, hi₀_ne.2, hj₀_ne.1, hj₀_ne.2, hk₀_ne.1, hk₀_ne.2,
                    ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                  rcases hperm3 i₀ j₀ k₀ with h | h
                  · exact h.symm
                  · exact absurd ⟨hi₀m, hj₀m, hk₀m, hij₀, hjk₀⟩ h
                · intro k _ hkne
                  split_ifs with hc
                  · exfalso
                    have := (huniq i₀ j₀ k hc.1 hc.2.1 (hmem5 i₀ hc.2.2.1 hc.2.2.2.1)
                      (hmem5 j₀ hc.2.2.2.2.1 hc.2.2.2.2.2.1)
                      (hmem5 k hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2)).2.2
                    exact hkne this
                  · rfl
                · simp
              · intro j _ hjne
                refine Finset.sum_eq_zero fun k _ => ?_
                split_ifs with hc
                · exfalso
                  have := (huniq i₀ j k hc.1 hc.2.1 (hmem5 i₀ hc.2.2.1 hc.2.2.2.1)
                    (hmem5 j hc.2.2.2.2.1 hc.2.2.2.2.2.1)
                    (hmem5 k hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2)).2.1
                  exact hjne this
                · rfl
              · simp
            · intro i _ hine
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
              split_ifs with hc
              · exfalso
                have := (huniq i j k hc.1 hc.2.1 (hmem5 i hc.2.2.1 hc.2.2.2.1)
                  (hmem5 j hc.2.2.2.2.1 hc.2.2.2.2.2.1)
                  (hmem5 k hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2)).1
                exact hine this
              · rfl
            · simp
          have hexp : T.T (w b) (w c) (w d) =
              T.T (Pi.single b 1) (Pi.single c 1) (Pi.single d 1) +
              v₀ b * T.T (Pi.single a₀ 1) (Pi.single c 1) (Pi.single d 1) +
              v₀ c * T.T (Pi.single b 1) (Pi.single a₀ 1) (Pi.single d 1) +
              v₀ d * T.T (Pi.single b 1) (Pi.single c 1) (Pi.single a₀ 1) := by
            dsimp only [w]
            rw [T.add_1, T.add_2, T.add_2, T.add_3, T.add_3, T.add_3, T.add_3]
            rcases zmod2_eq_zero_or_one (v₀ b) with hvb | hvb <;>
              rcases zmod2_eq_zero_or_one (v₀ c) with hvc | hvc <;>
              rcases zmod2_eq_zero_or_one (v₀ d) with hvd | hvd <;>
              simp [hvb, hvc, hvd, hz1, hz2, hz3, T.alt_12, T.alt_13, T.alt_23, add_assoc] <;>
              ring
          rw [hexp,
            hcoef b c d a₀ hbc hbd hcd hb hc hd heb.symm hec.symm hed.symm hea.symm,
            hcoef a₀ c d b hc.symm hd.symm hcd hb.symm (Ne.symm hbc) (Ne.symm hbd) hea.symm hec.symm hed.symm heb.symm,
            hcoef b a₀ d c hb hbd hd.symm hbc hc.symm (Ne.symm hcd) heb.symm hea.symm hed.symm hec.symm,
            hcoef b c a₀ d hbc hb hc hbd hcd hd.symm heb.symm hec.symm hea.symm hed.symm]
          have hsum5 : (∑ x : Fin 5, hodgeCoeff T e x * v₀ x) =
              hodgeCoeff T e a₀ * v₀ a₀ + hodgeCoeff T e b * v₀ b +
              hodgeCoeff T e c * v₀ c + hodgeCoeff T e d * v₀ d + hodgeCoeff T e e * v₀ e := by
            have h5 : (Finset.univ : Finset (Fin 5)) = {a₀, b, c, d, e} := by
              symm
              apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              have hc5 : ({a₀, b, c, d, e} : Finset (Fin 5)).card = 5 := by
                rw [Finset.card_insert_of_notMem (by simp [hb.symm, hc.symm, hd.symm, hea.symm]),
                  Finset.card_insert_of_notMem (by simp [hbc, hbd, heb.symm]),
                  Finset.card_insert_of_notMem (by simp [hcd, hec.symm]),
                  Finset.card_insert_of_notMem (by simp [hed.symm]),
                  Finset.card_singleton]
              rw [hc5]; simp
            rw [h5]
            simp [hea.symm, heb.symm, hec.symm, hed.symm, hb.symm, hc.symm, hd.symm,
              hbc, hbd, hcd, add_assoc]
          rw [hodgeCoeff_self, zero_mul, add_zero, ha₀, mul_one] at hsum5
          rw [← hker, hsum5]
          ring
  -- Finally, expand T(x, y, z) by trilinearity over Finset.univ.erase a₀!
  rw [expand x hx, expand y hy, expand z hz]
  have htrilin : ∀ (s₁ s₂ s₃ : Finset (Fin 5)),
      (∀ b ∈ s₁, b ≠ a₀) → (∀ c ∈ s₂, c ≠ a₀) → (∀ d ∈ s₃, d ≠ a₀) →
      T.T (∑ b ∈ s₁, x b • w b) (∑ c ∈ s₂, y c • w c) (∑ d ∈ s₃, z d • w d) = 0 := by
    intro s₁ s₂ s₃ hs₁ hs₂ hs₃
    induction s₁ using Finset.induction_on with
    | empty => simp [hz1]
    | @insert b s₁' hb ih1 =>
      rw [Finset.sum_insert hb, T.add_1]
      have ih_tail := ih1 (fun u hu => hs₁ u (Finset.mem_insert_of_mem hu))
      rw [ih_tail, add_zero]
      have hb_ne := hs₁ b (Finset.mem_insert_self b s₁')
      clear ih1 ih_tail
      induction s₂ using Finset.induction_on with
      | empty => simp [hz2]
      | @insert c s₂' hc ih2 =>
        rw [Finset.sum_insert hc, T.add_2]
        have ih_tail2 := ih2 (fun u hu => hs₂ u (Finset.mem_insert_of_mem hu))
        rw [ih_tail2, add_zero]
        have hc_ne := hs₂ c (Finset.mem_insert_self c s₂')
        clear ih2 ih_tail2
        induction s₃ using Finset.induction_on with
        | empty => simp [hz3]
        | @insert d s₃' hd ih3 =>
          rw [Finset.sum_insert hd, T.add_3]
          have ih_tail3 := ih3 (fun u hu => hs₃ u (Finset.mem_insert_of_mem hu))
          rw [ih_tail3, add_zero]
          have hd_ne := hs₃ d (Finset.mem_insert_self d s₃')
          rcases zmod2_eq_zero_or_one (x b) with hxb | hxb <;>
            rcases zmod2_eq_zero_or_one (y c) with hyc | hyc <;>
            rcases zmod2_eq_zero_or_one (z d) with hzd | hzd <;>
            simp [hxb, hyc, hzd, hz1, hz2, hz3, hw_zero b c d hb_ne hc_ne hd_ne]
  exact htrilin _ _ _ (fun _ hb => (Finset.mem_erase.mp hb).1)
    (fun _ hc => (Finset.mem_erase.mp hc).1) (fun _ hd => (Finset.mem_erase.mp hd).1)

/-- **Universal bound for `n = 5`:** `r_g + r_h + r_{g+h} + ℓ ≤ 5` for ALL `T : AltTrilinear 5` and `g, h`. -/
theorem multExp_le_zero_of_n_eq_five (T : AltTrilinear 5) (g h : ElemAb2 5) :
    T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) ≤ 5 := by
  rcases exists_vanishing_hyperplane_five T with ⟨v₀, hv₀_ne, hv₀_van⟩
  let dot : ElemAb2 5 → ZMod 2 := fun u => ∑ i : Fin 5, v₀ i * u i
  have hdot_add : ∀ u v, dot (u + v) = dot u + dot v := fun u v => by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  -- For any u with dot u = 0, rankHalf u ≤ 1 (since T(u, ·, ·) vanishes on the 4D hyperplane H)!
  have hr_le_one : ∀ u : ElemAb2 5, dot u = 0 → T.rankHalf u ≤ 1 := by
    intro u hu
    let H : Submodule (ZMod 2) (ElemAb2 5) :=
      { carrier := {w | dot w = 0}
        zero_mem' := by simp [dot]
        add_mem' := fun {a b} ha hb => by change dot (a + b) = 0; rw [hdot_add, ha, hb, add_zero]
        smul_mem' := fun r {w} hw => by
          rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
          · change dot (0 • w) = 0; simp [dot]
          · change dot (1 • w) = 0; simpa using hw }
    let dotMap : ElemAb2 5 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := dot
        map_add' := hdot_add
        map_smul' := fun r w => by
          rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
          · simp [dot]
          · simp [dot] }
    have hdot_surj : Function.Surjective dotMap := by
      have hex_a : ∃ a₀ : Fin 5, v₀ a₀ = 1 := by
        by_contra hnone; push Not at hnone; apply hv₀_ne; ext i
        rcases zmod2_eq_zero_or_one (v₀ i) with h0 | h1
        · exact h0
        · exact absurd h1 (hnone i)
      rcases hex_a with ⟨a₀, ha₀⟩
      intro r
      refine ⟨r • Pi.single a₀ 1, ?_⟩
      rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp [dotMap, dot]
      · simp [dotMap, dot, ha₀, Pi.single_apply]
    have hH_ker : H = LinearMap.ker dotMap := by ext w; rfl
    have hH_dim : Module.finrank (ZMod 2) H = 4 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker dotMap
      rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, ← hH_ker,
        show Module.finrank (ZMod 2) (ZMod 2) = 1 from by simp,
        show Module.finrank (ZMod 2) (ElemAb2 5) = 5 from by simp [ElemAb2]] at hrk
      omega
    -- Pick x₀ with dot x₀ = 1; then on H, φ(w) = T.T u w x₀ has ker φ ≤ T.radT u!
    rcases hdot_surj 1 with ⟨x₀, hx₀⟩
    let φ : H →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => T.T u w.1 x₀
        map_add' := fun a b => T.add_2 u a.1 b.1 x₀
        map_smul' := fun r a => by
          rcases (by fin_cases r; exact Or.inl rfl; exact Or.inr rfl : r = 0 ∨ r = 1) with rfl | rfl
          · simp only [zero_smul, ZeroMemClass.coe_zero, smul_eq_mul, zero_mul]
            have h := T.add_2 u 0 0 x₀; rw [zero_add] at h
            have := congrArg (· + T.T u 0 x₀) h
            simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
          · simp }
    have hker_le : (LinearMap.ker φ).map H.subtype ≤ T.radT u := by
      rintro w ⟨⟨w, hwH⟩, hwk, rfl⟩ y
      change T.T u w y = 0
      have hwy : y = dot y • x₀ + (y + dot y • x₀) := by
        ext i; simp [Pi.add_apply]; ring_nf; have h2z : (2 : ZMod 2) = 0 := rfl; simp [h2z]
      have hyH : dot (y + dot y • x₀) = 0 := by
        rw [hdot_add]
        rcases zmod2_eq_zero_or_one (dot y) with hdy | hdy
        · rw [hdy, zero_smul, show dot 0 = 0 from by simp [dot], add_zero]
        · rw [hdy, one_smul]
          have hx0' : dot x₀ = 1 := hx₀
          change (1 : ZMod 2) + dot x₀ = 0
          rw [hx0']; decide
      rw [hwy, T.add_3, hv₀_van u w (y + dot y • x₀) hu hwH hyH, add_zero]
      rcases zmod2_eq_zero_or_one (dot y) with hdy | hdy
      · rw [hdy, zero_smul]
        have h := T.add_3 u w 0 0; rw [zero_add] at h
        have := congrArg (· + T.T u w 0) h
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
      · rw [hdy, one_smul]; simpa [φ, LinearMap.mem_ker] using hwk
    have hdim_ker : 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hle1 : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank (ZMod 2) (LinearMap.range φ)
            ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
          _ = 1 := by simp
      rw [hH_dim] at hrk
      omega
    have hdim_rad : 3 ≤ Module.finrank (ZMod 2) (T.radT u) := by
      calc 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := hdim_ker
        _ = Module.finrank (ZMod 2) ((LinearMap.ker φ).map H.subtype) :=
            (Submodule.finrank_map_subtype_eq H (LinearMap.ker φ)).symm
        _ ≤ Module.finrank (ZMod 2) (T.radT u) := Submodule.finrank_mono hker_le
    have hru := T.rankHalf_spec u
    omega
  -- Now prove T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + ℓ ≤ 5!
  rcases T.rankHalf_spec g with ⟨_, hg⟩
  rcases T.rankHalf_spec h with ⟨_, hh⟩
  rcases T.rankHalf_spec (g + h) with ⟨_, hk⟩
  have hS_le : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) ≤
      Module.finrank (ZMod 2) (T.radT (g + h)) :=
    Submodule.finrank_mono (T.radT_inter_le_add g h)
  have hSg : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) ≤
      Module.finrank (ZMod 2) (T.radT g) :=
    Submodule.finrank_mono inf_le_left
  have hSh : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) ≤
      Module.finrank (ZMod 2) (T.radT h) :=
    Submodule.finrank_mono inf_le_right
  -- Handle degenerate cases (g = 0, h = 0, g = h, or rankHalf = 0):
  by_cases hg0 : T.rankHalf g = 0
  · have hrad_g : T.radT g = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hg, hg0])
    have hrad_eq : T.radT (g + h) = T.radT h := by
      ext x; simp only [mem_radT_iff, T.add_1]
      have h0 : ∀ y, T.T g x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_g x) y
      simp [h0]
    rw [hrad_eq] at hk hS_le
    have hrhk : T.rankHalf (g + h) = T.rankHalf h := by linarith [hh, hk]
    calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
          Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5)))
        = 0 + T.rankHalf h + T.rankHalf h +
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) := by rw [hg0, hrhk]
      _ ≤ 2 * T.rankHalf h + Module.finrank (ZMod 2) (T.radT h) := by linarith [hSh]
      _ = 5 := hh
  · by_cases hh0 : T.rankHalf h = 0
    · have hrad_h : T.radT h = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hh, hh0])
      have hrad_eq : T.radT (g + h) = T.radT g := by
        ext x; simp only [mem_radT_iff, T.add_1]
        have h0 : ∀ y, T.T h x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_h x) y
        simp [h0]
      rw [hrad_eq] at hk hS_le
      have hrgk : T.rankHalf (g + h) = T.rankHalf g := by linarith [hg, hk]
      calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5)))
          = T.rankHalf g + 0 + T.rankHalf g +
              Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) := by rw [hh0, hrgk]
        _ ≤ 2 * T.rankHalf g + Module.finrank (ZMod 2) (T.radT g) := by linarith [hSg]
        _ = 5 := hg
    · by_cases hk0 : T.rankHalf (g + h) = 0
      · have hrad_k : T.radT (g + h) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by simp [ElemAb2]; linarith [hk, hk0])
        have hrad_eq : T.radT g = T.radT h := by
          ext x; simp only [mem_radT_iff]
          have h0 : ∀ y, T.T (g + h) x y = 0 := fun y => (Submodule.eq_top_iff'.mp hrad_k x) y
          simp only [T.add_1] at h0
          constructor <;> intro hx y <;> have hy := h0 y
          · rw [hx y, zero_add] at hy; exact hy
          · rw [hx y, add_zero] at hy; exact hy
        rw [hrad_eq] at hg
        have hrgh : T.rankHalf g = T.rankHalf h := by linarith [hg, hh]
        calc T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
              Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5)))
            = T.rankHalf h + T.rankHalf h + 0 +
                Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) := by rw [hrgh, hk0]
          _ ≤ 2 * T.rankHalf h + Module.finrank (ZMod 2) (T.radT h) := by linarith [hSh]
          _ = 5 := hh
      · have hg_ne0 : g ≠ 0 := fun h0 => hg0 (by rw [h0, T.rankHalf_zero])
        have hh_ne0 : h ≠ 0 := fun h0 => hh0 (by rw [h0, T.rankHalf_zero])
        have hk_ne0 : g + h ≠ 0 := fun h0 => hk0 (by rw [h0, T.rankHalf_zero])
        have hgh_ne : g ≠ h := fun h0 => hk_ne0 (by subst h0; exact elemAb2_add_self g)
        have hdg1 : 1 ≤ Module.finrank (ZMod 2) (T.radT g) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hg_ne0 (by simpa [hbot] using T.g_mem_radT g))
        have hdh1 : 1 ≤ Module.finrank (ZMod 2) (T.radT h) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hh_ne0 (by simpa [hbot] using T.g_mem_radT h))
        have hdk1 : 1 ≤ Module.finrank (ZMod 2) (T.radT (g + h)) :=
          Submodule.one_le_finrank_iff.mpr (fun hbot => hk_ne0 (by simpa [hbot] using T.g_mem_radT (g + h)))
        -- Since dot g + dot h + dot (g+h) = 0, at least one of g, h, g+h has dot = 0, so rankHalf ≤ 1!
        have hdot_sum : dot g + dot h + dot (g + h) = 0 := by
          rw [hdot_add]; exact CharTwo.add_self_eq_zero _
        have hone_le1 : T.rankHalf g ≤ 1 ∨ T.rankHalf h ≤ 1 ∨ T.rankHalf (g + h) ≤ 1 := by
          rcases zmod2_eq_zero_or_one (dot g) with hdg_dot | hdg_dot <;>
            rcases zmod2_eq_zero_or_one (dot h) with hdh_dot | hdh_dot
          · exact Or.inl (hr_le_one g hdg_dot)
          · exact Or.inl (hr_le_one g hdg_dot)
          · exact Or.inr (Or.inl (hr_le_one h hdh_dot))
          · right; right; exact hr_le_one (g + h) (by rw [hdot_add, hdg_dot, hdh_dot]; decide)
        -- Helper: if rankHalf u = 2, then radT u = span{u}, so u ∉ radT v for any v ≠ u, v ≠ 0 with T(v,u,.)=0?
        -- Actually: if rankHalf g = 2, then dim(radT g) = 1 and g ∈ radT g, so radT g = span{g};
        -- if S has dim ≥ 1, then g ∈ S ≤ radT h, so T(h,g,y)=0, so T(g,h,y)=0, so h ∈ radT g = span{g}, contradicting h ≠ 0, h ≠ g!
        have h_ell_zero_of_rg2 : T.rankHalf g = 2 →
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) = 0 := by
          intro hrg2
          have hdg_eq : Module.finrank (ZMod 2) (T.radT g) = 1 := by omega
          by_contra hnz
          have hpos : 1 ≤ Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) :=
            Nat.pos_of_ne_zero hnz
          have hS_eq : T.radT g ⊓ T.radT h = T.radT g :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
          have hg_in_h : g ∈ T.radT h := (hS_eq ▸ T.g_mem_radT g).2
          have hh_in_g : h ∈ T.radT g := fun y => by rw [T.skew_12]; exact hg_in_h y
          have hsp_g : Submodule.span (ZMod 2) {g} = T.radT g :=
            Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (T.g_mem_radT g)))
              (by rw [finrank_span_singleton hg_ne0, hdg_eq])
          have hh_span : h ∈ Submodule.span (ZMod 2) {g} := hsp_g.symm ▸ hh_in_g
          rcases Submodule.mem_span_singleton.mp hh_span with ⟨r, hr⟩
          rcases zmod2_eq_zero_or_one r with rfl | rfl
          · exact hh_ne0 (by simpa using hr.symm)
          · exact hgh_ne (by simpa using hr)
        have h_ell_zero_of_rh2 : T.rankHalf h = 2 →
            Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) = 0 := by
          intro hrh2
          have hdh_eq : Module.finrank (ZMod 2) (T.radT h) = 1 := by omega
          by_contra hnz
          have hpos : 1 ≤ Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) :=
            Nat.pos_of_ne_zero hnz
          have hS_eq : T.radT g ⊓ T.radT h = T.radT h :=
            Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
          have hh_in_g : h ∈ T.radT g := (hS_eq ▸ T.g_mem_radT h).1
          have hg_in_h : g ∈ T.radT h := fun y => by rw [T.skew_12]; exact hh_in_g y
          have hsp_h : Submodule.span (ZMod 2) {h} = T.radT h :=
            Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (T.g_mem_radT h)))
              (by rw [finrank_span_singleton hh_ne0, hdh_eq])
          have hg_span : g ∈ Submodule.span (ZMod 2) {h} := hsp_h.symm ▸ hg_in_h
          rcases Submodule.mem_span_singleton.mp hg_span with ⟨r, hr⟩
          rcases zmod2_eq_zero_or_one r with rfl | rfl
          · exact hg_ne0 (by simpa using hr.symm)
          · exact hgh_ne (by simpa using hr.symm)
        -- Now check if all three rankHalf ≤ 1:
        by_cases hrg2 : T.rankHalf g = 2
        · rw [h_ell_zero_of_rg2 hrg2]; omega
        · by_cases hrh2 : T.rankHalf h = 2
          · rw [h_ell_zero_of_rh2 hrh2]; omega
          · -- Now r_g ≤ 1 and r_h ≤ 1! If r_k = 2, can ℓ = 2? No, because 2*r_k + ℓ ≤ 5 => ℓ ≤ 1!
            have hrg1 : T.rankHalf g = 1 := by omega
            have hrh1 : T.rankHalf h = 1 := by omega
            by_cases hrk2 : T.rankHalf (g + h) = 2
            · omega
            · have hrk1 : T.rankHalf (g + h) = 1 := by omega
              by_cases hℓ3 : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) ≤ 2
              · omega
              · have hℓ_eq : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 5))) = 3 := by omega
                have hSg_eq : T.radT g ⊓ T.radT h = T.radT g :=
                  Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
                have hSh_eq : T.radT g ⊓ T.radT h = T.radT h :=
                  Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
                have hTeq := T.eq_of_radT_eq_codim_two g h (hSg_eq.symm.trans hSh_eq) hrg1 hrh1
                have hrad_k : T.radT (g + h) = ⊤ := by
                  rw [eq_top_iff]; intro x _ y; rw [T.add_1, hTeq x y, CharTwo.add_self_eq_zero]
                rw [hrad_k, finrank_top, show Module.finrank (ZMod 2) (ElemAb2 5) = 5 from by simp [ElemAb2]] at hk
                omega

end AltTrilinear

/-! ### Explicit `n = 6` Witnesses (`m = 2` and `m = 4`) -/

def n6Form (triples : List (Fin 6 × Fin 6 × Fin 6)) (a b d : ElemAb2 6) : ZMod 2 :=
  (triples.map fun t => a t.1 * b t.2.1 * d t.2.2).sum

lemma n6Form_cocycle (triples : List (Fin 6 × Fin 6 × Fin 6)) (a b d e : ElemAb2 6) :
    n6Form triples b d e + n6Form triples a (b + d) e + n6Form triples a b d =
      n6Form triples (a + b) d e + n6Form triples a b (d + e) := by
  unfold n6Form
  induction triples with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    linear_combination ih

def pm1 (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

lemma pm1_add (x y : ZMod 2) : pm1 (x + y) = pm1 x * pm1 y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [pm1] <;> norm_num

def n6Cocycle (triples : List (Fin 6 × Fin 6 × Fin 6)) : NormalizedCocycle3 6 where
  ω a b d := pm1 (n6Form triples a b d)
  unit_mod a b d := by simp only [pm1]; split_ifs <;> norm_num
  cocycle a b d e := by
    have h := n6Form_cocycle triples a b d e
    calc pm1 (n6Form triples b d e) * pm1 (n6Form triples a (b + d) e) * pm1 (n6Form triples a b d)
        = pm1 (n6Form triples b d e + n6Form triples a (b + d) e + n6Form triples a b d) := by
          rw [← pm1_add, ← pm1_add]
      _ = pm1 (n6Form triples (a + b) d e + n6Form triples a b (d + e)) := by rw [h]
      _ = pm1 (n6Form triples (a + b) d e) * pm1 (n6Form triples a b (d + e)) := pm1_add _ _
  norm_left b d := by
    have h : n6Form triples 0 b d = 0 := by
      unfold n6Form
      induction triples with
      | nil => rfl
      | cons t ts ih => simp [ih]
    simp [h, pm1]
  norm_mid a d := by
    have h : n6Form triples a 0 d = 0 := by
      unfold n6Form
      induction triples with
      | nil => rfl
      | cons t ts ih => simp [ih]
    simp [h, pm1]
  norm_right a b := by
    have h : n6Form triples a b 0 = 0 := by
      unfold n6Form
      induction triples with
      | nil => rfl
      | cons t ts ih => simp [ih]
    simp [h, pm1]

def n6BForm (triples : List (Fin 6 × Fin 6 × Fin 6)) (g x y : ElemAb2 6) : ZMod 2 :=
  n6Form triples g x y + n6Form triples x y g + n6Form triples x g y +
  n6Form triples g y x + n6Form triples y x g + n6Form triples y g x

lemma B_n6Cocycle_eq_one_iff (triples : List (Fin 6 × Fin 6 × Fin 6)) (g x y : ElemAb2 6) :
    B (n6Cocycle triples) g x y = 1 ↔ n6BForm triples g x y = 0 := by
  unfold B alpha n6Cocycle n6BForm
  dsimp only
  have hpm_inv : ∀ z : ZMod 2, (pm1 z)⁻¹ = pm1 z := fun z => by
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp [pm1]
  simp only [mul_inv, hpm_inv]
  have hprod : pm1 (n6Form triples g x y) * pm1 (n6Form triples x y g) * pm1 (n6Form triples x g y) *
      (pm1 (n6Form triples g y x) * pm1 (n6Form triples y x g) * pm1 (n6Form triples y g x)) =
      pm1 (n6Form triples g x y + n6Form triples x y g + n6Form triples x g y +
        n6Form triples g y x + n6Form triples y x g + n6Form triples y g x) := by
    simp only [← pm1_add, add_assoc]
  rw [hprod]
  rcases zmod2_eq_zero_or_one (n6Form triples g x y + n6Form triples x y g + n6Form triples x g y +
      n6Form triples g y x + n6Form triples y x g + n6Form triples y g x) with h0 | h1
  · rw [h0]; simp [pm1]
  · rw [h1]; simp [pm1]; norm_num

lemma n6Form_add_right (triples : List (Fin 6 × Fin 6 × Fin 6)) (a b d₁ d₂ : ElemAb2 6) :
    n6Form triples a b (d₁ + d₂) = n6Form triples a b d₁ + n6Form triples a b d₂ := by
  unfold n6Form
  induction triples with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply]; linear_combination ih

lemma n6Form_add_mid (triples : List (Fin 6 × Fin 6 × Fin 6)) (a b₁ b₂ d : ElemAb2 6) :
    n6Form triples a (b₁ + b₂) d = n6Form triples a b₁ d + n6Form triples a b₂ d := by
  unfold n6Form
  induction triples with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply]; linear_combination ih

lemma n6Form_add_left (triples : List (Fin 6 × Fin 6 × Fin 6)) (a₁ a₂ b d : ElemAb2 6) :
    n6Form triples (a₁ + a₂) b d = n6Form triples a₁ b d + n6Form triples a₂ b d := by
  unfold n6Form
  induction triples with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply]; linear_combination ih

lemma n6BForm_add_right (triples : List (Fin 6 × Fin 6 × Fin 6)) (g x y₁ y₂ : ElemAb2 6) :
    n6BForm triples g x (y₁ + y₂) = n6BForm triples g x y₁ + n6BForm triples g x y₂ := by
  unfold n6BForm
  rw [n6Form_add_right, n6Form_add_mid, n6Form_add_right, n6Form_add_mid, n6Form_add_left, n6Form_add_left]
  ring

lemma n6BForm_zero_right (triples : List (Fin 6 × Fin 6 × Fin 6)) (g x : ElemAb2 6) :
    n6BForm triples g x 0 = 0 := by
  have h := n6BForm_add_right triples g x 0 0
  rw [zero_add] at h
  have := congrArg (· + n6BForm triples g x 0) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm

lemma n6BForm_eq_zero_forall_iff_basis (triples : List (Fin 6 × Fin 6 × Fin 6)) (g z : ElemAb2 6) :
    (∀ y : ElemAb2 6, n6BForm triples g z y = 0) ↔
      ∀ i : Fin 6, n6BForm triples g z (Pi.single i 1) = 0 := by
  constructor
  · intro h i; exact h _
  · intro hb y
    have hy : y = ∑ i : Fin 6, y i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    have hsum : ∀ s : Finset (Fin 6),
        n6BForm triples g z (∑ i ∈ s, y i • Pi.single i (1 : ZMod 2)) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [n6BForm_zero_right]
      | @insert i s' hi ih =>
        rw [Finset.sum_insert hi, n6BForm_add_right, ih, add_zero]
        rcases zmod2_eq_zero_or_one (y i) with h0 | h1
        · rw [h0, zero_smul, n6BForm_zero_right]
        · rw [h1, one_smul]; exact hb i
    exact hsum Finset.univ

def n6_triples_m2 : List (Fin 6 × Fin 6 × Fin 6) := [(0, 2, 3), (0, 4, 5), (1, 2, 4)]
def n6_triples_m4 : List (Fin 6 × Fin 6 × Fin 6) := [(0, 2, 3), (0, 4, 5), (1, 2, 4), (1, 3, 5), (1, 4, 5)]

lemma rad_n6_m2_common :
    let c := n6Cocycle n6_triples_m2
    let g : ElemAb2 6 := Pi.single 0 1
    let h : ElemAb2 6 := Pi.single 1 1
    Fintype.card (rad c g) = 4 ∧
    Fintype.card (rad c h) = 16 ∧
    Fintype.card (rad c (g + h)) = 4 ∧
    Fintype.card (↥(rad c g ⊓ rad c h)) = 4 := by
  dsimp only
  have h1 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1) z (Pi.single i 1) = 0).card = 4 := by decide +kernel
  have h2 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 1 1) z (Pi.single i 1) = 0).card = 16 := by decide +kernel
  have h3 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1 + Pi.single 1 1) z (Pi.single i 1) = 0).card = 4 := by decide +kernel
  have h4 : (Finset.univ.filter fun z : ElemAb2 6 =>
      (∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1) z (Pi.single i 1) = 0) ∧
      (∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 1 1) z (Pi.single i 1) = 0)).card = 4 := by decide +kernel
  classical
  have heq1 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m2) (Pi.single 0 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq2 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m2) (Pi.single 1 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 1 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq3 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m2) (Pi.single 0 1 + Pi.single 1 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1 + Pi.single 1 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq4 : (Finset.univ.filter fun z : ElemAb2 6 =>
        z ∈ (rad (n6Cocycle n6_triples_m2) (Pi.single 0 1) ⊓
          rad (n6Cocycle n6_triples_m2) (Pi.single 1 1) : Submodule (ZMod 2) (ElemAb2 6))) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        (∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 0 1) z (Pi.single i 1) = 0) ∧
        (∀ i : Fin 6, n6BForm n6_triples_m2 (Pi.single 1 1) z (Pi.single i 1) = 0)) := by
    ext z; simp [Submodule.mem_inf, mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_subtype, heq1]; exact h1
  · rw [Fintype.card_subtype, heq2]; exact h2
  · rw [Fintype.card_subtype, heq3]; exact h3
  · rw [Fintype.card_subtype, heq4]; exact h4

lemma rad_n6_m4_common :
    let c := n6Cocycle n6_triples_m4
    let g : ElemAb2 6 := Pi.single 0 1
    let h : ElemAb2 6 := Pi.single 1 1
    Fintype.card (rad c g) = 4 ∧
    Fintype.card (rad c h) = 4 ∧
    Fintype.card (rad c (g + h)) = 4 ∧
    Fintype.card (↥(rad c g ⊓ rad c h)) = 4 := by
  dsimp only
  have h1 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1) z (Pi.single i 1) = 0).card = 4 := by decide +kernel
  have h2 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 1 1) z (Pi.single i 1) = 0).card = 4 := by decide +kernel
  have h3 : (Finset.univ.filter fun z : ElemAb2 6 =>
      ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1 + Pi.single 1 1) z (Pi.single i 1) = 0).card = 4 := by decide +kernel
  have h4 : (Finset.univ.filter fun z : ElemAb2 6 =>
      (∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1) z (Pi.single i 1) = 0) ∧
      (∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 1 1) z (Pi.single i 1) = 0)).card = 4 := by decide +kernel
  classical
  have heq1 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m4) (Pi.single 0 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq2 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m4) (Pi.single 1 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 1 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq3 : (Finset.univ.filter fun z : ElemAb2 6 => z ∈ rad (n6Cocycle n6_triples_m4) (Pi.single 0 1 + Pi.single 1 1)) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        ∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1 + Pi.single 1 1) z (Pi.single i 1) = 0) := by
    ext z; simp [mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  have heq4 : (Finset.univ.filter fun z : ElemAb2 6 =>
        z ∈ (rad (n6Cocycle n6_triples_m4) (Pi.single 0 1) ⊓
          rad (n6Cocycle n6_triples_m4) (Pi.single 1 1) : Submodule (ZMod 2) (ElemAb2 6))) =
      (Finset.univ.filter fun z : ElemAb2 6 =>
        (∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 0 1) z (Pi.single i 1) = 0) ∧
        (∀ i : Fin 6, n6BForm n6_triples_m4 (Pi.single 1 1) z (Pi.single i 1) = 0)) := by
    ext z; simp [Submodule.mem_inf, mem_rad_iff, B_n6Cocycle_eq_one_iff, n6BForm_eq_zero_forall_iff_basis]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_subtype, heq1]; exact h1
  · rw [Fintype.card_subtype, heq2]; exact h2
  · rw [Fintype.card_subtype, heq3]; exact h3
  · rw [Fintype.card_subtype, heq4]; exact h4

/-- **Sharp `n = 6` `M_2(ℂ)` Witness:** At `n = 6` with `T_2`, `r_g = 2, r_h = 1, r_{g+h} = 2`,
    `ℓ = 2`, `m = 2^(2+1+2+2-6) = 2`, `L = 1`, and `dim End(a ⊗ b) = 4` (`M_2(ℂ)`). -/
theorem n6_witness_m2_end_dim
    {ιa ιb : Type}
    [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    (a : ProjRep (n6Cocycle n6_triples_m2) (Pi.single 0 1) ιa)
    (b : ProjRep (n6Cocycle n6_triples_m2) (Pi.single 1 1) ιb)
    (ha : IsIrreducible (n6Cocycle n6_triples_m2) a)
    (hb : IsIrreducible (n6Cocycle n6_triples_m2) b) :
    Fintype.card ιa = 4 ∧ Fintype.card ιb = 2 ∧
    Module.finrank ℂ (EndSpace (n6Cocycle n6_triples_m2) (tensorRep (n6Cocycle n6_triples_m2) a b)) = 4 := by
  have hcards := rad_n6_m2_common
  have hra := irred_card_sq_mul_rad (n6Cocycle n6_triples_m2) a ha
  have hrb := irred_card_sq_mul_rad (n6Cocycle n6_triples_m2) b hb
  rw [hcards.1] at hra
  rw [hcards.2.1] at hrb
  have hca : Fintype.card ιa = 2 ^ 2 := by nlinarith
  have hcb : Fintype.card ιb = 2 ^ 1 := by nlinarith
  have hrk : (2 ^ 2) ^ 2 * Fintype.card (rad (n6Cocycle n6_triples_m2) (Pi.single 0 1 + Pi.single 1 1)) = 2 ^ 6 := by
    rw [hcards.2.2.1]; norm_num
  have hres := mixed_flux_end_dim_and_summands (n6Cocycle n6_triples_m2) a b ha hb 2 1 2 hca hcb hrk
  have hℓ : Module.finrank (ZMod 2) ((rad (n6Cocycle n6_triples_m2) (Pi.single 0 1) ⊓
      rad (n6Cocycle n6_triples_m2) (Pi.single 1 1) : Submodule (ZMod 2) (ElemAb2 6))) = 2 := by
    have hc4 := hcards.2.2.2
    rw [card_submodule_zmod2] at hc4
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hc4)
  refine ⟨by simpa using hca, by simpa using hcb, ?_⟩
  rw [hres.2.2.1, hℓ]
  norm_num

/-- **Sharp `n = 6` `M_4(ℂ)` Witness:** At `n = 6` with `T_4`, `r_g = r_h = r_{g+h} = 2`,
    `ℓ = 2`, `m = 2^(2+2+2+2-6) = 4`, `L = 1`, and `dim End(a ⊗ b) = 16` (`M_4(ℂ)`). -/
theorem n6_witness_m4_end_dim
    {ιa ιb : Type}
    [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    (a : ProjRep (n6Cocycle n6_triples_m4) (Pi.single 0 1) ιa)
    (b : ProjRep (n6Cocycle n6_triples_m4) (Pi.single 1 1) ιb)
    (ha : IsIrreducible (n6Cocycle n6_triples_m4) a)
    (hb : IsIrreducible (n6Cocycle n6_triples_m4) b) :
    Fintype.card ιa = 4 ∧ Fintype.card ιb = 4 ∧
    Module.finrank ℂ (EndSpace (n6Cocycle n6_triples_m4) (tensorRep (n6Cocycle n6_triples_m4) a b)) = 16 := by
  have hcards := rad_n6_m4_common
  have hra := irred_card_sq_mul_rad (n6Cocycle n6_triples_m4) a ha
  have hrb := irred_card_sq_mul_rad (n6Cocycle n6_triples_m4) b hb
  rw [hcards.1] at hra
  rw [hcards.2.1] at hrb
  have hca : Fintype.card ιa = 2 ^ 2 := by nlinarith
  have hcb : Fintype.card ιb = 2 ^ 2 := by nlinarith
  have hrk : (2 ^ 2) ^ 2 * Fintype.card (rad (n6Cocycle n6_triples_m4) (Pi.single 0 1 + Pi.single 1 1)) = 2 ^ 6 := by
    rw [hcards.2.2.1]; norm_num
  have hres := mixed_flux_end_dim_and_summands (n6Cocycle n6_triples_m4) a b ha hb 2 2 2 hca hcb hrk
  have hℓ : Module.finrank (ZMod 2) ((rad (n6Cocycle n6_triples_m4) (Pi.single 0 1) ⊓
      rad (n6Cocycle n6_triples_m4) (Pi.single 1 1) : Submodule (ZMod 2) (ElemAb2 6))) = 2 := by
    have hc4 := hcards.2.2.2
    rw [card_submodule_zmod2] at hc4
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hc4)
  refine ⟨by simpa using hca, by simpa using hcb, ?_⟩
  rw [hres.2.2.1, hℓ]
  norm_num

/-! ### Conditional 15-Operation Stability Bound
Explicit operation count for the routed elementary protocol:
3 shared vacuum pairs + 4 same-flux shared crossings + 2 local vacuum pairs +
1 Alice fusion + 4 Bob fusions + 0–1 Alice routing crossing = 14–15 elementary operations.
Conditional on per-operation error `ε`, advantage `> 8 / 9` holds whenever `ε < 1 / 135`. -/
theorem conditional_stability_fifteen_primitives (ε : ℝ) (hε : 0 ≤ ε) (hlt : ε < 1 / 135) :
    (8 / 9 : ℝ) < 1 - 15 * ε := by
  linarith

end SharpThreshold

end

end ObeliskV6.Analysis.Games.MixedFluxMultiplicity

