import Mathlib

/-!
# The area law for every number of cells

Mathlib (finite-dimensional linear algebra over `ℤ/2`). The words on `n` cells up to sign are
`V = (ℤ/2 × ℤ/2)ⁿ` (`(aᵢ, bᵢ)` the powers of `X` and `Z` on cell `i`), with the symplectic form
`ω(v, w) = Σᵢ (aᵢ b'ᵢ + bᵢ a'ᵢ)` of `Bridges.ManyCells` (`symp`). A Lagrangian subgroup is an
isotropic subspace `L` of dimension `n`. For a cut of the cells into `A` and its complement `B`,
`L_A = L ∩ U_A` is the words of `L` supported on `A`.

Proved:
* `area_law`: **`|A| − dim L_A = |B| − dim L_B`** for every Lagrangian `L` and every cut. Hence
  `area_law_half`: `2(|A| − dim L_A) = dim L − dim L_A − dim L_B`: the number `|A| − dim L_A` is half
  the number of independent words of `L` that are supported on neither side, i.e. that cross the cut.
  It is the entropy, in bits (one bit is `log 2` nats), of either side of the joint fixed direction of `L`: the reduced state
  on `A` is the projector onto the joint fixed space of `L_A`, normalised, a flat law on
  `2^{|A| − dim L_A}` directions (checked exactly in `Bridges.Information.AreaLaw` at two cells and in
  `engine/information/check.py` at three cells, every Lagrangian and every cut; that step is the
  standard reduction of a stabiliser state, not formalised here). So the area law holds on every
  number of cells, with the symmetric form `S_A = S_B`.

The proof: `U_B^⊥ = U_A`, `L^⊥ = L` (isotropic of half dimension, `ω` nondegenerate), so
`(L + U_B)^⊥ = L ∩ U_A = L_A`, and counting dimensions,
`dim L_A = 2n − (n + 2|B| − dim L_B)`.
-/

namespace ObeliskV6.Analysis.Information.AreaLawN

open Module LinearMap LinearMap.BilinForm

variable (n : ℕ)

/-- The words on `n` cells, up to sign. -/
abbrev V := Fin n → ZMod 2 × ZMod 2

/-- The symplectic form `ω(v, w) = Σᵢ (aᵢ b'ᵢ + bᵢ a'ᵢ)`. -/
def omega : LinearMap.BilinForm (ZMod 2) (V n) :=
  LinearMap.mk₂ (ZMod 2) (fun v w => ∑ i, ((v i).1 * (w i).2 + (v i).2 * (w i).1))
    (fun v v' w => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v w => by simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
                      Finset.mul_sum]
                     exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v w w' => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v w => by simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
                      Finset.mul_sum]
                     exact Finset.sum_congr rfl fun i _ => by ring)

theorem omega_apply (v w : V n) :
    omega n v w = ∑ i, ((v i).1 * (w i).2 + (v i).2 * (w i).1) := rfl

theorem omega_single_fst (v : V n) (i : Fin n) : omega n v (Pi.single i (1, 0)) = (v i).2 := by
  rw [omega_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem omega_single_snd (v : V n) (i : Fin n) : omega n v (Pi.single i (0, 1)) = (v i).1 := by
  rw [omega_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem omega_sepLeft (v : V n) (hv : ∀ w, omega n v w = 0) : v = 0 := by
  funext i
  have h1 := hv (Pi.single i (1, 0))
  have h2 := hv (Pi.single i (0, 1))
  rw [omega_single_fst] at h1
  rw [omega_single_snd] at h2
  exact Prod.ext h2 h1

theorem omega_refl : (omega n).IsRefl := by
  intro v w h
  rw [omega_apply] at h ⊢
  rw [← h]; exact Finset.sum_congr rfl fun i _ => by ring

theorem omega_nondegenerate : (omega n).Nondegenerate :=
  ⟨fun v hv => omega_sepLeft n v hv,
    fun w hw => omega_sepLeft n w (fun v => omega_refl n _ _ (hw v))⟩

/-- Words supported on the cells of `S`. -/
def U (S : Finset (Fin n)) : Submodule (ZMod 2) (V n) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c v hv i hi => by simp [hv i hi]

/-- The restriction to the cells outside `S`. -/
def restrictOut (S : Finset (Fin n)) : V n →ₗ[ZMod 2] ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → ZMod 2 × ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) Subtype.val

theorem U_eq_ker (S : Finset (Fin n)) : U n S = LinearMap.ker (restrictOut n S) := by
  ext v
  simp only [U, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    LinearMap.mem_ker, restrictOut]
  constructor
  · intro h; funext ⟨i, hi⟩
    simp only [LinearMap.funLeft_apply, Pi.zero_apply]
    exact h i (by simpa using hi)
  · intro h i hi
    have := congrFun h ⟨i, by simpa using hi⟩
    simpa using this

theorem finrank_V : finrank (ZMod 2) (V n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Module.finrank_self]; ring

theorem finrank_U (S : Finset (Fin n)) : finrank (ZMod 2) (U n S) = 2 * S.card := by
  have hsurj : Function.Surjective (restrictOut n S) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have hrk := LinearMap.finrank_range_add_finrank_ker (restrictOut n S)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← U_eq_ker] at hrk
  have hout : finrank (ZMod 2) ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → ZMod 2 × ZMod 2) =
      2 * (Sᶜ).card := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Module.finrank_self]; ring
  rw [hout, finrank_V] at hrk
  have hc : (Sᶜ).card + S.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_univ S; simp at this; omega
  omega

/-- `U_{Sᶜ}^⊥ = U_S`. -/
theorem orth_U (S : Finset (Fin n)) : (omega n).orthogonal (U n Sᶜ) = U n S := by
  ext v
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h i hi
    have h1 := h (Pi.single i (1, 0)) (fun j hj => by
      by_cases e : j = i
      · subst e; simp at hj; exact absurd hj hi
      · simp [Pi.single_apply, e])
    have h2 := h (Pi.single i (0, 1)) (fun j hj => by
      by_cases e : j = i
      · subst e; simp at hj; exact absurd hj hi
      · simp [Pi.single_apply, e])
    have h1' : omega n v (Pi.single i (1, 0)) = 0 := omega_refl n _ _ h1
    have h2' : omega n v (Pi.single i (0, 1)) = 0 := omega_refl n _ _ h2
    rw [omega_single_fst] at h1'
    rw [omega_single_snd] at h2'
    exact Prod.ext h2' h1'
  · intro hv w hw
    show omega n w v = 0
    rw [omega_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · have : w i = 0 := hw i (by simpa using hi)
      simp [this]
    · have : v i = 0 := hv i hi
      simp [this]

variable {n}

/-- An isotropic subspace of half dimension is its own orthogonal. -/
theorem lagrangian_orth {L : Submodule (ZMod 2) (V n)} (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : finrank (ZMod 2) L = n) : (omega n).orthogonal L = L := by
  have hle : L ≤ (omega n).orthogonal L := fun w hw v hv => hiso v hv w hw
  have hfin : finrank (ZMod 2) ((omega n).orthogonal L) = n := by
    rw [finrank_orthogonal (omega_nondegenerate n), finrank_V, hdim]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hfin])).symm

theorem orth_sup (P Q : Submodule (ZMod 2) (V n)) :
    (omega n).orthogonal (P ⊔ Q) = (omega n).orthogonal P ⊓ (omega n).orthogonal Q := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy), fun y hy => h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    show omega n (a + b) x = 0
    rw [map_add, LinearMap.add_apply]
    rw [show omega n a x = 0 from h1 a ha, show omega n b x = 0 from h2 b hb, add_zero]

/-- **The area law:** `|A| − dim L_A = |B| − dim L_B`. -/
theorem area_law {L : Submodule (ZMod 2) (V n)} (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : finrank (ZMod 2) L = n) (A : Finset (Fin n)) :
    (A.card : ℤ) - finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n)) =
      ((Aᶜ).card : ℤ) - finrank (ZMod 2) (L ⊓ U n Aᶜ : Submodule (ZMod 2) (V n)) := by
  -- `(L + U_{Aᶜ})^⊥ = L ∩ U_A`
  have horth : (omega n).orthogonal (L ⊔ U n Aᶜ) = L ⊓ U n A := by
    rw [orth_sup, lagrangian_orth hiso hdim, orth_U]
  have h1 := finrank_orthogonal (omega_nondegenerate n) (L ⊔ U n Aᶜ)
  rw [horth, finrank_V] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq L (U n Aᶜ)
  rw [hdim, finrank_U] at h2
  have hle : finrank (ZMod 2) (L ⊔ U n Aᶜ : Submodule (ZMod 2) (V n)) ≤ 2 * n := by
    rw [← finrank_V n]; exact Submodule.finrank_le _
  have hc : (Aᶜ).card + A.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_univ A; simp at this; omega
  omega

/-- `2(|A| − dim L_A) = dim L − dim L_A − dim L_B`: half the crossing words. -/
theorem area_law_half {L : Submodule (ZMod 2) (V n)} (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : finrank (ZMod 2) L = n) (A : Finset (Fin n)) :
    2 * ((A.card : ℤ) - finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n))) =
      (finrank (ZMod 2) L : ℤ) - finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n)) -
        finrank (ZMod 2) (L ⊓ U n Aᶜ : Submodule (ZMod 2) (V n)) := by
  have h := area_law hiso hdim A
  have hc : (Aᶜ).card + A.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_univ A; simp at this; omega
  rw [hdim]
  omega

end ObeliskV6.Analysis.Information.AreaLawN
