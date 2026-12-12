import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Polynomial.Basic
import ObeliskV6.Forms.QubitPortBound

/-!
# Analysis — `n` pairwise anticommuting involutions need dimension divisible by `2^⌊n/2⌋`

Mathlib. Continues `Forms.QubitPortBound` (four ports on one qubit cannot all be nearly
orthogonal), whose next item is the exact divisibility `2^{⌊n/2⌋} ∣ d` for `n` pairwise
anticommuting involutions on a space of dimension `d`.

* `dvd_finrank`: over an algebraically closed field with `2 ≠ 0`, if `A₀, …, A_{n−1}` are
  pairwise anticommuting involutions of a finite-dimensional space `V`, then
  `2^{⌊n/2⌋} ∣ dim V`.
* `dvd_matrix_rat`: the same for rational `d × d` matrices: `2^{⌊n/2⌋} ∣ d`.

The proof halves the dimension two involutions at a time. `A₀` splits `V` into its `±1`
eigenspaces (`2 ≠ 0`), and `A₁` exchanges them, so each has dimension `d/2` (`halve`). On the
`+1` eigenspace the operators `C_k = i A₀ A₁ A_k` (`k ≥ 2`, `i² = −1`) are again pairwise
anticommuting involutions (`step_rel`), `n − 2` of them.
-/

set_option linter.unusedSimpArgs false

namespace ObeliskV6.Analysis.Substrate.CliffordDivisibility

open Module

/-! ## Ring identities -/

section RingIds

variable {R : Type*} [Ring R]

theorem sw {x y : R} (h : x * y = -(y * x)) (t : R) : x * (y * t) = -(y * (x * t)) := by
  rw [← mul_assoc, h, neg_mul, mul_assoc]

theorem sq1 {x : R} (h : x * x = 1) (t : R) : x * (x * t) = t := by
  rw [← mul_assoc, h, one_mul]

theorem id_comm {a b x : R} (ha : a * a = 1) (hba : b * a = -(a * b)) (hxa : x * a = -(a * x)) :
    (a * b * x) * a = a * (a * b * x) := by
  simp only [mul_assoc, sw hxa, sw hba, sq1 ha, mul_neg, neg_neg, hxa, hba]

theorem id_sq {a b x : R} (ha : a * a = 1) (hb : b * b = 1) (hx : x * x = 1)
    (hba : b * a = -(a * b)) (hxa : x * a = -(a * x)) (hxb : x * b = -(b * x)) :
    (a * b * x) * (a * b * x) = -1 := by
  simp only [mul_assoc, sw hxa, sw hba, sw hxb, sq1 ha, sq1 hb, mul_neg, neg_neg, hx, hxa, hxb,
    hba, ha, hb, mul_one, neg_mul]

theorem id_anti {a b x y : R} (ha : a * a = 1) (hb : b * b = 1)
    (hba : b * a = -(a * b)) (hxa : x * a = -(a * x)) (hya : y * a = -(a * y))
    (hxb : x * b = -(b * x)) (hyb : y * b = -(b * y)) (hyx : y * x = -(x * y)) :
    (a * b * x) * (a * b * y) = -((a * b * y) * (a * b * x)) := by
  simp only [mul_assoc, sw hxa, sw hba, sw hxb, sw hya, sw hyb, sw hyx, sq1 ha, sq1 hb,
    mul_neg, neg_neg, hya, hyb, hyx, hxa, hxb, hba, ha, hb, mul_one, neg_mul]

end RingIds

/-! ## Halving -/

variable {K : Type*} [Field K]

/-- The `+1` eigenspace of `A`. -/
def plus {V : Type*} [AddCommGroup V] [Module K V] (A : End K V) : Submodule K V :=
  LinearMap.ker (A - 1)

/-- The `−1` eigenspace of `A`. -/
def minus {V : Type*} [AddCommGroup V] [Module K V] (A : End K V) : Submodule K V :=
  LinearMap.ker (A + 1)

theorem mem_plus {V : Type*} [AddCommGroup V] [Module K V] (A : End K V) (v : V) :
    v ∈ plus A ↔ A v = v := by
  simp [plus, sub_eq_zero]

theorem mem_minus {V : Type*} [AddCommGroup V] [Module K V] (A : End K V) (v : V) :
    v ∈ minus A ↔ A v = -v := by
  simp [minus, add_eq_zero_iff_eq_neg]

/-- **Halving**: an involution `A` and an involution `B` anticommuting with it split `V` into
two eigenspaces of equal dimension. -/
theorem halve (h2 : (2 : K) ≠ 0) {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : End K V) (hA : A * A = 1) (hB : B * B = 1)
    (hAB : A * B = -(B * A)) : finrank K V = 2 * finrank K (plus A) := by
  have hA' : ∀ v, A (A v) = v := fun v => by
    have := congrArg (fun f => f v) hA; simpa using this
  have hB' : ∀ v, B (B v) = v := fun v => by
    have := congrArg (fun f => f v) hB; simpa using this
  have hAB' : ∀ v, A (B v) = -(B (A v)) := fun v => by
    have := congrArg (fun f => f v) hAB; simpa using this
  -- sup and inf
  have hsup : plus A ⊔ minus A = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have e : v = (2 : K)⁻¹ • (v + A v) + (2 : K)⁻¹ • (v - A v) := by
      rw [← smul_add]; rw [show v + A v + (v - A v) = (2 : K) • v by
        rw [two_smul]; abel]
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [e]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_plus]; simp [map_smul, hA']; rw [add_comm]
    · rw [mem_minus]; simp only [map_smul, map_add, map_sub, hA']; rw [← smul_neg, neg_sub]
  have hinf : plus A ⊓ minus A = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_plus, mem_minus] at hv
    have : (2 : K) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← hv.1]; rw [hv.2]; abel
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp this).resolve_left h2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (plus A) (minus A)
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at hsum
  -- `B` exchanges the two eigenspaces injectively
  have hBinj : Function.Injective B := fun u w h => by
    have := congrArg B h; rwa [hB', hB'] at this
  have m1 : (plus A).map B ≤ minus A := by
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_plus] at hv
    rw [mem_minus, hAB', hv]
  have m2 : (minus A).map B ≤ plus A := by
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_minus] at hv
    rw [mem_plus, hAB', hv, map_neg, neg_neg]
  have e1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hBinj (plus A))
  have e2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hBinj (minus A))
  have l1 := Submodule.finrank_mono m1
  have l2 := Submodule.finrank_mono m2
  omega

/-! ## The induction -/

/-- **`2^m` divides the dimension** for `2m` pairwise anticommuting involutions. -/
theorem dvd_even [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A : Fin (2 * m) → End K V), (∀ i, A i * A i = 1) →
      (∀ i j, i ≠ j → A i * A j = -(A j * A i)) → 2 ^ m ∣ finrank K V := by
  intro m
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro V _ _ _ A hsq hanti
    have i01 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨1, by omega⟩ := by simp
    set a := A ⟨0, by omega⟩
    set b := A ⟨1, by omega⟩
    have hd := halve h2 a b (hsq _) (hsq _) (hanti _ _ i01)
    obtain ⟨c, hc⟩ := IsAlgClosed.isSquare (-1 : K)
    -- the remaining operators, shifted by two
    let x : Fin (2 * m) → End K V := fun k => A ⟨k.val + 2, by omega⟩
    have rel : ∀ k, x k * a = -(a * x k) ∧ x k * b = -(b * x k) := by
      intro k
      refine ⟨hanti _ _ ?_, hanti _ _ ?_⟩ <;> intro h <;> simp only [Fin.mk.injEq] at h <;> omega
    have hba : b * a = -(a * b) := hanti _ _ (Ne.symm i01)
    have hxx : ∀ k l, k ≠ l → x l * x k = -(x k * x l) := by
      intro k l hkl
      exact hanti _ _ (by simp [Fin.ext_iff]; omega)
    let C : Fin (2 * m) → End K V := fun k => c • (a * b * x k)
    have Ccomm : ∀ k, C k * a = a * C k := by
      intro k
      simp only [C, smul_mul_assoc, mul_smul_comm]
      rw [id_comm (hsq _) hba (rel k).1]
    have Csq : ∀ k, C k * C k = 1 := by
      intro k
      simp only [C, smul_mul_smul_comm]
      rw [id_sq (hsq _) (hsq _) (hsq _) hba (rel k).1 (rel k).2, ← hc]
      simp
    have Canti : ∀ k l, k ≠ l → C k * C l = -(C l * C k) := by
      intro k l hkl
      simp only [C, smul_mul_smul_comm]
      rw [id_anti (hsq _) (hsq _) hba (rel k).1 (rel l).1 (rel k).2 (rel l).2 (hxx k l hkl),
        smul_neg]
    have keep : ∀ k, ∀ v ∈ plus a, C k v ∈ plus a := by
      intro k v hv
      rw [mem_plus] at hv ⊢
      have := congrArg (fun f => f v) (Ccomm k)
      simp only [mul_apply_eq_comp] at this
      rw [← this, hv]
    let Cr : Fin (2 * m) → End K (plus a) := fun k => (C k).restrict (keep k)
    have Crsq : ∀ k, Cr k * Cr k = 1 := by
      intro k; ext v
      simp only [Cr, mul_apply_eq_comp, LinearMap.restrict_apply, one_apply_eq_self]
      have := congrArg (fun f => f (v : V)) (Csq k)
      simpa using this
    have Cranti : ∀ k l, k ≠ l → Cr k * Cr l = -(Cr l * Cr k) := by
      intro k l hkl; ext v
      simp only [Cr, mul_apply_eq_comp, LinearMap.restrict_apply, LinearMap.neg_apply,
        Submodule.coe_neg]
      have := congrArg (fun f => f (v : V)) (Canti k l hkl)
      simpa using this
    have := ih (plus a) Cr Crsq Cranti
    rw [hd, pow_succ, mul_comm (2 ^ m) 2]
    exact Nat.mul_dvd_mul_left 2 this

/-- **`2^{⌊n/2⌋}` divides the dimension** for `n` pairwise anticommuting involutions. -/
theorem dvd_finrank [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (n : ℕ) {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : Fin n → End K V) (hsq : ∀ i, A i * A i = 1)
    (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) : 2 ^ (n / 2) ∣ finrank K V := by
  have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  refine dvd_even h2 (n / 2) V (fun k => A (Fin.castLE hle k)) (fun k => hsq _) ?_
  intro i j hij
  exact hanti _ _ (fun h => hij (Fin.castLE_injective hle h))

/-- **The same for rational matrices**: `n` pairwise anticommuting involutive `d × d` rational
matrices force `2^{⌊n/2⌋} ∣ d`. -/
theorem dvd_matrix_rat (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℚ)
    (hsq : ∀ i, A i * A i = 1) (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    2 ^ (n / 2) ∣ d := by
  let f : Matrix (Fin d) (Fin d) ℚ →+* End ℂ (Fin d → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)).toRingEquiv.toRingHom.comp
      (algebraMap ℚ ℂ).mapMatrix
  have h := dvd_finrank (K := ℂ) two_ne_zero n (fun i => f (A i))
    (fun i => by rw [← map_mul, hsq, map_one])
    (fun i j hij => by rw [← map_mul, hanti i j hij, map_neg, map_mul])
  simpa using h

end ObeliskV6.Analysis.Substrate.CliffordDivisibility
