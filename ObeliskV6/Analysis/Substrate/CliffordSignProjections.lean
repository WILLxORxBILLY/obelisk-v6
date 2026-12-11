import ObeliskV6.Analysis.Substrate.CliffordCarrierPositive
import ObeliskV6.Analysis.Substrate.CliffordSignLaw

/-!
# Doubled Clifford sign projections

JOIN. The same anticommutation sign occurs twice, so the doubled operators
are commuting Hermitian involutions. Their joint sign projectors are an
explicit recursive product. The file proves orthogonality, positivity,
resolution of identity, and both Walsh identities for the joint spectrum.

The actual probability law of every positive trace-one doubled matrix is
constructed, with all ordered word moments and the exact inverse transform.
No Choi or tensor-category axiom is added. This is a finite matrix theorem,
not a claim that a local predictive quotient is a physical channel.

Compiled in Lean 4.36.0.
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One signed spectral factor. The Boolean true denotes the negative sign. -/
def factor (K : Mat ι) (b : Bool) : Mat ι :=
  (1 / 2 : ℝ) • (1 + sign b • K)

theorem factor_sum (K : Mat ι) : factor K false + factor K true = 1 := by
  simp only [factor, sign_false, sign_true, one_smul, neg_one_smul]
  module

theorem factor_diff (K : Mat ι) : factor K false - factor K true = K := by
  simp only [factor, sign_false, sign_true, one_smul, neg_one_smul]
  module

theorem factor_comm (A K : Mat ι) (h : A*K = K*A) (b : Bool) :
    A * factor K b = factor K b * A := by
  simp only [factor, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  rw [h]

theorem factor_hermitian (K : Mat ι) (h : Kᴴ = K) (b : Bool) :
    (factor K b)ᴴ = factor K b := by
  cases b <;> simp [factor, sign, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,h]

theorem factor_mul (K : Mat ι) (h : K*K = 1) (b c : Bool) :
    factor K b * factor K c = if b = c then factor K b else 0 := by
  cases b <;> cases c <;>
    simp only [factor, sign_false, sign_true, one_smul, neg_one_smul, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, smul_mul_smul_comm, add_mul, mul_add,
      mul_neg, neg_mul, neg_mul_neg, one_mul, mul_one, h] <;> module

/-- Ordered product over selected indices, with no Hermitian phase.
Doubled products are Hermitian because their factors commute. -/
def word : {d : Nat} → (Fin d → Mat ι) → Mask d → Mat ι
  | 0, _, _ => 1
  | d + 1, K, a =>
    (if a 0 then K 0 else 1) * word (Fin.tail K) (Fin.tail a)

/-- Recursive product of the commuting signed factors. -/
def joint : {d : Nat} → (Fin d → Mat ι) → Mask d → Mat ι
  | 0, _, _ => 1
  | d + 1, K, s => factor (K 0) (s 0) * joint (Fin.tail K) (Fin.tail s)

theorem joint_cons {d : Nat} (K : Fin (d+1) → Mat ι) (b : Bool) (s : Mask d) :
    joint K (Fin.cons b s) = factor (K 0) b * joint (Fin.tail K) s := by
  simp [joint]

@[simp] theorem word_zero {d : Nat} (K : Fin d → Mat ι) :
    word K (zeroMask d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : Fin.tail (zeroMask (d+1)) = zeroMask d := rfl
    simp [word,zeroMask,h,ih]

theorem word_single {d : Nat} (K : Fin d → Mat ι) (i : Fin d) :
    word K (singletonMask i) = K i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have h : Fin.tail (singletonMask (0 : Fin (d+1))) = zeroMask d := by
        funext j
        simp [Fin.tail,singletonMask,zeroMask]
      simp [word,h]
    | succ j =>
      have h : Fin.tail (singletonMask j.succ) = singletonMask j := by
        funext k
        simp [Fin.tail,singletonMask]
      simp [word, h, singletonMask, ih, Fin.tail, (Fin.succ_ne_zero j).symm]

theorem commute_joint {d : Nat} (K : Fin d → Mat ι) (s : Mask d) (A : Mat ι)
    (h : ∀ i, A*K i = K i*A) : A*joint K s = joint K s*A := by
  induction d with
  | zero => simp [joint]
  | succ d ih =>
    have ht := ih (Fin.tail K) (Fin.tail s) (fun i => h i.succ)
    simp only [joint]
    rw [← mul_assoc, factor_comm A (K 0) (h 0), mul_assoc, ht, ← mul_assoc]

theorem head_factor_comm_tail {d : Nat} (K : Fin (d+1) → Mat ι)
    (hc : ∀ i j, K i*K j = K j*K i) (b : Bool) (s : Mask d) :
    factor (K 0) b * joint (Fin.tail K) s =
      joint (Fin.tail K) s * factor (K 0) b := by
  apply commute_joint
  intro i
  exact (factor_comm (K i.succ) (K 0) (hc i.succ 0) b).symm

theorem joint_hermitian {d : Nat} (K : Fin d → Mat ι) (s : Mask d)
    (hc : ∀ i j, K i*K j = K j*K i) (hh : ∀ i, (K i)ᴴ = K i) :
    (joint K s)ᴴ = joint K s := by
  induction d with
  | zero => simp [joint]
  | succ d ih =>
    simp only [joint, Matrix.conjTranspose_mul,
      factor_hermitian (K 0) (hh 0)]
    rw [ih (Fin.tail K) (Fin.tail s) (fun i j => hc i.succ j.succ)
      (fun i => hh i.succ)]
    exact (head_factor_comm_tail K hc (s 0) (Fin.tail s)).symm

theorem mask_eq_of_head_tail {d : Nat} (s t : Mask (d+1))
    (h : s 0 = t 0) (ht : Fin.tail s = Fin.tail t) : s = t := by
  rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t, h, ht]

/-- Orthogonal joint spectral projections, including idempotence. -/
theorem joint_mul {d : Nat} (K : Fin d → Mat ι) (s t : Mask d)
    (hc : ∀ i j, K i*K j = K j*K i) (hsq : ∀ i, K i*K i = 1) :
    joint K s * joint K t = if s = t then joint K s else 0 := by
  classical
  induction d with
  | zero =>
    have h : s = t := by funext i; exact Fin.elim0 i
    simp [joint,h]
  | succ d ih =>
    have hcomm := head_factor_comm_tail K hc (t 0) (Fin.tail s)
    have hprod : joint K s * joint K t =
        (factor (K 0) (s 0) * factor (K 0) (t 0)) *
          (joint (Fin.tail K) (Fin.tail s) * joint (Fin.tail K) (Fin.tail t)) := by
      simp only [joint]
      calc
        _ = factor (K 0) (s 0) *
            (joint (Fin.tail K) (Fin.tail s) * factor (K 0) (t 0)) *
              joint (Fin.tail K) (Fin.tail t) := by noncomm_ring
        _ = _ := by rw [← hcomm]; noncomm_ring
    rw [hprod, factor_mul (K 0) (hsq 0),
      ih (Fin.tail K) (Fin.tail s) (Fin.tail t)
        (fun i j => hc i.succ j.succ) (fun i => hsq i.succ)]
    by_cases h : s = t
    · subst t
      simp [joint]
    · by_cases h0 : s 0 = t 0
      · have ht : Fin.tail s ≠ Fin.tail t := fun ht =>
          h (mask_eq_of_head_tail s t h0 ht)
        simp [h,h0,ht]
      · simp [h,h0]

theorem joint_psd {d : Nat} (K : Fin d → Mat ι) (s : Mask d)
    (hc : ∀ i j, K i*K j = K j*K i) (hsq : ∀ i, K i*K i = 1)
    (hh : ∀ i, (K i)ᴴ = K i) : (joint K s).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (joint K s)
  rw [joint_hermitian K s hc hh, joint_mul K s s hc hsq] at h
  simpa using h

/-- The resolution of identity is algebraic, even before square/commutation
hypotheses are imposed. -/
theorem joint_total {d : Nat} (K : Fin d → Mat ι) :
    (∑ s : Mask d, joint K s) = 1 := by
  classical
  induction d with
  | zero => simp [joint]
  | succ d ih =>
    rw [sum_masks_succ]
    simp only [joint_cons]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih (Fin.tail K)]
    simp [factor_sum]

/-- All Walsh moments of the projection resolution are the actual ordered
products of the generators. No commutativity is needed for this identity. -/
theorem word_from_joint {d : Nat} (K : Fin d → Mat ι) (a : Mask d) :
    (∑ s, chi a s • joint K s) = word K a := by
  classical
  induction d with
  | zero => simp [chi,joint,word]
  | succ d ih =>
    have hsplit (b : Bool) :
        (∑ s : Mask d, chi a (Fin.cons b s) • joint K (Fin.cons b s)) =
          (if a 0 then sign b else 1) •
            (factor (K 0) b * word (Fin.tail K) (Fin.tail a)) := by
      simp only [chi_cons_right, joint_cons]
      rw [← ih (Fin.tail K) (Fin.tail a), Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_smul_comm, smul_smul]
    rw [sum_masks_succ, hsplit false, hsplit true]
    cases ha : a 0
    · simp only [word, ha, Bool.false_eq_true, ↓reduceIte, one_smul, one_mul]
      rw [← add_mul, factor_sum, one_mul]
    · simp only [word, ha, ↓reduceIte, sign_false, sign_true, one_smul, neg_one_smul]
      rw [← sub_eq_add_neg, ← sub_mul, factor_diff]

/-- The inverse character expansion of each individual joint projector. -/
theorem joint_from_word {d : Nat} (K : Fin d → Mat ι) (s : Mask d) :
    joint K s = (scale d)⁻¹ • ∑ a, chi a s • word K a := by
  have h := walsh_inversion (joint K) s
  simp_rw [word_from_joint] at h
  exact h.symm

/-- A positive trace-one matrix supplies a genuine joint sign distribution. -/
def matrixLaw {d : Nat} (K : Fin d → Mat ι) (A : Mat ι)
    (hc : ∀ i j, K i*K j = K j*K i) (hsq : ∀ i, K i*K i = 1)
    (hh : ∀ i, (K i)ᴴ = K i) (hA : A.PosSemidef) (ht : tr A = 1) : Law d where
  mass s := tr (joint K s * A)
  nonneg s := by
    have h := hA.conjTranspose_mul_mul_same (joint K s)
    rw [joint_hermitian K s hc hh] at h
    have htr := tr_nonneg_of_psd h
    rw [tr_mul_cycle, joint_mul K s s hc hsq] at htr
    simpa using htr
  total := by
    let f : Mat ι →ₗ[ℝ] ℝ :=
      { toFun := fun X => tr (X*A)
        map_add' X Y := by rw [add_mul,tr_add]
        map_smul' r X := by rw [smul_mul_assoc,tr_smul]; rfl }
    change ∑ s, f (joint K s) = 1
    rw [← map_sum,joint_total]
    change tr (1*A) = 1
    rwa [one_mul]

theorem matrixLaw_moment {d : Nat} (K : Fin d → Mat ι) (A : Mat ι)
    (hc : ∀ i j, K i*K j = K j*K i) (hsq : ∀ i, K i*K i = 1)
    (hh : ∀ i, (K i)ᴴ = K i) (hA : A.PosSemidef) (ht : tr A = 1)
    (a : Mask d) :
    moment (matrixLaw K A hc hsq hh hA ht).mass a = tr (word K a * A) := by
  let f : Mat ι →ₗ[ℝ] ℝ :=
    { toFun := fun X => tr (X*A)
      map_add' X Y := by rw [add_mul,tr_add]
      map_smul' r X := by rw [smul_mul_assoc,tr_smul]; rfl }
  have he := congrArg f (word_from_joint K a)
  rw [map_sum] at he
  simpa only [moment,matrixLaw,map_smul,smul_eq_mul,f,LinearMap.coe_mk,
    AddHom.coe_mk] using he

section Double

variable {d : Nat} (D : BalancedData d ι)

def gen (i : Fin d) : Mat ι := D.gamma (axis i)

theorem gen_hermitian (i : Fin d) : (gen D i)ᴴ = gen D i := D.hermitian _

theorem gen_square (i : Fin d) : gen D i * gen D i = 1 := by
  unfold gen
  rw [D.square,dot_axis_right]
  simp [axis]

theorem gen_anticomm {i j : Fin d} (h : i ≠ j) :
    gen D i * gen D j = -(gen D j * gen D i) := by
  have hh := D.anticomm (axis i) (axis j)
  rw [dot_axis_right] at hh
  have hz : axis i j = 0 := by simp [axis, Ne.symm h]
  rw [hz,mul_zero,zero_smul] at hh
  change gen D i * gen D j + gen D j * gen D i = 0 at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Input/output frames are allowed to differ. Taking D = F is the cube case. -/
def doubled (F : BalancedData d ι) (i : Fin d) : Mat (ι × ι) :=
  (gen D i)ᵀ ⊗ₖ gen F i

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_hermitian_of_hermitian (A : Mat ι) (hA : Aᴴ = A) :
    (Aᵀ)ᴴ = Aᵀ := by
  ext i j
  exact congrFun (congrFun hA j) i

theorem doubled_hermitian (F : BalancedData d ι) (i : Fin d) :
    (doubled D F i)ᴴ = doubled D F i := by
  unfold doubled
  rw [Matrix.conjTranspose_kronecker,
    transpose_hermitian_of_hermitian _ (gen_hermitian D i),gen_hermitian F i]

theorem doubled_square (F : BalancedData d ι) (i : Fin d) :
    doubled D F i * doubled D F i = 1 := by
  unfold doubled
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul,
    gen_square D i, gen_square F i]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem neg_kron_neg (A B : Mat ι) : (-A) ⊗ₖ (-B) = A ⊗ₖ B := by
  ext p q
  change (-A p.1 q.1) * (-B p.2 q.2) = A p.1 q.1 * B p.2 q.2
  ring

/-- The two minus signs cancel. This is the actual doubled Clifford join. -/
theorem doubled_commute (F : BalancedData d ι) (i j : Fin d) :
    doubled D F i * doubled D F j = doubled D F j * doubled D F i := by
  by_cases h : i = j
  · subst j
    rfl
  · unfold doubled
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    rw [gen_anticomm D (Ne.symm h), gen_anticomm F h,
      Matrix.transpose_neg, neg_kron_neg]

/-- The full doubled product equals the transpose of the adjoint input word
tensored with the output word. This avoids choosing a phase convention.
For the Hermitian phase-adjusted Clifford words it is W^T ⊗ W. -/
theorem doubled_word (F : BalancedData d ι) (a : Mask d) :
    word (doubled D F) a =
      ((word (gen D) a)ᴴ)ᵀ ⊗ₖ word (gen F) a := by
  -- Prove a slightly more general identity so the induction may drop the head.
  have general : ∀ (n : Nat) (G H : Fin n → Mat ι) (b : Mask n),
      (∀ i, (G i)ᴴ = G i) →
      word (fun i => (G i)ᵀ ⊗ₖ H i) b =
        ((word G b)ᴴ)ᵀ ⊗ₖ word H b := by
    intro n
    induction n with
    | zero =>
      intro G H b hh
      simp [word]
    | succ n ih =>
      intro G H b hh
      have ht := ih (Fin.tail G) (Fin.tail H) (Fin.tail b) (fun i => hh i.succ)
      have ht' : word (Fin.tail (fun i => (G i)ᵀ ⊗ₖ H i)) (Fin.tail b) =
          ((word (Fin.tail G) (Fin.tail b))ᴴ)ᵀ ⊗ₖ word (Fin.tail H) (Fin.tail b) := ht
      simp only [word,ht']
      cases hb : b 0
      · simp
      · simp only [↓reduceIte,Matrix.conjTranspose_mul,Matrix.transpose_mul,hh]
        rw [← Matrix.mul_kronecker_mul]
  exact general d (gen D) (gen F) a (gen_hermitian D)

/-- The sign law of any normalized positive operator on the doubled carrier.
This includes every normalized Choi state. -/
def doubledLaw (F : BalancedData d ι) (J : Mat (ι × ι))
    (hJ : J.PosSemidef) (htrace : tr J = 1) : Law d :=
  matrixLaw (doubled D F) J (doubled_commute D F) (doubled_square D F)
    (doubled_hermitian D F) hJ htrace

theorem doubledLaw_moment (F : BalancedData d ι) (J : Mat (ι × ι))
    (hJ : J.PosSemidef) (htrace : tr J = 1) (a : Mask d) :
    moment (doubledLaw D F J hJ htrace).mass a =
      tr ((((word (gen D) a)ᴴ)ᵀ ⊗ₖ word (gen F) a) * J) := by
  rw [doubledLaw, matrixLaw_moment, doubled_word]

end Double
end
end Obelisk.Substrate.CliffordSign
