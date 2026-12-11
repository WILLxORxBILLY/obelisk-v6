import ObeliskV6.Analysis.Substrate.CliffordSignProjections

/-!
# Finite Choi matrix and the doubled sign law of a physical channel

JOIN. The chosen tensor composition is ordinary finite-dimensional complex matrix
composition. Unlike the real-linear boundary reduction, channels here are complex
linear. Complete positivity means positivity of every finite reference
amplification. The Choi criterion is proved by a concrete contraction of a
positive Kronecker product; it is not added as a new axiom.

The joint sign law of a normalized Choi matrix identifies all diagonal word
transfers of any physical channel, without a word-diagonal assumption. This gives
the exact necessary first-degree bound and the degree-cutoff LP constraint.

Compiled in Lean 4.36.0. Mathematical convention: the
first tensor index is the input/reference, the second is the output.
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

abbrev ChannelMap (ι : Type u) [Fintype ι] := Mat ι →ₗ[ℂ] Mat ι

def TracePreserving (L : ChannelMap ι) : Prop :=
  ∀ A, (L A).trace = A.trace

/-- Apply L to each reference block of the input matrix. -/
def amplify {κ : Type u} (L : ChannelMap ι) (A : Mat (κ × ι)) : Mat (κ × ι) :=
  Matrix.of fun p q =>
    L (Matrix.of fun i j => A (p.1,i) (q.1,j)) p.2 q.2

def CompletelyPositive (L : ChannelMap ι) : Prop :=
  ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (A : Mat (κ × ι)),
    A.PosSemidef → (amplify L A).PosSemidef

def CPTP (L : ChannelMap ι) : Prop := CompletelyPositive L ∧ TracePreserving L

/-- Use the unnormalized Choi matrix first, to keep the inverse exact without
a dimension scalar. Normalize only for the probability law. -/
def rawChoi (L : ChannelMap ι) : Mat (ι × ι) :=
  Matrix.of fun p q => L (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2

def fromChoi (J : Mat (ι × ι)) : ChannelMap ι where
  toFun A := Matrix.of fun k l => ∑ i, ∑ j, A i j * J (i,k) (j,l)
  map_add' A B := by
    ext k l
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

theorem matrix_unit_sum (A : Mat ι) :
    (∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ)) = A := by
  classical
  ext k l
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul,
    ite_and, mul_ite]

theorem fromChoi_rawChoi (L : ChannelMap ι) : fromChoi (rawChoi L) = L := by
  apply LinearMap.ext
  intro A
  ext k l
  change (∑ i, ∑ j, A i j * L (Matrix.single i j 1) k l) = L A k l
  conv_rhs => rw [← matrix_unit_sum A, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem rawChoi_fromChoi (J : Mat (ι × ι)) : rawChoi (fromChoi J) = J := by
  classical
  ext p q
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  change (∑ a, ∑ b, Matrix.single i j (1 : ℂ) a b * J (a,k) (b,l)) =
    J (i,k) (j,l)
  simp [Matrix.single, ite_and, ite_mul]

/-- The maximally entangled input, without the normalizing dimension. -/
def omegaVector : ι × ι → ℂ := fun p => if p.1 = p.2 then 1 else 0

def omegaMatrix : Mat (ι × ι) :=
  Matrix.vecMulVec (omegaVector (ι := ι)) (star (omegaVector (ι := ι)))

theorem omegaMatrix_psd : (omegaMatrix (ι := ι)).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem rawChoi_eq_amplify (L : ChannelMap ι) :
    rawChoi L = amplify L (omegaMatrix (ι := ι)) := by
  classical
  ext p q
  change L (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 =
    L (Matrix.of fun i j => omegaMatrix (p.1,i) (q.1,j)) p.2 q.2
  have hM : Matrix.single p.1 q.1 (1 : ℂ) =
      Matrix.of (fun i j => omegaMatrix (p.1, i) (q.1, j)) := by
    ext i j
    by_cases hi : i = p.1 <;> by_cases hj : j = q.1 <;>
      simp [omegaMatrix,omegaVector,Matrix.vecMulVec,Matrix.single,
        hi,hj,eq_comm]
  rw [hM]

theorem rawChoi_psd_of_cp (L : ChannelMap ι) (h : CompletelyPositive L) :
    (rawChoi L).PosSemidef := by
  rw [rawChoi_eq_amplify]
  exact h ι omegaMatrix omegaMatrix_psd

/-! ## The reverse Choi implication by an explicit tensor contraction -/

variable {κ : Type u} [Fintype κ] [DecidableEq κ]

abbrev BigIndex (κ ι : Type u) := (κ × ι) × (ι × ι)

/-- C embeds a reference-output basis vector as a sum over equal input
indices in the input matrix and the Choi matrix. -/
def contraction : Matrix (BigIndex κ ι) (κ × ι) ℂ :=
  Matrix.of fun u v =>
    if u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 then 1 else 0

/-- The finite sum underlying contraction, proved by three singleton sums. -/
theorem contraction_sum (v : κ × ι) (f : BigIndex κ ι → ℂ) :
    (∑ u, if u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 then f u else 0) =
      ∑ i : ι, f ((v.1,i),(i,v.2)) := by
  classical
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ a : κ, ∑ i : ι, ∑ j : ι,
        if a = v.1 ∧ i = j then f ((a,i),(j,v.2)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single v.2]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
    _ = ∑ a : κ, ∑ i : ι,
        if a = v.1 then f ((a,i),(i,v.2)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ = _ := by
      rw [Finset.sum_eq_single v.1]
      · simp
      · intro a _ ha
        simp [ha]
      · simp

theorem contraction_left (B : Mat (BigIndex κ ι)) (v : κ × ι) (w : BigIndex κ ι) :
    ((contraction (ι := ι) (κ := κ))ᴴ * B) v w =
      ∑ i : ι, B ((v.1,i),(i,v.2)) w := by
  classical
  rw [Matrix.mul_apply]
  calc
    _ = ∑ u, if u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 then B u w else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 <;>
        simp [contraction,Matrix.conjTranspose_apply,h]
    _ = _ := contraction_sum v (fun u => B u w)

theorem contraction_right (B : Matrix (κ × ι) (BigIndex κ ι) ℂ)
    (v w : κ × ι) :
    (B * contraction (κ := κ) (ι := ι)) v w = ∑ j : ι, B v ((w.1,j),(j,w.2)) := by
  classical
  rw [Matrix.mul_apply]
  calc
    _ = ∑ u, if u.1.1 = w.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = w.2 then B v u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u.1.1 = w.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = w.2 <;>
        simp [contraction,h]
    _ = _ := contraction_sum w (fun u => B v u)

/-- The Choi inverse amplified by an arbitrary reference is a congruence of
A ⊗ J, hence is positive whenever A and J are positive. -/
theorem amplify_fromChoi (J : Mat (ι × ι)) (A : Mat (κ × ι)) :
    amplify (fromChoi J) A =
      (contraction (ι := ι) (κ := κ))ᴴ * (A ⊗ₖ J) * contraction := by
  classical
  ext v w
  let C : Matrix (BigIndex κ ι) (κ × ι) ℂ := contraction (ι := ι) (κ := κ)
  let B : Matrix (κ × ι) (BigIndex κ ι) ℂ := Cᴴ * (A ⊗ₖ J)
  change amplify (fromChoi J) A v w = (B * C) v w
  rw [contraction_right B v w]
  have hl : ∀ j : ι,
      B v ((w.1, j), (j, w.2)) =
      ∑ i : ι, (A ⊗ₖ J) ((v.1, i), (i, v.2)) ((w.1, j), (j, w.2)) :=
    fun j => contraction_left (A ⊗ₖ J) v ((w.1, j), (j, w.2))
  simp_rw [hl]
  change (∑ i : ι, ∑ j : ι, A (v.1, i) (w.1, j) * J (i, v.2) (j, w.2)) =
    ∑ j : ι, ∑ i : ι, A (v.1, i) (w.1, j) * J (i, v.2) (j, w.2)
  exact Finset.sum_comm

theorem cp_fromChoi_of_psd (J : Mat (ι × ι)) (hJ : J.PosSemidef) :
    CompletelyPositive (fromChoi J) := by
  intro κ _ _ A hA
  rw [amplify_fromChoi]
  exact (hA.kronecker hJ).conjTranspose_mul_mul_same contraction

/-- Choi positivity criterion, both directions on the declared finite matrices.
No abstract Stinespring theorem is required. -/
theorem cp_iff_rawChoi_psd (L : ChannelMap ι) :
    CompletelyPositive L ↔ (rawChoi L).PosSemidef := by
  constructor
  · exact rawChoi_psd_of_cp L
  · intro h
    have hp := cp_fromChoi_of_psd (rawChoi L) h
    rwa [fromChoi_rawChoi] at hp

/-! ## Partial trace and exact trace-preserving condition -/

/-- Trace out the output factor. Both partial traces are real-linear, enough
for the projection / Walsh normalization arguments. -/
def ptrOut : Mat (ι × ι) →ₗ[ℝ] Mat ι where
  toFun J := Matrix.of fun i j => ∑ k, J (i,k) (j,k)
  map_add' A B := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' r J := by
    ext i j
    simp [Matrix.smul_apply, Finset.smul_sum]

def ptrIn : Mat (ι × ι) →ₗ[ℝ] Mat ι where
  toFun J := Matrix.of fun i j => ∑ k, J (k,i) (k,j)
  map_add' A B := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' r J := by
    ext i j
    simp [Matrix.smul_apply, Finset.smul_sum]

theorem ptrOut_kron (A B : Mat ι) :
    ptrOut (A ⊗ₖ B) = B.trace • A := by
  ext i j
  change (∑ k, A i j * B k k) = (∑ k, B k k) * A i j
  rw [mul_comm,Finset.mul_sum]

theorem ptrIn_kron (A B : Mat ι) :
    ptrIn (A ⊗ₖ B) = A.trace • B := by
  ext i j
  change (∑ k, A k k * B i j) = (∑ k, A k k) * B i j
  rw [Finset.sum_mul]

theorem trace_ptrOut (J : Mat (ι × ι)) :
    (ptrOut J).trace = J.trace := by
  simp [Matrix.trace,ptrOut,Fintype.sum_prod_type]

theorem trace_ptrIn (J : Mat (ι × ι)) :
    (ptrIn J).trace = J.trace := by
  simp only [Matrix.trace,ptrIn,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_fromChoi (J : Mat (ι × ι)) (A : Mat ι) :
    (fromChoi J A).trace = ∑ i, ∑ j, A i j * ptrOut J i j := by
  classical
  change (∑ k, ∑ i, ∑ j, A i j * J (i,k) (j,k)) =
    ∑ i, ∑ j, A i j * ∑ k, J (i,k) (j,k)
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, A i j * J (i,k) (j,k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

theorem tp_fromChoi_of_ptrOut (J : Mat (ι × ι)) (hJ : ptrOut J = 1) :
    TracePreserving (fromChoi J) := by
  intro A
  rw [trace_fromChoi,hJ]
  simp [Matrix.one_apply,Matrix.trace,mul_ite]

theorem ptrOut_rawChoi_of_tp (L : ChannelMap ι) (h : TracePreserving L) :
    ptrOut (rawChoi L) = 1 := by
  ext i j
  change (L (Matrix.single i j 1)).trace = (1 : Mat ι) i j
  rw [h]
  simp [Matrix.trace,Matrix.single,Matrix.one_apply,ite_and,eq_comm]

theorem tp_iff_ptrOut_rawChoi (L : ChannelMap ι) :
    TracePreserving L ↔ ptrOut (rawChoi L) = 1 := by
  constructor
  · exact ptrOut_rawChoi_of_tp L
  · intro h
    have ht := tp_fromChoi_of_ptrOut (rawChoi L) h
    rwa [fromChoi_rawChoi] at ht

/-! ## Full Choi trace pairing -/

/-- Reorder the four finite indices, making the transpose on the input
factor explicit. This is the actual Choi identity, not a supplied hypothesis. -/
theorem choi_pairing_fromChoi (J : Mat (ι × ι)) (A B : Mat ι) :
    ((Aᵀ ⊗ₖ B) * J).trace = (B * fromChoi J A).trace := by
  classical
  let e : ((ι × ι) × (ι × ι)) ≃ ((ι × ι) × (ι × ι)) :=
    { toFun := fun u => ((u.1.2,u.2.2),(u.2.1,u.1.1))
      invFun := fun u => ((u.2.2,u.1.1),(u.2.1,u.1.2))
      left_inv := by intro ⟨⟨i,k⟩,⟨j,l⟩⟩; rfl
      right_inv := by intro ⟨⟨k,l⟩,⟨j,i⟩⟩; rfl }
  calc
    _ = ∑ u : (ι × ι) × (ι × ι),
        A u.2.1 u.1.1 * B u.1.2 u.2.2 * J u.2 u.1 := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply,Matrix.transpose_apply]
    _ = ∑ u : (ι × ι) × (ι × ι),
        B u.1.1 u.1.2 *
          (A u.2.1 u.2.2 * J (u.2.1,u.1.2) (u.2.2,u.1.1)) := by
      apply Fintype.sum_equiv e
      intro u
      rcases u with ⟨⟨i,k⟩,⟨j,l⟩⟩
      change A j i * B k l * J (j,l) (i,k) =
        B k l * (A j i * J (j,l) (i,k))
      ring
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
      change (∑ k, ∑ l, ∑ j, ∑ i, B k l *
        (A j i * J (j,l) (i,k))) =
        ∑ k, ∑ l, B k l * ∑ j, ∑ i, A j i * J (j,l) (i,k)
      simp_rw [Finset.mul_sum]

theorem rawChoi_pairing (L : ChannelMap ι) (A B : Mat ι) :
    ((Aᵀ ⊗ₖ B) * rawChoi L).trace = (B * L A).trace := by
  rw [choi_pairing_fromChoi,fromChoi_rawChoi]

variable [Nonempty ι]

def normalizedChoi (L : ChannelMap ι) : Mat (ι × ι) :=
  ((Fintype.card ι : ℝ)⁻¹) • rawChoi L

theorem normalizedChoi_psd (L : ChannelMap ι) (h : CompletelyPositive L) :
    (normalizedChoi L).PosSemidef :=
  (rawChoi_psd_of_cp L h).smul (inv_nonneg.mpr (BalancedData.card_pos (ι := ι)).le)

theorem normalizedChoi_trace (L : ChannelMap ι) (h : TracePreserving L) :
    tr (normalizedChoi L) = 1 := by
  rw [normalizedChoi,tr_smul]
  have ht : tr (rawChoi L) = (Fintype.card ι : ℝ) := by
    unfold tr
    rw [← trace_ptrOut,ptrOut_rawChoi_of_tp L h,Matrix.trace_one]
    simp
  rw [ht,inv_mul_cancel₀ (ne_of_gt (BalancedData.card_pos (ι := ι)))]

theorem normalizedChoi_pairing (L : ChannelMap ι) (A B : Mat ι) :
    tr ((Aᵀ ⊗ₖ B) * normalizedChoi L) =
      (Fintype.card ι : ℝ)⁻¹ * tr (B * L A) := by
  rw [normalizedChoi,mul_smul_comm,tr_smul]
  unfold tr
  rw [rawChoi_pairing]

/-! ## Application to physical Clifford transfers -/

variable {d : Nat} (D F : BalancedData d ι)

/-- Phase-independent transfer. The adjoint input word compensates for
the absence of a Hermitian phase in the raw ordered product. -/
def transfer (L : ChannelMap ι) (a : Mask d) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * tr (word (gen F) a * L ((word (gen D) a)ᴴ))

def channelSignLaw (L : ChannelMap ι) (h : CPTP L) : Law d :=
  doubledLaw D F (normalizedChoi L) (normalizedChoi_psd L h.1)
    (normalizedChoi_trace L h.2)

theorem channelSignLaw_transfer (L : ChannelMap ι) (h : CPTP L) (a : Mask d) :
    moment (channelSignLaw D F L h).mass a = transfer D F L a := by
  rw [channelSignLaw,doubledLaw_moment,normalizedChoi_pairing]
  rfl

/-- Every CPTP channel, not merely a diagonal multiplier, must have a
positive Walsh inverse of its diagonal Clifford transfer table. -/
theorem transfer_positive_inverse (L : ChannelMap ι) (h : CPTP L) :
    transfer D F L (zeroMask d) = 1 ∧ ∀ s, 0 ≤ inverse (transfer D F L) s :=
  (exists_law_iff (transfer D F L)).mp
    ⟨channelSignLaw D F L h,channelSignLaw_transfer D F L h⟩

theorem transfer_single (L : ChannelMap ι) (i : Fin d) :
    transfer D F L (singletonMask i) =
      (Fintype.card ι : ℝ)⁻¹ * tr (gen F i * L (gen D i)) := by
  rw [transfer,word_single,word_single,gen_hermitian]

/-- Exact first-degree necessity in any orthonormal input/output Clifford
frame. Full-output forgetting implies the stated erasure premise; the
stronger forgetting condition is not silently needed in this theorem. -/
theorem channel_first_order_bound (L : ChannelMap ι) (h : CPTP L)
    (v : Fin d → ℝ)
    (hfirst : ∀ i, transfer D F L (singletonMask i) = v i)
    (hhigh : ∀ a, Higher a → transfer D F L a = 0) :
    (∑ i, |v i|) ≤ 1 := by
  apply (first_order_forgetting_iff v).mp
  refine ⟨channelSignLaw D F L h,?_,?_⟩
  · intro i
    rw [channelSignLaw_transfer,hfirst]
  · intro a ha
    rw [channelSignLaw_transfer,hhigh a ha]

theorem channel_no_lossless_forgetting (L : ChannelMap ι) (h : CPTP L)
    (hd : 2 ≤ d)
    (hfirst : ∀ i, transfer D F L (singletonMask i) = 1)
    (hhigh : ∀ a, Higher a → transfer D F L a = 0) : False := by
  apply no_lossless_first_order hd (channelSignLaw D F L h)
  · intro i
    rw [channelSignLaw_transfer,hfirst]
  · intro a ha
    rw [channelSignLaw_transfer,hhigh a ha]

theorem channel_retention_feasible (L : ChannelMap ι) (h : CPTP L)
    (k : Nat) (p : ℝ)
    (hfirst : ∀ i, transfer D F L (singletonMask i) = p)
    (hhigh : ∀ a, k < degree a → transfer D F L a = 0) :
    RetentionFeasible d k p := by
  refine ⟨channelSignLaw D F L h,?_,?_⟩
  · intro i
    rw [channelSignLaw_transfer,hfirst]
  · intro a ha
    rw [channelSignLaw_transfer,hhigh a ha]

end
end Obelisk.Substrate.CliffordSign
