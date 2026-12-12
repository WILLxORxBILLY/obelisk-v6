import ObeliskV6.Analysis.Substrate.CliffordQ8FusionJoin

/-!
# Ordered Hermitian words of the cube Clifford frame, and the native `ρ̄ ⊗ ρ` join

Mathlib (`ObeliskV6.Analysis.Substrate`). JOIN on the explicit signed cube of
`CliffordCubeMatrix` (`Γ_i = gen d i`, `Γ_iᵀ = Γ_i`) and the native `Q₈` representation of
`ObeliskV6.Analysis.Memory.NonInvertibleCharge`.

A support `S ⊆ Fin d` gives the ordered word `W_S = √−1^{|S|(|S|−1)/2} Γ_{i₁} ⋯ Γ_{i_m}`
(`i₁ < ⋯ < i_m`). Independent diagonal sign conjugations of the cube give trace orthogonality in
every dimension, odd included; no trace-orthogonality hypothesis is assumed.

**Proved.**
* `cube_words`: `W_S` is Hermitian, `W_S² = 1`, `W_Sᵀ = (−1)^{|S|(|S|−1)/2} W_S`, and
  `Tr (W_S W_T) = 2^d δ_{S,T}` (`trace_word_pair`).
* `word_double_eq_sign_word`: `W_Sᵀ ⊗ W_S` is the doubled cube's sign word of `S`, for every `S`
  and `d`; at `d = 2`, `S = {0, 1}` this is `W₁₂ᵀ ⊗ W₁₂ = L₀ L₁` of `CliffordQ8FusionJoin`.
* `NativeJoin.native_cube_fusion_join`: for each sign label `s` (the `1`-dimensional
  representation `ℓ s` of `Q₈`), the native conjugate square `ρ̄ ⊗ ρ` on `ℂ² ⊗ ℂ²` has a rank-one
  projection (Hermitian, idempotent, trace `1`; the four resolve the identity,
  `nativeProjection_total`) on which `ρ̄(g) ⊗ ρ(g)` acts by `χ_{ℓ s}(g)` for every `g ∈ Q₈`; the
  doubled cube sector `P_s` carries the same character for every `g` with trace `4`: the cube
  carrier (dimension `4`) holds `ρ` twice, so the doubled sector has multiplicity `2 · 2`. The
  integer certificate is an exact kernel decision on the actual `ρ` matrices.
-/

namespace Obelisk.Substrate.CliffordCarrier.Words

open Matrix
open scoped BigOperators Kronecker symmDiff

noncomputable section

abbrev Mask (d : Nat) := Finset (Fin d)
abbrev Carrier (d : Nat) := Mat (Cube.Index d)

def gen (d : Nat) (i : Fin d) : Carrier d :=
  (Cube.balancedCube d).gamma (axis i)

theorem gen_hermitian (d : Nat) (i : Fin d) : (gen d i)ᴴ = gen d i :=
  (Cube.balancedCube d).hermitian _

theorem gen_square (d : Nat) (i : Fin d) : gen d i * gen d i = 1 := by
  unfold gen
  rw [(Cube.balancedCube d).square, dot_axis_right]
  simp [axis, Pi.single_apply]

theorem gen_transpose (d : Nat) (i : Fin d) : (gen d i)ᵀ = gen d i := by
  have h := Cube.cube_transpose d (axis i)
  ext a b
  change Complex.ofReal (Cube.realMatrix d (axis i) b a) =
    Complex.ofReal (Cube.realMatrix d (axis i) a b)
  exact congrArg Complex.ofReal (congrFun (congrFun h a) b)

theorem gen_anti (d : Nat) (i j : Fin d) (hij : i ≠ j) :
    gen d i * gen d j = -(gen d j * gen d i) := by
  have h := (Cube.balancedCube d).anticomm (axis i) (axis j)
  have hz : dot (axis i) (axis j) = 0 := by
    rw [dot_axis_right]
    simp [axis, Pi.single_apply, Ne.symm hij]
  rw [hz] at h
  change gen d i * gen d j + gen d j * gen d i =
    (2 * 0 : ℝ) • (1 : Carrier d) at h
  simp only [mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Number of pairwise reversals in a word of length n: n(n-1)/2. -/
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

def rawList (d : Nat) (l : List (Fin d)) : Carrier d := (l.map (gen d)).prod

@[simp] theorem raw_nil (d : Nat) : rawList d [] = 1 := rfl

@[simp] theorem raw_cons (d : Nat) (i : Fin d) (l : List (Fin d)) :
    rawList d (i :: l) = gen d i * rawList d l := rfl

/-- Moving one absent generator across a word gives one sign per crossing. -/
theorem raw_mul_gen (d : Nat) (l : List (Fin d)) (i : Fin d) (hi : i ∉ l) :
    rawList d l * gen d i = ((-1 : ℂ)^l.length) • (gen d i * rawList d l) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hji : j ≠ i := by
      intro h
      apply hi
      simp [h]
    have ht : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    calc
      rawList d (j :: l) * gen d i =
          gen d j * (rawList d l * gen d i) := by rw [raw_cons, mul_assoc]
      _ = ((-1 : ℂ)^l.length) • (gen d j * gen d i * rawList d l) := by
        rw [ih ht, mul_smul_comm, ← mul_assoc]
      _ = ((-1 : ℂ)^(j :: l).length) • (gen d i * rawList d (j :: l)) := by
        rw [gen_anti d j i hji, neg_mul, raw_cons, ← mul_assoc, List.length_cons,
          pow_succ, mul_comm ((-1 : ℂ)^l.length) (-1), mul_smul, neg_one_smul, smul_neg]

theorem raw_transpose (d : Nat) (l : List (Fin d)) (hl : l.Nodup) :
    (rawList d l)ᵀ = ((-1 : ℂ)^tri l.length) • rawList d l := by
  induction l with
  | nil => simp [tri]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [raw_cons, Matrix.transpose_mul, gen_transpose, ih ht, smul_mul_assoc,
      raw_mul_gen d l i hi, smul_smul, ← pow_add, List.length_cons, tri]

theorem raw_adjoint (d : Nat) (l : List (Fin d)) :
    (rawList d l)ᴴ = (rawList d l)ᵀ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [raw_cons, Matrix.conjTranspose_mul, Matrix.transpose_mul,
      gen_hermitian, gen_transpose, ih]

theorem raw_orthogonal (d : Nat) (l : List (Fin d)) :
    (rawList d l)ᵀ * rawList d l = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [raw_cons, Matrix.transpose_mul, gen_transpose]
    calc
      (rawList d l)ᵀ * gen d i * (gen d i * rawList d l) =
          (rawList d l)ᵀ * (gen d i * gen d i) * rawList d l := by noncomm_ring
      _ = 1 := by rw [gen_square, mul_one, ih]

/-- W_S: increasing coordinate order, with the Hermitian Clifford phase. -/
def word (d : Nat) (S : Mask d) : Carrier d :=
  Complex.I ^ tri S.card • rawList d (S.sort (· ≤ ·))

@[simp] theorem word_empty (d : Nat) : word d ∅ = 1 := by
  simp [word, tri]

@[simp] theorem word_singleton (d : Nat) (i : Fin d) : word d {i} = gen d i := by
  simp [word, tri]

theorem word_transpose (d : Nat) (S : Mask d) :
    (word d S)ᵀ = ((-1 : ℂ)^tri S.card) • word d S := by
  unfold word
  rw [Matrix.transpose_smul, raw_transpose d _ (S.sort_nodup _),
    Finset.length_sort, smul_smul, smul_smul, mul_comm]

theorem word_hermitian (d : Nat) (S : Mask d) : (word d S)ᴴ = word d S := by
  unfold word
  rw [Matrix.conjTranspose_smul, raw_adjoint,
    raw_transpose d _ (S.sort_nodup _), Finset.length_sort, smul_smul]
  have h : star (Complex.I ^ tri S.card) * (-1 : ℂ)^tri S.card =
      Complex.I ^ tri S.card := by
    rw [star_pow, ← mul_pow]
    congr 1
    simp
  rw [h]

theorem word_square (d : Nat) (S : Mask d) : word d S * word d S = 1 := by
  have h := raw_orthogonal d (S.sort (· ≤ ·))
  rw [raw_transpose d _ (S.sort_nodup _), Finset.length_sort, smul_mul_assoc] at h
  unfold word
  rw [smul_mul_smul_comm, ← mul_pow, Complex.I_mul_I, h]

/-- A sign mask acts by independent diagonal conjugations on the actual cube. -/
def signC (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem signC_sq (b : Bool) : signC b * signC b = 1 := by
  cases b <;> norm_num [signC]

@[simp] theorem signC_star (b : Bool) : star (signC b) = signC b := by
  cases b <;> simp [signC]

def signMatrix : (n : Nat) → (Fin n → Bool) → Carrier n
  | 0, _ => 1
  | n+1, s =>
    Matrix.fromBlocks (signMatrix n (Fin.tail s)) 0 0
      (signC (s 0) • signMatrix n (Fin.tail s))

theorem signMatrix_square (n : Nat) (s : Fin n → Bool) :
    signMatrix n s * signMatrix n s = 1 := by
  induction n with
  | zero => simp [signMatrix]
  | succ n ih =>
    simp only [signMatrix, Matrix.fromBlocks_multiply, mul_zero, zero_mul,
      add_zero, zero_add, smul_mul_smul_comm, signC_sq, one_smul, ih]
    exact Matrix.fromBlocks_one

theorem signMatrix_hermitian (n : Nat) (s : Fin n → Bool) :
    (signMatrix n s)ᴴ = signMatrix n s := by
  induction n with
  | zero => simp [signMatrix]
  | succ n ih =>
    simp [signMatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul, ih]

private theorem block_sign_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Mat ι) (a b : ℂ) (hb : b*b=1) (hU : U*U=1) :
    Matrix.fromBlocks U 0 0 (b • U) *
      Matrix.fromBlocks A (a • (1 : Mat ι)) (a • (1 : Mat ι)) (-A) *
      Matrix.fromBlocks U 0 0 (b • U) =
      Matrix.fromBlocks (U*A*U) ((b*a) • (1 : Mat ι))
        ((b*a) • (1 : Mat ι)) (-(U*A*U)) := by
  simp only [Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    smul_zero, neg_zero]
  congr 1
  all_goals simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hU, smul_smul, hb,
    one_smul, neg_mul, mul_neg, smul_neg, mul_assoc, mul_comm b a, smul_zero, neg_zero,
    add_zero, zero_add]

theorem signMatrix_conj_cube (n : Nat) (s : Fin n → Bool) (x : Fin n → ℂ) :
    signMatrix n s * Cube.cube n x * signMatrix n s =
      Cube.cube n (fun i => signC (s i) * x i) := by
  induction n with
  | zero => simp [signMatrix, Cube.cube]
  | succ n ih =>
    change Matrix.fromBlocks (signMatrix n (Fin.tail s)) 0 0
        (signC (s 0) • signMatrix n (Fin.tail s)) *
      Matrix.fromBlocks (Cube.cube n (Fin.tail x)) (x 0 • 1)
        (x 0 • 1) (-Cube.cube n (Fin.tail x)) *
      Matrix.fromBlocks (signMatrix n (Fin.tail s)) 0 0
        (signC (s 0) • signMatrix n (Fin.tail s)) =
      Matrix.fromBlocks
        (Cube.cube n (fun i => signC (s i.succ) * x i.succ))
        ((signC (s 0) * x 0) • 1) ((signC (s 0) * x 0) • 1)
        (-Cube.cube n (fun i => signC (s i.succ) * x i.succ))
    rw [block_sign_conj _ _ _ _ (signC_sq _) (signMatrix_square _ _), ih]
    rfl

theorem signMatrix_conj_gen (d : Nat) (s : Fin d → Bool) (i : Fin d) :
    signMatrix d s * gen d i * signMatrix d s = signC (s i) • gen d i := by
  change signMatrix d s * Cube.complexMatrix d (axis i) * signMatrix d s =
    signC (s i) • Cube.complexMatrix d (axis i)
  rw [Cube.complexMatrix_eq_cube, signMatrix_conj_cube, ← Cube.cube_smul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    rfl
  · simp [axis, Pi.single_apply, h]

private theorem sandwich_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A B : Mat ι) (h : U*U=1) :
    U*(A*B)*U = (U*A*U)*(U*B*U) := by
  symm
  calc
    (U*A*U)*(U*B*U) = U*A*(U*U)*B*U := by noncomm_ring
    _ = U*(A*B)*U := by rw [h, mul_one]; noncomm_ring

theorem signMatrix_conj_raw (d : Nat) (s : Fin d → Bool) (l : List (Fin d)) :
    signMatrix d s * rawList d l * signMatrix d s =
      ((l.map fun i => signC (s i)).prod) • rawList d l := by
  induction l with
  | nil => simp [signMatrix_square]
  | cons i l ih =>
    rw [raw_cons, sandwich_mul _ _ _ (signMatrix_square _ _),
      signMatrix_conj_gen, ih, List.map_cons, List.prod_cons, smul_mul_smul_comm]

/-- Real Walsh character, with T the set of negative signs. -/
def char {d : Nat} (S T : Mask d) : ℝ :=
  ∏ i ∈ S, if i ∈ T then -1 else 1

theorem char_symm {d : Nat} (S T : Mask d) : char S T = char T S := by
  unfold char
  rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.inter_comm]

@[simp] theorem char_empty_left {d : Nat} (T : Mask d) : char ∅ T = 1 := by simp [char]
@[simp] theorem char_empty_right {d : Nat} (S : Mask d) : char S ∅ = 1 := by simp [char]

@[simp] theorem char_single_left {d : Nat} (i : Fin d) (T : Mask d) :
    char {i} T = if i ∈ T then -1 else 1 := by
  unfold char
  rw [Finset.prod_singleton]

@[simp] theorem char_single_right {d : Nat} (S : Mask d) (i : Fin d) :
    char S {i} = if i ∈ S then -1 else 1 := by rw [char_symm, char_single_left]

theorem signMatrix_conj_word (d : Nat) (T S : Mask d) :
    signMatrix d (fun i => decide (i ∈ T)) * word d S *
        signMatrix d (fun i => decide (i ∈ T)) =
      (char S T : ℂ) • word d S := by
  unfold word
  rw [mul_smul_comm, smul_mul_assoc, signMatrix_conj_raw, smul_smul, smul_smul]
  have hp : ((S.sort (· ≤ ·)).map fun i => signC (decide (i ∈ T))).prod =
      (char S T : ℂ) := by
    rw [← List.prod_toFinset _ (S.sort_nodup _), Finset.sort_toFinset]
    simp only [char]
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [signC, hi]
  rw [hp, mul_comm]

/-- Independent sign flips force all distinct words to be trace-orthogonal.
This is where the specific cube, rather than only its scalar anticommutators, enters. -/
theorem trace_word_pair (d : Nat) (S T : Mask d) :
    (word d S * word d T).trace =
      if S = T then ((2^d : ℕ) : ℂ) else 0 := by
  classical
  by_cases h : S = T
  · subst T
    simp [word_square, Cube.index_card]
  · obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr h
    let U := signMatrix d (fun j => decide (j ∈ ({i} : Mask d)))
    have hU : U*U=1 := signMatrix_square _ _
    have ht : (U*(word d S * word d T)*U).trace =
        (word d S * word d T).trace := by
      rw [Matrix.trace_mul_cycle, hU, one_mul]
    have hs := signMatrix_conj_word d ({i} : Mask d) S
    have hr := signMatrix_conj_word d ({i} : Mask d) T
    change U*word d S*U = (char S {i} : ℂ) • word d S at hs
    change U*word d T*U = (char T {i} : ℂ) • word d T at hr
    have hn : U*(word d S * word d T)*U = -(word d S * word d T) := by
      rw [sandwich_mul _ _ _ hU, hs, hr, smul_mul_smul_comm,
        char_single_right, char_single_right]
      rcases Finset.mem_symmDiff.mp hi with hst | hts
      · simp [hst.1, hst.2]
      · simp [hts.1, hts.2]
    rw [hn, Matrix.trace_neg] at ht
    rw [ite_eq_right h]
    linear_combination (-1/2 : ℂ) * ht

theorem trace_word (d : Nat) (S : Mask d) :
    (word d S).trace = if S = ∅ then ((2^d : ℕ) : ℂ) else 0 := by
  simpa using trace_word_pair d S ∅

/-- The Hermitian phase cancels its transpose reversal in the doubled word. -/
theorem word_double_raw (d : Nat) (S : Mask d) :
    (word d S)ᵀ ⊗ₖ word d S =
      rawList d (S.sort (· ≤ ·)) ⊗ₖ rawList d (S.sort (· ≤ ·)) := by
  rw [word_transpose]
  unfold word
  rw [smul_kronecker, smul_kronecker, kronecker_smul, smul_smul, smul_smul]
  have h : (-1 : ℂ)^tri S.card *
      (Complex.I ^ tri S.card * Complex.I ^ tri S.card) = 1 := by
    rw [← mul_pow, Complex.I_mul_I, ← mul_pow]
    simp
  rw [mul_assoc, h, one_smul]

/-- The two-letter word in increasing order is i times the ordered product. -/
theorem word_pair_ordered (d : Nat) (i j : Fin d) (hij : i < j) :
    word d {i,j} = Complex.I • (gen d i * gen d j) := by
  have hs : ({i,j} : Mask d).sort (· ≤ ·) = [i,j] := by
    have hn : ([i,j] : List (Fin d)).Nodup := by simp [hij.ne]
    have hsorted : ([i,j] : List (Fin d)).Pairwise (· ≤ ·) := by simp [hij.le]
    have h := (List.toFinset_sort (r := (· ≤ ·)) hn).mpr hsorted
    simpa using h
  simp [word, hs, Finset.card_pair hij.ne, tri]

/-! ## The doubled word is the doubled cube's sign word, for every `S` -/

/-- The sign mask of a support set. -/
def maskOf {d : Nat} (S : Mask d) : CliffordSign.Mask d := fun i => decide (i ∈ S)

theorem gen_eq_sign_gen (d : Nat) (i : Fin d) :
    gen d i = CliffordSign.gen (Cube.balancedCube d) i := rfl

theorem doubled_eq (d : Nat) (i : Fin d) :
    CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d) i = gen d i ⊗ₖ gen d i := by
  change (gen d i)ᵀ ⊗ₖ gen d i = _
  rw [gen_transpose]

theorem doubled_mul_joint (d : Nat) (i : Fin d) (s : CliffordSign.Mask d) :
    (gen d i ⊗ₖ gen d i) *
        CliffordSign.joint (CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d)) s =
      CliffordSign.sign (s i) •
        CliffordSign.joint (CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d)) s := by
  have h := CliffordSign.word_mul_joint (Cube.balancedCube d) (Cube.balancedCube d) s
    (CliffordSign.singletonMask i)
  rw [CliffordSign.word_single, CliffordSign.chi_single, doubled_eq] at h
  exact h

theorem raw_double_mul_joint (d : Nat) (l : List (Fin d)) (s : CliffordSign.Mask d) :
    (rawList d l ⊗ₖ rawList d l) *
        CliffordSign.joint (CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d)) s =
      (l.map fun i => CliffordSign.sign (s i)).prod •
        CliffordSign.joint (CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d)) s := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [raw_cons, Matrix.mul_kronecker_mul, mul_assoc, ih, mul_smul_comm, doubled_mul_joint,
      smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem chi_maskOf {d : Nat} (S : Mask d) (s : CliffordSign.Mask d) :
    CliffordSign.chi (maskOf S) s = ((S.sort (· ≤ ·)).map fun i => CliffordSign.sign (s i)).prod := by
  rw [← List.prod_toFinset _ (S.sort_nodup _), Finset.sort_toFinset, CliffordSign.chi,
    ← Finset.prod_filter]
  congr 1
  ext i
  simp [maskOf]

/-- **`W_Sᵀ ⊗ W_S` is the doubled cube's sign word of `S`, for every support `S`.** This is
`W₁₂ᵀ ⊗ W₁₂ = L₀ L₁` (`CliffordQ8FusionJoin.pair_word_doubled`) in every degree and dimension:
the Hermitian phase `√−1^{|S|(|S|−1)/2}` cancels against the transpose reversal sign. -/
theorem word_double_eq_sign_word (d : Nat) (S : Mask d) :
    (word d S)ᵀ ⊗ₖ word d S =
      CliffordSign.word (CliffordSign.doubled (Cube.balancedCube d) (Cube.balancedCube d))
        (maskOf S) := by
  rw [word_double_raw, ← CliffordSign.word_from_joint, ← mul_one (rawList d _ ⊗ₖ rawList d _),
    ← CliffordSign.joint_total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [raw_double_mul_joint, chi_maskOf]

/-- The transpose sign in closed form: `W_Sᵀ = (−1)^{|S|(|S|−1)/2} W_S`. -/
theorem two_tri (n : Nat) : 2 * tri n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, mul_add, ih]
    rcases n with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring

theorem tri_eq (n : Nat) : tri n = n * (n - 1) / 2 := by
  have := two_tri n
  omega

theorem word_transpose_closed (d : Nat) (S : Mask d) :
    (word d S)ᵀ = ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) • word d S := by
  rw [word_transpose, tri_eq]

/-- **The ordered Hermitian cube words.** `W_S` is Hermitian, `W_S² = 1`,
`W_Sᵀ = (−1)^{|S|(|S|−1)/2} W_S`, and `Tr (W_S W_T) = 2^d δ_{S,T}`. -/
theorem cube_words (d : Nat) (S T : Mask d) :
    (word d S)ᴴ = word d S ∧ word d S * word d S = 1 ∧
      (word d S)ᵀ = ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) • word d S ∧
      (word d S * word d T).trace = if S = T then ((2 ^ d : ℕ) : ℂ) else 0 :=
  ⟨word_hermitian d S, word_square d S, word_transpose_closed d S, trace_word_pair d S T⟩

end
end Obelisk.Substrate.CliffordCarrier.Words

/-! ## The native conjugate square `ρ̄ ⊗ ρ` against the doubled cube at `d = 2` -/

namespace Obelisk.Substrate.CliffordSign.NativeJoin

open Obelisk.Substrate.CliffordCarrier
open Obelisk.Substrate.CliffordCarrier.Cube
open Matrix
open scoped BigOperators Kronecker
open ObeliskV6.Bridges.QuaternionClass (Q)
open ObeliskV6.Analysis.Memory.NonInvertibleCharge (GI rho lin rhoChar unitQ)

noncomputable section

/-- Entry `(i, j)` of the native `2 × 2` Gaussian-integer matrix `ρ(g)`. -/
def rhoEntry (g : Q) (i j : Fin 2) : GI :=
  let A := rho g
  if i = 0 then (if j = 0 then A.1 else A.2.1)
  else (if j = 0 then A.2.2.1 else A.2.2.2)

abbrev NativeIndex := Fin 2 × Fin 2
abbrev NativeIntMat := Matrix NativeIndex NativeIndex ℤ

/-- The real integer matrix of `ρ̄(g) ⊗ ρ(g)`: conjugating one factor cancels the phases. -/
def nativeDoubleInt (g : Q) : NativeIntMat :=
  fun u v =>
    let x := rhoEntry g u.1 v.1
    let y := rhoEntry g u.2 v.2
    x.1 * y.1 + x.2 * y.2

theorem nativeDouble_imag_zero :
    ∀ (g : Q) (u v : NativeIndex),
      (rhoEntry g u.1 v.1).1 * (rhoEntry g u.2 v.2).2 -
        (rhoEntry g u.1 v.1).2 * (rhoEntry g u.2 v.2).1 = 0 := by
  decide +kernel

def giComplex (z : GI) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- The native representation `ρ` as complex `2 × 2` matrices. -/
def nativeRho (g : Q) : Mat (Fin 2) := fun i j => giComplex (rhoEntry g i j)

def castNative (A : NativeIntMat) : Mat NativeIndex := A.map (Int.castRingHom ℂ)

/-- `nativeDoubleInt g` is the conjugate tensor square `ρ̄(g) ⊗ ρ(g)`. -/
theorem nativeDouble_tensor (g : Q) :
    castNative (nativeDoubleInt g) = (nativeRho g).map (starRingEnd ℂ) ⊗ₖ nativeRho g := by
  ext u v
  have hz := nativeDouble_imag_zero g u v
  apply Complex.ext
  · simp [castNative, nativeDoubleInt, nativeRho, giComplex, Matrix.kroneckerMap_apply,
      Complex.mul_re]
  · simp [castNative, nativeDoubleInt, nativeRho, giComplex, Matrix.kroneckerMap_apply,
      Complex.mul_im]
    have : ((rhoEntry g u.1 v.1).1 : ℝ) * (rhoEntry g u.2 v.2).2 -
        ((rhoEntry g u.1 v.1).2 : ℝ) * (rhoEntry g u.2 v.2).1 = 0 := by exact_mod_cast hz
    linarith

/-- Four times the native character projector on the sign label `s`. -/
def nativeFourSector (s : Mask 2) : NativeIntMat :=
  (1 + signInt (s 0) • nativeDoubleInt (unitQ 0)) * (1 + signInt (s 1) • nativeDoubleInt (unitQ 1))

/-- The exact integer certificate: `N_s² = 4 N_s`, `N_s` symmetric, `tr N_s = 4`, and
`ρ̄(g) ⊗ ρ(g) · N_s = χ_{ℓ s}(g) N_s` for every `g ∈ Q₈`. -/
theorem native_sector_certificate :
    (∀ (s : Mask 2) (uv : NativeIndex × NativeIndex),
      (nativeFourSector s * nativeFourSector s) uv.1 uv.2 = 4 * nativeFourSector s uv.1 uv.2) ∧
    (∀ (s : Mask 2) (uv : NativeIndex × NativeIndex),
      nativeFourSector s uv.2 uv.1 = nativeFourSector s uv.1 uv.2) ∧
    (∀ s : Mask 2, (nativeFourSector s).trace = 4) ∧
    (∀ (s : Mask 2) (g : Q) (uv : NativeIndex × NativeIndex),
      (nativeDoubleInt g * nativeFourSector s) uv.1 uv.2 =
        lin (ℓ s) g * nativeFourSector s uv.1 uv.2) ∧
    (∀ uv : NativeIndex × NativeIndex,
      (∑ s : Mask 2, nativeFourSector s) uv.1 uv.2 = 4 * (1 : NativeIntMat) uv.1 uv.2) := by
  decide +kernel

private theorem castNative_mul (A B : NativeIntMat) :
    castNative (A * B) = castNative A * castNative B := by
  ext u v
  simp [castNative, Matrix.mul_apply]

private theorem castNative_zsmul (a : ℤ) (A : NativeIntMat) :
    castNative (a • A) = (a : ℂ) • castNative A := by
  ext u v
  simp only [castNative, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom,
    Int.cast_mul]

/-- The native rank-one projection of the label `s`. -/
def nativeProjection (s : Mask 2) : Mat NativeIndex :=
  (1 / 4 : ℂ) • castNative (nativeFourSector s)

theorem nativeProjection_hermitian (s : Mask 2) :
    (nativeProjection s)ᴴ = nativeProjection s := by
  ext u v
  simp [nativeProjection, castNative, Matrix.conjTranspose_apply,
    native_sector_certificate.2.1 s (u, v)]

theorem nativeProjection_idempotent (s : Mask 2) :
    nativeProjection s * nativeProjection s = nativeProjection s := by
  have h : nativeFourSector s * nativeFourSector s = (4 : ℤ) • nativeFourSector s := by
    ext u v
    simpa [Matrix.smul_apply] using native_sector_certificate.1 s (u, v)
  unfold nativeProjection
  rw [smul_mul_smul_comm, ← castNative_mul, h, castNative_zsmul, smul_smul]
  norm_num

theorem nativeProjection_trace (s : Mask 2) : tr (nativeProjection s) = 1 := by
  unfold nativeProjection tr
  rw [Matrix.trace_smul]
  have h : (castNative (nativeFourSector s)).trace = ((nativeFourSector s).trace : ℂ) := by
    simp [castNative, Matrix.trace]
  rw [h, native_sector_certificate.2.2.1 s]
  norm_num

/-- The native sectors resolve the identity of `ℂ² ⊗ ℂ²`. -/
theorem nativeProjection_total : (∑ s : Mask 2, nativeProjection s) = 1 := by
  have h : (∑ s : Mask 2, nativeFourSector s) = (4 : ℤ) • (1 : NativeIntMat) := by
    ext u v
    simpa [Matrix.smul_apply] using native_sector_certificate.2.2.2.2 (u, v)
  have hc : castNative (∑ s : Mask 2, nativeFourSector s) =
      ∑ s : Mask 2, castNative (nativeFourSector s) := by
    ext u v
    simp [castNative, Matrix.sum_apply]
  unfold nativeProjection
  rw [← Finset.smul_sum, ← hc, h, castNative_zsmul]
  ext u v
  simp [castNative, Matrix.one_apply]

/-- `ρ̄(g) ⊗ ρ(g)` acts on the native sector `s` by `χ_{ℓ s}(g)`. -/
theorem native_fusion_eigen (s : Mask 2) (g : Q) :
    ((nativeRho g).map (starRingEnd ℂ) ⊗ₖ nativeRho g) * nativeProjection s =
      ((lin (ℓ s) g : ℤ) : ℂ) • nativeProjection s := by
  have h : nativeDoubleInt g * nativeFourSector s = lin (ℓ s) g • nativeFourSector s := by
    ext u v
    simpa [Matrix.smul_apply] using native_sector_certificate.2.2.2.1 s g (u, v)
  rw [← nativeDouble_tensor, nativeProjection, mul_smul_comm, ← castNative_mul, h,
    castNative_zsmul, smul_comm]

/-! ### The cube side for every element of `Q₈` -/

/-- The doubled cube word read by `g`: `1 ↦ ∅`, `i ↦ {0}`, `j ↦ {1}`, `k ↦ {0, 1}`,
the sign `g ↦ −g` being invisible to the doubled (conjugate-square) word. -/
def cubeMask (g : Q) : Mask 2 := ![decide (g.val % 2 = 1), decide (g.val % 4 ≥ 2)]

theorem cubeMask_char : ∀ (s : Mask 2) (g : Q),
    (∏ i : Fin 2, if cubeMask g i then signInt (s i) else 1) = lin (ℓ s) g := by
  decide +kernel

theorem chi_cubeMask (s : Mask 2) (g : Q) :
    chi (cubeMask g) s = ((lin (ℓ s) g : ℤ) : ℝ) := by
  rw [← cubeMask_char s g, chi]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp [sign_eq_signInt]

/-- The doubled cube word of `g`. -/
abbrev cubeDouble (g : Q) : Mat (Index 2 × Index 2) :=
  word (doubled (balancedCube 2) (balancedCube 2)) (cubeMask g)

theorem cube_fusion_eigen (s : Mask 2) (g : Q) :
    cubeDouble g * P s = ((lin (ℓ s) g : ℤ) : ℝ) • P s := by
  rw [word_mul_joint, chi_cubeMask]

theorem cube_sector_trace (s : Mask 2) : tr (P s) = 4 := by
  rw [tr_joint_doubled _ _ (cube_wordTraceless 2), index_card]
  norm_num [scale]

/-- **The native–cube fusion join.** For each of the four sign labels `s` (the four
`1`-dimensional representations `ℓ s` of `Q₈`):
* the native conjugate square `ρ̄ ⊗ ρ` on `ℂ² ⊗ ℂ²` has a rank-one projection `Π_s`
  (Hermitian, idempotent, trace `1`, the four resolving the identity) on which `ρ̄(g) ⊗ ρ(g)`
  acts by `χ_{ℓ s}(g)` for every `g ∈ Q₈`;
* the doubled cube has the sign projection `P_s` with the same character for every `g` but
  trace `4`: the cube carrier `Index 2` (dimension `4`) carries `ρ` with multiplicity `2`, so each
  doubled sector has multiplicity `2 · 2 = 4`.
The characters agree; the carrier dimensions do not, and are not identified. -/
theorem native_cube_fusion_join (s : Mask 2) :
    (nativeProjection s)ᴴ = nativeProjection s ∧
    nativeProjection s * nativeProjection s = nativeProjection s ∧
    tr (nativeProjection s) = 1 ∧ tr (P s) = 4 ∧
    ∀ g : Q,
      ((nativeRho g).map (starRingEnd ℂ) ⊗ₖ nativeRho g) * nativeProjection s =
          ((lin (ℓ s) g : ℤ) : ℂ) • nativeProjection s ∧
        cubeDouble g * P s = ((lin (ℓ s) g : ℤ) : ℝ) • P s :=
  ⟨nativeProjection_hermitian s, nativeProjection_idempotent s, nativeProjection_trace s,
    cube_sector_trace s, fun g => ⟨native_fusion_eigen s g, cube_fusion_eigen s g⟩⟩

end
end Obelisk.Substrate.CliffordSign.NativeJoin
