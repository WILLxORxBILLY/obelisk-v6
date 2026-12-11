import Mathlib
import Obelisk.Readings.CliffordCube
import ObeliskV6.Analysis.Substrate.CliffordCarrier

/-!
# Explicit finite cube Clifford matrices and bridge to `Obelisk.Readings.CliffordCube`

Mathlib + `Obelisk.Readings.CliffordCube`.

**The stated choice.** Realizes `BalancedData n (Index n)` on the recursive sum index
`Index 0 = Unit`, `Index (n + 1) = Index n ⊕ Index n` (`Fintype.card (Index n) = 2 ^ n`) by the
signed block recursion `cube (n + 1) x = fromBlocks (cube n (tail x)) (x 0 • 1) (x 0 • 1) (-cube n (tail x))`
and entrywise real-to-complex inclusion (`balancedCube`).

Proves that under `wordEquiv : Obelisk.CliffordCube.Word n ≃ Index n`, `realMatrix` implements
the exact signed cube operator `Obelisk.CliffordCube.action` (`action_bridge`). No external
Clifford-algebra existence assumption is used.
-/

namespace Obelisk.Substrate.CliffordCarrier.Cube

open Matrix
open scoped BigOperators

noncomputable section

@[reducible] def Index : Nat → Type
  | 0 => Unit
  | n + 1 => Index n ⊕ Index n

instance indexFintype : (n : Nat) → Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeSum (Index n) (Index n) (indexFintype n) (indexFintype n)

instance indexDecidableEq : (n : Nat) → DecidableEq (Index n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqSum (Index n) (Index n) (indexDecidableEq n) (indexDecidableEq n)

instance indexNonempty : (n : Nat) → Nonempty (Index n)
  | 0 => ⟨()⟩
  | n + 1 => @ Nonempty.intro _ (Sum.inl (Classical.choice (indexNonempty n)))

theorem index_card (n : Nat) : Fintype.card (Index n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Index n ⊕ Index n) = 2 ^ (n + 1)
    rw [Fintype.card_sum, ih, pow_succ]
    omega

/-- The exact recursive block law, over either real or complex coefficients. -/
def cube {R : Type*} [CommRing R] : (n : Nat) → (Fin n → R) → Matrix (Index n) (Index n) R
  | 0, _ => 0
  | n + 1, x =>
      Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1)
        (x 0 • 1) (-cube n (Fin.tail x))

theorem cube_add {R : Type*} [CommRing R] (n : Nat) (x y : Fin n → R) :
    cube n (x + y) = cube n x + cube n y := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
    change Matrix.fromBlocks (cube n (Fin.tail (x + y))) ((x + y) 0 • 1)
        ((x + y) 0 • 1) (-cube n (Fin.tail (x + y))) =
      Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1) (x 0 • 1) (-cube n (Fin.tail x)) +
        Matrix.fromBlocks (cube n (Fin.tail y)) (y 0 • 1) (y 0 • 1) (-cube n (Fin.tail y))
    rw [Matrix.fromBlocks_add, ht, ih]
    simp [Pi.add_apply, add_smul, add_comm]

theorem cube_smul {R : Type*} [CommRing R] (n : Nat) (a : R) (x : Fin n → R) :
    cube n (a • x) = a • cube n x := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have ht : Fin.tail (a • x) = a • Fin.tail x := rfl
    change Matrix.fromBlocks (cube n (Fin.tail (a • x))) ((a • x) 0 • 1)
        ((a • x) 0 • 1) (-cube n (Fin.tail (a • x))) =
      a • Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1) (x 0 • 1) (-cube n (Fin.tail x))
    rw [Matrix.fromBlocks_smul, ht, ih]
    simp [Pi.smul_apply, smul_eq_mul, smul_smul, smul_neg]

theorem cube_square {R : Type*} [CommRing R] (n : Nat) (x : Fin n → R) :
    cube n x * cube n x = (∑ i, x i * x i) • (1 : Matrix (Index n) (Index n) R) := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1) (x 0 • 1) (-cube n (Fin.tail x)) *
        Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1) (x 0 • 1) (-cube n (Fin.tail x)) =
      (x 0 * x 0 + ∑ i : Fin n, x i.succ * x i.succ) •
        (1 : Matrix (Index n ⊕ Index n) (Index n ⊕ Index n) R)
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, one_mul, mul_one,
      mul_neg, neg_mul, smul_neg, neg_neg, ih (Fin.tail x)]
    have hz : x 0 • cube n (Fin.tail x) + -(x 0 • cube n (Fin.tail x)) = 0 :=
      add_neg_cancel _
    simp only [hz, neg_add_cancel]
    have hsum : (∑ i : Fin n, (Fin.tail x) i * (Fin.tail x) i) • (1 : Matrix (Index n) (Index n) R) +
        (x 0 * x 0) • (1 : Matrix (Index n) (Index n) R) =
      (x 0 * x 0 + ∑ i : Fin n, x i.succ * x i.succ) • (1 : Matrix (Index n) (Index n) R) := by
      rw [← add_smul]
      congr 1
      simp [Fin.tail, add_comm]
    rw [hsum, add_comm ((x 0 * x 0) • _), hsum, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp

theorem cube_transpose {R : Type*} [CommRing R] (n : Nat) (x : Fin n → R) :
    (cube n x)ᵀ = cube n x := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    change (Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1)
      (x 0 • 1) (-cube n (Fin.tail x)))ᵀ =
      Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1)
        (x 0 • 1) (-cube n (Fin.tail x))
    rw [Matrix.fromBlocks_transpose]
    simp [ih]

theorem cube_trace {R : Type*} [CommRing R] (n : Nat) (x : Fin n → R) :
    (cube n x).trace = 0 := by
  induction n with
  | zero => simp [cube]
  | succ n _ =>
    change (∑ i : Index n ⊕ Index n,
      Matrix.fromBlocks (cube n (Fin.tail x)) (x 0 • 1)
        (x 0 • 1) (-cube n (Fin.tail x)) i i) = 0
    simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      Finset.sum_neg_distrib]

def realMatrix (n : Nat) (x : Contrast n) : Matrix (Index n) (Index n) ℝ :=
  cube n x

def complexify {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  A.map Complex.ofReal

def complexMatrix (n : Nat) (x : Contrast n) : Mat (Index n) :=
  complexify (realMatrix n x)

/-- The revised complexification is the real recursion interpreted over C. -/
theorem complexMatrix_eq_cube (n : Nat) (x : Contrast n) :
    complexMatrix n x = cube n (fun i => (x i : ℂ)) := by
  induction n with
  | zero => ext i j; simp [complexMatrix, complexify, realMatrix, cube]
  | succ n ih =>
    change (Matrix.fromBlocks (realMatrix n (Fin.tail x)) (x 0 • 1)
      (x 0 • 1) (-realMatrix n (Fin.tail x))).map Complex.ofReal =
        Matrix.fromBlocks (cube n (fun i => (x i.succ : ℂ))) ((x 0 : ℂ) • 1)
          ((x 0 : ℂ) • 1) (-cube n (fun i => (x i.succ : ℂ)))
    rw [Matrix.fromBlocks_map]
    have h := ih (Fin.tail x)
    change (realMatrix n (Fin.tail x)).map Complex.ofReal =
      cube n (fun i => (x i.succ : ℂ)) at h
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.fromBlocks, Matrix.map_apply, ← h]
    · by_cases hij : i = j <;> simp [Matrix.fromBlocks, Matrix.map_apply, Matrix.one_apply, hij]
    · by_cases hij : i = j <;> simp [Matrix.fromBlocks, Matrix.map_apply, Matrix.one_apply, hij]
    · simp [Matrix.fromBlocks, Matrix.map_apply, ← h]

theorem complexMatrix_add (n : Nat) (x y : Contrast n) :
    complexMatrix n (x + y) = complexMatrix n x + complexMatrix n y := by
  simp only [complexMatrix_eq_cube]
  rw [show (fun i => (((x + y) i : ℝ) : ℂ)) =
    (fun i => (x i : ℂ)) + (fun i => (y i : ℂ)) by ext i; simp]
  exact cube_add n _ _

theorem complexMatrix_smul (n : Nat) (a : ℝ) (x : Contrast n) :
    complexMatrix n (a • x) = a • complexMatrix n x := by
  simp only [complexMatrix_eq_cube]
  rw [show (fun i => (((a • x) i : ℝ) : ℂ)) =
    (a : ℂ) • (fun i => (x i : ℂ)) by ext i; simp]
  rw [cube_smul]
  ext i j
  simp [Complex.real_smul]

theorem complexMatrix_hermitian (n : Nat) (x : Contrast n) :
    (complexMatrix n x)ᴴ = complexMatrix n x := by
  have h := cube_transpose n x
  ext i j
  change star (Complex.ofReal (realMatrix n x j i)) =
    Complex.ofReal (realMatrix n x i j)
  have he := congrFun (congrFun h i) j
  simp [realMatrix] at he
  simpa [he]

theorem complexMatrix_square (n : Nat) (x : Contrast n) :
    complexMatrix n x * complexMatrix n x = dot x x • (1 : Mat (Index n)) := by
  rw [complexMatrix_eq_cube, cube_square]
  ext i j
  simp [dot, Complex.real_smul, Matrix.one_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]

theorem complexMatrix_trace (n : Nat) (x : Contrast n) :
    (complexMatrix n x).trace = 0 := by
  rw [complexMatrix_eq_cube, cube_trace]

def balancedCube (n : Nat) : BalancedData n (Index n) where
  gamma :=
    { toFun := complexMatrix n
      map_add' := complexMatrix_add n
      map_smul' := complexMatrix_smul n }
  hermitian := complexMatrix_hermitian n
  square := complexMatrix_square n
  trace_zero := complexMatrix_trace n

/-- Identify the sum recursion with the existing core's Bool-product word. -/
def wordEquiv : (n : Nat) → Obelisk.CliffordCube.Word n ≃ Index n
  | 0 => Equiv.refl Unit
  | n + 1 =>
    { toFun := fun w => if w.1 then Sum.inr (wordEquiv n w.2)
        else Sum.inl (wordEquiv n w.2)
      invFun := fun w => match w with
        | Sum.inl q => (false, (wordEquiv n).symm q)
        | Sum.inr q => (true, (wordEquiv n).symm q)
      left_inv := by
        intro ⟨b, q⟩
        cases b <;> (dsimp; rw [Equiv.symm_apply_apply])
      right_inv := by
        intro w
        cases w <;> (dsimp; rw [Equiv.apply_symm_apply]) }

@[simp] theorem wordEquiv_false (n : Nat) (w : Obelisk.CliffordCube.Word n) :
    wordEquiv (n+1) (false,w) = Sum.inl (wordEquiv n w) := rfl

@[simp] theorem wordEquiv_true (n : Nat) (w : Obelisk.CliffordCube.Word n) :
    wordEquiv (n+1) (true,w) = Sum.inr (wordEquiv n w) := rfl

/-- Actual action comparison, in the core's existing list-of-weights convention.

Induction splits the vector into its false and true restrictions. The two output blocks
are A f_false + a f_true and a f_false - A f_true, precisely action's defining clauses.
The dependent List.get / Fin.tail transport is localized here for the local build.
-/
theorem action_bridge (v : List ℝ)
    (f : Obelisk.CliffordCube.State ℝ v.length)
    (w : Obelisk.CliffordCube.Word v.length) :
    (realMatrix v.length (fun i => v.get i) *ᵥ
      (fun j => f ((wordEquiv v.length).symm j))) (wordEquiv v.length w) =
        Obelisk.CliffordCube.action v f w := by
  induction v with
  | nil => simp [realMatrix, cube, Obelisk.CliffordCube.action]
  | cons a v ih =>
    obtain ⟨b, w⟩ := w
    let g : Index v.length ⊕ Index v.length → ℝ :=
      fun j => f ((wordEquiv (v.length + 1)).symm j)
    have hf0 : g ∘ Sum.inl =
        fun j => Obelisk.CliffordCube.part f false ((wordEquiv v.length).symm j) := rfl
    have hf1 : g ∘ Sum.inr =
        fun j => Obelisk.CliffordCube.part f true ((wordEquiv v.length).symm j) := rfl
    change (Matrix.fromBlocks (realMatrix v.length (fun i => v.get i))
      (a • 1) (a • 1) (-realMatrix v.length (fun i => v.get i)) *ᵥ g)
      (wordEquiv (v.length + 1) (b, w)) = _
    rw [Matrix.fromBlocks_mulVec]
    cases b
    · change (realMatrix v.length (fun i => v.get i) *ᵥ (g ∘ Sum.inl) +
        (a • (1 : Matrix (Index v.length) (Index v.length) ℝ)) *ᵥ (g ∘ Sum.inr))
        (wordEquiv v.length w) =
          Obelisk.CliffordCube.action v (Obelisk.CliffordCube.part f false) w + a * f (true, w)
      simp only [Pi.add_apply, hf0, hf1, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul, Equiv.symm_apply_apply]
      rw [ih (Obelisk.CliffordCube.part f false) w]
      rfl
    · change ((a • (1 : Matrix (Index v.length) (Index v.length) ℝ)) *ᵥ (g ∘ Sum.inl) +
        (-realMatrix v.length (fun i => v.get i)) *ᵥ (g ∘ Sum.inr))
        (wordEquiv v.length w) =
          a * f (false, w) - Obelisk.CliffordCube.action v (Obelisk.CliffordCube.part f true) w
      simp only [Pi.add_apply, hf0, hf1, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Equiv.symm_apply_apply, sub_eq_add_neg]
      rw [ih (Obelisk.CliffordCube.part f true) w]
      rfl

end
end Obelisk.Substrate.CliffordCarrier.Cube
