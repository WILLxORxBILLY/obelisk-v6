import Init

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/FoldKernel.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a heat law: the fold kernel. -/

/-! Equal-half cone, sealed native heat clock. Indices are zero based. A missing
neighbor contributes zero flux. The array is the symmetric extension of the
triangular address table. No conclusion about arbitrary mesh size is assumed. -/
namespace Obelisk

def foldNext {n : Nat} (i : Fin (n+1)) : Fin (n+1) := ⟨min (i.val+1) n, by omega⟩
def foldPrev {n : Nat} (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1, by omega⟩
def foldQ {n : Nat} (i : Fin (n+1)) : Rat := 1 / (2*(i.val : Rat)+1)

abbrev FoldPattern (n : Nat) := Fin (n+1) → Fin (n+1) → Rat

/-- Exterior and mirrored interior heat derivatives on one lifted address.
On the diagonal each half-cell has half the ring volume and two allowed faces. -/
def foldHeatRows {n : Nat} (f : FoldPattern n) (i j : Fin (n+1)) : Rat × Rat :=
  let a := f i j
  let u := f (foldNext i) j - a
  let d := f (foldPrev i) j - a
  let v := f i (foldNext j) - a
  let w := f i (foldPrev j) - a
  if i = j then (2*((1+foldQ i)*u+w), 2*(u+(1-foldQ j)*w))
  else ((1+foldQ i)*u+(1-foldQ i)*d+v+w, u+d+(1+foldQ j)*v+(1-foldQ j)*w)

/-- The two projected residuals vanish together exactly when the heat rows
agree. w is the normalized volume share of the first site. -/
theorem fold_hidden_zero_iff (u v w : Rat) :
    (u - (w*u+(1-w)*v) = 0 ∧ v - (w*u+(1-w)*v) = 0) ↔ u = v := by
  constructor
  · rintro ⟨h,k⟩; grind
  · rintro rfl; constructor <;> grind

/-- The row action of the clamped difference matrix A. -/
def foldRowAction {n : Nat} (f : FoldPattern n) (i j : Fin (n+1)) : Rat :=
  foldQ i * (f (foldNext i) j - f (foldPrev i) j)

/-- The equal-half leakage kernel on a finite triangle is the intersection of
AF = F Aᵀ on the symmetric square and the diagonal second-difference constraints. -/
theorem fold_kernel_reduction {n : Nat} (f : FoldPattern n) (symm : ∀ i j, f i j = f j i) :
    (∀ i j, j ≤ i → (foldHeatRows f i j).1 = (foldHeatRows f i j).2) ↔
    (∀ i j, foldRowAction f i j = foldRowAction f j i) ∧
    (∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i) := by
  have off (i j : Fin (n+1)) (hne : i ≠ j) :
      (foldHeatRows f i j).1 = (foldHeatRows f i j).2 ↔
      foldRowAction f i j = foldRowAction f j i := by
    simp [foldHeatRows, hne, foldRowAction]
    rw [symm (foldNext j) i, symm (foldPrev j) i]
    constructor <;> intro h <;> grind
  have diag (i : Fin (n+1)) :
      (foldHeatRows f i i).1 = (foldHeatRows f i i).2 ↔
      f (foldNext i) i + f i (foldPrev i) = 2*f i i := by
    have pos : (0 : Rat) < 2*(i.val : Rat)+1 := by
      have h : (0 : Rat) ≤ (i.val : Rat) := by exact_mod_cast Nat.zero_le i.val
      grind
    have hq : foldQ i ≠ 0 := by
      unfold foldQ; grind
    simp [foldHeatRows]
    constructor <;> intro h <;> grind
  constructor
  · intro safe
    constructor
    · intro i j
      by_cases e : i = j
      · subst j; rfl
      · by_cases le : j ≤ i
        · exact (off i j e).mp (safe i j le)
        · exact ((off j i (Ne.symm e)).mp (safe j i (by omega))).symm
    · intro i; exact (diag i).mp (safe i i (by omega))
  · rintro ⟨comm, d⟩ i j _
    by_cases e : i = j
    · subst j; exact (diag i).mpr (d i)
    · exact (off i j e).mpr (comm i j)

/-- p_k(A) applied to a first row. The endpoint relation will impose p_{n+1}=p_n
when the grid has n+1 indices. -/
def foldBesselRow {n : Nat} (g : Fin (n+1) → Rat) : Nat → Fin (n+1) → Rat
  | 0 => g
  | 1 => fun j => g j + foldQ j * (g (foldNext j) - g (foldPrev j))
  | k+2 => fun j => foldBesselRow g k j + (2*(k : Rat)+3)*foldQ j *
      (foldBesselRow g (k+1) (foldNext j) - foldBesselRow g (k+1) (foldPrev j))

/-- The cyclic reduction in operator form. Every safe finite array is
reconstructed from its first row by the Bessel recurrence, up to and including
the clamped right boundary where the last two generated rows coincide. -/
theorem fold_safe_bessel_rows {n : Nat} (f : FoldPattern n) (symm : ∀ i j, f i j = f j i)
    (safe : ∀ i j, j ≤ i → (foldHeatRows f i j).1 = (foldHeatRows f i j).2) :
    ∀ k, k ≤ n+1 → ∀ j, foldBesselRow (f 0) k j = f ⟨min k n, by omega⟩ j := by
  have comm := ((fold_kernel_reduction f symm).mp safe).1
  have move (i j : Fin (n+1)) :
      f (foldNext i) j = f (foldPrev i) j + (2*(i.val : Rat)+1)*foldQ j *
        (f i (foldNext j) - f i (foldPrev j)) := by
    have h := comm i j
    simp only [foldRowAction] at h
    rw [symm (foldNext j) i, symm (foldPrev j) i] at h
    have pos : (0 : Rat) < 2*(i.val : Rat)+1 := by
      have h : (0 : Rat) ≤ (i.val : Rat) := by exact_mod_cast Nat.zero_le i.val
      grind
    have inv : (2*(i.val : Rat)+1)*foldQ i = 1 := by unfold foldQ; grind
    grind
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro bound j
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        have m := move 0 j
        simp [foldBesselRow, foldNext, foldPrev] at m ⊢
        grind
      | succ k =>
        have fit : k+1 ≤ n := by omega
        let i : Fin (n+1) := ⟨k+1, by omega⟩
        have m := move i j
        have prev : foldPrev i = ⟨min k n, by omega⟩ := by apply Fin.ext; simp [i,foldPrev]; omega
        have curr : i = ⟨min (k+1) n, by omega⟩ := by apply Fin.ext; simp [i]; omega
        have next : foldNext i = ⟨min (k+2) n, by omega⟩ := rfl
        rw [prev,next] at m
        simp only [foldBesselRow]
        rw [ih k (by omega) (by omega), ih (k+1) (by omega) (by omega),
            ih (k+1) (by omega) (by omega), ← curr]
        change _ = f ⟨min (k+2) n, _⟩ j
        have val : (i.val : Rat) = (k : Rat)+1 := by simp [i]
        rw [val] at m
        grind

/-- Historical statement name. EqualHalfGrid proves it for every n+1 ≥ 2 bins. -/
def equalHalfFoldKernelConjecture : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ f : FoldPattern n, (∀ i j, f i j = f j i) →
    (∀ i j, j ≤ i → (foldHeatRows f i j).1 = (foldHeatRows f i j).2) →
    ∃ c : Rat, ∀ i j, f i j = c

/-- It suffices to force the first row to be constant among arrays satisfying
the reduced finite equations. Every generated Bessel row then stays constant. -/
theorem fold_conjecture_iff_first_row : equalHalfFoldKernelConjecture ↔
    ∀ (n : Nat), 1 ≤ n → ∀ f : FoldPattern n, (∀ i j, f i j = f j i) →
      (∀ i j, foldRowAction f i j = foldRowAction f j i) →
      (∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i) →
      ∃ c : Rat, ∀ j, f 0 j = c := by
  constructor
  · intro h n hn f symm comm diag
    obtain ⟨c, hc⟩ := h n hn f symm ((fold_kernel_reduction f symm).mpr ⟨comm, diag⟩)
    exact ⟨c, hc 0⟩
  · intro h n hn f symm safe
    have ⟨comm, diag⟩ := (fold_kernel_reduction f symm).mp safe
    obtain ⟨c, hc⟩ := h n hn f symm comm diag
    have constant (k : Nat) (j : Fin (n+1)) : foldBesselRow (f 0) k j = c := by
      induction k using Nat.strongRecOn generalizing j with
      | ind k ih =>
        cases k with
        | zero => exact hc j
        | succ k =>
          cases k with
          | zero => simp [foldBesselRow, hc]; grind
          | succ k =>
            simp only [foldBesselRow]
            rw [ih k (by omega), ih (k+1) (by omega), ih (k+1) (by omega)]
            grind
    refine ⟨c, fun i j => ?_⟩
    have row := fold_safe_bessel_rows f symm safe i.val (by omega) j
    have ix : (⟨min i.val n, by omega⟩ : Fin (n+1)) = i := by apply Fin.ext; simp; omega
    rw [ix] at row
    exact row.symm.trans (constant i.val j)

end Obelisk
