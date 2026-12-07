import Mathlib
import ObeliskV6.Analysis.V1.StokesCone
import ObeliskV6.Analysis.V1.FoldClosure

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FoldBridge.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #225, continuation).

# A fold of amounts and the two by two tables: three obstructions

Agent-written (the worker session on branch `claude/stokes-hermitian-cone-c382c2`), 2026-11-14
UTC, **tracker #225**. Report: `records/runs/20261114-stokes-fold-breakthrough/FOLD-INFORMATION-MAP.md`;
build notes: `records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md`. Outside the build
root (not imported by `Obelisk.lean`); checked standalone against the main checkout's existing
build. It imports `Obelisk.StokesCone` (for `stokesJ`) and `Obelisk.FoldClosure` (for `push`),
both outside the build root, and changes no existing module.

**What is encoded, and what is not.** Every definition below is an agent's encoding. A "density"
is a function from a finite set of places to the reals; a "fold" is `FoldClosure.push`; a "table"
is a two by two complex matrix, written with total `S0` and arrow `(S1, S2, S3)` as
`StokesCone.stokesJ`. Nothing here gives a meaning to A, to the 45° angle, to departure, to
activation, to L3 or to V, and nothing says that any density, fold or table is an object of the
theory. These are statements of linear algebra. They are not evidence for any physical reading.

## What is proved (plain words)

* **Part A (`row_zero_of_diag_zero`, `no_coherence`).** Take any rule that turns a density on a
  finite set of places into a square table indexed by those places, such that (i) the rule
  respects sums and scalings of densities, (ii) a density with no negative amount gives a table
  with no negative value, and (iii) the table's diagonal is the density. Then every off-diagonal
  entry is zero, for every density. So an off-diagonal part cannot be a mixture-respecting
  function of the amounts: it is either extra data or a rule that does not respect mixtures.
* **Part B (`reading_factors_iff`).** Attach a table `K x` to each place and read a density as
  the sum of its amounts times those tables. That reading is a function of the folded density
  exactly when `K` is the same at any two places the fold lays on one another.
* **Part C (`blochDiag`, `transposeAvg`, `TwoPositive`, `omega_posSemidef`, `blochDiag_bounds`,
  `blur_bound`, `transposeAvg_not_twoPositive`, and the small facts beside them).** "Average a
  table with its transpose" keeps the total, keeps "no negative value", gives the same result
  applied twice, and drops exactly the arrow's second component `S2`: its fibres on the ball of
  arrows are parallel chords, two points on the sphere, which is the shape of a fold of a solid
  onto a disc. It fails the two-copy test (it is not two-positive, hence not completely
  positive). More generally a map that scales the arrow's three components by `l1, l2, l3` and
  passes the two-copy test has `|l1 + l2| ≤ 1 + l3` and `|l1 − l2| ≤ 1 − l3`; so if it drops one
  component (`l2 = 0`) the other two obey `|l1| + |l3| ≤ 1`: they cannot both be kept whole.

## What is not established

That any of these maps is a law, a fold or a reading of the theory; the converse of
`blochDiag_bounds` (that the two inequalities are enough for complete positivity: true, by the
eigenvalues of the block matrix, but not proved here); the classification of all folds of the
ball (by hand in the report); anything continuous; any dynamics.
-/

namespace ObeliskV1.FoldBridge

open Matrix ObeliskV1.StokesCone ObeliskV1.FoldClosure
open scoped ComplexOrder

noncomputable section

/-! ## Part A: no off-diagonal part from a density -/

/-- A table with no negative value and a zero on its diagonal has zeros along that row. -/
theorem row_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {i : ι} (hi : A i i = 0) (j : ι) : A i j = 0 := by
  have hB : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix _
  have hdet := hB.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : A j i = star (A i j) := (hA.1.apply j i).symm
  rw [hi, hji, zero_mul, zero_sub] at hdet
  have hn : A i j * star (A i j) = ((Complex.normSq (A i j) : ℝ) : ℂ) := Complex.mul_conj _
  rw [hn, ← Complex.ofReal_neg, Complex.zero_le_real] at hdet
  have h0 : Complex.normSq (A i j) = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg _)
  exact Complex.normSq_eq_zero.1 h0

/-- **No off-diagonal part from a density.** A rule from densities to square tables that respects
sums and scalings, sends densities with no negative amount to tables with no negative value, and
puts the density on the diagonal, gives a diagonal table for every density. -/
theorem no_coherence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℂ)
    (hpos : ∀ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) → (M ρ).PosSemidef)
    (hdiag : ∀ (ρ : ι → ℝ) (i : ι), M ρ i i = (ρ i : ℂ)) (ρ : ι → ℝ) :
    M ρ = Matrix.diagonal fun i => (ρ i : ℂ) := by
  have hbasis : ∀ k i j, i ≠ j → M (Pi.single k (1 : ℝ)) i j = 0 := by
    intro k i j hij
    have hk : (M (Pi.single k (1 : ℝ))).PosSemidef :=
      hpos _ (fun l => by by_cases h : l = k <;> simp [h])
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
      have hjj : M (Pi.single k (1 : ℝ)) j j = 0 := by
        rw [hdiag]; simp [hjk]
      have hz := row_zero_of_diag_zero hk hjj i
      have h2 := hk.1.apply i j
      rw [← h2, hz, star_zero]
    · have hii : M (Pi.single k (1 : ℝ)) i i = 0 := by
        rw [hdiag]; simp [hik]
      exact row_zero_of_diag_zero hk hii j
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hdiag, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hρ : ρ = ∑ k, ρ k • (Pi.single k (1 : ℝ) : ι → ℝ) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hρ, map_sum]
    simp only [map_smul]
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply, hbasis k i j hij, smul_zero]

/-! ## Part B: when a reading is a function of the folded density -/

/-- **A reading uses only the fold exactly when its table is the same along every fibre.** -/
theorem reading_factors_iff {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y} (hf : Function.Surjective f) (K : X → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ Kt : Y → Matrix (Fin 2) (Fin 2) ℂ,
        ∀ ρ : X → ℝ, ∑ x, (ρ x : ℂ) • K x = ∑ y, ((push f ρ y : ℝ) : ℂ) • Kt y)
      ↔ ∀ x x', f x = f x' → K x = K x' := by
  constructor
  · rintro ⟨Kt, h⟩ x x' hxx'
    have key : ∀ x, K x = Kt (f x) := by
      intro x
      have hx := h (Pi.single x (1 : ℝ))
      have hl : ∑ x', ((Pi.single x (1 : ℝ) : X → ℝ) x' : ℂ) • K x' = K x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      have hp : ∀ y, push f (Pi.single x (1 : ℝ)) y = if f x = y then 1 else 0 := by
        intro y
        unfold push
        rw [Finset.sum_filter, Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      have hr : ∑ y, ((push f (Pi.single x (1 : ℝ)) y : ℝ) : ℂ) • Kt y = Kt (f x) := by
        rw [Finset.sum_eq_single (f x)]
        · rw [hp]; simp
        · intro b _ hb; rw [hp]; simp [Ne.symm hb]
        · intro hx'; exact absurd (Finset.mem_univ (f x)) hx'
      rw [hl, hr] at hx
      exact hx
    rw [key x, key x', hxx']
  · intro hK
    refine ⟨fun y => K (Function.surjInv hf y), fun ρ => ?_⟩
    have hKs : ∀ x, K (Function.surjInv hf (f x)) = K x :=
      fun x => hK _ _ (Function.surjInv_eq hf (f x))
    rw [← Finset.sum_fiberwise Finset.univ f (fun x => (ρ x : ℂ) • K x)]
    apply Finset.sum_congr rfl
    intro y _
    unfold push
    rw [Complex.ofReal_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← (Finset.mem_filter.1 hx).2]
    simp only [hKs]

/-! ## Part C: the matrix fold with the shape of the geometric fold fails the two-copy test -/

/-- ADDED candidate encoding, adopts nothing. The map on two by two matrices that keeps the total
and scales the arrow's three components by `l1`, `l2`, `l3`. -/
def blochDiag (l1 l2 l3 : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(A 0 0 + A 1 1) / 2 + l3 * ((A 0 0 - A 1 1) / 2),
     l1 * ((A 0 1 + A 1 0) / 2) + l2 * ((A 0 1 - A 1 0) / 2);
     l1 * ((A 0 1 + A 1 0) / 2) - l2 * ((A 0 1 - A 1 0) / 2),
     (A 0 0 + A 1 1) / 2 - l3 * ((A 0 0 - A 1 1) / 2)]

/-- On a table with total `S0` and arrow `(S1, S2, S3)` it gives total `S0` and arrow
`(l1 S1, l2 S2, l3 S3)`. -/
theorem blochDiag_stokesJ (l1 l2 l3 S0 S1 S2 S3 : ℝ) :
    blochDiag l1 l2 l3 (stokesJ S0 S1 S2 S3) = stokesJ S0 (l1 * S1) (l2 * S2) (l3 * S3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochDiag, stokesJ] <;> ring

/-- ADDED candidate encoding, adopts nothing. The average of a matrix with its transpose. -/
def transposeAvg (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (A + Aᵀ)

theorem transposeAvg_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : transposeAvg A = blochDiag 1 0 1 A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transposeAvg, blochDiag, Matrix.transpose_apply] <;> ring

/-- It drops exactly the arrow's second component. -/
theorem transposeAvg_stokesJ (S0 S1 S2 S3 : ℝ) :
    transposeAvg (stokesJ S0 S1 S2 S3) = stokesJ S0 S1 0 S3 := by
  rw [transposeAvg_eq, blochDiag_stokesJ, one_mul, zero_mul, one_mul]

/-- Applied twice it is the same as applied once. -/
theorem transposeAvg_idem (A : Matrix (Fin 2) (Fin 2) ℂ) :
    transposeAvg (transposeAvg A) = transposeAvg A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transposeAvg, Matrix.transpose_apply] <;> ring

/-- It keeps the total. -/
theorem transposeAvg_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (transposeAvg A).trace = A.trace := by
  simp [transposeAvg, Matrix.trace_fin_two]
  ring

/-- It keeps "no negative value". -/
theorem transposeAvg_posSemidef {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    (transposeAvg A).PosSemidef := by
  unfold transposeAvg
  have h2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.2 (by norm_num)
  exact (hA.add hA.transpose).smul h2

/-- ADDED candidate encoding, adopts nothing. The two-copy test (two-positivity): the map,
applied to each block of a two by two block matrix with no negative value, gives a block matrix
with no negative value. Every completely positive map passes it. -/
def TwoPositive (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ A B C D : Matrix (Fin 2) (Fin 2) ℂ, (Matrix.fromBlocks A B C D).PosSemidef →
    (Matrix.fromBlocks (Φ A) (Φ B) (Φ C) (Φ D)).PosSemidef

/-- The four matrices with a single entry one. -/
def E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
def E11 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The quadratic form of the block matrix of the four units, at a real vector. -/
theorem omega_form (x : Fin 2 ⊕ Fin 2 → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks E00 E01 E10 E11 *ᵥ x)
      = ((Complex.normSq (x (Sum.inl 0) + x (Sum.inr 1)) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      E00, E01, E10, E11, Complex.normSq_apply] <;> ring

/-- The block matrix of the four units has no negative value. -/
theorem omega_posSemidef : (Matrix.fromBlocks E00 E01 E10 E11).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks, E00, E01, E10, E11, Matrix.conjTranspose_apply]
  · rw [omega_form, Complex.zero_le_real]
    exact Complex.normSq_nonneg _

/-- The quadratic form of the image block matrix at the real vector `(a, b, c, d)`. -/
theorem image_form (l1 l2 l3 a b c d : ℝ) :
    star (Sum.elim ![(a : ℂ), (b : ℂ)] ![(c : ℂ), (d : ℂ)]) ⬝ᵥ
        (Matrix.fromBlocks (blochDiag l1 l2 l3 E00) (blochDiag l1 l2 l3 E01)
            (blochDiag l1 l2 l3 E10) (blochDiag l1 l2 l3 E11) *ᵥ
          Sum.elim ![(a : ℂ), (b : ℂ)] ![(c : ℂ), (d : ℂ)])
      = (((1 + l3) / 2 * (a ^ 2 + d ^ 2) + (1 - l3) / 2 * (b ^ 2 + c ^ 2)
            + (l1 + l2) * a * d + (l1 - l2) * b * c : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      blochDiag, E00, E01, E10, E11, pow_two]
  ring

/-- **The two-copy bounds.** A map that scales the arrow's components by `l1, l2, l3` and passes
the two-copy test has `|l1 + l2| ≤ 1 + l3` and `|l1 − l2| ≤ 1 − l3`. -/
theorem blochDiag_bounds {l1 l2 l3 : ℝ} (h : TwoPositive (blochDiag l1 l2 l3)) :
    |l1 + l2| ≤ 1 + l3 ∧ |l1 - l2| ≤ 1 - l3 := by
  have hC := (posSemidef_iff_dotProduct_mulVec.1 (h E00 E01 E10 E11 omega_posSemidef)).2
  have h1 := hC (Sum.elim ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)])
  have h2 := hC (Sum.elim ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] ![((0 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)])
  have h3 := hC (Sum.elim ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)])
  have h4 := hC (Sum.elim ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] ![((-1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)])
  rw [image_form, Complex.zero_le_real] at h1 h2 h3 h4
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

/-- **Dropping one component blurs the other two.** If the second component is dropped and the
map passes the two-copy test, the other two scalings obey `|l1| + |l3| ≤ 1`. -/
theorem blur_bound {l1 l3 : ℝ} (h : TwoPositive (blochDiag l1 0 l3)) : |l1| + |l3| ≤ 1 := by
  obtain ⟨h1, h2⟩ := blochDiag_bounds h
  rw [add_zero] at h1
  rw [sub_zero] at h2
  rcases abs_cases l3 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- **The fold-shaped map fails the two-copy test.** Averaging with the transpose is not
two-positive, hence not completely positive. -/
theorem transposeAvg_not_twoPositive : ¬ TwoPositive transposeAvg := by
  intro h
  have h' : TwoPositive (blochDiag 1 0 1) := by
    intro A B C D hABCD
    have := h A B C D hABCD
    rwa [transposeAvg_eq, transposeAvg_eq, transposeAvg_eq, transposeAvg_eq] at this
  have := blur_bound h'
  norm_num at this

end

end ObeliskV1.FoldBridge

#print axioms ObeliskV1.FoldBridge.row_zero_of_diag_zero
#print axioms ObeliskV1.FoldBridge.no_coherence
#print axioms ObeliskV1.FoldBridge.reading_factors_iff
#print axioms ObeliskV1.FoldBridge.blochDiag_stokesJ
#print axioms ObeliskV1.FoldBridge.transposeAvg_eq
#print axioms ObeliskV1.FoldBridge.transposeAvg_stokesJ
#print axioms ObeliskV1.FoldBridge.transposeAvg_idem
#print axioms ObeliskV1.FoldBridge.transposeAvg_trace
#print axioms ObeliskV1.FoldBridge.transposeAvg_posSemidef
#print axioms ObeliskV1.FoldBridge.omega_form
#print axioms ObeliskV1.FoldBridge.omega_posSemidef
#print axioms ObeliskV1.FoldBridge.image_form
#print axioms ObeliskV1.FoldBridge.blochDiag_bounds
#print axioms ObeliskV1.FoldBridge.blur_bound
#print axioms ObeliskV1.FoldBridge.transposeAvg_not_twoPositive
