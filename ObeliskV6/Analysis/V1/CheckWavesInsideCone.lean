import Mathlib
import ObeliskV6.Analysis.V1.WaveOnLattice
import ObeliskV6.Analysis.V1.FieldReadings
import ObeliskV6.Analysis.V1.SurfaceBook
import ObeliskV6.Analysis.V1.DriftDiffusion
import ObeliskV6.Analysis.V1.MoveKinds
import ObeliskV6.Analysis.V1.RecordSharpenings

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CheckWavesInsideCone.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing. Taken into the proof tree on 2026-11-12 by the Claude Code
session `e13cf057` (tracker #171) from the research session's file `T5_WavesInsideCone.lean`
(tracker #163; pinned copy and SHA-256 in `records/runs/20261112-theorist-check-intake/input/`).
Nothing in the definitions, statements or proofs is changed. The only edits are this note and the
removal of the file's 37 `#print axioms` lines; the axiom report is `check/CheckWavesInsideConeAxioms.lean`.
This module is outside the build root: build it with `lake build ObeliskV1.CheckWavesInsideCone`.

# T5: waves on the lattice, what the outside can learn, and the cone's shape

Agent-written 2026-11-11 (alpha-trion, theorist check), **tracker #163**. Candidate checks kept
outside the theory tree, in `records/runs/20261111-theorist-check/lean/`. Nothing here is adopted
and nothing here is theory text. Built against the library at
`claude/session-e13cf057-20261111` = `c2a9ea2e`. Report: `../T5-waves-inside-cone.md`.

Every `def` below is marked: ADDED candidate encoding, adopts nothing (or a tool only).
-/

namespace ObeliskV1.TheoristCheck.T5

open ObeliskV1 ObeliskV1.WaveOnLattice

noncomputable section

/-! ## 1. The lattice rule and the rectangle increment (C-043) -/

/-- A tool only, ADDED, adopts nothing. The rectangle increment of `φ` over the rectangle with
corners `(i, j)` and `(i', j')`. -/
def rectInc (φ : ℤ → ℤ → ℝ) (i j i' j' : ℤ) : ℝ := φ i' j' - φ i' j - φ i j' + φ i j

/-- The lattice rule at every unit square is the vanishing of the rectangle increment on every
unit square (a relabelling, by definition). -/
theorem latticeRule_iff_unit_rectInc (φ : ℤ → ℤ → ℝ) :
    LatticeRule φ ↔ ∀ i j, rectInc φ i j (i + 1) (j + 1) = 0 := by
  unfold LatticeRule rectInc
  exact forall_congr' fun i => forall_congr' fun j => by constructor <;> intro h <;> linarith

/-- **Three-way equivalence on the whole grid.** The lattice rule at every unit square, the
vanishing of the rectangle increment on every rectangle, and the split `φ = F(i) + G(j)`. -/
theorem lattice_three_way (φ : ℤ → ℤ → ℝ) :
    (LatticeRule φ ↔ ∀ i j i' j', rectInc φ i j i' j' = 0) ∧
      (LatticeRule φ ↔ ∃ F G : ℤ → ℝ, ∀ i j, φ i j = F i + G j) := by
  refine ⟨⟨fun h i j i' j' => ?_, fun h => (latticeRule_iff_unit_rectInc φ).2 fun i j => h _ _ _ _⟩,
    latticeRule_iff_split φ⟩
  obtain ⟨F, G, hs⟩ := (latticeRule_iff_split φ).1 h
  unfold rectInc; rw [hs, hs, hs, hs]; ring

/-- A tool only, ADDED, adopts nothing. The product of the two one-step differences along the
sides of the unit square at `(i, j)`: the other first-level feature. -/
def diffProduct (φ : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := (φ (i + 1) j - φ i j) * (φ i (j + 1) - φ i j)

/-- **The product of differences does not vanish for split fields in general:** `φ = i + j`
obeys the lattice rule, and its product of differences is `1` on every unit square. -/
theorem sum_field_rule_and_product :
    LatticeRule (fun i j => (i : ℝ) + j) ∧ ∀ i j, diffProduct (fun i j => (i : ℝ) + j) i j = 1 := by
  refine ⟨fun i j => by push_cast; ring, fun i j => ?_⟩
  unfold diffProduct; push_cast; ring

/-! ## 1b. The lattice rule on the slice grid's own region (the cone's half-plane) -/

/-- A tool only, ADDED, adopts nothing. The index set of `LinkedPlaces.SliceIx N`, as a predicate
on `ℕ × ℕ`: separation index `i ≤ N`, height index `j < N`, on or outside the cone `N ≤ i + j`. -/
abbrev InSlice (N i j : ℕ) : Prop := i ≤ N ∧ j < N ∧ N ≤ i + j

/-- A tool only. The lattice rule at the unit square with lower corner `(i, j)` (on `ℕ × ℕ`). -/
def RuleAt (φ : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  φ (i + 1) (j + 1) = φ (i + 1) j + φ i (j + 1) - φ i j

/-- A tool only, ADDED, adopts nothing. The lattice rule at every unit square whose four corners
lie in the slice region. (For this region, the corners `(i,j)` and `(i+1,j+1)` in the region put
the other two in it.) -/
def RuleOnSlice (N : ℕ) (φ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, InSlice N i j → InSlice N (i + 1) (j + 1) → RuleAt φ i j

/-- A column strip: unit squares stacked vertically give a vanishing increment over the strip. -/
theorem strip_inc (φ : ℕ → ℕ → ℝ) (i j0 : ℕ) :
    ∀ b : ℕ, (∀ j, j0 ≤ j → j < j0 + b → RuleAt φ i j) →
      φ (i + 1) (j0 + b) - φ (i + 1) j0 - φ i (j0 + b) + φ i j0 = 0 := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro h
    have h1 := ih fun j hj hj' => h j hj (by omega)
    have h2 : RuleAt φ i (j0 + b) := h (j0 + b) (by omega) (by omega)
    unfold RuleAt at h2
    rw [show j0 + (b + 1) = j0 + b + 1 by omega]
    linarith

/-- **Rectangles from unit squares.** If the lattice rule holds on every unit square inside a
rectangle, the rectangle increment vanishes. -/
theorem rect_inc (φ : ℕ → ℕ → ℝ) (i0 j0 : ℕ) :
    ∀ a b : ℕ, (∀ i j, i0 ≤ i → i < i0 + a → j0 ≤ j → j < j0 + b → RuleAt φ i j) →
      φ (i0 + a) (j0 + b) - φ (i0 + a) j0 - φ i0 (j0 + b) + φ i0 j0 = 0 := by
  intro a
  induction a with
  | zero => intro b _; simp
  | succ a ih =>
    intro b h
    have h1 := ih b fun i j hi hi' hj hj' => h i j hi (by omega) hj hj'
    have h2 := strip_inc φ (i0 + a) j0 b fun j hj hj' => h (i0 + a) j (by omega) (by omega) hj hj'
    rw [show i0 + (a + 1) = i0 + a + 1 by omega]
    linarith

/-- **The lattice rule on the slice grid's own region implies the split there.** If the rule holds
on every unit square contained in the region `{i ≤ N, j < N, N ≤ i + j}`, then on the region
`φ(i, j) = φ(i, N-1) + φ(N, j) - φ(N, N-1)`: the field is fixed by its values on the top row and
the outer column, and it splits. -/
theorem slice_explicit {N : ℕ} {φ : ℕ → ℕ → ℝ} (h : RuleOnSlice N φ) {i j : ℕ}
    (hij : InSlice N i j) : φ i j = φ i (N - 1) + φ N j - φ N (N - 1) := by
  obtain ⟨hi, hj, hs⟩ := hij
  have := rect_inc φ i j (N - i) (N - 1 - j) fun i' j' h1 h2 h3 h4 =>
    h i' j' ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
  rw [show i + (N - i) = N by omega, show j + (N - 1 - j) = N - 1 by omega] at this
  linarith

/-- **On the slice region: rule on contained unit squares ⇔ split.** -/
theorem slice_rule_iff_split (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    RuleOnSlice N φ ↔ ∃ F G : ℕ → ℝ, ∀ i j, InSlice N i j → φ i j = F i + G j := by
  constructor
  · intro h
    exact ⟨fun i => φ i (N - 1), fun j => φ N j - φ N (N - 1), fun i j hij => by
      rw [slice_explicit h hij]; ring⟩
  · rintro ⟨F, G, hs⟩ i j h1 h2
    have hA : InSlice N (i + 1) j := ⟨h2.1, h1.2.1, by have := h1.2.2; omega⟩
    have hB : InSlice N i (j + 1) := ⟨h1.1, h2.2.1, by have := h1.2.2; omega⟩
    unfold RuleAt
    rw [hs _ _ h2, hs _ _ hA, hs _ _ hB, hs _ _ h1]; ring

/-- A tool only, ADDED, adopts nothing. A field on the slice grid's labels, extended by zero to
`ℕ × ℕ`. -/
def extend {N : ℕ} (ψ : LinkedPlaces.SliceIx N → ℝ) (i j : ℕ) : ℝ :=
  if h : InSlice N i j then ψ (LinkedPlaces.SliceIx.mk' i j h.1 h.2.1 h.2.2) else 0

/-- **The same on `SliceIx N` itself.** A field on the slice grid's labels that obeys the lattice
rule on every unit square of labels splits as a part in the separation index plus a part in the
height index. -/
theorem sliceIx_split {N : ℕ} (ψ : LinkedPlaces.SliceIx N → ℝ) (h : RuleOnSlice N (extend ψ)) :
    ∃ F G : ℕ → ℝ, ∀ a : LinkedPlaces.SliceIx N, ψ a = F a.1.1.val + G a.1.2.val := by
  obtain ⟨F, G, hs⟩ := (slice_rule_iff_split N _).1 h
  refine ⟨F, G, fun a => ?_⟩
  have ha : InSlice N a.1.1.val a.1.2.val :=
    ⟨Nat.le_of_lt_succ a.1.1.isLt, a.1.2.isLt, a.2⟩
  have := hs _ _ ha
  unfold extend at this
  rw [dif_pos ha, ← LinkedPlaces.SliceIx.eq_mk'] at this
  exact this

/-- **A region with a hole: the implication fails.** On the 3×3 grid of points with its centre
removed, no unit square has all four corners in the region (so the rule holds vacuously), yet the
field that is `1` at `(0,0)` and `0` elsewhere is not a split on the region. -/
theorem ring_counterexample :
    let S : ℕ → ℕ → Prop := fun i j => i ≤ 2 ∧ j ≤ 2 ∧ ¬ (i = 1 ∧ j = 1)
    let φ : ℕ → ℕ → ℝ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    (∀ i j, S i j → S (i + 1) j → S i (j + 1) → S (i + 1) (j + 1) → False) ∧
      ¬ ∃ F G : ℕ → ℝ, ∀ i j, S i j → φ i j = F i + G j := by
  intro S φ
  refine ⟨fun i j h1 h2 h3 h4 => by simp only [S] at *; omega, ?_⟩
  rintro ⟨F, G, h⟩
  have e00 := h 0 0 (by simp [S])
  have e01 := h 0 1 (by simp [S])
  have e21 := h 2 1 (by simp [S])
  have e20 := h 2 0 (by simp [S])
  simp [φ] at e00 e01 e21 e20
  linarith

/-! ## 7. The lattice rule is not a curvature condition -/

/-- **The loop sum of differences of any scalar field vanishes round every unit square.** -/
theorem loop_sum_zero (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    (φ (i + 1) j - φ i j) + (φ (i + 1) (j + 1) - φ (i + 1) j) - (φ (i + 1) (j + 1) - φ i (j + 1))
      - (φ i (j + 1) - φ i j) = 0 := by ring

/-- **`φ = i·j` has zero loop sums (as every field does) but violates the lattice rule.** -/
theorem product_violates_rule : ¬ LatticeRule (fun i j => (i : ℝ) * j) := by
  intro h
  have := h 0 0
  norm_num at this

/-! ## 2. Rank statements -/

open Matrix

/-- **A split two-way table has rank at most 2**: it is the product of an `m × 2` and a `2 × n`
matrix. -/
theorem split_rank_le_two {m n : ℕ} (F : Fin m → ℝ) (G : Fin n → ℝ) :
    (Matrix.of fun i j => F i + G j).rank ≤ 2 := by
  have hPQ : (Matrix.of fun i j => F i + G j) =
      (Matrix.of fun i (k : Fin 2) => if k = 0 then F i else 1) *
        (Matrix.of fun (k : Fin 2) j => if k = 0 then 1 else G j) := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hPQ]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

/-- **Split ⇔ no interaction term** on a rectangle with a corner `0`: the table is additive exactly
when every doubly-centred entry `M i j - M i 0 - M 0 j + M 0 0` vanishes. -/
theorem split_iff_no_interaction {m n : ℕ} (M : Fin (m + 1) → Fin (n + 1) → ℝ) :
    (∃ (F : Fin (m + 1) → ℝ) (G : Fin (n + 1) → ℝ), ∀ i j, M i j = F i + G j) ↔ ∀ i j, M i j - M i 0 - M 0 j + M 0 0 = 0 := by
  constructor
  · rintro ⟨F, G, h⟩ i j; rw [h, h, h, h]; ring
  · intro h
    exact ⟨fun i => M i 0, fun j => M 0 j - M 0 0, fun i j => by linarith [h i j]⟩

/-- **Rank at most 2 does not give a split:** the table `i·j` on `3 × 3` has rank at most 1 and
is not additive. -/
theorem rank_le_two_not_split :
    (Matrix.of fun (i j : Fin 3) => ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)).rank ≤ 1 ∧
      ¬ ∃ F G : Fin 3 → ℝ, ∀ i j : Fin 3, ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ) = F i + G j := by
  refine ⟨?_, ?_⟩
  · have : (Matrix.of fun (i j : Fin 3) => ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)) =
        vecMulVec (fun i : Fin 3 => ((i : ℕ) : ℝ)) (fun j : Fin 3 => ((j : ℕ) : ℝ)) := by
      ext i j; simp [vecMulVec_apply]
    rw [this]; exact rank_vecMulVec_le _ _
  · rintro ⟨F, G, h⟩
    have h11 := h 1 1; have h10 := h 1 0; have h01 := h 0 1; have h00 := h 0 0
    norm_num at h11 h10 h01 h00
    linarith

/-- A 1×1 submatrix with a non-zero entry gives rank at least 1. -/
theorem one_le_rank_of_ne {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) {i : m} {j : n}
    (h : M i j ≠ 0) : 1 ≤ M.rank := by
  have hs := rank_submatrix_le M (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hu : IsUnit (M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact Ne.isUnit (by simpa using h)
  rw [rank_of_isUnit _ hu, Fintype.card_fin] at hs
  exact hs

/-- **Rank at most 1 forces every 2×2 minor to vanish.** -/
theorem minor_zero_of_rank_le_one {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank ≤ 1) (i i' : m) (j j' : n) : M i j * M i' j' - M i j' * M i' j = 0 := by
  by_contra hne
  have hs := rank_submatrix_le M ![i, i'] ![j, j']
  have hu : IsUnit (M.submatrix ![i, i'] ![j, j']) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    exact Ne.isUnit (by simpa using hne)
  rw [rank_of_isUnit _ hu, Fintype.card_fin] at hs
  omega

/-- **With the collecting law's profile and a split field, the settled pattern is a rank-one
table**: `collectProfile β Φ (i, j) = e^{βF i} e^{βG j}`, so its rank is exactly 1 (on a non-empty
rectangle). -/
theorem collect_rank_one {m n : ℕ} (β : ℝ) (Φ : Fin (m + 1) × Fin (n + 1) → ℝ)
    (F : Fin (m + 1) → ℝ) (G : Fin (n + 1) → ℝ) (hΦ : ∀ i j, Φ (i, j) = F i + G j) :
    (Matrix.of fun i j => DriftDiffusion.collectProfile β Φ (i, j)) =
        vecMulVec (fun i => Real.exp (β * F i)) (fun j => Real.exp (β * G j)) ∧
      (Matrix.of fun i j => DriftDiffusion.collectProfile β Φ (i, j)).rank = 1 := by
  have hM : (Matrix.of fun i j => DriftDiffusion.collectProfile β Φ (i, j)) =
      vecMulVec (fun i => Real.exp (β * F i)) (fun j => Real.exp (β * G j)) := by
    ext i j
    simp only [of_apply, vecMulVec_apply, DriftDiffusion.collectProfile, hΦ, mul_add,
      Real.exp_add]
  refine ⟨hM, le_antisymm ?_ ?_⟩
  · rw [hM]; exact rank_vecMulVec_le _ _
  · exact one_le_rank_of_ne _ (i := 0) (j := 0)
      (by simp [DriftDiffusion.collectProfile, (Real.exp_pos _).ne'])

/-- **A positive table has vanishing 2×2 minors exactly when its log is a split field** (on a
rectangle with a corner `0`). -/
theorem pos_minors_iff_log_split {m n : ℕ} (u : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hu : ∀ i j, 0 < u i j) :
    (∀ i i' j j', u i j * u i' j' - u i j' * u i' j = 0) ↔
      ∃ (F : Fin (m + 1) → ℝ) (G : Fin (n + 1) → ℝ), ∀ i j, Real.log (u i j) = F i + G j := by
  constructor
  · intro h
    refine ⟨fun i => Real.log (u i 0), fun j => Real.log (u 0 j) - Real.log (u 0 0), fun i j => ?_⟩
    have h1 : u i j * u 0 0 = u i 0 * u 0 j := by linarith [h i 0 j 0]
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (hu i j).ne' (hu 0 0).ne', Real.log_mul (hu i 0).ne' (hu 0 j).ne'] at h2
    linarith
  · rintro ⟨F, G, h⟩ i i' j j'
    have e : ∀ a b, u a b = Real.exp (F a) * Real.exp (G b) := fun a b => by
      rw [← Real.exp_add, ← h, Real.exp_log (hu a b)]
    rw [e, e, e, e]; ring

/-- **A positive table of rank at most 1 has a split log.** -/
theorem pos_rank_one_log_split {m n : ℕ} (u : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hu : ∀ i j, 0 < u i j) (hr : (Matrix.of u).rank ≤ 1) :
    ∃ (F : Fin (m + 1) → ℝ) (G : Fin (n + 1) → ℝ), ∀ i j, Real.log (u i j) = F i + G j :=
  (pos_minors_iff_log_split u hu).1 fun i i' j j' => minor_zero_of_rank_le_one _ hr i i' j j'

/-- **The replacement on the slice region (a ragged table): unit-square minors.** A positive
field on the slice region has every unit-square 2×2 minor inside the region zero exactly when its
log is a split field on the region. -/
theorem slice_minors_iff_log_split (N : ℕ) (u : ℕ → ℕ → ℝ)
    (hu : ∀ i j, InSlice N i j → 0 < u i j) :
    (∀ i j, InSlice N i j → InSlice N (i + 1) (j + 1) →
        u (i + 1) (j + 1) * u i j = u (i + 1) j * u i (j + 1)) ↔
      ∃ F G : ℕ → ℝ, ∀ i j, InSlice N i j → Real.log (u i j) = F i + G j := by
  rw [← slice_rule_iff_split]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun h1 =>
    forall_congr' fun h2 => ?_
  have hA : InSlice N (i + 1) j := ⟨h2.1, h1.2.1, by have := h1.2.2; omega⟩
  have hB : InSlice N i (j + 1) := ⟨h1.1, h2.2.1, by have := h1.2.2; omega⟩
  have p1 := hu _ _ h1; have p2 := hu _ _ h2; have pA := hu _ _ hA; have pB := hu _ _ hB
  unfold RuleAt
  constructor
  · intro h
    have h' := congrArg Real.log h
    rw [Real.log_mul p2.ne' p1.ne', Real.log_mul pA.ne' pB.ne'] at h'
    linarith
  · intro h
    have : Real.log (u (i + 1) (j + 1) * u i j) = Real.log (u (i + 1) j * u i (j + 1)) := by
      rw [Real.log_mul p2.ne' p1.ne', Real.log_mul pA.ne' pB.ne']; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos p2 p1)) (Set.mem_Ioi.2 (mul_pos pA pB)) this

/-! ## 3. More than one snapshot: Cayley–Hamilton and rank (C-047, extends C-051 item 10) -/

section Observe

open Module Polynomial

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- **Later moments add nothing (Cayley–Hamilton).** If the inside reads zero at the first
`dim V` moments, it reads zero at every moment. -/
theorem later_moments_add_nothing (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (z : V)
    (h : ∀ k < finrank ℝ V, C ((A ^ k) z) = 0) (t : ℕ) : C ((A ^ t) z) = 0 := by
  by_cases h0 : finrank ℝ V = 0
  · have : z = 0 := (finrank_zero_iff_forall_zero.1 h0) z
    simp [this]
  · set χ := A.charpoly
    have hmon : χ.Monic := LinearMap.charpoly_monic A
    have hdeg : χ.natDegree = finrank ℝ V := LinearMap.charpoly_natDegree A
    have hne1 : χ ≠ 1 := by
      intro h1; rw [h1, natDegree_one] at hdeg; exact h0 hdeg.symm
    have hr : ((X : ℝ[X]) ^ t %ₘ χ).natDegree < finrank ℝ V := by
      rw [← hdeg]; exact natDegree_modByMonic_lt _ hmon hne1
    have hA : A ^ t = aeval A ((X : ℝ[X]) ^ t %ₘ χ) := by
      have e := congrArg (aeval A) (modByMonic_add_div ((X : ℝ[X]) ^ t) χ)
      rw [map_add, map_mul, LinearMap.aeval_self_charpoly, zero_mul, add_zero, map_pow,
        aeval_X] at e
      exact e.symm
    rw [hA, aeval_eq_sum_range' hr, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [LinearMap.smul_apply, map_smul, h k (Finset.mem_range.1 hk), smul_zero]

/-- **The first `dim V` moments decide.** Readings at the first `dim V` moments determine the inside
exactly when readings at all moments do (only the zero inside reads zero at every moment). -/
theorem first_dim_moments_iff (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) :
    Function.Injective (RecordSharpenings.stackRead C A (finrank ℝ V)) ↔
      ∀ z, (∀ t : ℕ, C ((A ^ t) z) = 0) → z = 0 := by
  rw [RecordSharpenings.stack_determines_iff]
  constructor
  · intro h z hz; exact h z fun k => hz k
  · intro h z hz
    exact h z (later_moments_add_nothing C A z fun k hk => hz ⟨k, hk⟩)

/-- **Any number of moments is no better than `dim V`.** If readings at some number `n` of moments
determine the inside, so do readings at the first `dim V`. -/
theorem stack_n_implies_dim (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (n : ℕ)
    (h : Function.Injective (RecordSharpenings.stackRead C A n)) :
    Function.Injective (RecordSharpenings.stackRead C A (finrank ℝ V)) := by
  rw [RecordSharpenings.stack_determines_iff] at h
  rw [first_dim_moments_iff]
  exact fun z hz => h z fun k => hz k

/-- **Determination ⇔ full rank** of any linear reading map on a finite-dimensional inside: it is
injective exactly when its range has dimension `dim V` (the rank of the stacked matrix). -/
theorem injective_iff_finrank_range (f : V →ₗ[ℝ] W) :
    Function.Injective f ↔ finrank ℝ (LinearMap.range f) = finrank ℝ V := by
  constructor
  · exact LinearMap.finrank_range_of_inj
  · intro h
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hk : finrank ℝ (LinearMap.ker f) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 hk

/-- **The stacked statement in rank form.** -/
theorem stack_injective_iff_rank (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (n : ℕ) :
    Function.Injective (RecordSharpenings.stackRead C A n) ↔
      finrank ℝ (LinearMap.range (RecordSharpenings.stackRead C A n)) = finrank ℝ V :=
  injective_iff_finrank_range _

omit [FiniteDimensional ℝ V] in
/-- **An inside that does not change, with more parts than readings, is never determined**,
whatever the number of moments (`A = 1`, `dim W < dim V`). -/
theorem static_not_determined [FiniteDimensional ℝ W] (C : V →ₗ[ℝ] W)
    (hlt : finrank ℝ W < finrank ℝ V) (n : ℕ) :
    ¬ Function.Injective (RecordSharpenings.stackRead C 1 n) := by
  intro h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have := LinearMap.finrank_le_finrank_of_injective h
    have h0 : Module.finrank ℝ (Fin 0 → W) = 0 := Module.finrank_zero_of_subsingleton
    omega
  · have hC := (RecordSharpenings.stack_static C hn).1 h
    have := LinearMap.finrank_le_finrank_of_injective hC
    omega

end Observe

/-! ## 4. What the ledger shows: the integrated balance (C-040) -/

section Ledger

variable {X S : Type*} [Fintype X] [Fintype S]

/-- **The stores' total at time `t`.** Given cumulative supply `Ps` and cumulative losses `Ls`
(functions whose rates are the book's total supply and total losses, both zero at time 0), under
the surface line at all times the stores hold
`Σ σ(t) = (Σ u(0) + Σ σ(0)) − Σ u(t) + Ps(t) − Ls(t)`. -/
theorem stores_total (r : SurfaceBook.Run X S) (hS : ∀ t, (r.book t).SurfaceLine)
    (Ps Ls : ℝ → ℝ) (hPs : ∀ t, HasDerivAt Ps (r.book t).totalSupply t)
    (hLs : ∀ t, HasDerivAt Ls (r.book t).losses t) (hP0 : Ps 0 = 0) (hL0 : Ls 0 = 0) (t : ℝ) :
    ∑ s, r.σ t s = (∑ x, r.u 0 x + ∑ s, r.σ 0 s) - ∑ x, r.u t x + Ps t - Ls t := by
  have hg : ∀ τ, HasDerivAt (fun τ => r.total τ - Ps τ + Ls τ) 0 τ := by
    intro τ
    have := ((r.total_rate hS τ).sub (hPs τ)).add (hLs τ)
    convert this using 1; ring
  have hc := is_const_of_deriv_eq_zero (fun τ => (hg τ).differentiableAt)
    (fun τ => (hg τ).deriv) t 0
  simp only [hP0, hL0, sub_zero, add_zero] at hc
  unfold SurfaceBook.Run.total at hc
  linarith

end Ledger

/-! ## 5. Recovery of the inside with known positions (C-047) -/

section Recovery

open ConeField TwoPartState FieldReadings Matrix

/-- A tool only, ADDED, adopts nothing. The `m × n` table of kernel values from the reading places
to the inside points. -/
def kernelMatrix {m n : ℕ} (K : Point → Point → ℝ) (P : Fin m → Point) (q : Fin n → Point) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun a b => K (P a) (q b)

theorem reads_eq_mulVec {m n : ℕ} (K : Point → Point → ℝ) (P : Fin m → Point) (q : Fin n → Point)
    (w : Fin n → ℝ) (hq : ∀ i, q i ∈ cone) (a : Fin m) :
    kernelGen K ⟨q, w, hq⟩ (P a) = (kernelMatrix K P q *ᵥ w) a := by
  simp only [kernelGen, kernelMatrix, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Known positions: the readings at `m` places determine the `n` weights exactly when the
`m × n` kernel table has rank `n`.** -/
theorem weights_determined_iff_rank {m n : ℕ} (K : Point → Point → ℝ) (P : Fin m → Point)
    (q : Fin n → Point) (hq : ∀ i, q i ∈ cone) :
    (∀ w w' : Fin n → ℝ, (∀ a, kernelGen K ⟨q, w, hq⟩ (P a) = kernelGen K ⟨q, w', hq⟩ (P a)) →
        w = w') ↔ (kernelMatrix K P q).rank = n := by
  have key : (∀ w w' : Fin n → ℝ,
      (∀ a, kernelGen K ⟨q, w, hq⟩ (P a) = kernelGen K ⟨q, w', hq⟩ (P a)) → w = w') ↔
      Function.Injective (kernelMatrix K P q).mulVecLin := by
    constructor
    · intro h w w' hw
      exact h w w' fun a => by
        rw [reads_eq_mulVec, reads_eq_mulVec]; exact congrFun hw a
    · intro h w w' hw
      apply h
      funext a
      have := hw a
      rw [reads_eq_mulVec, reads_eq_mulVec] at this
      exact this
  rw [key, injective_iff_finrank_range, Module.finrank_fin_fun]
  rfl

/-- **A mirror-symmetric arrangement fails:** two inside points that are mirror images across the
slice's upright plane, read at places in that plane, give two equal columns, so the weighting
`(1, −1)` reads zero at every place and the rank is not 2. -/
theorem mirror_pair_fails {m : ℕ} (k : ℝ → ℝ) (P : Fin m → Point) (hP : ∀ a, (P a).1 ∈ sliceLine)
    (q0 : Point) (hq0 : q0 ∈ cone) :
    let q : Fin 2 → Point := ![q0, mirrorPt q0]
    (kernelMatrix (sepKernel k) P q).rank ≠ 2 := by
  intro q
  have hq : ∀ i, q i ∈ cone := by
    intro i; fin_cases i
    · exact hq0
    · exact mirrorPt_mem_cone hq0
  intro hr
  have hdet := (weights_determined_iff_rank (sepKernel k) P q hq).2 hr
  have hcol : ∀ a, sepKernel k (P a) (mirrorPt q0) = sepKernel k (P a) q0 := by
    intro a
    have h := sepSq_mirror (P a) q0
    rw [mirrorPt_fixed (hP a)] at h
    unfold sepKernel sep; rw [h]
  have h01 := hdet ![1, -1] 0 fun a => by
    simp only [kernelGen, Fin.sum_univ_two]
    simp [q, hcol a]
  have := congrFun h01 0
  simp at this

/-- **A two-point example where the readings do determine the weights**, with the module's own
profile `1/(1+s²)`: inside points on the axis at heights `0` and `1/2`, places at separation `2`
from the axis at heights `0` and `1/2`. The table is `[[1/5, 4/21], [4/21, 1/5]]`, determinant
`41/11025 ≠ 0`. -/
theorem two_point_example :
    let q : Fin 2 → Point := ![(!₂[0, 0], 0), (!₂[0, 0], 1 / 2)]
    let P : Fin 2 → Point := ![(!₂[2, 0], 0), (!₂[2, 0], 1 / 2)]
    kernelMatrix (sepKernel invSq) P q = !![1 / 5, 4 / 21; 4 / 21, 1 / 5] ∧
      (kernelMatrix (sepKernel invSq) P q).rank = 2 := by
  intro q P
  have hk : ∀ p r : Point, sepKernel invSq p r = 1 / (1 + sepSq p r) := by
    intro p r
    unfold sepKernel invSq sep
    rw [Real.sq_sqrt (sepSq_nonneg p r)]
  have hM : kernelMatrix (sepKernel invSq) P q = !![1 / 5, 4 / 21; 4 / 21, 1 / 5] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · simp only [kernelMatrix, of_apply, hk, sepSq, q, P]
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
  refine ⟨hM, ?_⟩
  rw [hM]
  have hu : IsUnit (!![1 / 5, 4 / 21; 4 / 21, 1 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    exact Ne.isUnit (by norm_num)
  rw [rank_of_isUnit _ hu, Fintype.card_fin]

end Recovery

/-! ## 6. The cone's own topology: the cell domain in place coordinates -/

section Topology

/-- **The cell domain in place coordinates.** A place is a cell exactly when `0 ≤ h < 1` and
`1 − h ≤ r`; the direction is free. So the domain is a product: a circle of directions times the
half-plane region `Q = {(h, r) : 0 ≤ h < 1, 1 − h ≤ r}`. -/
theorem isCell_iff (P : Place) :
    MoveKinds.IsCell P ↔ 0 ≤ P.height ∧ P.height < 1 ∧ 1 - P.height ≤ P.axisDist := by
  unfold MoveKinds.IsCell Place.Outside coneRadius
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨P.height_mem.1, h2, h1⟩
  · rintro ⟨_, h2, h3⟩; exact ⟨⟨h3, fun h => absurd h.1 h2.ne⟩, h2⟩

/-- **No cell lies on the axis**: for a cell, the horizontal part of its point is non-zero. So the
map from cells to the punctured plane, `(x, y, h) ↦ (x, y)`, is well defined. -/
theorem cell_off_axis (P : Place) (hP : MoveKinds.IsCell P) : 0 < ‖(Interior.toPoint P).1‖ := by
  rw [Interior.toPoint_axisDist]
  exact Interior.axisDist_pos_of_outside P hP.1

/-- A tool only, ADDED, adopts nothing. The region `Q` of (height, axis distance) pairs. -/
def Q : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ 1 - p.1 ≤ p.2}

/-- **`Q` is convex**, hence contractible. -/
theorem Q_convex : Convex ℝ Q := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · positivity
  · rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0; simp at hab; subst hab; simpa using hy1
    · nlinarith
  · nlinarith

/-- **The straight-line deformation stays in the cell domain.** For `0 ≤ s ≤ 1`, the map
`(h, r) ↦ ((1 − s) h, (1 − s) r + s)` keeps `Q` in `Q`; at `s = 0` it is the identity and at `s = 1`
it sends everything to `(0, 1)`, the circle of radius 1 at height 0 (on the surface, a cell). With
the direction kept, this retracts the cell domain onto that circle. -/
theorem deform_stays {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p : ℝ × ℝ} (hp : p ∈ Q) :
    ((1 - s) * p.1, (1 - s) * p.2 + s) ∈ Q := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨mul_nonneg (by linarith) h0, ?_, ?_⟩
  · simp only; nlinarith
  · simp only; nlinarith

theorem deform_ends (p : ℝ × ℝ) :
    ((1 - (0 : ℝ)) * p.1, (1 - (0 : ℝ)) * p.2 + 0) = p ∧
      ((1 - (1 : ℝ)) * p.1, (1 - (1 : ℝ)) * p.2 + 1) = ((0 : ℝ), (1 : ℝ)) := by
  constructor <;> ext <;> simp

theorem base_circle_in_Q : ((0 : ℝ), (1 : ℝ)) ∈ Q := by
  refine ⟨le_refl _, by norm_num, by norm_num⟩

end Topology

end

end ObeliskV1.TheoristCheck.T5

open ObeliskV1.TheoristCheck.T5
