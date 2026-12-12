import ObeliskV6.Analysis.Substrate.PairingGramJoin
import ObeliskV6.Bridges.PairingIsingRank

/-!
# Join: the all-size Ising pairing Gram matrix over `ℝ` is positive semidefinite, of rank `2^(m−1)`

Joins the core modules `Bridges.PairingIsingGram` and `Bridges.PairingIsingRank`, which work over
the exact coefficients `Scalar = ℚ[δ]` with `δ² = 2`, to `PairingGramJoin`, which reads the
loop-counting form `⟨p, q⟩ = d ^ loops p q` over `ℝ`. The stated choice is the positive square
root: the ring map `a + b δ ↦ a + b √2` (`realOf`). It is injective (`√2` is irrational), so
nothing of the exact algebra is lost on the way.

Throughout, `n` is the index of `PairingIsingRank`: `m = n + 1` cells, `2m` endpoints, the
coordinate cube `Cube n` with `2^n = 2^(m−1)` points.

**Proved.**
* `realOf_add`, `realOf_mul`, `realOf_pow`, `realOf_delta` (`δ ↦ √2`), `realOf_injective`:
  the join is an injective ring map.
* `realOf_cubeSum`: the core's recursive cube sum is the Mathlib sum over `Fin n → Bool`.
* `sqrt_two_pow_loops`: for every two valid noncrossing pairings of `2m` endpoints,
  `√2 ^ loops p q = (√2/2)^m · Σₓ vₚ(x) v_q(x)`, the real image of
  `PairingIsingGram.pairingGram_eq_loop_power`.
* `realGram_eq_transpose_mul`: for any finite family `P` of such pairings, the loop Gram matrix
  `G = (√2 ^ loops (P i) (P j))` is `Eᵀ E`, with `E` the cube coordinates of `P` scaled by
  `(√2/2)^(m/2)`.
* `realGram_posSemidef`, `realGram_quadratic_nonneg`: **positivity at every number of cells.**
  `G` is positive semidefinite; `Σᵢⱼ cᵢ cⱼ √2^loops(Pᵢ, Pⱼ) ≥ 0` for every real `c`. This is the
  positivity `PairingGramJoin` left open (cited there to Jones), now proved.
* `realGram_rank_le`: every such Gram matrix has rank at most `2^n`.
* `realGram_rank`: **exact real rank.** If the family contains the `2^n` interval pairings of
  `PairingIsingRank`, its Gram matrix has rank exactly `2^n = 2^(m−1)`. The proof sends the core's
  explicit coefficient extraction (`realize_coefficients`) through `realOf`: every coordinate
  vector of the cube is a real combination of the pairings' vectors.
* `intervalGram_posDef`: the Gram matrix of the interval pairings alone is positive definite.
* `twoCell_posDef`, `twoCell_constant`: at two cells the join is `PairingGramJoin`'s own pair
  `p₁, p₂` at `d = √2`: the Gram matrix `[[2, √2], [√2, 2]]` is positive definite and
  `gramCReal √2 = 0`.
-/

namespace Obelisk.Substrate.PairingIsingReal

open Matrix
open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingIsingLinear
open ObeliskV6.Bridges.PairingIsingRank

noncomputable section

/-! ### The ring map `a + b δ ↦ a + b √2` -/

/-- The positive real reading of `ℚ[δ]`, `δ² = 2`. -/
def realOf (a : Scalar) : ℝ := (a.rat : ℝ) + (a.root : ℝ) * √2

theorem sqrt_two_mul_self : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

@[simp] theorem realOf_add (a b : Scalar) : realOf (a + b) = realOf a + realOf b := by
  simp only [realOf, Scalar.add_rat, Scalar.add_root]
  push_cast
  ring

@[simp] theorem realOf_mul (a b : Scalar) : realOf (a * b) = realOf a * realOf b := by
  simp only [realOf, Scalar.mul_rat, Scalar.mul_root]
  push_cast
  linear_combination (-((a.root : ℝ) * b.root)) * sqrt_two_mul_self

@[simp] theorem realOf_neg (a : Scalar) : realOf (-a) = -realOf a := by
  simp only [realOf, Scalar.neg_rat, Scalar.neg_root]
  push_cast
  ring

@[simp] theorem realOf_sub (a b : Scalar) : realOf (a - b) = realOf a - realOf b := by
  simp only [realOf, Scalar.sub_rat, Scalar.sub_root]
  push_cast
  ring

@[simp] theorem realOf_zero : realOf 0 = 0 := by simp [realOf]

@[simp] theorem realOf_one : realOf 1 = 1 := by simp [realOf]

@[simp] theorem realOf_pow (a : Scalar) (k : ℕ) : realOf (a ^ k) = realOf a ^ k := by
  induction k with
  | zero => simp [realOf]
  | succ k ih => rw [Scalar.pow_succ, realOf_mul, ih, _root_.pow_succ]

@[simp] theorem realOf_delta : realOf delta = √2 := by simp [realOf, delta]

theorem realOf_invDelta : realOf invDelta = √2 / 2 := by
  simp only [realOf, invDelta]
  push_cast
  ring

theorem realOf_metricWeight (m : ℕ) : realOf (metricWeight m) = (√2 / 2) ^ m := by
  rw [metricWeight, realOf_pow, realOf_invDelta]

/-- The join loses nothing: `√2` is irrational. -/
theorem realOf_injective : Function.Injective realOf := by
  intro a b h
  simp only [realOf] at h
  have hroot : a.root = b.root := by
    by_contra hne
    have hne' : ((a.root : ℝ) - b.root) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply irrational_sqrt_two
    refine ⟨(b.rat - a.rat) / (a.root - b.root), ?_⟩
    push_cast
    field_simp
    linarith
  have hrat : a.rat = b.rat := by
    rw [hroot] at h
    exact_mod_cast add_right_cancel h
  exact Scalar.ext hrat hroot

/-- The core's recursive cube sum is the sum over the finite cube. -/
theorem realOf_cubeSum (n : ℕ) (f : Cube n → Scalar) :
    realOf (Endpoint.cubeSum n f) = ∑ x : Cube n, realOf (f x) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Endpoint.cubeSum]
    congr 2
  | succ n ih =>
    simp only [Endpoint.cubeSum, realOf_add, ih]
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      add_comm]
    rfl

/-! ### The loop Gram form over `ℝ` -/

/-- The level weight `(√2/2)^m`, `m = n + 1` cells. -/
def weight (n : ℕ) : ℝ := (√2 / 2) ^ (n + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

/-- The real cube coordinates of a matching. -/
def realState (n : ℕ) (p : Matching n) : Cube n → ℝ := fun x => realOf (state n p x)

/-- **The real loop form factors through the cube.** -/
theorem sqrt_two_pow_loops (n : ℕ) (p q : Matching n) :
    √2 ^ loops p.raw q.raw = weight n * ∑ x : Cube n, realState n p x * realState n q x := by
  have h := congrArg realOf (state_form n p q)
  rw [realOf_pow, realOf_delta] at h
  rw [← h, Duality.form, realOf_mul, realOf_metricWeight, realOf_cubeSum]
  simp only [realOf_mul, realState, weight]

/-- The loop Gram matrix of a family of matchings at `d = √2`. -/
def realGram {ι : Type*} (n : ℕ) (P : ι → Matching n) : Matrix ι ι ℝ :=
  Matrix.of fun i j => √2 ^ loops (P i).raw (P j).raw

/-- The scaled cube coordinates: column `i` is `√weight · v_{P i}`. -/
def coordMatrix {ι : Type*} (n : ℕ) (P : ι → Matching n) : Matrix (Cube n) ι ℝ :=
  Matrix.of fun x i => √(weight n) * realState n (P i) x

/-- **`G = Eᵀ E`.** -/
theorem realGram_eq_transpose_mul {ι : Type*} (n : ℕ) (P : ι → Matching n) :
    realGram n P = (coordMatrix n P)ᵀ * coordMatrix n P := by
  ext i j
  simp only [realGram, coordMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sqrt_two_pow_loops, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw := Real.mul_self_sqrt (weight_pos n).le
  linear_combination (-(realState n (P i) x * realState n (P j) x)) * hw

/-- **Positivity at every number of cells.** -/
theorem realGram_posSemidef {ι : Type*} [Fintype ι] (n : ℕ) (P : ι → Matching n) :
    (realGram n P).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (coordMatrix n P)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [realGram_eq_transpose_mul]
  exact h

/-- The same positivity, written out: `Σᵢⱼ cᵢ cⱼ √2^loops(Pᵢ, Pⱼ) ≥ 0`. -/
theorem realGram_quadratic_nonneg {ι : Type*} [Fintype ι] (n : ℕ) (P : ι → Matching n)
    (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * √2 ^ loops (P i).raw (P j).raw := by
  have h := (realGram_posSemidef n P).dotProduct_mulVec_nonneg c
  simp only [star_trivial, dotProduct, mulVec, realGram, Matrix.of_apply, Finset.mul_sum] at h
  convert h using 2 with i _
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Every loop Gram matrix at `d = √2` has rank at most `2^n`. -/
theorem realGram_rank_le {ι : Type*} [Fintype ι] (n : ℕ) (P : ι → Matching n) :
    (realGram n P).rank ≤ 2 ^ n := by
  rw [realGram_eq_transpose_mul, rank_transpose_mul_self]
  refine (rank_le_card_height _).trans (le_of_eq ?_)
  simp

/-! ### Exact rank -/

/-- A formal sum whose matchings all lie in the family realizes, over `ℝ`, a vector in the span
of the family's columns. -/
theorem realize_mem_span {ι : Type*} (n : ℕ) (P : ι → Matching n) (c : FormalSum n)
    (hc : ∀ ap ∈ c, ∃ i, P i = ap.2) :
    (fun x => realOf (realize n c x)) ∈
      Submodule.span ℝ (Set.range (coordMatrix n P).col) := by
  induction c with
  | nil =>
    have e : (fun x => realOf (realize n [] x)) = 0 := by
      funext x
      simp [realize_nil]
    rw [e]
    exact Submodule.zero_mem _
  | cons ap c ih =>
    rcases ap with ⟨a, p⟩
    obtain ⟨i, hi⟩ := hc (a, p) List.mem_cons_self
    have hrest := ih fun bq hbq => hc bq (List.mem_cons_of_mem _ hbq)
    have hw : √(weight n) ≠ 0 := (Real.sqrt_pos.mpr (weight_pos n)).ne'
    have e : (fun x => realOf (realize n ((a, p) :: c) x)) =
        (realOf a / √(weight n)) • (coordMatrix n P).col i +
          fun x => realOf (realize n c x) := by
      funext x
      simp only [realize_cons, realOf_add, realOf_mul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.col_apply, coordMatrix, Matrix.of_apply, realState, hi]
      field_simp
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) hrest

/-- If the family contains every interval pairing, its columns span the whole real cube. -/
theorem span_cols_eq_top {ι : Type*} (n : ℕ) (P : ι → Matching n)
    (hP : ∀ s, ∃ i, P i = intervalMatching n s) :
    Submodule.span ℝ (Set.range (coordMatrix n P).col) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  let e : Cube n → Scalar := fun x => if y = x then 1 else 0
  have he : (fun x => if y = x then (1 : ℝ) else 0) =
      fun x => realOf (realize n (intervalCombination n (coefficients n e)) x) := by
    rw [realize_coefficients]
    funext x
    simp only [e]
    split_ifs <;> simp
  rw [he]
  refine realize_mem_span n P _ fun ap hap => ?_
  simp only [intervalCombination, List.mem_map] at hap
  obtain ⟨s, _, rfl⟩ := hap
  exact hP s

/-- **Exact real rank `2^n = 2^(m−1)`.** -/
theorem realGram_rank {ι : Type*} [Fintype ι] (n : ℕ) (P : ι → Matching n)
    (hP : ∀ s, ∃ i, P i = intervalMatching n s) :
    (realGram n P).rank = 2 ^ n := by
  rw [realGram_eq_transpose_mul, rank_transpose_mul_self, rank_eq_finrank_span_cols,
    span_cols_eq_top n P hP, finrank_top]
  simp

/-- The interval pairings, indexed by the cube. -/
def intervalFamily (n : ℕ) : Cube n → Matching n :=
  fun x => intervalMatching n (Basis.ofCube n x)

theorem intervalFamily_complete (n : ℕ) (s : Basis.BitWord n) :
    ∃ x, intervalFamily n x = intervalMatching n s :=
  ⟨Basis.toCube n s, by rw [intervalFamily, Basis.ofCube_toCube]⟩

/-- **The interval pairings have a positive definite Gram matrix.** -/
theorem intervalGram_posDef (n : ℕ) : (realGram n (intervalFamily n)).PosDef := by
  classical
  refine (realGram_posSemidef n _).posDef_iff_isUnit.mpr ?_
  rw [← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
    realGram_rank n _ (intervalFamily_complete n)]
  simp

/-! ### Two cells: `PairingGramJoin`'s pair at `d = √2` -/

/-- `p₁` as a matching of two cells. -/
def m₁ : Matching 1 := ⟨p₁, by decide, by decide, by decide⟩

/-- `p₂` as a matching of two cells. -/
def m₂ : Matching 1 := ⟨p₂, by decide, by decide, by decide⟩

/-- The two-cell Gram matrix is `[[2, √2], [√2, 2]]`, and it is positive definite. -/
theorem twoCell_posDef : (realGram 1 ![m₁, m₂]).PosDef := by
  classical
  refine (realGram_posSemidef 1 _).posDef_iff_det_ne_zero.mpr ?_
  have h21 : loops p₂ p₁ = 1 := by decide
  rw [Matrix.det_fin_two]
  simp only [realGram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    m₁, m₂, loops_p₁_p₁, loops_p₁_p₂, loops_p₂_p₂, h21]
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [h2, pow_one, sqrt_two_mul_self]
  norm_num

/-- At `d = √2` the loop-counting constant of `PairingGramJoin` vanishes. -/
theorem twoCell_constant : gramCReal √2 = 0 :=
  gramCReal_four √2 (Real.sq_sqrt (by norm_num))

end

end Obelisk.Substrate.PairingIsingReal
